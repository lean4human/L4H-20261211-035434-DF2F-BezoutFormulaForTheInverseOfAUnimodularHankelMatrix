import Target

open Polynomial

private def cross {R : Type} [CommRing R] (c d : Polynomial R) (i k : ℕ) : R :=
  c.coeff i * d.coeff k - d.coeff i * c.coeff k

private noncomputable def bezout {R : Type} [CommRing R] (c d : Polynomial R) (r k : ℕ) : R :=
  -∑ v ∈ Finset.range (k + 1), cross c d (r + k - v) v

private theorem cross_sum {R : Type} [CommRing R] (c d : Polynomial R) (m : ℕ) :
    (∑ v ∈ Finset.range (m + 1), cross c d (m - v) v) = 0 := by
  unfold cross
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  conv_lhs => rw [← Finset.sum_range_reflect (fun v => c.coeff (m - v) * d.coeff v)]
  apply Finset.sum_congr rfl
  intro v hv
  have hvm := Finset.mem_range.mp hv
  rw [show m + 1 - 1 - v = m - v by omega, show m - (m - v) = v by omega, mul_comm]

private theorem bezout_zero_row {R : Type} [CommRing R] (c d : Polynomial R) (k : ℕ) :
    bezout c d 0 k = 0 := by
  simp [bezout, cross_sum]

private theorem bezout_zero_col {R : Type} [CommRing R] (c d : Polynomial R) (r : ℕ) :
    bezout c d r 0 = -cross c d r 0 := by
  simp [bezout]

private theorem bezout_succ_col {R : Type} [CommRing R] (c d : Polynomial R) (r k : ℕ) :
    bezout c d r (k + 1) = bezout c d (r + 1) k - cross c d r (k + 1) := by
  unfold bezout
  rw [Finset.sum_range_succ, neg_add_rev, sub_eq_add_neg, add_comm]
  congr 2
  · apply Finset.sum_congr rfl
    intro v _
    rw [show r + (k + 1) = r + 1 + k by omega]
  · rw [show r + (k + 1) - (k + 1) = r by omega]

private theorem bezout_end_row {R : Type} [CommRing R] (c d : Polynomial R) (N k : ℕ)
    (hc : c.coeff N = 1) (hc0 : ∀ j, N < j → c.coeff j = 0)
    (hd0 : ∀ j, N ≤ j → d.coeff j = 0) :
    bezout c d N k = -d.coeff k := by
  unfold bezout
  rw [Finset.sum_eq_single k]
  · simp [cross, hc, hd0 _ le_rfl]
  · intro v hv hne
    have hvk := Finset.mem_range.mp hv
    simp [cross, hc0 (N + k - v) (by omega), hd0 (N + k - v) (by omega)]
  · simp

private theorem bezout_beyond_row {R : Type} [CommRing R] (c d : Polynomial R) (N r k : ℕ)
    (hr : N < r) (hc0 : ∀ j, N < j → c.coeff j = 0)
    (hd0 : ∀ j, N ≤ j → d.coeff j = 0) :
    bezout c d r k = 0 := by
  unfold bezout
  rw [Finset.sum_eq_zero, neg_zero]
  intro v hv
  have hvk := Finset.mem_range.mp hv
  simp [cross, hc0 (r + k - v) (by omega), hd0 (r + k - v) (by omega)]

private theorem bezout_end_col {R : Type} [CommRing R] (c d : Polynomial R) (N r : ℕ)
    (hN : 0 < N) (hc : c.coeff N = 1) (hc0 : ∀ j, N < j → c.coeff j = 0)
    (hd0 : ∀ j, N ≤ j → d.coeff j = 0) :
    bezout c d (r + 1) (N - 1) = -d.coeff r := by
  have ht : r + 1 + (N - 1) = N + r := by omega
  have hcount : N - 1 + 1 = N := by omega
  have htail : (∑ v ∈ Finset.range (r + 1), cross c d (N + r - (N + v)) (N + v))
      = -d.coeff r := by
    rw [Finset.sum_eq_single 0]
    · simp [cross, hc, hd0 _ le_rfl]
    · intro v _ hv
      simp [cross, hc0 (N + v) (by omega), hd0 (N + v) (by omega)]
    · simp
  have hsum := cross_sum c d (N + r)
  rw [show N + r + 1 = N + (r + 1) by omega, Finset.sum_range_add, htail] at hsum
  unfold bezout
  rw [ht, hcount]
  rw [eq_neg_of_add_eq_zero_left hsum, neg_neg]

private noncomputable def moments {R : Type} [CommRing R] (N : ℕ)
    (g : ℕ → R) (c d : Polynomial R) (r v : ℕ) : R :=
  ∑ k ∈ Finset.range N, bezout c d r k * g (k + v)

private theorem moment_step {R : Type} [CommRing R] (N : ℕ)
    (g : ℕ → R) (c d : Polynomial R) (r v : ℕ) (hN : 0 < N)
    (hcol : bezout c d (r + 1) (N - 1) = -d.coeff r)
    (hcv : (∑ k ∈ Finset.range N, c.coeff k * g (k + v)) = -g (N + v))
    (hdv : (∑ k ∈ Finset.range N, d.coeff k * g (k + v)) = 0) :
    moments N g c d r v = moments N g c d (r + 1) (v + 1) := by
  let prev (k : ℕ) : R := if k = 0 then 0 else bezout c d (r + 1) (k - 1) * g (k + v)
  have hrec : (∑ k ∈ Finset.range N, bezout c d r k * g (k + v)) =
      (∑ k ∈ Finset.range N, prev k) -
      (∑ k ∈ Finset.range N, cross c d r k * g (k + v)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    cases k with
    | zero => simp [prev, bezout_zero_col]
    | succ k =>
      rw [bezout_succ_col]
      simp [prev, sub_mul]
  have hprev : (∑ k ∈ Finset.range N, prev k) =
      moments N g c d (r + 1) (v + 1) + d.coeff r * g (N + v) := by
    have hcount : N - 1 + 1 = N := by omega
    have hs : (∑ k ∈ Finset.range N, prev k) =
        ∑ k ∈ Finset.range (N - 1), bezout c d (r + 1) k * g (k + (v + 1)) := by
      conv_lhs => rw [← hcount, Finset.sum_range_succ']
      simp only [prev, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [show k + 1 + v = k + (v + 1) by omega]
    unfold moments
    have hsplit := Finset.sum_range_succ
      (fun k => bezout c d (r + 1) k * g (k + (v + 1))) (N - 1)
    rw [hcount, hcol, show N - 1 + (v + 1) = N + v by omega] at hsplit
    rw [hs, hsplit]
    ring
  unfold moments at hrec ⊢
  rw [hrec, hprev]
  simp only [cross, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hcv, hdv]
  unfold moments
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro R _ N g c d _ hmonic hdegree hd hcm hdm i k
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hcN : c.coeff N = 1 := hdegree ▸ hmonic.coeff_natDegree
  have hc0 : ∀ j, N < j → c.coeff j = 0 := by
    intro j hj
    exact coeff_eq_zero_of_natDegree_lt (hdegree.symm ▸ hj)
  have hd0 := (degree_lt_iff_coeff_zero d N).mp hd
  have hc_sum (v : ℕ) (hv : v < N) :
      (∑ j ∈ Finset.range N, c.coeff j * g (j + v)) = -g (N + v) := by
    have H := hcm v hv
    unfold momentL at H
    rw [c.sum_over_range (fun j => zero_mul (g (j + v))), hdegree,
      Finset.sum_range_succ, hcN, one_mul] at H
    exact eq_neg_of_add_eq_zero_left H
  have hd_sum (v : ℕ) (hv : v < N) :
      (∑ j ∈ Finset.range N, d.coeff j * g (j + v)) = if v = N - 1 then -1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => d.coeff j * g (j + v))]
    rw [Polynomial.sum_fin (fun j a => a * g (j + v)) (fun _ => zero_mul _) hd]
    exact hdm v hv
  have hstep (r v : ℕ) (hv : v + 1 < N) :
      moments N g c d r v = moments N g c d (r + 1) (v + 1) := by
    apply moment_step N g c d r v hN (bezout_end_col c d N r hN hcN hc0 hd0)
      (hc_sum v (by omega))
    rw [hd_sum v (by omega), ite_eq_right (by omega)]
  have hshift (r v t : ℕ) (ht : v + t < N) :
      moments N g c d r v = moments N g c d (r + t) (v + t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      exact (ih (by omega)).trans (hstep (r + t) (v + t) (by omega))
  have hzero (v : ℕ) : moments N g c d 0 v = 0 := by
    simp [moments, bezout_zero_row]
  have hbeyond (r v : ℕ) (hr : N < r) : moments N g c d r v = 0 := by
    simp [moments, bezout_beyond_row c d N r _ hr hc0 hd0]
  have hend : moments N g c d N (N - 1) = 1 := by
    simp only [moments, bezout_end_row c d N _ hcN hc0 hd0, neg_mul, Finset.sum_neg_distrib,
      hd_sum (N - 1) (by omega), ite_true, neg_neg]
  have hmatrix (a b : Fin N) : moments N g c d ((a : ℕ) + 1) b =
      if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst b
      have hs := hshift ((a : ℕ) + 1) a (N - 1 - a) (by omega)
      rw [show (a : ℕ) + 1 + (N - 1 - a) = N by omega,
        show (a : ℕ) + (N - 1 - a) = N - 1 by omega, hend] at hs
      simpa using hs
    · rw [ite_eq_right hab]
      by_cases hl : (a : ℕ) < b
      · have hs := hshift 0 ((b : ℕ) - ((a : ℕ) + 1)) ((a : ℕ) + 1) (by omega)
        rw [zero_add, show (b : ℕ) - ((a : ℕ) + 1) + ((a : ℕ) + 1) = b by omega,
          hzero] at hs
        exact hs.symm
      · have hne : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
        have hs := hshift ((a : ℕ) + 1) b (N - (a : ℕ)) (by omega)
        rw [hbeyond ((a : ℕ) + 1 + (N - (a : ℕ))) _ (by omega)] at hs
        exact hs
  let B : Matrix (Fin N) (Fin N) R := Matrix.of fun a b => bezout c d ((a : ℕ) + 1) b
  let H : Matrix (Fin N) (Fin N) R := Matrix.of fun a b => g ((a : ℕ) + (b : ℕ))
  have hBH : B * H = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ j : Fin N, bezout c d ((a : ℕ) + 1) j * g ((j : ℕ) + b)) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => bezout c d ((a : ℕ) + 1) j * g (j + b))]
    exact hmatrix a b
  change H⁻¹ i k = _
  rw [Matrix.inv_eq_left_inv hBH]
  simp only [B, Matrix.of_apply, bezout, cross, Nat.add_right_comm (i : ℕ) 1 (k : ℕ)]
