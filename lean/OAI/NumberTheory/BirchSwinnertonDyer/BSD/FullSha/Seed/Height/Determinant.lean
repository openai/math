module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Height upper bound using a single determinant

Over Qbar, take square M,N, with M invertible; and a full-row-rank matrix W.
Suppose `W*M⁻¹*N = diag(λ) * W`. Then the **sum** of heights of the λ
is bounded by the total cost of rows of (M N), up to archimedean overhead
`O(n log(n+1))`.

We use an elementary determinant inequality at each place:
det M times a partial product of eigenvalues can be realized as det M'
where M' has controlled row lengths, via an update of rank at most
the number of eigenvalues in the partial product.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height

open P2 Pole Module Matrix

lemma basis_choice {I V : Type} [AddCommGroup V] [Module Qbar V] (b : Basis I Qbar V)
    {s : Set V} (hs : ⊤ ≤ Submodule.span Qbar s) :
    ∃ c : Basis I Qbar V, ∀ i, c i ∈ s := by
  let c := Basis.ofSpan hs
  refine ⟨c.reindex (c.indexEquiv b),fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset hs (Set.mem_range_self _)

variable {I J : Type} [Fintype I] [Fintype J]

section minor
variable [DecidableEq J]

private lemma exists_minor (W : Matrix J I Qbar) (hw : LinearIndependent Qbar W.row) :
    ∃ c : J → I, (W.submatrix id c).det ≠ 0 := by
  have hs : ⊤ ≤ Submodule.span Qbar (Set.range W.col) := by
    apply top_le_iff.mpr
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hw.rank_matrix, finrank_pi]
  obtain ⟨b,hb⟩ := basis_choice (Pi.basisFun Qbar J) hs
  choose c hc using hb
  have h : LinearIndependent Qbar (W.submatrix id c).col := by
    rw [show (W.submatrix id c).col = b from funext hc]
    exact b.linearIndependent
  exact ⟨c,((Matrix.isUnit_iff_isUnit_det _).mp
    (linearIndependent_cols_iff_isUnit.mp h)).ne_zero⟩

private lemma max_minor (W : Matrix J I Qbar) (hw : LinearIndependent Qbar W.row)
    (v : AbsPlace) :
    ∃ c : J → I, IsUnit (W.submatrix id c).det ∧
      ∀ j i, v.abs (((W.submatrix id c)⁻¹ * W) j i) ≤ 1 := by
  obtain ⟨c',hc'⟩ := exists_minor W hw
  have : Nonempty (J → I) := ⟨c'⟩
  obtain ⟨c,hc⟩ := Finite.exists_max (fun c => v.abs (W.submatrix id c).det)
  let A := W.submatrix id c
  have hp : 0 < v.abs A.det := (v.abs.pos_iff.mpr hc').trans_le (hc c')
  have ha : IsUnit A.det := (v.abs.pos_iff.mp hp).isUnit
  refine ⟨c,ha,fun j i => ?_⟩
  let b k := (A⁻¹ * W) k i
  have hk (k) : ∑ l, b l • A k l = W k i := by
    simp_rw [smul_eq_mul]
    rw [show (∑ l, b l * A k l) = (A * (A⁻¹ * W)) k i from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _, mul_nonsing_inv_cancel_left _ _ ha]
  have hm := A.det_updateCol_sum j b
  simp_rw [hk, smul_eq_mul] at hm
  apply (mul_le_mul_iff_left₀ hp).mp
  change v.abs (b j) * _ ≤ _
  rw [← map_mul, ← hm, one_mul]
  have e : A.updateCol j (fun k => W k i) = W.submatrix id (Function.update c j i) := by
    ext k l; by_cases hl : l = j <;> simp [hl,A]
  rw [e]; apply hc

private lemma updated [DecidableEq I] (M N : Matrix I I Qbar)
    (W : Matrix J I Qbar) (a : J → Qbar)
    (hm : IsUnit M.det) (he : W * M⁻¹ * N = diagonal a * W)
    (c : J → I) (hc : IsUnit (W.submatrix id c).det) :
    (M + ((N - M).submatrix id c) * ((W.submatrix id c)⁻¹ * W)).det =
      M.det * ∏ j, a j := by
  let A := W.submatrix id c
  have h : W * M⁻¹ * (N - M) = (diagonal a - 1) * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul, he, nonsing_inv_mul_cancel_right _ _ hm, Matrix.one_mul]
  have h' : W * M⁻¹ * (N - M).submatrix id c = (diagonal a - 1) * A :=
    congrArg (fun T => Matrix.submatrix T id c) h
  rw [← Matrix.mul_assoc, Matrix.det_add_mul _ _ hm, ← Matrix.mul_assoc, h',
    Matrix.mul_nonsing_inv_cancel_right A _ hc, add_sub_cancel, det_diagonal]

end minor

lemma log_nat_le {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : (n : ℝ) ≤ Real.exp L) :
    Real.log n ≤ L := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simpa
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h

private lemma fits_det [DecidableEq I] (M : Matrix I I Qbar) (p : I → Pole)
    (h : ∀ i j, (p i).Fits (M i j))
    (L : ℝ) (hL : 0 ≤ L) (hn : (Fintype.card I : ℝ) ≤ Real.exp L) :
    (∑ i, (p i + L • Pole.H)).Fits M.det := by
  rw [← det_transpose M, det_apply']
  refine (Fits.sum (p := ∑ i, p i) ?_).mono ?_
  · intro σ _
    have hf : (∑ i, p i).Fits (∏ i, Mᵀ (σ i) i) := by
      intro v
      rw [map_prod, Pole.sum_apply, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => v.abs.nonneg _) (fun _ _ => h _ _ v)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
    · simpa [he]
    · simpa [he] using hf.neg
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul]
  have : Real.log (Fintype.card (Equiv.Perm I)) ≤ Fintype.card I * L := by
    apply log_nat_le (by positivity)
    rw [Fintype.card_perm, Real.exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hn _)
    exact_mod_cast Nat.factorial_le_pow _
  gcongr
  exact Pole.H_nonneg
  simpa

private lemma harmless {T : Type} [Fintype T] (u : T → Qbar) (v : AbsPlace)
    (hu : ∀ t, v.abs (u t) ≤ 1) :
    ∃ q : Pole, 0 ≤ q ∧ q (.inl v) = 0 ∧ ∀ t, q.Fits (u t) := by
  refine ⟨∑ t, (growth (u t))⁺, Finset.sum_nonneg (fun _ _ => posPart_nonneg _), ?_,
    fun t => (fits_posPart_growth _).mono ?_⟩
  · rw [Pole.sum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [posPart_apply, growth_inl, posPart_eq_zero]
    exact Real.log_nonpos (v.abs.nonneg _) (hu _)
  · exact Finset.single_le_sum (f := fun t => (growth (u t))⁺)
      (fun _ _ => posPart_nonneg _) (Finset.mem_univ t)

section eigen

variable [DecidableEq I] (M N : Matrix I I Qbar)
    (W : Matrix J I Qbar) (a : J → Qbar)
    (hm : IsUnit M.det)
    (hw : LinearIndependent Qbar W.row)
    -- Avoid diagonal here as DecidableEq J not assumed
    (he : ∀ j i, (W * M⁻¹ * N) j i = a j * W j i)
    (p : I → Pole)
    (hM : ∀ i j, (p i).Fits (M i j))
    (hN : ∀ i j, (p i).Fits (N i j))
    (L : ℝ) (hL : Real.log 2 ≤ L)
    (hn : (Fintype.card I : ℝ) ≤ Real.exp L)
include hm hw he hM hN hL hn

private lemma fits_eigen :
    (∑ i, (p i + (4 * L) • Pole.H)).Fits (M.det * ∏ j, a j) := by
  classical
  intro v
  obtain ⟨c,hc,hc'⟩ := max_minor W hw v
  let U := (W.submatrix id c)⁻¹ * W
  let X := (N - M).submatrix id c
  obtain ⟨q,hq,hv,hU⟩ := harmless (fun t : J × I => U t.1 t.2) v (fun _ => hc' _ _)
  have hL0 : 0 ≤ L := (Real.log_nonneg (by norm_num)).trans hL
  let r := L • Pole.H
  have hr : 0 ≤ r := smul_nonneg hL0 Pole.H_nonneg
  have h₂ : Real.log 2 • Pole.H ≤ r := smul_le_smul_of_nonneg_right hL Pole.H_nonneg
  have hj : Real.log (Finset.univ (α := J)).card • Pole.H ≤ r := by
    apply smul_le_smul_of_nonneg_right _ Pole.H_nonneg
    apply log_nat_le hL0
    rw [Finset.card_univ]
    apply le_trans _ hn
    exact_mod_cast (hw.fintype_card_le_finrank.trans_eq (finrank_pi _))
  have cost (i j : I) :
      (p i + r + q + r + r).Fits ((M + X * U) i j) := by
    refine (Fits.add (p := p i + r + q + r) ((hM i j).mono ?_) ?_).mono (by gcongr)
    · exact ((le_add_of_nonneg_right hr).trans (le_add_of_nonneg_right hq)).trans
        (le_add_of_nonneg_right hr)
    · refine (Fits.sum (p := p i + r + q) ?_).mono (by gcongr)
      intro k _
      have hx : (p i + r).Fits (X i k) :=
        ((hN i (c k)).sub (hM i (c k))).mono (by gcongr)
      exact hx.mul (hU (k,j))
  have he' : W * M⁻¹ * N = diagonal a * W := by
    ext; rw [he, diagonal_mul]
  rw [← updated M N W a hm he' c hc]
  refine (fits_det (M + X * U) _ cost L hL0 hn v).trans_eq ?_
  rw [Pole.sum_apply, Pole.sum_apply]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [r, Pole.add_apply, Pole.smul_apply, hv]
  ring

lemma eigen_bound :
    ∑ j, hgt (a j) ≤ ∑ i, ((p i).pin.width + 4 * L) := by
  classical
  let q := ∑ i, (p i + (4 * L) • Pole.H)
  suffices growth M.det + ∑ j, (growth (a j))⁺ ≤ q.pin by
    have := width_le_width this
    simpa only [q, hgt, width_add, width_growth, zero_add, width_sum, pin_sum, pin_add, pin_smul,
      isPin_H.pin_eq, width_smul, width_H, mul_one] using this
  rintro (v|t)
  · let P (j : J) := 1 < v.abs (a j)
    let X := Subtype P
    have hf : q.Fits (M.det * ∏ j : X, a j.val) :=
      fits_eigen M N (W.submatrix Subtype.val id) (fun j : X => a j.val)
        hm (hw.comp _ Subtype.val_injective) (fun j i => he _ i) p hM hN L hL hn
    rw [Pole.add_apply, Pole.sum_apply, ← Fintype.sum_subtype_add_sum_subtype P,
      Finset.sum_eq_zero (f := fun j : {j // ¬P j} => (growth (a j.val))⁺ (.inl v)), add_zero]
    · rw [← Real.exp_le_exp, Real.exp_add, Real.exp_sum, growth_inl, pin_inl,
        Real.exp_log (v.abs.pos_iff.mpr hm.ne_zero)]
      refine le_of_eq_of_le ?_ (hf v)
      rw [map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hp : 1 < v.abs (a j.val) := j.property
      rw [posPart_apply, growth_inl, posPart_eq_self.mpr (Real.log_nonneg hp.le),
        Real.exp_log (zero_lt_one.trans hp)]
    · intro j _
      rw [posPart_apply, growth_inl, posPart_eq_zero]
      exact Real.log_nonpos (v.abs.nonneg _) (not_lt.mp j.property)
  · simp [Pole.sum_apply, posPart_apply]

end eigen

variable {V : Type} [AddCommGroup V] [Module Qbar V]

private lemma basis_bound (b : Basis I Qbar V) (c : Basis I Qbar (Dual Qbar V))
    (e : J → Dual Qbar V) (a : J → Qbar) (y : I → V)
    (hi : LinearIndependent Qbar e)
    (hy : ∀ j k, e j (y k) = a j * e j (b k))
    (p : I → Pole)
    (hb : ∀ i k, (p i).Fits (c i (b k)))
    (hv : ∀ i k, (p i).Fits (c i (y k)))
    (L : ℝ) (hL : Real.log 2 ≤ L)
    (hn : (Fintype.card I : ℝ) ≤ Real.exp L) :
    ∑ j, hgt (a j) ≤ ∑ i, ((p i).pin.width + 4 * L) := by
  classical
  let M := Matrix.of fun i k => c i (b k)
  let N := Matrix.of fun i k => c i (y k)
  let W := Matrix.of fun j k => e j (b k)
  let f := LinearMap.pi fun i => Dual.eval Qbar V (b i)
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr fun _ _ h =>
    b.ext (congrFun h)
  have hm : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (linearIndependent_rows_iff_isUnit.mp (c.linearIndependent.map' f hf))
  refine eigen_bound M N W a hm (hi.map' f hf) ?_ p hb hv L hL hn
  let R := Matrix.of fun i k => b.repr (y k) i
  have repr (g : Dual Qbar V) (k) : ∑ i, g (b i) * R i k = g (y k) := by
    simpa only [R, of_apply, map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg g (b.sum_repr (y k))
  have h : N = M * R := Matrix.ext fun i k => (repr (c i) k).symm
  rw [h, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hm]
  intro j k
  exact (repr (e j) k).trans (hy j k)

/-- Height bound from paired columns in an abstract vector space.

The probes `r` separate elements of `V`; `e` are evaluations. Two vectors x,y are
paired if evaluating them yields values related by scaling by the scalars `a`.
If V is spanned by x with partners y, both fitting a fixed pole on each probe,
then the sum of heights of the scalars is bounded as in `eigen_bound`. -/
lemma paired_bound [FiniteDimensional Qbar V]
    {T : Type} (r : T → Dual Qbar V) (e : J → Dual Qbar V)
    (a : J → Qbar) (p : T → Pole) (A L : ℝ)
    (hr : ∀ x, (∀ t, r t x = 0) → x = 0)
    (hi : LinearIndependent Qbar e)
    (hp : ∀ t, (p t).pin.width ≤ A)
    (hL : Real.log 2 ≤ L) (hn : (finrank Qbar V : ℝ) ≤ Real.exp L)
    (hs : ⊤ ≤ Submodule.span Qbar
      {x | (∀ t, (p t).Fits (r t x)) ∧
        ∃ y, (∀ j, e j y = a j * e j x) ∧ ∀ t, (p t).Fits (r t y)}) :
    ∑ j, hgt (a j) ≤ finrank Qbar V * (A + 4 * L) := by
  classical
  obtain ⟨b,hb⟩ := basis_choice (finBasis Qbar V) hs
  choose y hy hy' using fun i => (hb i).2
  have hrt : Submodule.span Qbar (Set.range r) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    exact hx (hr x fun t => h _ (Set.mem_range_self t))
  obtain ⟨c,hc⟩ := basis_choice b.dualBasis hrt.ge
  choose t ht using hc
  refine (basis_bound b c e a y hi (fun j i => hy i j) (p ∘ t)
    (fun i k => by rw [← ht]; exact (hb k).1 _) (fun i k => by rw [← ht]; exact hy' k _)
    L hL (by simpa)).trans ?_
  refine (Finset.sum_le_sum (fun i _ => add_le_add_left (hp (t i)) (4 * L))).trans_eq ?_
  simp [mul_add]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height
