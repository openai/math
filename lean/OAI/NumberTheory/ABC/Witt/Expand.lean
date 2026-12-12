module

public import OAI.NumberTheory.ABC.Witt.Bounds

/-!
# Substituting Witt ring polynomials

Results for the slot expansion of ring polynomials (§2).
These combine with the evaluation bounds to control substitution
into scalar polynomials (e.g. `Deg.waeval_scaled` with `Deg.expandW`).

The weighted degree bounds are reductions to homogeneity on monomials.
The energy bound uses the energy results for ring operations, in
characteristic `p`. Finally the increment bound uses that an increment
in one factor suffices to get the lower weight bound for the product.
It is this bound that enables pulling jet congruences back along
ring polynomials.
-/

public section

namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {σ τ R : Type*} [CommRing R]
variable {w : σ → ℝ} {d : ℝ}

/-! ## Weight and energy -/

private theorem expandW_monomial_scaled
    (m : σ →₀ ℕ) (r : W p s R) :
    WHomog (scaledWt p w) (Finsupp.weight w m)
      (expandW (monomial m r)) := by
  rw [monomial_eq, map_mul, expandW_C, ← zero_add (Finsupp.weight w m)]
  apply WHomog.map_C.mul
  simp only [Finsupp.prod, map_prod, map_pow, expandW_X,
    Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  exact WHomog.prod fun i _ => WHomog.wx_scaled.pow _

section
variable {f : MvPolynomial σ (W p s R)}

theorem Deg.expandW_scaled (hf : Deg w d f) :
    WDeg (scaledWt p w) d (expandW f) := by
  rw [as_sum f, map_sum]
  exact WDeg.sum fun m hm => (expandW_monomial_scaled m _).deg.mono (hf _ hm)

theorem Low.expandW_scaled (hf : Low w d f) :
    WLow (scaledWt p w) d (expandW f) := by
  rw [as_sum f, map_sum]
  exact WLow.sum fun m hm => (expandW_monomial_scaled m _).low.mono (hf _ hm)

theorem Homog.expandW_scaled (hf : Homog w d f) :
    WHomog (scaledWt p w) d (expandW f) :=
  WHomog.of hf.deg.expandW_scaled hf.low.expandW_scaled

omit [Fact p.Prime] in
private theorem scaledWt_one : scaledWt p (σ := σ) (s := s) 1 = wt p := by
  funext; simp [scaledWt]

protected theorem Deg.expandW (hf : Deg 1 d f) :
    WDeg (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled

protected theorem Low.expandW (hf : Low 1 d f) :
    WLow (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled

protected theorem Homog.expandW (hf : Homog 1 d f) :
    WHomog (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled

end

protected theorem WEnergy.expandW [CharP R p] (f : MvPolynomial σ (W p s R)) :
    WEnergy (energy p) (expandW f) := by
  induction f using MvPolynomial.induction_on with
  | C => rw [expandW_C]; exact WEnergy.map_C
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf => rw [map_mul, expandW_X]; exact hf.mul WEnergy.wx

omit [Fact p.Prime] in
/-- Obtain a starting energy bound before any substitutions. -/
theorem Deg.to_energy [NeZero s] {f : WP σ s R} (hf : Deg (wt p) d f) :
    Deg (energy p) (((s : ℝ) - 1) * d) f := by
  have hs : 0 ≤ (s : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (NeZero.one_le (n := s)))
  refine (hf.scaled hs).mono_weight fun i =>
    mul_le_mul_of_nonneg_right ?_ (wt_nonneg p i)
  rw [le_sub_iff_add_le]
  exact_mod_cast i.2.isLt

/-! ## Increments and pullback -/

/-- The increment of a ring polynomial. This estimates slots of the
Witt difference, not differences of slots. -/
theorem WLow.expandW_shift_sub (f : MvPolynomial σ (W p s R))
    (z : σ → W p s R) :
    WLow (wt p) 1 (W.map (shift z) (expandW f) - W.map C (eval z f)) := by
  induction f using MvPolynomial.induction_on with
  | C =>
    rw [expandW_C, W.algHom_map_C, algebraMap_eq, eval_C, sub_self]
    exact WLow.zero
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul, expandW_X, map_mul, map_shift_wx, map_mul, eval_X, map_mul,
      mul_add, add_sub_right_comm, ← sub_mul]
    apply WLow.add
    · rw [← add_zero (1 : ℝ)]
      exact hf.mul WLow.map_C
    · rw [← zero_add (1 : ℝ)]
      exact (WLow.any (wt_nonneg p)).mul WLow.wx

theorem WLow.expandW_shift {f : MvPolynomial σ (W p s R)}
    {z : σ → W p s R} (h : eval z f = 0) :
    WLow (wt p) 1 (W.map (shift z) (expandW f)) := by
  simpa [h] using WLow.expandW_shift_sub f z

variable {z : σ → W p s R} {F : τ → MvPolynomial σ (W p s R)}
  {f g : WP τ s R}

/-- After centering at the evaluation points, substitution acts by
plugging in increments. -/
theorem shift_waeval_centered (x : τ → W p s R)
    (z : σ → W p s R) (Y : τ → W p s (WP σ s R)) (f : WP τ s R) :
    shift z (waeval Y f) =
      waeval (fun i => W.map (shift z) (Y i) - W.map C (x i)) (shift x f) := by
  simp [waeval_shift, algHom_waeval]

theorem Low.waeval_expandW
    (h : Low (wt p) d (shift (fun i => eval z (F i)) f)) :
    Low (wt p) d (shift z (waeval (fun i => Witt.expandW (F i)) f)) := by
  rw [shift_waeval_centered (fun i => eval z (F i))]
  exact h.waeval_wt fun i => WLow.expandW_shift_sub (F i) z

/-- Pullback of congruences through a tuple of ring polynomials. -/
protected theorem Jet.expandW
    (h : Jet (fun i => eval z (F i)) d f g) :
    Jet z d (waeval (fun i => expandW (F i)) f)
      (waeval (fun i => expandW (F i)) g) := by
  unfold Jet at *
  rw [← map_sub, shift_waeval_centered (fun i => eval z (F i))]
  exact h.waeval_wt fun i => WLow.expandW_shift_sub (F i) z

end OAI.NumberTheory.ABC.Witt
