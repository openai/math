module

public import OAI.Analysis.Fourier.RealSobolev.WeightedCoefficients
public import OAI.Analysis.Fourier.RealSobolev.Isometry

/-!
# Exact realization of the weighted Fourier coefficients

The ambient real L² norm of the coefficients equals the weighted
complex Fourier norm. There is no constant depending on the radius
or order of the Gevrey class.
-/

namespace OAI.Analysis.Fourier.RealSobolev

public section

open _root_.MeasureTheory VectorCalculus WeightedSobolev
open HartleySpace HartleySpace.ComplexTheory
open scoped FourierTransform

variable {m : ℕ} (w : Weight) (u q : Field 3 m)

theorem mixed_fourier_iff :
    (let F := 𝓕 ((complexify m).compLpL 2 volume u)
     ∀ᵐ ξ ∂volume, ofRealVec ℂ (q ξ) = w ξ • (a • F ξ + b • F (-ξ))) ↔
    q =ᵐ[volume] fun ξ => w ξ • hartley u ξ := by
  let z := mapL2 (ofRealVec (d := m) ℂ) u
  have mix : (fun ξ => a • 𝓕 z ξ + b • 𝓕 z (-ξ)) =ᵐ[volume]
      fun ξ => ofRealVec ℂ (hartley u ξ) := by
    refine (H_mix_ae z).symm.trans ?_
    rw [← complex_target (ofRealVec ℂ) u]
    exact mapL2_ae ..
  change (∀ᵐ ξ ∂volume, ofRealVec ℂ (q ξ) = w ξ • (a • 𝓕 z ξ + b • 𝓕 z (-ξ))) ↔ _
  refine Filter.eventually_congr ?_
  filter_upwards [mix] with ξ eq
  rw [eq, ← map_smul]
  exact (ofRealVecLI ℂ).injective.eq_iff

variable {w} (v : HartleySpace w (V m)) {g : R3 → V m}

theorem hasWeightedCoefficients_iff :
    HasWeightedCoefficients w.order w.rho w.sigma g v.coeff ↔ v.toL2 =ᵐ[volume] g := by
  constructor
  · rintro ⟨z, hz, mixed⟩
    let R := reVec (d := m) ℂ
    let u := R.compLpL 2 volume z
    have rep : u =ᵐ[volume] g := by
      filter_upwards [R.coeFn_compLpL z, hz] with x he zg
      rw [show u x = _ from he, zg]
      exact reVec_ofRealVec (𝕜 := ℂ) (g x)
    have ez : (complexify m).compLpL 2 volume u = z := by
      apply Lp.ext
      filter_upwards [(complexify m).coeFn_compLpL u, hz, rep] with x e zg ug
      rw [e, zg, ug]
      rfl
    rw [← ez] at mixed
    have eq := (mixed_fourier_iff w u v.coeff).mp mixed
    have e : hartley v.toL2 = hartley u := by
      rw [hartley_toL2]
      exact Lp.ext (hart_iff_coeff.mpr eq)
    have := congrArg hartley e
    rw [hartley_hartley, hartley_hartley] at this
    exact this ▸ rep
  · intro rep
    have e := ((complexify m).coeFn_compLpL v.toL2).trans
      (rep.fun_comp (complexify m))
    refine .of_fourier _ e ((mixed_fourier_iff w v.toL2 v.coeff).mpr ?_)
    rw [hartley_toL2]
    exact hart_iff_coeff.mp v.hasHart

theorem hasWeightedCoefficients :
    HasWeightedCoefficients w.order w.rho w.sigma v v.coeff :=
  (hasWeightedCoefficients_iff v).mpr ((fourierDescription_real w m).ae v)

theorem hasWeightedCoefficients_unique :
    HasWeightedCoefficients w.order w.rho w.sigma v q ↔ q = v.coeff := by
  obtain ⟨f, rfl⟩ := (coeffLIE (w := w) (𝕜 := ℝ)).surjective q
  change HasWeightedCoefficients w.order w.rho w.sigma v f.coeff ↔ f.coeff = v.coeff
  constructor
  · intro e
    have ae := (hasWeightedCoefficients_iff f).mp e
    have same := (fourierDescription_real w m).injective
      (Lp.ext (ae.trans ((fourierDescription_real w m).ae v).symm))
    exact congrArg HartleySpace.coeff same
  · intro e
    rw [e]
    exact hasWeightedCoefficients v

theorem hasWeightedCoefficients_of_le {u : Weight} (h : u ≤ w) :
    HasWeightedCoefficients u.order u.rho u.sigma v (toWeight u v).coeff := by
  rw [hasWeightedCoefficients_iff, toL2_toWeight h]
  exact (fourierDescription_real w m).ae v

theorem coeff_zero_eq (f : Sobolev 0 (V m)) : f.coeff = f.hartleyTransform := by
  apply Lp.ext
  simpa only [Weight.polynomial_zero_apply, one_smul] using hart_iff_coeff.mp f.hasHart

theorem coeff_toWeight_zero :
    (toWeight (.polynomial 0) v).coeff = v.hartleyTransform := by
  rw [coeff_zero_eq, hartleyTransform_toWeight (Weight.polynomial_le (Nat.zero_le _))]

theorem hasUnweightedCoefficients :
    HasWeightedCoefficients 0 0 1 v v.hartleyTransform := by
  rw [← coeff_toWeight_zero]
  exact hasWeightedCoefficients_of_le v (Weight.polynomial_le (Nat.zero_le _))

theorem enorm_weightedCoefficients :
    ‖v.coeff‖ₑ =
      eLpNorm (fun ξ => w ξ • 𝓕 ((complexify m).compLpL 2 volume v.toL2) ξ) 2 volume :=
  ((coeffLIE (𝕜 := ℝ)).toLinearIsometry.enorm_map v).trans ((fourierDescription_real w m).norm v)

theorem HasWeightedCoefficients.eq_physical {v : HartleySpace w (V m)}
    (h : HasWeightedCoefficients w.order w.rho w.sigma g v.coeff)
    (cg : Continuous g) (hw : 2 ≤ w.order) :
    g = v :=
  (cg.ae_eq_iff_eq volume (HartleySpace.continuous hw v)).mp
    (((hasWeightedCoefficients_iff v).mp h).symm.trans ((fourierDescription_real w m).ae v))

variable {I : Set ℝ} {f : ℝ → R3 → V m} (z : ℝ → HartleySpace w (V m))

theorem contDiffOn_coefficients_iff {n : WithTop ℕ∞}
    (h : ∀ t ∈ I, HasWeightedCoefficients w.order w.rho w.sigma (f t) (z t).coeff) :
    (∃ p : ℝ → Field 3 m, ContDiffOn ℝ n p I ∧
      ∀ t ∈ I, HasWeightedCoefficients w.order w.rho w.sigma (f t) (p t)) ↔
      ContDiffOn ℝ n z I := by
  let e := coeffLIE (E := V m) (w := w) (𝕜 := ℝ)
  constructor
  · rintro ⟨p, hp, rep⟩
    apply (e.symm.contDiff.comp_contDiffOn hp).congr
    intro t ht
    exact e.eq_symm_apply.mpr ((h t ht).unique (rep t ht))
  · exact fun hz => ⟨_, e.contDiff.comp_contDiffOn hz, h⟩

theorem continuousOn_coefficients_iff
    (h : ∀ t ∈ I, HasWeightedCoefficients w.order w.rho w.sigma (f t) (z t).coeff) :
    (∃ p : ℝ → Field 3 m, ContinuousOn p I ∧
      ∀ t ∈ I, HasWeightedCoefficients w.order w.rho w.sigma (f t) (p t)) ↔
      ContinuousOn z I := by
  simpa only [contDiffOn_zero] using contDiffOn_coefficients_iff z (n := 0) h

theorem hasDerivWithinAt_coeff_iff {y : HartleySpace w (V m)} {t : ℝ} :
    HasDerivWithinAt (fun s => (z s).coeff) y.coeff I t ↔ HasDerivWithinAt z y I t := by
  let e := coeffLIE (E := V m) (w := w) (𝕜 := ℝ)
  constructor
  · intro h
    have d : HasDerivWithinAt (fun s => e.symm (e (z s))) (e.symm (e y)) I t :=
      e.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h
    simpa only [e.symm_apply_apply] using d
  · exact fun h => e.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h

/-- Express a closed subspace of supported fields in real Fourier coordinates. -/
theorem exists_supported_coefficient_space {K : Set R3} (hw : 2 ≤ w.order)
    {Z : Submodule ℝ (HartleySpace w (V m))} (hc : IsClosed (Z : Set (HartleySpace w (V m))))
    (hz : ∀ p : HartleySpace w (V m), p ∈ Z ↔ ∀ y ∉ K, p y = 0) :
    ∃ Z' : Submodule ℝ (Field 3 m), IsClosed (Z' : Set (Field 3 m)) ∧
      (∀ p, p ∈ Z' ↔ ∃ g : R3 → V m, Continuous g ∧ Function.support g ⊆ K ∧
        HasWeightedCoefficients w.order w.rho w.sigma g p) ∧
      ∃ i : Z' ≃ₗᵢ[ℝ] Z, ∀ p : Z', (i p).val.coeff = p.val := by
  let e := coeffLIE (𝕜 := ℝ) (E := V m) (w := w)
  refine ⟨Z.map (e : _ →ₗ[ℝ] _), ?_, ?_,
    (e.submoduleMap Z).symm, fun p => ?_⟩
  · rw [Submodule.map_coe]
    exact e.toIsometryEquiv.toHomeomorph.isClosedMap _ hc
  · intro p
    constructor
    · rintro ⟨v, h, rfl⟩
      exact ⟨v, HartleySpace.continuous hw v, Function.support_subset_iff'.mpr ((hz v).mp h),
        hasWeightedCoefficients v⟩
    rintro ⟨g, cg, supp, rep⟩
    let v := (⟨p⟩ : HartleySpace w (V m))
    have ev := rep.eq_physical (v := v) cg hw
    rw [ev] at supp
    exact ⟨v, (hz _).mpr (Function.support_subset_iff'.mp supp), rfl⟩
  · exact congrArg Subtype.val ((e.submoduleMap Z).apply_symm_apply p)

end

end OAI.Analysis.Fourier.RealSobolev
