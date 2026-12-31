module

public import OAI.NumberTheory.Langlands.MGL.Unitary
public import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.MGL.Characters
import OAI.NumberTheory.Langlands.BasicTop
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Maximal compact geometry

For GL over a real or complex field.

* Given a compact subgroup, integrate to get a positive definite
  invariant form, hence reference coordinates by square root.
* The conjugating matrix is self-adjoint. Thus if this conjugation
  preserves the standard compact, the inverse conjugation does too.
* Generation: no proper open subgroup contains the standard compact.
-/

public section

namespace OAI.NumberTheory.Langlands.AEB.Hilb

open MGL _root_.MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.Operator ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private noncomputable local instance instMatENorm : ContinuousENorm (Matrix (Fin n) (Fin n) 𝕜) :=
  @SeminormedAddGroup.toContinuousENorm _ inferInstance

private theorem posDef_integral {X : Type} [MeasurableSpace X] {μ : Measure X} [NeZero μ]
    {f : X → Matrix (Fin n) (Fin n) 𝕜}
    (hf : Integrable f μ) (hp : ∀ x, (f x).PosDef) : (∫ x, f x ∂μ).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv => ?_⟩
  · let T : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] Matrix (Fin n) (Fin n) 𝕜 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A => Aᴴ
          map_add' := by simp
          map_smul' := by simp }
    change T _ = _
    erw [← T.integral_comp_comm hf]
    exact integral_congr_ae (.of_forall fun i => (hp i).1)
  · let T : Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] 𝕜 := LinearMap.toContinuousLinearMap
      { toFun := fun A => star v ⬝ᵥ (A *ᵥ v)
        map_add' := by simp [add_mulVec, dotProduct_add]
        map_smul' := by simp [smul_mulVec] }
    change 0 < T _
    erw [← T.integral_comp_comm hf]
    have h (x) := RCLike.pos_iff.mp (show 0 < T (f x) from (hp x).dotProduct_mulVec_pos hv)
    have i := T.integrable_comp hf
    rw [RCLike.pos_iff, ← integral_re i, ← integral_im i]
    constructor
    · refine (integral_pos_iff_support_of_nonneg (fun x => (h x).1.le) i.re).mpr ?_
      have hs : Function.support (fun x => RCLike.re (T (f x))) = Set.univ :=
        Set.eq_univ_of_forall fun x => (h x).1.ne'
      erw [hs]
      exact Measure.measure_univ_pos.mpr (NeZero.ne _)
    · exact (integral_congr_ae (.of_forall fun x => (h x).2)).trans (integral_zero _ _)

private theorem form (H : Subgroup (MGL n 𝕜)) (h : IsCompact (H : Set (MGL n 𝕜))) :
    ∃ A : Matrix (Fin n) (Fin n) 𝕜, IsStrictlyPositive A ∧
      ∀ g ∈ H, g.val * A * g.valᴴ = A := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp h
  borelize (↥H)
  let μ : Measure H := Measure.haar
  let f (x : H) := x.val.val * x.val.valᴴ
  have hc : Continuous f := by unfold f; fun_prop
  have hi : Integrable f μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ x, f x ∂μ, Matrix.isStrictlyPositive_iff_posDef.mpr
    (posDef_integral hi fun x => ?_), fun g hg => ?_⟩
  · exact (CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mpr
      ⟨_, x.val.isUnit, rfl⟩).posDef
  let T : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] Matrix (Fin n) (Fin n) 𝕜 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => g.val * A * g.valᴴ
        map_add' := by simp [mul_add, add_mul]
        map_smul' := by simp }
  change T _ = _
  refine (T.integral_comp_comm hi).symm.trans
    (Eq.trans ?_ (integral_mul_left_eq_self f ⟨g, hg⟩))
  exact integral_congr_ae (.of_forall fun x => by
    change g.val * (_ * _) * _ = (g.val * x.val.val) * (g.val * x.val.val)ᴴ
    simp [mul_assoc])

/-- Positive-square-root conjugation and maximality. -/
theorem local_compact (H : Subgroup (MGL n 𝕜)) (h : IsCompact (H : Set (MGL n 𝕜))) :
    (∃ a : MGL n 𝕜, ∀ g ∈ H, a * g * a⁻¹ ∈ maxK n 𝕜) ∧
      (maxK n 𝕜 ≤ H → H ≤ maxK n 𝕜) := by
  obtain ⟨A, hA, hf⟩ := form H h
  obtain ⟨_, ⟨a, rfl⟩, ha, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp hA
  have sa : star a = a := Units.ext ha
  have send (g) (hg : g ∈ H) : a⁻¹ * g * a ∈ maxK n 𝕜 := by
    have hg' : g * (a * a) * star g = a * a := Units.ext (hf g hg)
    have one : a⁻¹ * g * a * star (a⁻¹ * g * a) = 1 := by
      rw [star_mul, star_mul, star_inv, sa]
      calc
        _ = a⁻¹ * (g * (a * a) * star g) * a⁻¹ := by simp [mul_assoc]
        _ = 1 := by rw [hg']; simp [← mul_assoc]
    exact mem_maxK_iff_unitary.mpr (congrArg Units.val one)
  refine ⟨⟨a⁻¹, by simpa using send⟩, fun hsub g hg => ?_⟩
  have preserve (k) (hk : k ∈ maxK n 𝕜) : star k ∈ maxK n 𝕜 := by
    rw [show star k = k⁻¹ from Units.ext ((mem_maxK_iff_unitary'.mp hk).symm)]
    exact (maxK ..).inv_mem hk
  have back (k) (hk : k ∈ maxK n 𝕜) : a * k * a⁻¹ ∈ maxK n 𝕜 := by
    have p := preserve _ (send _ (hsub (preserve k hk)))
    rwa [star_mul, star_mul, star_star, star_inv, sa, ← mul_assoc] at p
  simpa [mul_assoc] using back _ (send g hg)

/-- The maximal compact meets every connected component in the sense needed
to integrate infinitesimal equivariance. -/
theorem local_generation (H : Subgroup (MGL n 𝕜)) (h : maxK n 𝕜 ≤ H)
    (o : IsOpen (H : Set (MGL n 𝕜))) (g : MGL n 𝕜) : g ∈ H := by
  have cl : IsClopen (H : Set (MGL n 𝕜)) := ⟨H.isClosed_of_isOpen o, o⟩
  have path (u : ℝ → MGL n 𝕜) (c : Continuous u) (e : u 0 = 1) : u 1 ∈ H :=
    Set.eq_univ_iff_forall.mp ((cl.preimage c).eq_univ ⟨0, show u 0 ∈ H by rw [e]; exact H.one_mem⟩)
      (1 : ℝ)
  refine diag_root_induction g (fun a => ?_) (fun _ _ he x => ?_) (fun _ _ => H.mul_mem)
  · let u (t : ℝ) (i : Fin n) : 𝕜ˣ := Units.mk0
      (Real.exp (t * Real.log ‖(a i : 𝕜)‖) : 𝕜) (by simp)
    have cu : Continuous u := by
      refine continuous_pi fun i => Units.continuous_iff.mpr ⟨?_, ?_⟩
      · unfold u
        simp only [Function.comp_def, Units.val_mk0]
        fun_prop
      · unfold u
        simp
        fun_prop (disch := simp)
    have mem := path (fun t => MGL.diag (u t)) (continuous_diag.comp cu)
      (by rw [show u 0 = 1 by ext; simp [u], map_one])
    have rot : MGL.diag (a / u 1) ∈ maxK n 𝕜 := by
      refine (diag_mem_maxK _).mpr fun i => ?_
      simp [u, Real.exp_log (norm_pos_iff.mpr (Units.ne_zero (a i)))]
    simpa only [map_div, div_mul_cancel] using H.mul_mem (h rot) mem
  · simpa using path (fun t => root he (t • x)) ((continuous_root he).comp (by fun_prop))
      (by simp [root_zero])

end OAI.NumberTheory.Langlands.AEB.Hilb
