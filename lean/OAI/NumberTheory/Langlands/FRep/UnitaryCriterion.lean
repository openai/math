module

public import OAI.NumberTheory.Langlands.URep.URepBasic
public import Mathlib.Topology.Algebra.Group.Units
import OAI.NumberTheory.Langlands.URep.UnitBasis
import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Unitarizability criterion
-/

open Topology Filter MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.FRep

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

private lemma unitary_of_average
    {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : FRep ℂ G) (hc : X.IsContinuous) (j : G → K) (F : K → X →ₗ[ℂ] E)
    (hF : ∀ x, Continuous (fun k ↦ F k x)) (hi : Function.Injective (F 1))
    (h : ∀ k g x, F k (X.ρ g x) = F (k * j g) x) : X.UNITARY := by
  borelize K
  let : Inner ℂ X := ⟨fun x y ↦ ∫ k, ⟪F k x, F k y⟫_ℂ ∂haarProb K⟩
  have hf x y : ⟪x, y⟫_ℂ = ∫ k, ⟪F k x, F k y⟫_ℂ ∂haarProb K := rfl
  have int x y : Integrable (fun k ↦ ⟪F k x, F k y⟫_ℂ) (haarProb K) :=
    ((hF x).inner (hF y)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let core : InnerProductSpace.Core ℂ X := {
    conj_inner_symm x y := by simp only [hf, ← integral_conj, inner_conj_symm]
    re_inner_nonneg x := by
      rw [hf, ← integral_re (int x x)]
      exact integral_nonneg fun _ ↦ inner_self_nonneg
    add_left x y z := by
      rw [hf, hf, hf, ← integral_add (int ..) (int ..)]
      simp only [map_add, inner_add_left]
    smul_left x y r := by
      rw [hf, hf, ← integral_const_mul]
      simp only [map_smul, inner_smul_left]
    definite x hx := by
      by_contra ne
      have pos : 0 < RCLike.re ⟪x, x⟫_ℂ := by
        rw [hf, ← integral_re (int x x)]
        refine integral_pos_of_integrable_nonneg_nonzero
          (x := 1) (RCLike.continuous_re.comp ((hF x).inner (hF x))) (int x x).re
          (fun _ ↦ inner_self_nonneg) ?_
        rw [inner_self_eq_norm_sq]
        have : F 1 x ≠ 0 := by rw [← (F 1).map_zero]; exact hi.ne ne
        positivity
      simp [hx] at pos }
  let : NormedAddCommGroup X := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ X := InnerProductSpace.ofCore core.toCore
  have cont : ∀ x, Continuous (fun g ↦ X.ρ g x) := by
    intro x
    let b := Module.finBasis ℂ X
    have cont : Continuous (fun g ↦ ∑ i, b.repr (X.ρ g x) i • b i) :=
      continuous_finsetSum _ fun i _ ↦ (hc x (b.coord i)).smul continuous_const
    simpa only [b.sum_repr] using cont
  have iso : ∀ g x, ‖X.ρ g x‖ = ‖x‖ := by
    intro g x
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hf, hf]
    simp_rw [h]
    rw [integral_mul_right_eq_self (fun k ↦ ⟪F k x, F k x⟫_ℂ)]
  obtain ⟨Y, e, he⟩ := URep.exists_isometry X.ρ cont iso
  exact ⟨Y, ⟨.mk e.toLinearEquiv fun g ↦ LinearMap.ext (he g)⟩⟩

private lemma unitary_of_bounded (X : FRep ℂ G) (hc : X.IsContinuous)
    (hb : ∀ (x : X) (f : X →ₗ[ℂ] ℂ), ∃ C : ℝ, ∀ g, ‖f (X.ρ g x)‖ ≤ C) : X.UNITARY := by
  let b := Module.finBasis ℂ X
  let r := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp X.ρ
  let S := (MonoidHom.mrange r).topologicalClosure
  choose C hC using fun i j ↦ hb (b j) (b.coord i)
  have ck : IsCompact {a : Matrix _ _ ℂ | ∀ i j, a i j ∈ Metric.closedBall 0 (C i j)} :=
    isCompact_pi_infinite fun i ↦ isCompact_pi_infinite fun j ↦ isCompact_closedBall _ _
  have cr : IsCompact S.carrier := by
    refine ck.closure_of_subset ?_
    rintro _ ⟨g, rfl⟩ i j
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(X.ρ g).toMatrix b b i j‖ ≤ C i j
    rw [LinearMap.toMatrix_apply]
    exact hC i j g
  have : CompactSpace S.units := isCompact_iff_compactSpace.mp (S.units_isCompact cr)
  have hr (g) : r g ∈ S := subset_closure (s := (MonoidHom.mrange r).carrier) ⟨g, rfl⟩
  let j (g) : S.units := ⟨r.toHomUnits g, hr g, hr g⁻¹⟩
  let F (k : S.units) : X →ₗ[ℂ] EuclideanSpace ℂ _ :=
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ k.val.val.mulVecLin ∘ₗ b.equivFun.toLinearMap
  refine unitary_of_average X hc j F (fun x ↦ ?_) ?_ (fun k g x ↦ ?_)
  · change Continuous (fun k : S.units ↦ WithLp.toLp 2 (k.val.val *ᵥ b.equivFun x))
    exact (PiLp.continuous_toLp _ _).comp
      ((Units.continuous_val.comp continuous_subtype_val).matrix_mulVec continuous_const)
  · intro x y hxy
    change WithLp.toLp 2 (1 *ᵥ b.equivFun x) = WithLp.toLp 2 (1 *ᵥ b.equivFun y) at hxy
    simpa using hxy
  · change WithLp.toLp 2 (k.val.val *ᵥ ⇑(b.repr (X.ρ g x))) =
      WithLp.toLp 2 ((k.val.val * r g) *ᵥ ⇑(b.repr x))
    rw [← mulVec_mulVec, ← LinearMap.toMatrix_mulVec_repr b b]
    rfl

public section

lemma UNITARY_iff (X : FRep ℂ G) : X.UNITARY ↔ X.IsContinuous ∧
    ∀ (x : X) (f : X →ₗ[ℂ] ℂ), ∃ C : ℝ, ∀ g, ‖f (X.ρ g x)‖ ≤ C := by
  refine ⟨?_, fun h ↦ unitary_of_bounded X h.1 h.2⟩
  rintro ⟨Y, ⟨e⟩⟩
  let i : X ≃ₗ[ℂ] Y.Space := e.toLinearEquiv
  let j (f : X →ₗ[ℂ] ℂ) := (f ∘ₗ i.symm.toLinearMap).toContinuousLinearMap
  have eq g x (f : X →ₗ[ℂ] ℂ) : f (X.ρ g x) = j f (Y.act g (i x)) := by
    have : i (X.ρ g x) = Y.act g (i x) := e.isIntertwining _ _ g x
    rw [← this]
    exact congrArg f (i.symm_apply_apply _).symm
  constructor
  · intro x f
    simp_rw [eq]
    exact (j f).continuous.comp (Y.continuous_act _)
  · intro x f
    refine ⟨‖j f‖ * ‖i x‖, fun g ↦ ?_⟩
    rw [eq]
    simpa using (j f).le_opNorm (Y.act g (i x))

lemma UNITARY.isContinuous {X : FRep ℂ G} (h : X.UNITARY) : X.IsContinuous :=
  ((UNITARY_iff X).mp h).1

lemma UNITARY.bounded {X : FRep ℂ G} (h : X.UNITARY)
    (x : X) (f : X →ₗ[ℂ] ℂ) : ∃ C : ℝ, ∀ g, ‖f (X.ρ g x)‖ ≤ C :=
  ((UNITARY_iff X).mp h).2 x f

lemma IsContinuous.unitary [CompactSpace G] {X : FRep ℂ G} (h : X.IsContinuous) :
    X.UNITARY := by
  refine (UNITARY_iff X).mpr ⟨h, fun x f ↦ ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_range (h x f).norm).bddAbove
  exact ⟨C, fun g ↦ hC (Set.mem_range_self g)⟩

lemma UNITARY.semisimple {X : FRep ℂ G} (h : X.UNITARY) : X.Semisimple := by
  obtain ⟨Y, ⟨e⟩⟩ := h
  let i : X ≃ₗ[ℂ] Y.Space := e.toLinearEquiv
  have hi g x : i (X.ρ g x) = Y.act g (i x) := e.isIntertwining _ _ g x
  let := NormedAddCommGroup.induced X Y.Space i i.injective
  let := InnerProductSpace.induced i
  have inner g x y : ⟪X.ρ g x, X.ρ g y⟫_ℂ = ⟪x, y⟫_ℂ := by
    change ⟪i _, i _⟫_ℂ = _
    rw [hi, hi, Y.inner_act_act]
    rfl
  refine ⟨fun S ↦ ⟨⟨S.toSubmoduleᗮ, ?_⟩, ?_, ?_⟩⟩
  · intro g x hx y hy
    rw [← inner g⁻¹, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    exact hx _ (S.apply_mem_toSubmodule _ hy)
  · exact disjoint_iff.mpr (Subrepresentation.toSubmodule_injective
      S.toSubmodule.isCompl_orthogonal.inf_eq_bot)
  · exact codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective
      S.toSubmodule.isCompl_orthogonal.sup_eq_top)

end
end OAI.NumberTheory.Langlands.FRep
