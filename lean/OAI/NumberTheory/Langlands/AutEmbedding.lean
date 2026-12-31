module

public import OAI.NumberTheory.Langlands.Spectral
public import OAI.NumberTheory.Langlands.AutoApprox
public import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
public import OAI.NumberTheory.Langlands.HilbRep.Subrep
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Embeddings into the regular representation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

open scoped InnerProductSpace ComplexConjugate
open HilbRep

variable {π σ : HilbRep (MGL n (Adele F))}

lemma MapsAutoIntegrals.comp {T : (G → ℂ) → π} (hT : MapsAutoIntegrals π T)
    (hu : π.Unitary)
    (L : π →L[ℂ] σ) (h : π.Intertwines σ L) :
    MapsAutoIntegrals σ (L ∘ T) := by
  intro α mα μ _ k b s hk hb hs he f hf
  obtain ⟨hf', heq⟩ := hT hk hb hs he hf
  refine ⟨hf', ?_⟩
  unfold Intertwines at h
  simp only [Function.comp_apply, heq, ← h]
  rw [← L.integral_comp_comm]
  · simp only [map_smul]
  · refine (hk.norm.mul_const ‖T f‖).mono' ?_ (.of_forall fun x => ?_)
    · exact hk.aestronglyMeasurable.smul
        ((π.continuous_ρ (T f)).aestronglyMeasurable.comp_measurable hb)
    rw [norm_smul, hu]

/-- Pull a realization through an intertwiner. -/
def AutoRealization.pull (r : AutoRealization σ)
    (L : π →L[ℂ] σ) (h : π.Intertwines σ L) :
    AutoRealization π where
  eval := r.eval.comp (aMap L h).toLinearMap
  rational_eval γ v := by
    change r.eval (aMap L h _) = _
    rw [aMap_aρ, r.rational_eval]
    rfl
  bound := by
    obtain ⟨d, C, hC, hb⟩ := r.bound
    refine ⟨d, C * (‖L‖ + 1), by positivity, fun m hm v hv => ?_⟩
    calc
      _ ≤ C * m ^ d * σ.aSemi d (aMap L h v) := hb m hm _ (aMap_mem L h hv)
      _ ≤ C * m ^ d * ((‖L‖ + 1) * π.aSemi d v) := by
        refine mul_le_mul_of_nonneg_left ((aSemi_aMap_le L h d v).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (apply_nonneg _ _)
      _ = _ := by ring

lemma AutoRealization.pull_form (r : AutoRealization σ)
    (L : π →L[ℂ] σ) (h : π.Intertwines σ L) (v) :
    (r.pull L h).form v = r.form (aMap L h v) := by
  funext g
  exact congrArg r.eval (aMap_aρ L h g v)

namespace RegularData

variable (D : RegularData n F)

/-- Specification of the cuspidal subrepresentation of regular L².
All continuous cusp functions are in the space.
All smooth vectors of the space realize cusp forms. -/
structure IsCuspSpace (C : Subrep D.rep) : Prop where
  mem {f} (hf : IsAutoL2 f) (hc : IsCuspidal f) : D.ofFn f ∈ C.S
  cusp {v} (hv : D.rep.aVal v ∈ C.S) : IsCuspidal (D.r.form v)

variable (L : π →ₗᵢ[ℂ] D.rep) (h : π.Intertwines D.rep L)

include h in
lemma split_of_embedding : π.Split := by
  intro t
  ext x
  apply L.injective
  rw [h, D.split]
  rfl

variable {C : Subrep D.rep}

set_option backward.isDefEq.respectTransparency.types false in
def realize (hC : D.IsCuspSpace C) (hm : ∀ x, L x ∈ C.S) :
    CuspRealization π where
  toAutoRealization := D.r.pull L.toContinuousLinearMap h
  cusp v := by
    rw [AutoRealization.pull_form]
    exact hC.cusp (hm (π.aVal v))
  memLp v := by
    rw [AutoRealization.pull_form]
    exact (D.isAutoL2 _).memLp
  inner v w := by
    rw [AutoRealization.pull_form, AutoRealization.pull_form,
      ← D.inner (D.isAutoL2 _) (D.isAutoL2 _), D.ofFn_form, D.ofFn_form]
    exact (L.inner_map_map _ _).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma ofFn_realize (hC : D.IsCuspSpace C) (hm : ∀ x, L x ∈ C.S) (v) :
    IsAutoL2 ((D.realize L h hC hm).form v) ∧
    D.ofFn ((D.realize L h hC hm).form v) = L (π.aVal v) := by
  simp only [realize, AutoRealization.pull_form, D.ofFn_form]
  exact ⟨D.isAutoL2 _, rfl⟩

include h in
lemma occurs_of_embedding [HaveAutoApprox] (hC : D.IsCuspSpace C)
    (hm : ∀ x, L x ∈ C.S) (hu : π.Unitary) (hi : π.Irred) :
    ∃ f, Witness (π.mkDual hu hi) f := by
  have := hi.nontrivial
  obtain ⟨_, hv, v, rfl⟩ := π.denseRange_aVal.inter_open_nonempty
    {x | x ≠ 0} (isOpen_ne_fun continuous_id continuous_const) (exists_ne 0)
  let r := D.realize L h hC hm
  have hf : IsAutoL2 (r.form v) := (D.ofFn_realize L h hC hm v).1
  have hc (g) : ⟪π.aVal v, π.ρ g (π.aVal v)⟫_ℂ = l2Corr (r.form v) g := by
    rw [← π.aVal_aρ, r.inner]
    simp only [l2Corr, AutoRealization.form_mul]
  refine ⟨r.form v, hf.continuous, hf.rational, fun t => ⟨1, norm_one, fun g => ?_⟩,
    hf.memLp, r.cusp v, ⟨π.aVal v, funext hc⟩, ?_⟩
  · rw [hf.split_inv, one_mul]
  · rw [← hc, π.ρ_one]
    exact mt inner_self_eq_zero.mp hv

end RegularData

end OAI.NumberTheory.Langlands
