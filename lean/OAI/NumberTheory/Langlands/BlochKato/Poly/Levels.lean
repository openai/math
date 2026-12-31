module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Common
public import OAI.NumberTheory.Langlands.BlochKato.Poly.View.ViewExist

import OAI.NumberTheory.Langlands.PlacesRational

/-! # Reading the common model at finite levels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open Langlands

open scoped TensorProduct

section

variable {E F H K : Type} [Field E] [Field F] [Field K] [Group H]

abbrev Model.level (s : Model E (H × AbsGal F)) (i : ClosureHom F K) : Submodule E s :=
  (s.ρ.along (MonoidHom.inr ..)).fixed i.range

lemma Model.Sound.finite [NumberField F] [NumberField K] [TopologicalSpace H] [DiscreteTopology H]
    {s : Model E (H × AbsGal F)} (h : s.Sound) (i : ClosureHom F K) :
    FiniteDimensional E (s.level i) := by
  refine h.admissible.along _ ?_ _ (i.isOpenEmbedding_galMap i.finite).isOpen_range
  intro U hU
  have : (MonoidHom.inr H (AbsGal F)) '' U = {(1 : H)} ×ˢ U := by
    ext ⟨j,g⟩
    simp [eq_comm, and_comm]
  rw [this]
  exact (isOpen_discrete _).prod hU

abbrev Model.levelEmbed (s : Model E (H × AbsGal F)) (i : ClosureHom F K)
    (l : Type) [Field l] [Algebra E l] :
    l ⊗[E] (s.level i) →ₗ[l] (s.baseChange l) :=
  (s.level i).subtype.baseChange l

end

namespace Family

variable {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Group H]

variable [PeriodRings]
  {Y : Family E F H} {s : Model E (H × AbsGal F)} {v : FinPlace E}
  (e : (s.baseChange v.Comp).ρ.Equiv (Y.shadows v).ρ)
  {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  (i : ClosureHom F K) (j : ClosureHom F L)

abbrev M0 (Y : Family E F H) (v : FinPlace E) := down (Y.M v)

variable (Y v) in
abbrev localLevel :=
  ((Y.M0 v).galRes i).selmerOver v.p.val (FinPlace.above i.base ∅)

def levelIso :
    v.Comp ⊗[E] (s.level i) ≃ₗ[v.Comp] Y.localLevel v i :=
  let d : (((s.baseChange v.Comp).ρ.along (MonoidHom.inr ..)).along i.range.subtype).Equiv
      (((Y.M0 v).selmerTower v.p.val ∅).along i.range.subtype) :=
    .mk e.toLinearEquiv fun g => LinearMap.ext fun x =>
      (DFunLike.congr_fun (e.isIntertwining' (1,g.val)) x).trans
        (Subtype.ext (joint_right (Y.M v) g (e x).val))
  (s.ρ.along (MonoidHom.inr ..)).extendFixed v.Comp i.range ≪≫ₗ
    d.restrictToInvariants ≪≫ₗ
    ((Y.M0 v).selmerFixedEquiv v.p.val ∅ i).symm

lemma levelIso_apply (x) :
    (Y.M0 v).galAtGerm i (levelIso e i x).val =
      (e (s.levelEmbed i v.Comp x)).val := by
  change ((Y.M0 v).selmerFixedEquiv v.p.val ∅ i (levelIso e i x)).val.val = _
  simp only [levelIso, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

lemma level_trace {I : Type*} [Fintype I] (q : I → H × AbsGal F) (x y) :
    s.levelEmbed j v.Comp y = ∑ r, (s.baseChange v.Comp).ρ (q r) (s.levelEmbed i v.Comp x) ↔
    (Y.M0 v).galAtGerm j (levelIso e j y).val =
      ∑ r, joint (Y.M v) (q r) ((Y.M0 v).galAtGerm i (levelIso e i x).val) := by
  rw [levelIso_apply]
  simp_rw [levelIso_apply]
  have hf r z : e ((s.baseChange v.Comp).ρ (q r) z) = (Y.shadows v).ρ (q r) (e z) :=
    DFunLike.congr_fun (e.isIntertwining' _) _
  rw [← e.injective.eq_iff, map_sum]
  let inc : (Y.shadows v) →ₗ[v.Comp] (Y.M0 v).Germ :=
    (pool v.p.val (Y.M v)).subtype
  have hi : Function.Injective inc := Subtype.val_injective
  rw [← hi.eq_iff, map_sum]
  apply iff_of_eq
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg inc (hf r _)

variable [TopologicalSpace H] [LocalWDData]

lemma Common.independent (h : Y.Common) (x y : View E) (he : x.foot = y.foot)
    {χ} (hχ : χ.OpenKer) : Y.order x χ = Y.order y χ := by
  obtain ⟨t, ht⟩ := h.existence
  rw [← h.multiplicity t ht x χ hχ, ← h.multiplicity t ht y χ hχ, he]

end Family

lemma View.exists_foot {E : Type} [Field E] [NumberField E]
    (σ : E →+* ℂ) : ∃ x : View E, x.foot = σ :=
  let ⟨x,_,h⟩ := View.through (Classical.ofNonempty : FinPlace E) σ
  ⟨x,h⟩

end OAI.NumberTheory.Langlands.BlochKato.Poly
