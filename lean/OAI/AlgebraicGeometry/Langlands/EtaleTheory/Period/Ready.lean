module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Studio
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Calm
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Dock
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Generic

/-! Completion of the finiteness and descent hypotheses. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open _root_.CategoryTheory Inf HTheory AG Space
variable {p : ℕ} [Fact p.Prime]

private lemma see : OpenImm (sp (generic p)) := by
  have := generic_away p
  let s : aff (Inte p) := p
  let E := IsLocalization.algEquiv (Submonoid.powers (p : Inte p))
    (Localization.Away (p : Inte p)) (QpBar p)
  let f : AwayAlg s ⟶ aff (QpBar p) := ofRingMap E.toRingEquiv.toRingHom
  have : IsIso f :=
    ⟨ofRingMap E.symm.toRingEquiv.toRingHom,
      by ext; exact E.symm_apply_apply _, by ext; exact E.apply_symm_apply _⟩
  have e : ofRingMap (generic p) = toAway s ≫ f := by
    ext; exact (E.commutes _).symm
  rw [sp_eq_ofRingMap,e,Spec.map_comp]
  have : IsIso (Spec.map f) :=
    ⟨Spec.map (inv f), by rw [← Spec.map_comp, IsIso.inv_hom_id]; rfl,
      by rw [← Spec.map_comp, IsIso.hom_inv_id]; rfl⟩
  exact (OpenImm.of_isIso _).comp (openImm_toAway s)

lemma prepared [ChowLemma] [Concrete] [ProperBC] [ProperAdic]
    (h : GenericIso p) : Prepared p := by
  intro X hx d
  refine ⟨calm p hx.proper, fun i => ?_⟩
  refine anchor_loose (Pot p d) i (radar hx.proper)
    (dock see (IsAffine.spec _) hx.proper) ?_
  intro V W y z f w g j
  have t := h g.1 g.2 (by
    change f ≫ y ≫ hub p = (z ≫ X.hom ≫ sp (generic p)) ≫ hub p
    rw [← Category.assoc, w]) d j
  unfold Pot
  rw [ink_res]
  exact ⟨t.inj,t.surj⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
