import OAI.CategoryTheory.DG.NerveCocone

/-!
Local simplicial presheaf models transfer change-of-index results for homotopy colimits to a
relative category.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

open Homotopical

namespace HasLocalPresheafModels

theorem link [HasLocalPresheafModels C] {W : MorphismProperty I} {X : I ⥤ C}
    (hX : Inverts W X) :
    ∃ (R : I ⥤ Iᵒᵖ ⥤ SmallSSet) (T : (Iᵒᵖ ⥤ SmallSSet) ⥤ C)
      (d : Homotopical T) (_ : d.Link R X), Inverts W R ∧ d.KeepsColimits := by
  obtain ⟨R, T, d, e, hR, hk, he⟩ := presheafModel hX
  exact ⟨R, T, d, ⟨inv e, inferInstance⟩, hR, hk⟩

theorem preservesHocolim [HasLocalPresheafModels C] {W : MorphismProperty I} {X : I ⥤ C}
    (hX : Inverts W X) (u : J ⥤ K) (v : K ⥤ I)
    (h : ∀ Y : I ⥤ SmallSSet, Inverts W Y → PreservesHocolim u (v ⋙ Y)) :
    PreservesHocolim u (v ⋙ X) := by
  obtain ⟨R, T, d, a, hR, hk⟩ := link hX
  apply (PreservesHocolim.iso_iff u (a.pre v).edge).mp
  apply hk.preservesHocolim
  rw [param_PreservesHocolim_iff]
  exact fun i => h _ (hR.post (homotopical_eval i))

instance (priority := 100) [HasLocalPresheafModels C] : Finality C where
  preservesHocolim h Y := preservesHocolim (W := ⊥) (X := Y) (fun _ _ _ t => t.elim) _ (𝟭 _) (fun _ _ => h.preservesHocolim _)

end HasLocalPresheafModels

/-- An index comparison applied to a diagram induces an iso on colimits. -/
def ComputesOn (u : J ⥤ K) {v : J ⥤ I} (w : K ⥤ I) (α : v ⟶ u ⋙ w)
    (X : I ⥤ C) : Prop :=
  HocolimEquiv u (Y := w ⋙ X) (ho (whiskerRight α X))

variable (u : J ⥤ K) {v : J ⥤ I} (w : K ⥤ I) (α : v ⟶ u ⋙ w)

theorem computes_link [ExtendsLeft C] {D : Type*} [Category* D] [Relative D]
    {T : C ⥤ D} {d : Homotopical T} {R : I ⥤ C} {X : I ⥤ D}
    (a : d.Link R X) (k : d.KeepsColimits) (h : ComputesOn u w α R) :
    ComputesOn u w α X := by
  have b := a.whisker α
  rw [← Link.pre_pre] at b
  exact b.hocolimEquiv_post k h

theorem computes_param [ExtendsLeft C] [PointwiseConservative C]
    {L : Type} [SmallCategory L] (R : I ⥤ L ⥤ C) :
    ComputesOn u w α R ↔ ∀ l, ComputesOn u w α (R ⋙ (evaluation _ _).obj l) := by
  rw [ComputesOn, param_HocolimEquiv_iff]
  refine forall_congr' fun l => ?_
  rw [post_ho]
  rfl

theorem HasPresheafModels.link [HasPresheafModels C] (X : I ⥤ C) :
    ∃ (T : (Iᵒᵖ ⥤ SmallSSet) ⥤ C) (d : Homotopical T) (_ : d.Link (discreteYoneda I) X),
      d.KeepsColimits := by
  obtain ⟨T, d, e, hk, he⟩ := HasPresheafModels.factor X
  exact ⟨T, d, ⟨inv e, inferInstance⟩, hk⟩

def discreteCorepresentable (i : I) : I ⥤ SmallSSet :=
  coyoneda.obj (Opposite.op i) ⋙ const SimplexCategoryᵒᵖ

theorem HasLocalPresheafModels.preservesHocolim_local [HasLocalPresheafModels C]
    [SimplicialHomotopy.LocalSystems]
    {u : I ⥤ J} (h : WeakEq (nerveMap u))
    {Y : J ⥤ C} (hY : Inverts ⊤ Y) : PreservesHocolim u Y :=
  HasLocalPresheafModels.preservesHocolim hY u
    (𝟭 J) fun _ => SimplicialHomotopy.LocalSystems.preservesHocolim h

instance (priority := 100) [HasLocalPresheafModels C] [ExtendsLeft C] [PointwiseConservative C]
    [SimplicialHomotopy.LocalSystems] :
    FlatSections C where
  constant ha X hX := by
    obtain ⟨x, p, hp⟩ := ExtendsLeft.cone X
    refine ⟨x, p, PointwiseConservative.pointwise _ (fun i => ?_)⟩
    let t := terminalIsTerminal (C := Discrete Unit)
    have k := (HasLocalPresheafModels.preservesHocolim_local
      ((Aspheric.isTerminal t).nerveMap_weakEq ha ((const _).obj i)) hX).cocone hp
    rwa [isHocolim_tip_iff t, hoEval_res] at k

theorem Aspheric.isHocolim_iff [Finality C] [FlatSections C]
    (ha : Aspheric I) {X : I ⥤ C} (hX : Inverts ⊤ X)
    {y : C} (p : DerivedHom X ((const I).obj y)) : IsHocolim p ↔ IsIso p := by
  constructor
  · intro hp
    obtain ⟨x, q, hq⟩ := FlatSections.constant ha X hX
    have k : IsHocolim q := by
      simpa using! (ha.isCocone x).pre q
    rw [← k.fac p]
    have := k.isIso_desc hp
    infer_instance
  · intro _
    simpa using! (ha.isCocone y).pre p

end

end OAI.CategoryTheory.DG
