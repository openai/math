import OAI.Geometry.Skein.SpatialAlgebra.LocalDiagrams

/-!
For Segal diagrams, weak equivalences and Morita equivalences along base arrows can be tested on
single slots.
-/

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace DG
open _root_.CategoryTheory Category MonoidalCategory

universe v u v' u' v'' u''
variable {J : Type u} [Category.{v} J] [HasProjections J]

/-- Induct on arity, cutting the index into two pieces. -/
lemma arity_induction (P : J → Prop)
    (zero : ∀ x, arity x = 0 → P x)
    (one : ∀ x, arity x = 1 → P x)
    (join : ∀ ⦃x a b⦄ ⦃p : x ⟶ a⦄ ⦃q : x ⟶ b⦄, Cuts p q →
      1 < arity x → arity a = 1 → P a → P b → P x)
    (x : J) : P x := by
  induction en : arity x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hz : arity x = 0
  · exact zero _ hz
  by_cases ho : arity x = 1
  · exact one _ ho
  have hs : Nonempty (Slot x) := not_isEmpty_iff.mp (fun e => hz (arity_eq_zero.mpr e))
  obtain ⟨i⟩ := hs
  obtain ⟨p, hp⟩ := ProjectionFrom.exists_live ({i} : Set (Slot x))
  obtain ⟨q, hq⟩ := ProjectionFrom.exists_live (live p.map)ᶜ
  have c : Cuts p.map q.map := ⟨p.good, q.good, hq⟩
  have hp1 : arity p.obj = 1 := by rw [← p.inert.ncard_live,hp,Set.ncard_singleton]
  exact join c (by omega) hp1 (one _ hp1)
    (ih (arity q.obj) (by have := c.arity; omega) _ rfl)

variable {K : Type u'} [Category.{v'} K] [HasProjections K]
  {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Map of pullbacks induced by transformation with active components. -/
def PreservesCuts.pullHom {F G : J ⥤ K} (s : PreservesCuts F) (t : PreservesCuts G)
    (α : F ⟶ G) (a : ∀ x, Active (α.app x)) (Y : SplitDiagram K C) :
    s.pullObj Y ⟶ t.pullObj Y where
  app i := Y.map (a i)
  natural {x y f} hf := by
    change Y.map (s.active hf) ≫ _ = _ ≫ Y.map (t.active hf)
    rw [← Y.map_comp, ← Y.map_comp]
    simp only [show _ = _ from α.naturality f]
  unit _ := Y.unit_natural _ _ _
  split _ := Y.natural _ _ _ _ _
    (α.naturality _).symm (α.naturality _).symm

variable [Relative C] [RelativeTensor C]

lemma SplitDiagram.weakEq_of_unary {X Y : SplitDiagram J C} (f : X ⟶ Y)
    (x : X.Segal) (y : Y.Segal)
    (w : ∀ i, arity i = 1 → WeakEq (f.app i)) : WeakEq f := by
  refine arity_induction (fun i => WeakEq (f.app i)) ?_ w ?_
  · intro i hi
    have e := arity_eq_zero.mp hi
    rw [← (WeakEq.iso (Y.unit e).hom).left, f.unit]
    exact WeakEq.iso _
  · intro i a b p q c _ _ ha hb
    rw [← (y c).left, f.split]
    exact (x c).comp (ha.tensor hb)

namespace Grothendieck
universe v₀ u₀
variable {I : Type u₀} [Category.{v₀} I]
  {B : I → Type u} [∀ i, Category.{v} (B i)] [∀ i, HasProjections (B i)]
  {s : IndexedCat B} [s.StrictTransport] {i j : I}

private lemma active (f : i ⟶ j) (x : B i) : Active (lift s f x) :=
  fun _ => ⟨_, slotMap_id _⟩

lemma weakEq_lift_all (f : i ⟶ j) {X : SplitDiagram (Grothendieck s) C} (seg : X.Segal)
    (h : ∀ (x : B i), arity x = 1 → WeakEq (X.map (active f x)))
    (x : B i) :
    WeakEq (X.map (active f x)) := by
  let α : fiberInclusion s i ⟶ s.act f ⋙ fiberInclusion s j :=
    ⟨lift s f, fun _ _ => lift_nat s f⟩
  let k := ((strictOnSlots_fiberInclusion s i).preservesSlots.toPreservesCuts.pullHom
    ((strictTransport s f).preservesSlots.toPreservesCuts.comp (strictOnSlots_fiberInclusion _ _).preservesSlots.toPreservesCuts)
    α (active f) X)
  exact SplitDiagram.weakEq_of_unary k (seg.pull _) (seg.pull _) h x

end Grothendieck
end DG

namespace WeightedDiagram
open _root_.CategoryTheory Category DG DG.DGCat OAI.Geometry.Skein.SpatialAlgebra
  OAI.Geometry.Skein.EnhancedSewing
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}

section morita
/-- Steps up to Morita. -/
def MoritaSteps (X : Diagram T) : Prop :=
  ∀ (x : Index T) {P : Topology.Prism} (r : P ⟶ x.cell), MoritaEquivalence (X.map (x.active_step r))

lemma moritaSteps_of_steps {X : Diagram T} (hX : PrismLocal X) : MoritaSteps X :=
  fun x _ r => (hX x r).morita

lemma moritaSteps_iff {X Y : Diagram T} {f : X ⟶ Y} (w : WeakEq f) :
    MoritaSteps X ↔ MoritaSteps Y := by
  refine forall_congr' (fun x => forall_congr' (fun P => forall_congr' (fun r => ?_)))
  erw [← weakEq_morita, ← weakEq_morita, ← (w (x.pull r)).left, f.natural, (w x).right]

end morita

attribute [local instance] relativeDK

lemma steps_iff_singleton {X : Diagram T} (hx : X.Segal) :
    PrismLocal X ↔
      ∀ (x : Index T), arity x = 1 →
        ∀ {P : Topology.Prism} (r : P ⟶ x.cell), DKEquivalence (X.map (x.active_step r)) :=
  ⟨fun x _ _ => x _, fun y x _ r =>
    Grothendieck.weakEq_lift_all r.op hx (fun b hb => y ⟨_, b⟩ hb _) x.fiber⟩

lemma MoritaSteps.steps {X : Diagram T} (y : MoritaSteps X) (hx : X.Segal)
    (d : ∀ x, arity x = 1 → (X.obj x).bundled.IsComplete) : PrismLocal X :=
  (steps_iff_singleton hx).mpr (fun x e _ r => (y x r).dk_of_moritaComplete (d x e))

end WeightedDiagram

end

end OAI.CategoryTheory
