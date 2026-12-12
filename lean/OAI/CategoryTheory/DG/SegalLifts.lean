import OAI.CategoryTheory.DG.DGCat.CofibrantBaseChange
import OAI.CategoryTheory.DG.DerivedCocartesian
import OAI.CategoryTheory.DG.PathRepresentations
import OAI.CategoryTheory.DG.RepDiagram

/-!
A bicartesian lift of a split diagram satisfies the Segal condition under the corresponding
cofibration and weak equivalence hypotheses.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open MonoidalCategory TotalRepOver

namespace RepLift

variable {J : Type*} [Category* J] [HasProjections J]

section
variable {T : Type*} [Category* T]

/-- Marking conditions on a diagram. -/
structure Recursion.IsBicartesian (R : Recursion T) (X : T ⥤ TotalRep) : Prop where
  pullCartesian : R.PullCartesian forgetRep X
  pushCocartesian : R.PushCocartesian forgetRep X

variable {R : Recursion T}

lemma Recursion.PullCartesian.of_pullClosure {X : T ⥤ TotalRep} (u : R.PullCartesian forgetRep X)
    {x y} {f : x ⟶ y} (p : R.PullClosure f) :
    Cartesian forgetRep (X.map f) := by
  induction p with
  | c h => exact u h
  | iso _ => exact Cartesian.ofIso _
  | comp _ _ h k => rw [X.map_comp]; exact h.comp k

lemma Recursion.PushCocartesian.of_pushClosure {X : T ⥤ TotalRep}
    (u : R.PushCocartesian forgetRep X)
    {x y} {f : x ⟶ y} (p : R.PushClosure f) :
    Cocartesian forgetRep (X.map f) := by
  induction p with
  | e h => exact u h
  | iso _ => exact Cocartesian.ofIso _
  | comp _ _ h k => rw [X.map_comp]; exact h.comp k

abbrev DiagramLift.Anchor.tensor {A B : T ⥤ DG.DGCat} {X : DiagramLift A} {Y : DiagramLift B}
    {P Q : TotalRep}
    {v : ∀ {x}, R.Base x → (A.obj x ⟶ P.base)}
    {w : ∀ {x}, R.Base x → (B.obj x ⟶ Q.base)}
    (a : X.Anchor R P v) (b : Y.Anchor R Q w) :
    (X.tensor Y).Anchor R (P ⊗ Q) (fun h => v h ⊗ₘ w h) where
  repr h := (a.app h ⊗ₘ b.app h).hom
  iso_repr h := inferInstanceAs (IsIso (a.app h ⊗ₘ b.app h))
  natural_repr hx hy f := by
    change (X.map f ⊗ₘ Y.map f) ≫ (a.app hy ⊗ₘ b.app hy) = a.app hx ⊗ₘ b.app hx
    rw [tensorHom_comp_tensorHom, a.natural hx, b.natural hx]

end

variable {R : Recursion (ActiveCat J)}

namespace Recursion.RespectsProjections
open ProjectionPair
variable (m : R.RespectsProjections)

lemma base_left {s} (h : m.branch.Base s) : R.Base (left.obj s) :=
  (m.base _).mpr ((item s).fst.blank ((m.base s.obj).mp h))

lemma base_right {s} (h : m.branch.Base s) : R.Base (right.obj s) :=
  (m.base _).mpr ((item s).snd.blank ((m.base s.obj).mp h))

lemma pullCartesian_both {X : ActiveCat J ⥤ TotalRep}
    (xc : R.PullCartesian forgetRep X) :
    m.branch.PullCartesian forgetRep (tensorDiagram X) := by
  intro s h
  exact cartesian_tensor
    (xc.of_pullClosure (m.projectsOnto_c h (left_projectsOnto (m.branch.pullStep h))))
    (xc.of_pullClosure (m.projectsOnto_c h (right_projectsOnto (m.branch.pullStep h))))

abbrev unitLaw (A : SplitDiagram J DG.DGCat) {x} (h : R.Base x) :=
  (A.unit ((m.base x).mp h)).hom

variable {A : SplitDiagram J DG.DGCat} {X : DiagramLift A.activeCat}

/-- Lift the blank-to-unit isomorphisms. -/
abbrev UnitSection (X : DiagramLift A.activeCat) :=
  X.Anchor R (𝟙_ TotalRep) (m.unitLaw A)

lemma exists_split (a : m.UnitSection X) (u : R.IsBicartesian X.total) :
    ∃ d : root ⋙ X.total ⟶ tensorDiagram X.total,
      (∀ s, (d.app s).base = A.split (item s).cuts) ∧
      ∀ {s} (h : m.branch.Base s),
        d.app s ≫ (a.app (m.base_left h) ⊗ₘ a.app (m.base_right h)) =
          a.app h ≫ (λ_ _).inv := by
  obtain ⟨d, p⟩ := DiagramLift.exists_respectsAnchor
    (a.reindex (r := m.branch) root (fun h => h))
    ((a.reindex left m.base_left).tensor (a.reindex right m.base_right))
    m.rules (fun h => u.pushCocartesian h) (m.pullCartesian_both u.pullCartesian)
    (λ_ _).inv (splits A)
    (fun _ => A.localLaws.blank _ _ _ _)
  exact ⟨d.total, fun _ => rfl, p⟩

include m
lemma exists_splitLift (A : SplitDiagram J DG.DGCat) :
    ∃ P : RepDiagram (𝟭 DG.DGCat) A, R.IsBicartesian P.total.activeCat := by
  obtain ⟨X, xc, xe, ⟨a⟩⟩ :=
    DiagramLift.exists_bicartesian_lift A.activeCat m.uniqueRules (𝟙_ TotalRep)
    (m.unitLaw A) (fun _ => (A.unit _).isIso_hom) (fun _ _ _ => A.unit_natural _ _ _)

  obtain ⟨d, base, blank⟩ := m.exists_split a ⟨xc, xe⟩

  let rows : RepDiagram.Modules (𝟭 DG.DGCat) A.obj := fun i => X.rep ⟨i⟩
  let s : SplitData (RepDiagram.modules rows) := {
    map := fun hf => X.map ⟨_, hf⟩
    unit := fun hx => asIso (a.app ((m.base _).mpr hx))
    split := fun c => d.app (ofCuts c) }
  have hum : s.LocalLaws := {
    map_id := fun i => X.map_id ⟨i⟩
    map_comp := fun hf hg => X.map_comp ⟨_, hf⟩ ⟨_, hg⟩
    unit_natural := fun hf _ _ => a.natural _ _ ⟨_, hf⟩
    natural := ProjectionPair.equation d
    blank := fun c hx _ _ => blank (s := ofCuts c) ((m.base _).mpr hx) }
  have foot : RepDiagram.baseData s = A.splitData :=
    SplitData.ext (by intros; rfl) (by intros; rfl) (by intros; apply base)
  have down : (s.project forgetRep).Laws := by
    change (s.project (π _)).Laws
    rw [RepDiagram.project_eq_baseData, foot]
    exact A.laws
  have laws := hum.laws m forgetRep cartesian_tensor down
    (fun c => xc.of_pullClosure c) (fun e => xe.of_pushClosure e)

  let P := RepDiagram.of A rows s foot laws
  have map {x y} (f : x ⟶ y) : P.total.activeCat.map f = X.total.map f :=
    congrArg (fun t => SplitData.map t f.active) (RepDiagram.of_splitData rows s foot laws)
  refine ⟨P, ?_, ?_⟩
  · intro x h; rw [map]; exact xc h
  · intro x h; rw [map]; exact xe h

end Recursion.RespectsProjections
end RepLift

end

end OAI.CategoryTheory.DG

/-! ## Segal property for `RespectsProjections` solutions -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open MonoidalCategory TotalRepOver TotalRep

variable {J : Type*} [Category* J] [HasProjections J]

/-- Module Segal property. -/
def RepDiagram.SplitQuasiIso {A : SplitDiagram J DG.DGCat} (P : RepDiagram (𝟭 DG.DGCat) A) : Prop :=
  ∀ ⦃x a b : J⦄ {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q),
    FiberQuasi (P.total.split c)

namespace RepLift

lemma Recursion.DerivedPushCocartesian.of_pushClosure
    {T : Type*} [Category* T] {R : Recursion T} {X : T ⥤ TotalRep}
    (u : R.DerivedPushCocartesian X) {x y} {f : x ⟶ y} (p : R.PushClosure f) :
    DerivedCocartesian (X.map f) := by
  induction p with
  | e h => exact u h
  | iso _ => exact DerivedCocartesian.ofIso _
  | comp _ _ h k => rw [X.map_comp]; exact h.comp k

namespace Recursion.RespectsProjections
open ProjectionPair

variable {R : Recursion (ActiveCat J)} (m : R.RespectsProjections)

lemma derivedPushCocartesian_both {X : ActiveCat J ⥤ TotalRep}
    (u : R.DerivedPushCocartesian X) :
    m.branch.DerivedPushCocartesian (tensorDiagram X) := by
  intro s h
  exact DerivedCocartesian.tensor
    (u.of_pushClosure (m.projectsOnto_e h (left_projectsOnto (m.branch.pushStep h))))
    (u.of_pushClosure (m.projectsOnto_e h (right_projectsOnto (m.branch.pushStep h))))

variable {A : SplitDiagram J DG.DGCat} (P : RepDiagram (𝟭 DG.DGCat) A)
include m

lemma derivedPushCocartesian (a : A.SegalCof) (u : R.IsBicartesian P.total.activeCat) :
    R.DerivedPushCocartesian P.total.activeCat := by
  refine Recursion.derivedPushCocartesian u.pushCocartesian fun h => DGCat.homotopical_push_cof ?_
  obtain ⟨r, p⟩ := m.section_e h
  exact a.preservesSectionsCof (R.pushStep h).active r p

lemma segal_of_bicartesian (a : A.SegalCof) (u : R.IsBicartesian P.total.activeCat) :
    P.SplitQuasiIso := by
  have d : R.DerivedPushCocartesian P.total.activeCat := m.derivedPushCocartesian P a u
  have good : ∀ s, FiberQuasi ((splits P.total).app s) := by
    refine Recursion.fiberQuasi_all ?_ ?_ (m.pullCartesian_both u.pullCartesian)
      (m.derivedPushCocartesian_both d) _
      (fun s => a.segal (item s).cuts) ?_
    · intro s h; exact u.pullCartesian h
    · intro s h; exact d h
    · intro s h
      have hx := (m.base s.obj).mp h
      have e := P.total.localLaws.blank (item s).cuts hx
        ((item s).fst.blank hx) ((item s).snd.blank hx)
      have hbright := (congrArg FiberQuasi e).mpr (FiberQuasi.ofIso _)
      exact (FiberQuasi.ofIso _).cancel hbright
  intro _ _ _ _ _ c
  exact good (ofCuts c)

end Recursion.RespectsProjections
end RepLift

end

end OAI.CategoryTheory.DG
