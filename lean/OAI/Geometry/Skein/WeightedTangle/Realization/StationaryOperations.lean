import OAI.Geometry.Skein.WeightedTangle.DecoratedOperations
import OAI.Geometry.Skein.WeightedTangle.RestrictedTransport

/-!
Finite families of sites form input contexts for moving operations. Constant families give
stationary operations and their evaluation maps.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

abbrev StationaryOp (t : ∀ i, Site (L i)) (s : Site M) :=
  MovingOp (P := Topology.Prism.unit) (fun i => .const (t i)) (.const s)

namespace StationaryOp

abbrev var (t : ∀ i, Site (L i)) (i) : StationaryOp t (t i) :=
  PartialOp.var _ i

abbrev sub (A : StationaryOp t s) (B : ∀ i, StationaryOp v (t i))
    (h : DisjointSupports fun i => (B i).dom) :
    StationaryOp v s :=
  PartialOp.sub A B h

abbrev regularOp (A : StationaryOp t s) : RegularOp (fun i : A.dom => t i) s :=
  A.admissibleOp Topology.Prism.unit.point

abbrev term (A : StationaryOp t s) (X : Labels) :
    Term X True (fun i : A.dom => t i) s :=
  Term.pure X A.regularOp

lemma term_hasFiniteFibers (A : StationaryOp t s) (X : Labels) (d : Prop) :
    (A.term X).HasFiniteFibers d :=
  fun _ => A.finiteNonzeroFibers _

abbrev join (A : StationaryOp t s) (x : ∀ i, ClosedTerm X True (t i)) :
    ClosedTerm X True s :=
  (A.term X).plug (fun i => x i)

lemma join_hasFiniteFibers (A : StationaryOp t s) {x : ∀ i, ClosedTerm X True (t i)}
    (h : ∀ i, (x i).HasFiniteFibers d) :
    (A.join x).HasFiniteFibers d := (A.term_hasFiniteFibers X d).plug (fun i => h i)

/-- Pure term associated to a variable. -/
lemma inputPlacement_var (x : Fin n) :
    ((var t x).term X).placements ⟨x, rfl⟩ = Manifold.Collars.OrientedEmbedding.refl _ :=
  Manifold.Collars.OrientedEmbedding.ext_fun <| funext <| var_eq (t:=fun i : ({x} : Set _) => t i) ⟨x,rfl⟩

lemma var_join (i) (x : ∀ i, ClosedTerm X True (t i)) :
    (var t i).join x = x i := by
  apply ClosedTerm.ext
  · funext c
    have e := ((var t i).term X).pasted_read (fun j => (x j).profile) ⟨i, rfl⟩ c
    rw [inputPlacement_var] at e
    exact (pullFrame_id _).symm.trans e
  unfold join
  rw [Term.plug_marks]
  have e : ((var t i).term X).marks = ∅ := rfl
  rw [e, empty_union]
  have uni (f : (var t i).dom → Set (Mark X (L i))) :
      (⋃ j, f j) = f ⟨i, rfl⟩ :=
    subset_antisymm
      (iUnion_subset (fun j => le_of_eq (congrArg f (Subtype.ext j.prop))))
      (subset_iUnion ..)
  rw [uni]
  erw [inputPlacement_var]
  exact image_id _

lemma term_marks (A : StationaryOp t s) : (A.term X).marks = ∅ := rfl

variable (A : StationaryOp t s) (B : ∀ i, StationaryOp v (t i))
  (h : DisjointSupports fun i => (B i).dom)

abbrev inc (i : A.dom) : (B i).dom → (A.sub B h).dom :=
  A.subtermInclusion (fun i => B i) i

lemma inc_split : InputPartition (A.inc B h) :=
  A.subtermInclusion_splits _ (fun _ _ _ p q => Subtype.ext (h p q))

lemma term_sub :
    (A.sub B h).term X =
    (A.term X).splice _ (A.inc_split B h) (fun i => (B i).term X) := by
  refine Term.ext rfl ?_ (fun k => ?_)
  · simp [Term.splice_marks, term_marks]
  · obtain ⟨⟨i, j⟩, rfl⟩ := (A.inc_split B h).2 k
    rw [Term.splice_placements]
    exact Manifold.Collars.OrientedEmbedding.ext_fun (A.leg_sub B h _ i.prop j.prop)

lemma sub_join (x : ∀ i, ClosedTerm X True (v i)) :
    (A.sub B h).join x = A.join (fun i => (B i).join x) := by
  unfold join
  rw [term_sub, Term.plug_splice]

end StationaryOp

namespace Families

abbrev bundleSites (t : Fin n → SiteFamily P) : TermContext (SitePresheaf (Opposite.op P)) :=
  ⟨n, t⟩

abbrev inputContext (t : Fin n → SiteFamily P) : SiteContexts :=
  ⟨Opposite.op P, bundleSites t⟩

abbrev oneSite (s : SiteFamily P) : SiteContexts :=
  Families.inputContext (fun _ : Fin 1 => s)

variable {s : SiteFamily P} {t : Fin n → SiteFamily P} {v : Fin m → SiteFamily P}

/-- Arrow with given components. -/
abbrev castList (B : ∀ i, MovingOp v (t i)) (h : DisjointSupports fun i => (B i).dom) :
    Families.inputContext v ⟶ Families.inputContext t :=
  (Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat SitePresheaf) (Opposite.op P)).map
    (show bundleSites v ⟶ bundleSites t from ⟨B, h⟩)

abbrev operationArrow (A : MovingOp t s) : Families.inputContext t ⟶ Families.oneSite s :=
  Families.castList (t := fun _ : Fin 1 => s) (fun _ => A) (fun _ _ _ _ _ => Subsingleton.elim ..)

abbrev slotAt (t : Fin n → SiteFamily P) (i) : Families.inputContext t ⟶ Families.oneSite (t i) :=
  operationArrow (PartialOp.var _ i)

lemma cast_operationArrow (A : MovingOp t s) (B : ∀ i, MovingOp v (t i)) (h) :
    Families.castList B h ≫ operationArrow A = operationArrow (A.sub B h) :=
  ((Grothendieck.fiberInclusion _ _).map_comp ..).symm

lemma cast_slotAt (B : ∀ i, MovingOp v (t i)) (h) (i) :
    Families.castList B h ≫ Families.slotAt _ i = operationArrow (B i) :=
  (cast_operationArrow ..).trans <| congrArg operationArrow <| PartialOp.var_sub B h i

lemma cast_var (h) :
    Families.castList (v := t) (PartialOp.var _) h = 𝟙 _ :=
  (Grothendieck.fiberInclusion _ _).map_id _

lemma slotAt_unique (s : SiteFamily P) (i : Fin 1) :
    Families.slotAt (fun _ : Fin 1 => s) i = 𝟙 _ := by
  let t : Fin 1 → SiteFamily P := fun _ => s
  let var := PartialOp.var (fun k => (t k).asPlot)
  have sep : DisjointSupports fun j => (var j).dom := fun _ _ _ _ _ => Subsingleton.elim ..
  rw [← cast_var (t := t) sep]
  refine congrArg ((Grothendieck.fiberInclusion ..).map) (TermContext.hom_ext (fun j => ?_))
  obtain rfl := Subsingleton.elim i j
  rfl

lemma operationArrow_active (A : MovingOp t s) (h : ∀ i, i ∈ A.dom) :
    Active (operationArrow A) := by
  rw [TotalContext.active_iff, TermContext.active_iff]
  exact fun i => ⟨0, h i⟩

/-- Face/step arrow. -/
abbrev step (t : Fin n → SiteFamily P) (j : Q ⟶ P) :
    Families.inputContext t ⟶ Families.inputContext (fun i => (t i).pull j) :=
  Grothendieck.lift (IndexedSubstitution.indexedCat SitePresheaf) j.op (bundleSites t)

lemma step_active (t : Fin n → SiteFamily P) (j : Q ⟶ P) : Active (step t j) :=
  (TotalContext.active_iff SitePresheaf _).mpr (Active.id _)

lemma step_operationArrow (A : MovingOp t s) (j : Q ⟶ P) :
    step t j ≫ operationArrow (A.pull j) =
      operationArrow A ≫ step _ j :=
  (Grothendieck.lift_nat (IndexedSubstitution.indexedCat SitePresheaf) j.op
    (show bundleSites t ⟶ bundleSites (fun _ : Fin 1 => s) from
      ⟨fun _ => A, fun _ _ _ _ _ => Subsingleton.elim ..⟩)).symm

lemma step_slotAt (t : Fin n → SiteFamily P) (j : Q ⟶ P) (i) :
    step t j ≫ Families.slotAt _ i =
      Families.slotAt t i ≫ step _ j :=
  step_operationArrow (PartialOp.var _ i) j

end Families

abbrev inputContext (t : ∀ i, Site (L i)) : SiteContexts :=
  Families.inputContext (P := Topology.Prism.unit) (fun i => .const (t i))

abbrev oneSite (s : Site M) : SiteContexts :=
  Families.oneSite (P := Topology.Prism.unit) (.const s)

abbrev castList (B : ∀ i, StationaryOp v (t i)) (h : DisjointSupports fun i => (B i).dom) :
    inputContext v ⟶ inputContext t :=
  Families.castList B h

abbrev slotAt (t : ∀ i, Site (L i)) (i) : inputContext t ⟶ oneSite (t i) :=
  Families.slotAt _ i

namespace StationaryOp

abbrev arrow (A : StationaryOp t s) : inputContext t ⟶ oneSite s :=
  Families.operationArrow A

lemma active (A : StationaryOp t s) (h : ∀ i, i ∈ A.dom) :
    Active A.arrow :=
  Families.operationArrow_active A h

lemma cast_arrow (A : StationaryOp t s) (B : ∀ i, StationaryOp v (t i)) (h) :
    castList B h ≫ A.arrow = (A.sub B h).arrow :=
  Families.cast_operationArrow A B h

lemma cast_slotAt (B : ∀ i, StationaryOp v (t i)) (h) (i) :
    castList B h ≫ slotAt t i = (B i).arrow :=
  Families.cast_slotAt B h i

end StationaryOp

/-- Restrict to a point. -/
abbrev MovingOp.spot {s : SiteFamily P} {t : Fin n → SiteFamily P} (A : MovingOp t s) (p : P) :
    StationaryOp (fun i => (t i).s p) (s.s p) :=
  A.pull (Topology.Prism.const Topology.Prism.unit p)

end

end OAI.Geometry.Skein.WeightedTangle.Realization
