import OAI.Geometry.Skein.CouponArray.MarkedFlags

/-!
Maps of covered substitutions reduce the Kan extension problem to split diagrams.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG

namespace OutgoingDiagram

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
variable {u : J ⥤ K} {a : K}

abbrev push (x : StructuredArrow a u) {j : J} (f : x.right ⟶ j) :
    StructuredArrow a u :=
  StructuredArrow.mk (x.hom ≫ u.map f)

def arrive (x : StructuredArrow a u) {j : J} (f : x.right ⟶ j) : x ⟶ push x f :=
  StructuredArrow.homMk f rfl

lemma after {x y z : StructuredArrow a u} (f : x ⟶ y) (g : x ⟶ z)
    (k : y.right ⟶ z.right) (h : f.right ≫ k = g.right) :
    y.hom ≫ u.map k = z.hom := by
  rw [← StructuredArrow.w f, assoc, ← u.map_comp, h, StructuredArrow.w]

def extend (x : StructuredArrow a u) (S : OutgoingDiagram I x.right) : OutgoingDiagram I x where
  diagram := {
    obj := fun i => push x (S.leg i)
    map := fun f => StructuredArrow.homMk (S.diagram.map f)
      (after (arrive x _) (arrive x _) _ (S.comm f))
    map_id := fun _ => StructuredArrow.hom_ext _ _ (S.diagram.map_id _)
    map_comp := fun _ _ => StructuredArrow.hom_ext _ _ (S.diagram.map_comp ..)
  }

  leg _ := arrive x _
  comm f := StructuredArrow.hom_ext _ _ (S.comm f)

lemma universalFactorization_extend {x y : StructuredArrow a u} (S : OutgoingDiagram I x.right)
    (f : x ⟶ y) (h : S.UniversalFactorization f.right) :
    (extend x S).UniversalFactorization f := by
  refine universalFactorization_lift _ (StructuredArrow.proj a u) f ?_ h
  intro i p w
  exact ⟨StructuredArrow.homMk p (after (arrive x _) f p w), rfl⟩

end OutgoingDiagram

open CouponArray MarkedArrays

variable {v : ArrayAction} {H : Decoration}

namespace InputAssignment

variable {x y z : ActiveCat (MarkedContext v H)}

abbrev assignedCells (x : ActiveCat (MarkedContext v H)) : Set x.underlying.base.Cells :=
  x.underlying.subset ∪ x.underlying.base.M

def AllAssigned (x : ActiveCat (MarkedContext v H)) : Prop := ∀ i, i ∈ assignedCells x

def Split (x : ActiveCat (MarkedContext v H)) : Prop := AllAssigned x ∧ x.underlying.Unmarked

lemma split_erase (h : AllAssigned x) : Split (v := v) ⟨x.underlying.erase⟩ := by
  refine ⟨?_, x.underlying.unmarked_erase⟩
  intro i
  by_cases a : i ∈ x.underlying.subset
  · exact .inl a
  · exact .inr ⟨(h i).resolve_left a, a⟩

def forgetInputs (v : ArrayAction) (H : Decoration) :
    ActiveCat (MarkedContext v H) ⥤ MarkedArrays v H where
  obj a := a.underlying.base
  map f := f.underlying.base

instance : (forgetInputs v H).Faithful := ⟨SlotSubset.activeCat_ext⟩

lemma preservesMarks_of_factorization (f : x ⟶ y) (w : W v H f)
    (g : x ⟶ z) (k : y.underlying.base ⟶ z.underlying.base)
    (h : f.underlying.base ≫ k = g.underlying.base) :
    y.underlying.subset ⊆ (cellIndex v H).preimage k z.underlying.subset := by
  intro j hj
  obtain ⟨i, t, _⟩ := w.1.left j
  have hi : i ∈ x.underlying.subset := w.2.subset ⟨j, t, hj⟩
  have a := SlotSubset.activeCat_domainSubset g hi
  rw [← h, MarkedSlots.preimage_comp] at a
  exact ((cellIndex v H).preimage_hit (f := f.underlying.base) t).mp a

def through (f : x ⟶ y) (w : W v H f) (hy : AllAssigned y)
    (g : x ⟶ z) (k : y.underlying.base ⟶ z.underlying.base)
    (h : f.underlying.base ≫ k = g.underlying.base) :
    y ⟶ z :=
  SlotSubset.active k (preservesMarks_of_factorization f w g k h) (fun j _ => hy j)

abbrev Windows (x : ActiveCat (MarkedContext v H)) :=
  Window H x.underlying.base.prism (assignedCells x) x.underlying.subset

abbrev underlyingRestrictions (x : ActiveCat (MarkedContext v H)) :=
  windowDiagram x.underlying.base (assignedCells x) x.underlying.subset

def view (a : Windows x) : ActiveCat (MarkedContext v H) :=
  ⟨⟨(underlyingRestrictions x).diagram.obj a,{j | ∃ i, a.arrayMap.hit i j ∧ i ∈ x.underlying.subset}⟩⟩

lemma covers (a : Windows x) : AllAssigned (view a) := by
  intro j
  by_cases s : j ∈ (view a).underlying.subset
  · exact .inl s
  · exact .inr fun i p => (a.hi ⟨j, p⟩).resolve_left fun h => s ⟨i, p, h⟩

lemma pre (a : Windows x) :
    (cellIndex v H).preimage ((underlyingRestrictions x).leg a) (view a).underlying.subset =
      x.underlying.subset := by
  ext i
  constructor
  · rintro ⟨j, p, i', p', h⟩
    exact (a.select.left j).unique p' p ▸ h
  · intro h
    obtain ⟨j, p⟩ := a.lo h
    exact ⟨j, p, i, p, h⟩

def read (a : Windows x) : x ⟶ view a := SlotSubset.exactActive _ (pre a)

lemma isEquivalence_read (a : Windows x) : W v H (read a) := ⟨a.select, pre a⟩

def restrictionDiagram (x : ActiveCat (MarkedContext v H)) : OutgoingDiagram (Windows x) x where
  diagram := {
    obj := view
    map := fun {a b} f =>
      through (read a) (isEquivalence_read a) (covers a) (read b) _ ((underlyingRestrictions x).comm f)
    map_id := fun _ => SlotSubset.activeCat_ext ((underlyingRestrictions x).diagram.map_id _)
    map_comp := fun _ _ => SlotSubset.activeCat_ext ((underlyingRestrictions x).diagram.map_comp ..)
  }
  leg := read
  comm f := SlotSubset.activeCat_ext ((underlyingRestrictions x).comm f)

lemma leads (f : x ⟶ y) (h : AllAssigned y) : (restrictionDiagram x).UniversalFactorization f := by
  refine OutgoingDiagram.universalFactorization_lift _ (forgetInputs v H) _ ?_
    (deck_leads f.underlying.base ?_ ?_)
  · intro a k c
    exact ⟨through (read a) (isEquivalence_read a) (covers a) f k c, rfl⟩
  · intro i hi
    obtain ⟨j, p, _⟩ := SlotSubset.activeCat_domainSubset f hi
    exact ⟨j, p⟩
  · rintro i ⟨j, p⟩
    rcases h j with k|k
    · exact SlotSubset.activeCat_markedCompl f ⟨j, p, k⟩
    · exact .inr (f.underlying.base.locked p k)

end InputAssignment

open SpatialAlgebra

abbrev InputColors (H : Decoration) := TermContext (Color (Rectangles H) Topology.Prism.unit)

abbrev inputProfile (L : InputColors H) : ActiveCat (RectangleIndex H) := ⟨Index.atCell L⟩

abbrev SubstitutionCategory (v : ArrayAction) (L : InputColors H) :=
  StructuredArrow (inputProfile L) (profileStructure v H)

namespace SubstitutionCategory

open InputAssignment

def covered (v : ArrayAction) (L : InputColors H) : ObjectProperty (SubstitutionCategory v L) :=
  fun x => AllAssigned x.right

def split (v : ArrayAction) (L : InputColors H) : ObjectProperty (SubstitutionCategory v L) :=
  fun x => Split x.right

variable {L : InputColors H}

def InvertsEquivalences (F : SubstitutionCategory v L ⥤ SmallSSet) :=
  ∀ ⦃a b : SubstitutionCategory v L⦄ (f : a ⟶ b), W v H f.right → WeakEq (F.map f)

variable {F : SubstitutionCategory v L ⥤ SmallSSet}

lemma isRightKan_covered (h : InvertsEquivalences F) : IsRightKan (covered v L) F := by
  apply IsRightKanAt.isRightKan
  intro x
  let S := OutgoingDiagram.extend x (restrictionDiagram x.right)
  have e (a) : WeakEq (F.map (S.leg a)) := h _ (isEquivalence_read a)
  refine rightKan_at S Set.subset_union_left covers ?_ ?_ (e _)
  · intro _ c f
    exact OutgoingDiagram.universalFactorization_extend _ f (leads f.right c)
  · intro a b f _
    apply (e a).right.mp
    rw [← F.map_comp, S.comm]
    exact e b

lemma isRightKan_split (h : InvertsEquivalences F) : IsRightKan (split v L) F := by
  refine (isRightKan_covered h).reflect (fun _ a => a.1) ?_
  intro x hx
  let f := OutgoingDiagram.arrive x (MarkedContext.delete x.right)
  refine ⟨OutgoingDiagram.push x (MarkedContext.delete x.right), split_erase hx, f,
      h f (MarkedContext.w_delete x.right), ?_⟩
  intro _ c g
  obtain ⟨k, e⟩ := MarkedContext.delete_factor g.right c.2
  exact ⟨StructuredArrow.homMk k (OutgoingDiagram.after f g k e), StructuredArrow.hom_ext _ _ e,
    fun _ t => StructuredArrow.hom_ext _ _ ((cancel_epi (MarkedContext.delete x.right)).mp
      ((congrArg (fun a => a.right) t).trans e.symm))⟩

end SubstitutionCategory

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG
open CouponArray SpatialAlgebra

variable {v : ArrayAction} {H : Decoration}
variable {P Q : Topology.Prism} {A B : ArrayFamily}

abbrev InputColors.colorsAt (L : InputColors H) (P : Topology.Prism) :=
  fun k => (L.color k).pull (terminalMap P)

def InputColors.names (L : InputColors H) (v : ArrayAction) {P : Topology.Prism} (k) :
    ObjectFamily (L.colorsAt P k) :=
  (v.available_any _).some

@[ext] structure SubstitutionFamily (L : InputColors H) (x : LayoutFamily P A) where
  substitution : ∀ i, Operation (L.colorsAt P) (x.color H i)
  apart : DisjointUses substitution
  uses_all (k) : ∃ i, k ∈ (substitution i).used

variable {L : InputColors H}

namespace SubstitutionFamily
variable {x : LayoutFamily P A} {y : LayoutFamily Q B} {r : Q ⟶ P} {w : ArrayMap H Q A B}

def substitutedOperation (t : SubstitutionFamily L x) (e : v.ActsOn w (x.pull r) y) (j) :
    Operation (L.colorsAt Q) (y.color H j) :=
  (v.cellOp e j).sub (fun i => (t.substitution i).pull r) t.apart

def occupies (t : SubstitutionFamily L x) : Set A.Cells :=
  {i | (t.substitution i).used.Nonempty}

def Compatible (t : SubstitutionFamily L x) (u : SubstitutionFamily L y)
    (e : v.ActsOn w (x.pull r) y) :=
  ∀ j, t.substitutedOperation e j = u.substitution j

lemma Compatible.id (v : ArrayAction) (t : SubstitutionFamily L x) :
    t.Compatible t (v := v) (r := 𝟙 _) .id := by
  intro j
  erw [substitutedOperation, v.cellOp_id, Operation.var_sub]
  rfl

lemma uses_substitutedOperation (t : SubstitutionFamily L x) (e : v.ActsOn w (x.pull r) y) (j k) :
    k ∈ (t.substitutedOperation e j).used ↔ ∃ i, w.hit i j ∧ k ∈ (t.substitution i).used := by
  rw [substitutedOperation, Operation.used_sub]
  exact exists_congr fun _ => and_congr_left' (v.uses_cellOp ..)

variable {t : SubstitutionFamily L x} {u : SubstitutionFamily L y} {e : v.ActsOn w (x.pull r) y}

lemma Compatible.hit (a : t.Compatible u e) {k i j}
    (p : k ∈ (t.substitution i).used) (q : k ∈ (u.substitution j).used) :
    w.hit i j := by
  rw [← a j, uses_substitutedOperation] at q
  obtain ⟨_, h, p'⟩ := q
  cases t.apart p p'
  exact h

lemma Compatible.occupies (a : t.Compatible u e) (j) :
    j ∈ u.occupies ↔ ∃ i, w.hit i j ∧ i ∈ t.occupies := by
  simp only [SubstitutionFamily.occupies, Set.mem_ofPred_eq, Set.Nonempty, ← a j, uses_substitutedOperation]
  exact exists_comm.trans (exists_congr fun _ => exists_and_left)

lemma Compatible.reaches (a : t.Compatible u e) {i} (p : i ∈ t.occupies) :
    ∃ j, w.hit i j ∧ j ∈ u.occupies := by
  obtain ⟨k, h⟩ := p
  obtain ⟨j, q⟩ := u.uses_all k
  exact ⟨j, a.hit h q, k, q⟩

abbrev selectedLabels (x : MarkedContext v H) (t : SubstitutionFamily L x.base.layoutFamily) :=
  fun k => t.substitution (x.selectedCell k)

lemma apart_selectedLabels (x : MarkedContext v H) (t : SubstitutionFamily L x.base.layoutFamily) :
    DisjointUses (selectedLabels x t) := t.apart.pre x.selectedCell_inj

def profileHom (x : MarkedContext v H) (t : SubstitutionFamily L x.base.layoutFamily) :
    (inputProfile L).underlying ⟶ x.profile :=
  Index.event (terminalMap _) (selectedLabels x t) (apart_selectedLabels x t)

lemma active (x : MarkedContext v H) (t : SubstitutionFamily L x.base.layoutFamily)
    (a : t.occupies ⊆ x.subset) : Active (profileHom x t) := by
  rw [Index.active_iff]
  intro k
  obtain ⟨i, h⟩ := t.uses_all k
  obtain ⟨l, rfl⟩ := x.selectedCell_exists (a ⟨k, h⟩)
  exact ⟨l, h⟩

end SubstitutionFamily

namespace SubstitutionCategory

abbrev assignment (x : SubstitutionCategory v L) := x.right.underlying

abbrev markedGrid (x : SubstitutionCategory v L) := x.assignment.base

abbrev face (x : SubstitutionCategory v L) := x.markedGrid.layoutFamily

structure Realizes (x : SubstitutionCategory v L) (t : SubstitutionFamily L x.face) : Prop where
  ok : split v L x
  slots : x.hom.underlying = SubstitutionFamily.profileHom x.assignment t
  mark (i) (h : i ∈ x.markedGrid.M) : t.substitution i = Operation.null _ (x.markedGrid.mark i h)

def Precise (x : SubstitutionCategory v L) (t : SubstitutionFamily L x.face) :=
  x.Realizes t ∧ x.assignment.subset ⊆ t.occupies

lemma Realizes.slot {x : SubstitutionCategory v L} {t} (h : x.Realizes t) :
    t.occupies ⊆ x.assignment.subset := by
  intro i
  rcases h.ok.1 i with a|a
  · exact fun _ => a
  · rintro ⟨k, hk⟩
    rw [h.mark i a] at hk
    exact (show False from hk).elim

end SubstitutionCategory

namespace SubstitutionFamily

variable {x : LayoutFamily P A}

def assignment (t : SubstitutionFamily L x) (v : ArrayAction) : MarkedContext v H :=
  ⟨⟨P, A, x, t.occupiesᶜ, fun i _ => (t.substitution i).evaluate (L.names v)⟩, t.occupies⟩

def toObject (t : SubstitutionFamily L x) (v : ArrayAction) : SubstitutionCategory v L := by
  refine StructuredArrow.mk (T := MarkedArrays.profileStructure v H) (Y := ⟨t.assignment v⟩) ?_
  exact ⟨profileHom (t.assignment v) t, active (t.assignment v) t Set.Subset.rfl⟩

lemma precise (t : SubstitutionFamily L x) (v : ArrayAction) : (t.toObject v).Precise t :=
  ⟨⟨⟨fun (i : A.Cells) => Classical.em (i ∈ t.occupies), fun _ a b => b a⟩, rfl, fun i m =>
    (OperationOps.null_mapNames (t.substitution i) (Set.not_nonempty_iff_eq_empty.mp m) (L.names v)).symm⟩, Set.Subset.rfl⟩

end SubstitutionFamily

namespace SubstitutionCategory
open SubstitutionFamily

section event
variable {x y : RectangleIndex H}

lemma exists_event (f : (inputProfile L).underlying ⟶ y) :
    ∃ w a, f = Index.event (terminalMap _) w a := by
  rcases f with ⟨r, g⟩
  obtain rfl : r = (terminalMap _).op := Quiver.Hom.unop_inj (terminalMap_eq _)
  exact ⟨_, g.apart, rfl⟩

lemma event_eq (r : y.cell ⟶ x.cell)
    (m n : ∀ i, Operation (x.pull r).colors (y.colors i)) (a b) :
    (Index.event r m a : x ⟶ y) = Index.event r n b ↔ ∀ i, m i = n i := by
  refine ⟨fun h => ?_, fun h => Index.ext rfl h⟩
  change OAI.CategoryTheory.DG.Grothendieck.Hom.mk _ _ = OAI.CategoryTheory.DG.Grothendieck.Hom.mk _ _ at h
  injection h with e k
  injection k
  subst_vars
  exact fun _ => rfl

lemma event_var (r : x.cell ⟶ x.cell)
    (m : ∀ i, Operation (x.pull r).colors (x.colors i)) (a)
    (h : Index.event r m a = (𝟙 x : x ⟶ x)) (i) :
    Renaming.Var (m i) i := by
  obtain rfl : r = 𝟙 _ := congrArg (fun f => f.base.unop) h
  rw [(event_eq _ m (Index.operations (𝟙 x)) a (Index.disjointUses _)).mp h i]
  exact .refl i

end event

lemma exists_realizes (x : SubstitutionCategory v L) (h : split v L x) :
    ∃ t, x.Realizes t := by
  obtain ⟨w, a, e⟩ := exists_event (y := x.assignment.profile) x.hom.underlying
  let z := x.assignment.cellTerm x.assignment.subset Set.Subset.rfl
  let n (i) := (z i).sub w a
  have spot (l) : n (x.assignment.selectedCell l) = w l := by
    unfold n z
    erw [ MarkedContext.cellTerm_selectedCell _ _ _ _ (x.assignment.in_selectedCell _),
        Operation.var_sub]
  have spends (k) : ∃ i, k ∈ (n i).used := by
    have act := x.hom.active
    erw [e, Index.active_iff] at act
    obtain ⟨l, p⟩ := act k
    exact ⟨x.assignment.selectedCell l, (spot l).symm ▸ show k ∈ (w l).used from p⟩
  refine ⟨⟨n, OperationOps.disjointUses_sub (x.assignment.disjointUses_cellTerm ..) a, spends⟩,
    h, e.trans ((event_eq ..).mpr (fun l => (spot l).symm)), ?_⟩
  intro i m
  change n i = _
  unfold n z
  erw [MarkedContext.cellTerm_null _ _ _ (fun s => h.2 i s m), OperationOps.null_sub,
      x.markedGrid.fits i m]

  rfl

variable {x y : SubstitutionCategory v L} {t : SubstitutionFamily L x.face}
  {u : SubstitutionFamily L y.face}

namespace Realizes

open MarkedContext

lemma stub (h : x.Realizes t) (U) (s : U ⊆ x.assignment.subset) (e : U = x.assignment.subset) (i) :
    (x.assignment.cellTerm U s i).sub (SubstitutionFamily.selectedLabels x.assignment t)
      (apart_selectedLabels x.assignment t) =
      t.substitution i := by
  subst U
  by_cases p : i ∈ x.assignment.subset
  · obtain ⟨l, rfl⟩ := x.assignment.selectedCell_exists p
    erw [cellTerm_selectedCell _ _ _ _ p, Operation.var_sub]
  · have m := (h.ok.1 i).resolve_left p
    erw [cellTerm_null _ _ _ p, OperationOps.null_sub, x.markedGrid.fits i m, h.mark i m]

lemma through (h : x.Realizes t) (f : x.right ⟶ y.right) (l) :
    (operation f.underlying l).sub
        (fun k => (SubstitutionFamily.selectedLabels x.assignment t k).pull f.underlying.base.base)
        (apart_selectedLabels x.assignment t) =
      t.substitutedOperation f.underlying.base.actsOn (y.assignment.selectedCell l) := by
  refine OperationOps.sub_sub_eq _ (fun i _ => ?_)
  exact (Operation.pull_sub ..).symm.trans (congrArg (·.pull f.underlying.base.base)
      (h.stub _ f.underlying.sub
    ((SlotSubset.active_iff _).mp f.active) i))

lemma comm (h : x.Realizes t) (k : y.Realizes u)
    (f : x.right ⟶ y.right) :
    x.hom ≫ (MarkedArrays.profileStructure v H).map f = y.hom ↔
      ∀ l, t.substitutedOperation f.underlying.base.actsOn (y.assignment.selectedCell l) =
        u.substitution (y.assignment.selectedCell l) := by
  let m (l) := (operation f.underlying l).sub
    (fun i => (SubstitutionFamily.selectedLabels x.assignment t i).pull f.underlying.base.base) (apart_selectedLabels x.assignment t)
  have a : DisjointUses m := OperationOps.disjointUses_sub (operation_disjointUses _) _
  rw [show ∀ g : inputProfile L ⟶ (MarkedArrays.profileStructure v H).obj y.right,
        g = y.hom ↔ g.underlying = y.hom.underlying from fun _ =>
      ⟨fun e => congrArg _ e, ActiveCat.Hom.ext⟩]
  change x.hom.underlying ≫ (MarkedArrays.profileFunctor v H).map f.underlying = y.hom.underlying ↔
    _
  rw [h.slots, k.slots]
  refine (event_eq (x := (inputProfile L).underlying) (y := y.assignment.profile)
    (terminalMap _) m (SubstitutionFamily.selectedLabels y.assignment u) a (apart_selectedLabels _ _)).trans ?_
  refine forall_congr' fun l => ?_
  erw [← through h f l]

lemma apply_eq_iff (h : x.Realizes t) (k : y.Realizes u)
    {r : y.markedGrid.prism ⟶ x.markedGrid.prism} {w : ArrayMap H y.markedGrid.prism
        x.markedGrid.arrayFamily y.markedGrid.arrayFamily}
    (e : v.ActsOn w (x.face.pull r) y.face)
    (j) (m : j ∈ y.markedGrid.M) (locked : ∀ i, w.hit i j → i ∈ x.markedGrid.M)
    (n : x.markedGrid.Cast) (s : x.markedGrid.Fits n) :
    t.substitutedOperation e j = u.substitution j ↔
      v.actOnLabels e (fun i => (n i).pull r) j = y.markedGrid.mark j m := by
  have z : t.substitutedOperation e j = Operation.null _ (v.actOnLabels e (fun i => (n i).pull r) j) := by
    unfold ArrayAction.actOnLabels
    rw [← OperationOps.sub_null]
    apply OperationOps.sub_eq
    intro i p
    have mi := locked i ((v.uses_cellOp ..).mp p)
    erw [h.mark i mi, s i mi]
    rfl
  rw [z, k.mark j m]
  exact ⟨fun a => congrArg (fun u => u.evaluate (L.names v)) a, congrArg _⟩

end Realizes

abbrev arrayMap (f : x ⟶ y) := f.right.underlying.base

lemma arrow_ext {f g : x ⟶ y} (a : (arrayMap f).base = (arrayMap g).base)
    (b : (arrayMap f).arrayMap = (arrayMap g).arrayMap) : f = g :=
  StructuredArrow.hom_ext _ _ (SlotSubset.activeCat_ext (MarkedArrays.Hom.ext a b))

lemma law (h : x.Realizes t) (k : y.Realizes u) (f : x ⟶ y) :
    t.Compatible u (arrayMap f).actsOn := by
  intro j
  rcases k.ok.1 j with s|m
  · obtain ⟨l, rfl⟩ := y.assignment.selectedCell_exists s
    exact (h.comm k _).mp (StructuredArrow.w f) l
  · exact (h.apply_eq_iff k _ j m (fun _ p => (arrayMap f).locked p m) _ x.markedGrid.fits).mpr
      ((arrayMap f).fits x.markedGrid.fits j m)

section
variable (h : x.Precise t) (k : y.Realizes u)
  {r : y.markedGrid.prism ⟶ x.markedGrid.prism} {w : ArrayMap H y.markedGrid.prism
      x.markedGrid.arrayFamily y.markedGrid.arrayFamily}
  (l : w.Linear) {e : v.ActsOn w (x.face.pull r) y.face} (a : t.Compatible u e)

include h k a in
lemma mem_marked {i j} (p : w.hit i j) (m : j ∈ y.markedGrid.M) : i ∈ x.markedGrid.M :=
  (h.1.ok.1 i).resolve_left fun s =>
    k.ok.2 j (k.slot ((a.occupies _).mpr ⟨i, p, h.2 s⟩)) m

def action : x.markedGrid ⟶ y.markedGrid where
  base := r
  arrayMap := w
  linear := l
  actsOn := e
  locked := fun _ _ => mem_marked h k a
  fits := fun _ s j m => (h.1.apply_eq_iff k _ j m (fun _ p => mem_marked h k a p m) _ s).mp (a j)

def arrow : x ⟶ y := by
  have spent :
      x.assignment.subset ⊆ (MarkedArrays.cellIndex v H).preimage
        (action h k l a) y.assignment.subset := by
    intro i s
    obtain ⟨j, p, q⟩ := a.reaches (h.2 s)
    exact ⟨j, p, k.slot q⟩
  exact StructuredArrow.homMk
    (SlotSubset.active (action h k l a) spent (fun i _ => h.1.ok.1 i))
    ((h.1.comm k _).mpr (fun _ => a _))

end

lemma right_isEquivalence (h : x.Realizes t) (k : y.Precise u)
    (f : x ⟶ y) (s : (arrayMap f).arrayMap.Select) : MarkedArrays.W v H f.right := by
  refine ⟨s, Set.Subset.antisymm ?_ (SlotSubset.activeCat_domainSubset f.right)⟩
  rintro i ⟨j, p, q⟩
  obtain ⟨i', p', o⟩ := ((law h k.1 f).occupies j).mp (k.2 q)
  obtain rfl := (s.left _).unique p p'
  exact h.slot o

end SubstitutionCategory

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon
