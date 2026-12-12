import OAI.CategoryTheory.StrictBar.StrandExtensions
import OAI.CategoryTheory.StrictBar.PinMatching

/-!
Ordered lists of extra strands extend the forest over a site map and determine its action on pin
strings.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

abbrev expandForest {a b : TotalContext C} (g : a ⟶ b) := Wiring.expand (forest g)

variable {a b c : TotalContext C}

lemma expandForest_comp (g : a ⟶ b) (h : b ⟶ c) (l) :
    expandForest (g ≫ h) l = expandForest g (expandForest h l) := by
  unfold expandForest
  rw [funext (forest_comp g h), Wiring.expand_assoc]

section
omit [FunctorialWiring C]

lemma expandForest_flip {T : I ⥤ I} (s : IndexedSubstitution.Map C C T)
    (hs : PreservesWiring true s)
    (g : a ⟶ b) (l : List (InputPort (Slot b))) :
    expandForest (s.totalMap.map g) l.reverse = (expandForest g l).reverse := by
  unfold expandForest
  rw [funext (forest_flip s hs g)]
  exact (Wiring.reverse_expand ..).symm

lemma expandForest_append (g : a ⟶ b) (l r) :
    expandForest g (l ++ r) = expandForest g l ++ expandForest g r := List.flatMap_append

lemma expandForest_one (g : a ⟶ b) (u) :
    expandForest g [u] = (forest g u.slot).root u.num := List.append_nil _

lemma id_forest (a : TotalContext C) (i) :
    forest (𝟙 a) i = Wiring.var (portShape a) i :=
  (forest_proj (Projects.id_mem a) (slotMap_id i)).2

lemma expandForest_id (l : List (InputPort (Slot a)))
    (h : ∀ u ∈ l, u.num < (portShape a u.slot).count) : expandForest (𝟙 a) l = l :=

  (List.flatMap_congr (g := fun u => [u]) (f := Wiring.substitutedPort (forest (𝟙 a))) fun u k => by
    rw [Wiring.substitutedPort,id_forest]; exact ite_eq_left (h u k)).trans (by simp)

end

variable {α : Type*}

def orientList (b : Bool) (l : List α) := if b then l else l.reverse

def orientAppend (b : Bool) (l r : List α) := if b then l ++ r else r ++ l

lemma mem_orientList {u : α} {l : List α} (b : Bool) :
    u ∈ orientList b l ↔ u ∈ l := by cases b <;> simp [orientList]

lemma nodup_orientList {l : List α} (b : Bool) :
    (orientList b l).Nodup ↔ l.Nodup := by cases b <;> simp [orientList]

lemma orientAppend_cancel (b : Bool) (l r r' : List α) :
    orientAppend b l r = orientAppend b l r' ↔ r = r' := by cases b <;> simp [orientAppend]

omit [FunctorialWiring C] in
lemma expandForest_orientAppend (g : a ⟶ b) (d : Bool) (l r) :
    expandForest g (orientAppend d l r) = orientAppend d (expandForest g l) (expandForest g r) := by
  cases d <;> exact expandForest_append ..

namespace StrandExtension

variable {x y z : WeightedSites C true} (E : StrandExtension x)

abbrev AtomList := List (InputPort (Slot E.context))

abbrev pin (p : StrictBar.Pin x) : InputPort (Slot E.context) :=
  InputPort.map E.baseSlot p.atom

abbrev extraAtom (u : E.Extra) : InputPort (Slot E.context) := ⟨u.val, 0⟩

def orientArm (p : StrictBar.Pin x) (l : List E.Extra) : E.AtomList :=
  orientList p.sign (E.pin p :: l.map E.extraAtom)

variable {E} {p q : StrictBar.Pin x} {u : E.Extra} {l : List E.Extra}

lemma pin_pin (E : StrandExtension x) (p : StrictBar.Pin x) :
    (E.pin p).Pin (portShape E.context) p.sign := by
  change (portShape _ (E.baseSlot _)).Pin _ _
  rw [E.shape_baseSlot]
  exact p.shaped

lemma extraAtom_core (u : E.Extra) :
    (E.extraAtom u).num < (portShape E.context (E.extraAtom u).slot).count := by
  change 0 < (portShape _ u.val).count
  rw [E.strandSlots]
  decide

lemma extraAtom_not_pin {d} :
    ¬(E.extraAtom u).Pin (portShape E.context) d :=
  fun h => h.1 (E.strandSlots u)

lemma extraAtom_injective (E : StrandExtension x) : Function.Injective E.extraAtom :=
  fun _ _ h => Subtype.ext (congrArg InputPort.slot h)

lemma pin_extraAtom_ne : E.pin p ≠ E.extraAtom u :=
  fun h => E.ne p.slot u (congrArg InputPort.slot h)

lemma pin_injective (E : StrandExtension x) : Function.Injective E.pin :=
  fun _ _ h => Pin.ext (InputPort.map_injective E.injective h)

lemma orientArm_nil (E : StrandExtension x) (p) : E.orientArm p [] = [E.pin p] := by
  unfold orientArm; cases p.sign <;> rfl

lemma orientArm_append (E : StrandExtension x) (p) (l r) :
    E.orientArm p (l ++ r) = orientAppend p.sign (E.orientArm p l)
      ((orientList p.sign r).map E.extraAtom) := by
  unfold orientArm; cases p.sign <;> simp [orientList, orientAppend]

lemma mem_orientArm {v} :
    v ∈ E.orientArm p l ↔ v = E.pin p ∨ ∃ u ∈ l, E.extraAtom u = v := by
  simp [orientArm, mem_orientList]

lemma nodup_orientArm (p : StrictBar.Pin x) (h : l.Nodup) : (E.orientArm p l).Nodup := by
  rw [orientArm, nodup_orientList, List.nodup_cons]
  exact ⟨fun v => by obtain ⟨_,_,e⟩ := List.mem_map.mp v; exact pin_extraAtom_ne e.symm,
    h.map E.extraAtom_injective⟩

lemma order_orientArm : (E.orientArm p l).Pairwise (Wiring.Before (portShape E.context)) := by
  rw [orientArm, orientList]
  split
  · rw [List.pairwise_cons, List.pairwise_map]
    constructor
    · rintro a h
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      refine ⟨fun k => ?_, extraAtom_not_pin⟩
      rw [(E.pin_pin p).unique k] at *
      contradiction
    · exact List.pairwise_of_forall fun _ _ => ⟨extraAtom_not_pin, extraAtom_not_pin⟩
  · rw [List.pairwise_reverse, List.pairwise_cons, List.pairwise_map]
    constructor
    · rintro a h
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact ⟨extraAtom_not_pin, fun k => by have := (E.pin_pin p).unique k; contradiction⟩
    · exact List.pairwise_of_forall fun _ _ => ⟨extraAtom_not_pin, extraAtom_not_pin⟩

lemma mirrorExtension_orientArm (E : StrandExtension x) {T : I ⥤ I}
    (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)
    (p : StrictBar.Pin x) (l : List E.Extra) :
    (E.mirrorExtension s hs).orientArm (mirrorPin s hs x p) l = (E.orientArm p l).reverse := by
  rw [orientArm, orientArm, mirror_sign]
  cases p.sign
  · exact (List.reverse_reverse _).symm
  · rfl

lemma expandForest_fill_extraAtom (u : E.Extra) : expandForest E.fill [E.extraAtom u] = [] := by
  rw [expandForest_one]
  change (forest E.fill u.val).root 0 = []
  rw [E.fill_extra]
  rfl

lemma expandForest_fill_extraAtoms (E : StrandExtension x) (l : List E.Extra) :
    expandForest E.fill (l.map E.extraAtom) = [] := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change expandForest E.fill ([E.extraAtom u] ++ l.map E.extraAtom) = []
    rw [expandForest_append, expandForest_fill_extraAtom, ih]; rfl

lemma expandForest_fill_orientArm (E : StrandExtension x) (p l) :
    expandForest E.fill (E.orientArm p l) = [p.atom] := by
  have h : expandForest E.fill [E.pin p] = [p.atom] := by
    rw [expandForest_one]
    change (forest E.fill (E.baseSlot p.slot)).root p.index = _
    rw [E.fill_baseSlot]
    exact ite_eq_left p.lt_count
  rw [← List.nil_append l, E.orientArm_append, E.orientArm_nil, expandForest_orientAppend, h,
      expandForest_fill_extraAtoms]
  cases p.sign <;> rfl

lemma expandForest_id_orientArm (E : StrandExtension x) (p l) :
    expandForest (𝟙 E.context) (E.orientArm p l) = E.orientArm p l :=
  expandForest_id _ (fun v h => by
    rcases mem_orientArm.mp h with rfl|⟨u,_,rfl⟩
    · exact (E.pin_pin p).2.1
    · exact extraAtom_core u)

end StrandExtension

end

/-! Knots and extensionality for layouts. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace StrandExtension

variable {x y z : WeightedSites C true} {E : StrandExtension x} {D : StrandExtension y}
  {H : StrandExtension z}
  {f : x ⟶ y} {g g' : E.context ⟶ D.context}

lemma uses_extraAtom_iff (g : E.context ⟶ D.context) (k) (u : E.Extra) :
    u.val ∈ (forest g k).used ↔ ∃ t l, (forest g k).Line t l ∧ E.extraAtom u ∈ l :=
  ⟨fun h => (forest_valid ..).locate ⟨h, extraAtom_core u⟩,
   fun ⟨_, _, h, m⟩ => ((forest_valid ..).validPort h m).1⟩

lemma extra_pairedAt (g : E.context ⟶ D.context) (u : D.Extra) :
    (forest g u.val).joinsInputs = ∅ :=
  (forest_valid ..).pure_joinsInputs (D.strandSlots u)

lemma LiesOver.eq (hg : E.LiesOver D f g) (hg' : E.LiesOver D f g')
    (kn : ∀ j, (forest g (D.baseSlot j)).joinsInputs = (forest g' (D.baseSlot j)).joinsInputs)
    (pin : ∀ b, expandForest g [D.pin b] = expandForest g' [D.pin b])
    (strandForest_eq : ∀ u, expandForest g [D.extraAtom u] = expandForest g' [D.extraAtom u]) : g = g' := by
  simp only [expandForest_one] at pin strandForest_eq
  refine hg.ext hg' (fun k => ?_)
  have root (n) : (forest g k).root n = (forest g' k).root n := by
    by_cases h : n < (portShape D.context k).count
    · rcases D.cases k with ⟨j,rfl⟩|⟨u,rfl⟩
      · rw [D.shape_baseSlot] at h
        exact pin ⟨⟨j, n⟩, h⟩
      · rw [D.strandSlots] at h
        obtain rfl := Nat.lt_one_iff.mp h
        exact strandForest_eq u
    · rw [(forest_valid ..).past h, (forest_valid ..).past h]
  have knot : (forest g k).joinsInputs = (forest g' k).joinsInputs := by
    rcases D.cases k with ⟨j,rfl⟩|⟨u,rfl⟩
    · exact kn _
    · rw [extra_pairedAt, extra_pairedAt]
  have line (t l) : (forest g k).Line t l ↔ (forest g' k).Line t l := by
    cases t <;> simp only [Wiring.Line, root, knot]
  refine Wiring.line_ext (Set.ext fun s => ?_) line
  rcases E.cases s with ⟨i,rfl⟩|⟨u,rfl⟩
  · rw [forest_slotMap, forest_slotMap, hg.baseSlot, hg'.baseSlot]
  · simp only [uses_extraAtom_iff, line]

lemma LiesOver.shrink (hg : E.LiesOver D f g) (j) :
    (forest g (D.baseSlot j)).sub (forest E.fill) = siteForest f j := by
  rw [← forest_comp, hg, forest_comp, D.fill_baseSlot]
  exact Wiring.var_sub (forest_valid f.context j)

section
variable {A : StrandExtension x} {r r' : E.context ⟶ A.context}

lemma LiesOver.no_pairedAt (hr : E.LiesOver A (𝟙 x) r) (j) :
    (forest r (A.baseSlot j)).joinsInputs = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun l k => ?_
  have : expandForest E.fill l ∈ ((forest r (A.baseSlot j)).sub (forest E.fill)).joinsInputs :=
    Or.inl ⟨_, k, rfl⟩
  rw [hr.shrink, siteForest_id] at this
  cases this

lemma LiesOver.eq_id (hr : E.LiesOver A (𝟙 x) r) (hr' : E.LiesOver A (𝟙 x) r')
    (pin : ∀ b, expandForest r [A.pin b] = expandForest r' [A.pin b])
    (strandForest_eq : ∀ u, expandForest r [A.extraAtom u] = expandForest r' [A.extraAtom u]) : r = r' :=
  hr.eq hr' (fun j => by rw [hr.no_pairedAt, hr'.no_pairedAt]) pin strandForest_eq

end

variable (E D) in

def PreservesPairs (f : x ⟶ y) (g : E.context ⟶ D.context) (t : StrictBar.Pin x → StrictBar.Pin x →
      E.AtomList) :=
  ∀ j l, l ∈ (forest g (D.baseSlot j)).joinsInputs ↔ ∃ p q, PairedAt f j p q ∧ l = t p q

namespace PreservesPairs

variable {t u : StrictBar.Pin x → StrictBar.Pin x → E.AtomList}

lemma same (h : E.PreservesPairs D f g t) (h' : E.PreservesPairs D f g' t) (j) :
    (forest g (D.baseSlot j)).joinsInputs = (forest g' (D.baseSlot j)).joinsInputs :=
  Set.ext fun l => (h j l).trans (h' j l).symm

lemma congr (h : E.PreservesPairs D f g t) (e : ∀ {j p q}, PairedAt f j p q → t p q = u p q) :
    E.PreservesPairs D f g u :=
  fun j l => (h j l).trans (exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun k => by rw [e k])

lemma of_id {A : StrandExtension x} {r : E.context ⟶ A.context}
    (hr : E.LiesOver A (𝟙 x) r) : E.PreservesPairs A (𝟙 x) r t := by
  intro j l
  rw [hr.no_pairedAt]
  exact iff_of_false (by simp) (fun ⟨_, _, k, _⟩ => not_pairedBy_id k.pairedBy)

lemma comp {a : y ⟶ z} {b : D.context ⟶ H.context}
    {v : StrictBar.Pin y → StrictBar.Pin y → D.AtomList}
    (hg : E.PreservesPairs D f g t) (hb : D.PreservesPairs H a b v)
    (sq : D.LiesOver H a b)
    (h : ∀ {k p q}, PairedAt a k p q →
      expandForest g (v p q) = t (pullPin f p) (pullPin f q)) :
    E.PreservesPairs H (f ≫ a) (g ≫ b) t := by
  intro k l
  rw [forest_comp]
  constructor

  · rintro (⟨_,m,rfl⟩ | ⟨s,w,m⟩)
    · obtain ⟨_, _, e, rfl⟩ := (hb ..).mp m
      exact ⟨_, _, (pairedAt_comp ..).mpr (Or.inl ⟨_, _, e, rfl, rfl⟩), h e⟩
    · rcases D.cases s with ⟨j,rfl⟩|⟨u,rfl⟩
      · obtain ⟨_, _, e, rfl⟩ := (hg ..).mp m
        rw [forest_slotMap, sq.baseSlot_iff] at w
        exact ⟨_, _, (pairedAt_comp ..).mpr (Or.inr ⟨_, e, w⟩), rfl⟩
      · rw [extra_pairedAt] at m
        cases m
  · rintro ⟨_, _, e, rfl⟩
    rcases (pairedAt_comp ..).mp e with ⟨_,_,d,rfl,rfl⟩|⟨j,d,w⟩
    · exact Or.inl ⟨_, (hb ..).mpr ⟨_, _, d, rfl⟩, h d⟩
    · exact Or.inr ⟨D.baseSlot j, (forest_slotMap ..).mpr ((sq.baseSlot_iff ..).mpr w),
        (hg ..).mpr ⟨_, _, d, rfl⟩⟩

lemma mirrorExtension {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)
    (h : E.PreservesPairs D f g t)
    {v : StrictBar.Pin ((flipped s hs).obj x) → StrictBar.Pin ((flipped s hs).obj x) →
        (E.mirrorExtension s hs).AtomList}
    (eq : ∀ {j p q}, PairedAt f j p q →
      (t p q).reverse = v (mirrorPin s hs x q) (mirrorPin s hs x p)) :
    (E.mirrorExtension s hs).PreservesPairs (D.mirrorExtension s hs) ((flipped s hs).map f)
      (s.totalMap.map g) v := by
  intro j l
  rw [forest_flip s hs]
  constructor
  · rintro ⟨_, m, rfl⟩
    obtain ⟨_, _, e, rfl⟩ := (h ..).mp m
    exact ⟨_, _, (pairedAt_flip ..).mpr e, eq e⟩
  · rintro ⟨p, q, e, rfl⟩
    obtain ⟨p, rfl⟩ := (mirrorPin s hs x).surjective p
    obtain ⟨q, rfl⟩ := (mirrorPin s hs x).surjective q
    have k := (pairedAt_flip ..).mp e
    exact ⟨_, (h ..).mpr ⟨_, _, k, rfl⟩, eq k⟩

end PreservesPairs
end StrandExtension

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

structure DisjointLists {α β : Type*} (w : α → List β) : Prop where
  nodup (p) : (w p).Nodup
  single {p q a} (hp : a ∈ w p) (hq : a ∈ w q) : p = q

lemma DisjointLists.empty {α β : Type*} : DisjointLists (fun _ : α => ([] : List β)) :=
  ⟨fun _ => List.nodup_nil, by simp⟩

namespace StrandExtension

variable {x : WeightedSites C true} {E : StrandExtension x} {i : Slot x}

def extendedForest (w : StrictBar.Pin x → List E.Extra) (i : Slot x) : Wiring (Slot E.context) where
  used := {k | E.baseSlot i = k ∨ ∃ p : StrictBar.Pin x, p.slot = i ∧ ∃ u ∈ w p, u.val = k}
  root n := if h : n < (portShape x.context i).count then
    let p : StrictBar.Pin x := ⟨⟨i, n⟩, h⟩
    E.orientArm p (w p) else []
  joinsInputs := ∅

variable (w : StrictBar.Pin x → List E.Extra)

lemma extendedForest_root (p : StrictBar.Pin x) :
    (extendedForest w p.slot).root p.index = E.orientArm p (w p) :=
  dite_eq_left p.lt_count

lemma extendedForest_baseSlot (i j) :
    E.baseSlot j ∈ (extendedForest w i).used ↔ i = j :=
  ⟨fun h => by
    rcases h with h|⟨_,_,u,_,h⟩
    · exact E.injective h
    · exact (E.ne _ u h.symm).elim,
   fun h => Or.inl (congrArg _ h)⟩

lemma extendedForest_extra (i) (u : E.Extra) :
    u.val ∈ (extendedForest w i).used ↔ ∃ p : StrictBar.Pin x, p.slot = i ∧ u ∈ w p :=
  ⟨fun h => by
    rcases h with h|⟨p,k,_,m,h⟩
    · exact (E.ne _ _ h).elim
    · exact ⟨_, k, Subtype.ext h ▸ m⟩,
   fun ⟨_, k, m⟩ => Or.inr ⟨_, k, _, m, rfl⟩⟩

variable {w}

lemma extendedForest_separate (hw : DisjointLists w) :
    DisjointSupports (fun i => (extendedForest w i).used) := by
  intro i j k h h'
  rcases E.cases k with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ((extendedForest_baseSlot ..).mp h).trans ((extendedForest_baseSlot ..).mp h').symm
  · obtain ⟨_, rfl, m⟩ := (extendedForest_extra ..).mp h
    obtain ⟨_, rfl, m'⟩ := (extendedForest_extra ..).mp h'
    rw [hw.single m m']

lemma extendedForest_line {t l} (h : (extendedForest w i).Line t l) :
    (∃ p : StrictBar.Pin x, i = p.slot ∧ t = some p.index ∧ l = E.orientArm p (w p)) ∨
      (∃ n, ¬n < (portShape x.context i).count ∧ t = some n ∧ l = []) := by
  cases t
  · cases h
  case some n =>
    cases h
    by_cases b : n < (portShape x.context i).count
    · exact Or.inl ⟨⟨⟨i, n⟩, b⟩, rfl, rfl, extendedForest_root w ⟨⟨i, n⟩, b⟩⟩
    · exact Or.inr ⟨n, b, rfl, dite_eq_right b⟩

lemma orientArm_single (hw : DisjointLists w) {p q a}
    (h : a ∈ E.orientArm p (w p)) (k : a ∈ E.orientArm q (w q)) : p = q := by
  rcases mem_orientArm.mp h with rfl|⟨u,m,rfl⟩
  · rcases mem_orientArm.mp k with e|⟨_,_,e⟩
    · exact E.pin_injective e
    · exact (pin_extraAtom_ne e.symm).elim
  · rcases mem_orientArm.mp k with e|⟨_,m',e⟩
    · exact (pin_extraAtom_ne e.symm).elim
    · exact hw.single m (E.extraAtom_injective e ▸ m')

lemma extendedForest_valid (hw : DisjointLists w) (i) :
    (extendedForest w i).Valid (portShape E.context) (portShape x.context i) where
  pure h := (x.site _ h).elim
  past h := dite_eq_right h
  validPort := by
    intro t l h a m
    rcases extendedForest_line h with ⟨p,rfl,rfl,rfl⟩|⟨_,_,_,rfl⟩
    · rcases mem_orientArm.mp m with rfl|⟨u,k,rfl⟩
      · exact ⟨Or.inl rfl, (E.pin_pin p).2.1⟩
      · exact ⟨Or.inr ⟨p, rfl, _, k, rfl⟩, extraAtom_core u⟩
    · cases m
  locate := by
    rintro ⟨s, n⟩ ⟨u, k⟩
    change n < (portShape E.context s).count at k
    change s ∈ (extendedForest w i).used at u
    rcases u with e|⟨p,rfl,v,m,e⟩

    · subst s
      rw [E.shape_baseSlot] at k
      let p : StrictBar.Pin x := ⟨⟨i, n⟩, k⟩
      exact ⟨some n, _, (extendedForest_root w p).symm, mem_orientArm.mpr (Or.inl rfl)⟩
    · subst s
      rw [E.strandSlots] at k
      obtain rfl := Nat.lt_one_iff.mp k
      exact ⟨some p.index, _, (extendedForest_root w p).symm, mem_orientArm.mpr
          (Or.inr ⟨v, m, rfl⟩)⟩
  nodup h := by
    rcases extendedForest_line h with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩
    · exact nodup_orientArm _ (hw.nodup _)
    · exact List.nodup_nil
  only := by
    intro _ _ h _ _ k _ m n
    rcases extendedForest_line h with ⟨_,_,rfl,rfl⟩|⟨_,_,_,rfl⟩
    · rcases extendedForest_line k with ⟨_,_,rfl,rfl⟩|⟨_,_,_,rfl⟩
      · obtain rfl := orientArm_single hw m n
        exact ⟨rfl, rfl⟩
      · cases n
    · cases m
  order h := by
    rcases extendedForest_line h with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩
    · exact order_orientArm
    · simp
  bit h := by
    intro d
    rcases extendedForest_line h with ⟨p,rfl,rfl,rfl⟩|⟨_,k,rfl,rfl⟩
    · constructor
      · intro h
        obtain rfl := p.shaped.unique h
        exact ⟨_, mem_orientArm.mpr (Or.inl rfl), E.pin_pin p⟩
      · rintro ⟨_, m, k⟩
        rcases mem_orientArm.mp m with rfl|⟨_,_,rfl⟩
        · obtain rfl := (E.pin_pin p).unique k
          exact p.shaped
        · exact (extraAtom_not_pin k).elim
    · exact iff_of_false (fun h => k h.2.1) (by simp)

lemma shrink_fill (F : Wiring (Slot E.context)) (hk : F.joinsInputs = ∅)
    (G : Wiring (Slot x.context)) (hk' : G.joinsInputs = ∅)
    (used : ∀ i, E.baseSlot i ∈ F.used ↔ i ∈ G.used)
    (root : ∀ n, expandForest E.fill (F.root n) = G.root n) :
    F.sub (forest E.fill) = G := by
  refine Wiring.ext (Set.ext fun i => ?_) (funext root) (hk'.symm ▸ ?_)
  · change (∃ k ∈ F.used, i ∈ (forest E.fill k).used) ↔ _
    simp only [forest_slotMap, E.fill_slotMap, Option.some.injEq]
    simpa using used i
  · refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro l (⟨_,k,_⟩ | ⟨s,_,k⟩)
    · rw [hk] at k; cases k
    · rcases E.cases s with ⟨_,rfl⟩|⟨_,rfl⟩
      · rw [E.fill_baseSlot] at k; cases k
      · rw [E.fill_extra] at k; cases k

lemma shrink_extendedForest (w : StrictBar.Pin x → List E.Extra) (i) :
    (extendedForest w i).sub (forest E.fill) = Wiring.var (portShape x.context) i := by
  refine shrink_fill _ rfl _ rfl (fun j => (extendedForest_baseSlot w i j).trans eq_comm)
    (fun n => ?_)
  simp only [extendedForest, Wiring.var]
  split
  · exact expandForest_fill_orientArm ..
  · rfl

def strandForest (l : List E.Extra) : Wiring (Slot E.context) :=
  Wiring.strands (l.map Subtype.val)

lemma strandForest_valid {l : List E.Extra} (h : l.Nodup) :
    (strandForest l).Valid (portShape E.context) strand :=
  Wiring.valid_strands _ (h.map Subtype.val_injective) (fun _ m => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp m
    exact E.strandSlots u)

lemma strandForest_baseSlot (l : List E.Extra) (i) : E.baseSlot i ∉ (strandForest l).used := by
  intro m
  obtain ⟨u, _, h⟩ := List.mem_map.mp (show E.baseSlot i ∈ l.map Subtype.val from m)
  exact E.ne _ u h.symm

lemma strandForest_extra (l : List E.Extra) (u : E.Extra) :
    u.val ∈ (strandForest l).used ↔ u ∈ l := by
  change u.val ∈ l.map Subtype.val ↔ _
  simp only [List.mem_map, Subtype.val_injective.eq_iff, exists_eq_right]

lemma strandForest_root (l : List E.Extra) : (strandForest l).root 0 = l.map E.extraAtom := by
  simp only [strandForest, Wiring.strands, ite_eq_left, List.map_map]
  rfl

lemma shrink_strandForest (l : List E.Extra) :
    (strandForest l).sub (forest E.fill) = Wiring.strands [] := by
  refine shrink_fill _ rfl _ rfl (fun i => iff_of_false (strandForest_baseSlot l i)
      (fun h => by cases h))
    (fun n => ?_)
  cases n
  · rw [strandForest_root, expandForest_fill_extraAtoms]; rfl
  · rfl

end StrandExtension

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace StrandExtension

variable {x y : WeightedSites C true} (E : StrandExtension x) (D : StrandExtension y)

lemma merge (α : Sort*) (f : Slot x → α) (g : E.Extra → α) :
    ∃ F : Slot E.context → α, (∀ i, F (E.baseSlot i) = f i) ∧ (∀ u : E.Extra, F u.val = g u) := by
  classical
  refine ⟨fun k => if h : k ∈ Set.range E.baseSlot then f h.choose else g ⟨k, h⟩, ?_, ?_⟩
  · intro i
    have h : E.baseSlot i ∈ Set.range E.baseSlot := ⟨_, rfl⟩
    beta_reduce
    rw [dite_eq_left h, E.injective h.choose_spec]
  · intro u
    beta_reduce
    rw [dite_eq_right u.2]

variable {E D} (f : x ⟶ y) (w : StrictBar.Pin x → List E.Extra) (read : D.Extra → List E.Extra)

structure RealizesForest (g : E.context ⟶ D.context) : Prop where
  square : E.LiesOver D f g
  site (j) : forest g (D.baseSlot j) = (siteForest f j).sub (extendedForest w)
  strandForest_eq (v : D.Extra) : forest g v.val = strandForest (read v)

lemma blank_sub {A B : Type} (b : A → Wiring B) :
    (Wiring.strands []).sub b = Wiring.strands [] := by
  refine Wiring.ext (Set.ext fun _ => ?_) (funext fun n => ?_) (Set.ext fun _ => ?_)
  · simp [Wiring.sub, Wiring.strands]
  · cases n <;> rfl
  · simp [Wiring.sub, Wiring.strands]

lemma install (hw : DisjointLists w) (hr : DisjointLists read)
    (apart : ∀ {p v u}, u ∈ w p → u ∉ read v) :
    ∃ g, RealizesForest f w read g := by
  obtain ⟨F, site, strandForest_eq⟩ := D.merge _ (fun j => (siteForest f j).sub (extendedForest w))
    (fun v => strandForest (read v))
  have validF (k) : (F k).Valid (portShape E.context) (portShape D.context k) := by
    rcases D.cases k with ⟨_,rfl⟩|⟨_,rfl⟩
    · rw [site, D.shape_baseSlot]
      exact (siteForest_valid ..).sub (extendedForest_valid hw) (extendedForest_separate hw)
    · rw [strandForest_eq, D.strandSlots]
      exact strandForest_valid (hr.nodup _)
  have cross {s j} {v : D.Extra}
      (m : s ∈ (F (D.baseSlot j)).used) (n : s ∈ (F v.val).used) : False := by
    rw [site] at m
    rw [strandForest_eq] at n
    rcases E.cases s with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact strandForest_baseSlot _ _ n
    · obtain ⟨_, _, m⟩ := m
      obtain ⟨_, _, m⟩ := (extendedForest_extra ..).mp m
      exact apart m ((strandForest_extra ..).mp n)
  have sep : DisjointSupports (fun k => (F k).used) := by
    intro k k' s m n
    beta_reduce at m n
    rcases D.cases k with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rcases D.cases k' with ⟨_,rfl⟩|⟨_,rfl⟩
    · rw [site] at m n
      obtain ⟨_, a, m⟩ := m
      obtain ⟨_, b, n⟩ := n
      obtain rfl := extendedForest_separate hw m n
      rw [siteForest_slotMap] at a b
      rw [Option.some.inj (a.symm.trans b)]
    · exact (cross m n).elim
    · exact (cross n m).elim
    · rw [strandForest_eq] at m n
      rcases E.cases s with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact (strandForest_baseSlot _ _ m).elim
      · rw [strandForest_extra] at m n
        rw [hr.single m n]
  have shrinkF k : (F k).sub (forest E.fill) = forest (f.context ≫ D.fill) k := by
    rw [forest_comp]
    rcases D.cases k with ⟨_,rfl⟩|⟨_,rfl⟩
    · rw [site, D.fill_baseSlot, Wiring.var_sub (forest_valid ..), Wiring.sub_sub]
      erw [funext (shrink_extendedForest w)]
      exact (siteForest_valid ..).sub_vars
    · rw [strandForest_eq, shrink_strandForest, D.fill_extra, blank_sub]
  obtain ⟨g, sq, h⟩ := (E.strandProjection.recover x.site E.fill E.ok _ F validF sep shrinkF).exists
  exact ⟨g, sq, fun j => (h _).trans (site j), fun v => (h _).trans (strandForest_eq v)⟩

namespace RealizesForest

variable {f w read} {g : E.context ⟶ D.context} (h : RealizesForest f w read g)
include h

lemma pin (b : StrictBar.Pin y) :
    expandForest g [D.pin b] = E.orientArm (pullPin f b) (w (pullPin f b)) := by
  rw [expandForest_one]
  change (forest g (D.baseSlot b.slot)).root b.index = _
  rw [h.site]
  change Wiring.expand (extendedForest w) ((siteForest f b.slot).root b.index) = _
  rw [root_back]
  exact (List.append_nil _).trans (extendedForest_root w (pullPin f b))

lemma letter (v : D.Extra) : expandForest g [D.extraAtom v] = (read v).map E.extraAtom := by
  rw [expandForest_one]
  change (forest g v.val).root 0 = _
  rw [h.strandForest_eq, strandForest_root]

lemma preservesPairs :
    E.PreservesPairs D f g (fun p q => E.orientArm p (w p) ++ E.orientArm q (w q)) := by
  have expand (p q : StrictBar.Pin x) :
      Wiring.expand (extendedForest w) [p.atom, q.atom] = E.orientArm p (w p) ++ E.orientArm q (w q) := by
    change (extendedForest w p.slot).root p.index ++ ((extendedForest w q.slot).root q.index ++
        []) = _
    rw [extendedForest_root, extendedForest_root, List.append_nil]
  intro j l
  rw [h.site]
  constructor
  · rintro (⟨_,k,rfl⟩|⟨_,_,k⟩)
    · obtain ⟨p, q, rfl⟩ := exists_pairedPins k
      exact ⟨_, _, k, expand p q⟩
    · cases k
  · rintro ⟨_, _, k, rfl⟩
    exact Or.inl ⟨_, k, expand ..⟩

lemma letter_slotMap (v : D.Extra) (u : E.Extra) :
    slotMap g u.val = some v.val ↔ u ∈ read v := by
  rw [← forest_slotMap, h.strandForest_eq, strandForest_extra]

lemma site_slotMap (j) (u : E.Extra) :
    slotMap g u.val = some (D.baseSlot j) ↔ ∃ p, u ∈ w p ∧ slotMap f p.slot = some j := by
  rw [← forest_slotMap, h.site]
  constructor
  · rintro ⟨_, m, k⟩
    obtain ⟨_, rfl, b⟩ := (extendedForest_extra ..).mp k
    exact ⟨_, b, (siteForest_slotMap ..).mp m⟩
  · exact fun ⟨_, k, e⟩ => ⟨_, (siteForest_slotMap ..).mpr e, (extendedForest_extra ..).mpr
        ⟨_, rfl, k⟩⟩

lemma live_iff (u : E.Extra) :
    u.val ∈ live g ↔ (∃ p, u ∈ w p ∧ p.slot ∈ live f) ∨ (∃ v, u ∈ read v) := by
  constructor
  · rintro ⟨k, m⟩
    rcases D.cases k with ⟨_,rfl⟩|⟨_,rfl⟩
    · obtain ⟨_, k, e⟩ := (h.site_slotMap ..).mp m
      exact Or.inl ⟨_, k, _, e⟩
    · exact Or.inr ⟨_, (h.letter_slotMap ..).mp m⟩
  · rintro (⟨_,k,_,e⟩|⟨_,k⟩)
    · exact ⟨_, (h.site_slotMap ..).mpr ⟨_, k, e⟩⟩
    · exact ⟨_, (h.letter_slotMap ..).mpr k⟩

end RealizesForest
end StrandExtension

end

end OAI.CategoryTheory.StrictBar
