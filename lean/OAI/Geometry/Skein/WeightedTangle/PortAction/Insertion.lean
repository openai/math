import OAI.CategoryTheory.DG.IndexedSubstitution
import OAI.Geometry.Skein.WeightedTangle.PortAction.Wiring

/-!
An action diagram interprets insertions into a port and relates the induced operation to filling a
variable.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function OAI.CategoryTheory.DG

variable {I J K : Type}

open PortShape OAI.CategoryTheory.DG.SubstitutionSystem _root_.CategoryTheory
universe v v' u u' a a' b b'

class StrandGrammar (C : Type u) [SubstitutionSystem.{v} C] where
  shape : C → PortShape
  strand : C
  shape_eq_strand_iff {c} : shape c = PortShape.strand ↔ c = strand
  wiring {x : TermContext C} {c} : Term x c → Wiring x.Pos
  valid {x : TermContext C} {c} (t : Term x c) :
    (wiring t).Valid (fun i => shape (x.color i)) (shape c)
  support {x : TermContext C} {c} (t : Term x c) : (wiring t).used = used t
  wiring_var (x : TermContext C) (i) :
    wiring (var x i) = Wiring.var (fun j => shape (x.color j)) i
  wiring_sub {x y : TermContext C} {c} (t : Term x c) (f : ∀ i, Term y (x.color i)) (h) :
    wiring (sub t f h) = (wiring t).sub fun i => wiring (f i)
  pure {x : TermContext C} {c} (hc : shape c = PortShape.strand)
    (F : Wiring x.Pos) (hF : F.Valid (fun i => shape (x.color i)) (shape c)) :
    ∃! t : Term x c, wiring t = F

  rewire {x : TermContext C} {c} (k : x ⟶ x)
    (hk : ∀ i, shape (x.color i) ≠ PortShape.strand → k.term i = var x i)
    (t : Term x c)
    (F : Wiring x.Pos) (hF : F.Valid (fun i => shape (x.color i)) (shape c))
    (h : (F.sub fun i => wiring (k.term i)) = wiring t) :
    ∃! t' : Term x c, wiring t' = F ∧ sub t' k.term k.apart = t

namespace StrandGrammar
section
variable {C : Type u} [SubstitutionSystem.{v} C] [StrandGrammar C]
variable {x y : TermContext C} {c : C}

theorem blank_valid (x : TermContext C) (hc : shape c = PortShape.strand) :
    (Wiring.strands []).Valid (fun i => shape (x.color i)) (shape c) :=
  hc.symm ▸ Wiring.valid_strands [] List.nodup_nil (by simp)

def nullaryTerm (x : TermContext C) (hc : shape c = PortShape.strand) : Term x c :=
  (StrandGrammar.pure hc _ (blank_valid x hc)).exists.choose

theorem wiring_nulla (x : TermContext C) (hc : shape c = PortShape.strand) :
    wiring (nullaryTerm x hc) = Wiring.strands [] :=
  (StrandGrammar.pure hc _ (blank_valid x hc)).exists.choose_spec

theorem used_nulla (x : TermContext C) (hc : shape c = PortShape.strand) :
    used (nullaryTerm x hc) = ∅ := by
  rw [← support, wiring_nulla]
  simp [Wiring.strands]

theorem eq_nulla (hc : shape c = PortShape.strand) (t : Term x c)
    (h : used t = ∅) : t = nullaryTerm x hc := by
  refine (StrandGrammar.pure hc _ (blank_valid x hc)).unique
    (Wiring.ext ?_ (funext fun n => ?_) (valid t |>.pure_joinsInputs hc)) (wiring_nulla x hc)
  · simp [support, h, Wiring.strands]
  · have : (wiring t).root n = [] := by
      by_contra k
      obtain ⟨a, p⟩ := List.exists_mem_of_ne_nil _ k
      have q := ((valid t).validPort ((wiring t).root_line n) p).1
      rw [support, h] at q
      cases q
    simp [this, Wiring.strands]

theorem strand_shape : shape (StrandGrammar.strand : C) = PortShape.strand := shape_eq_strand_iff.mpr rfl

theorem strand_ext (hc : shape c = PortShape.strand) {t t' : Term x c} (h : wiring t = wiring t') :
    t = t' :=
  (StrandGrammar.pure hc _ (valid t')).unique h rfl

theorem recover (k : y ⟶ x) (p : x ⟶ y) (id : k ≫ p = 𝟙 y)
    (hk : ∀ i, shape (x.color i) ≠ PortShape.strand → (p ≫ k).term i = var x i)
    (t : Term y c)
    (F : Wiring x.Pos) (hF : F.Valid (fun i => shape (x.color i)) (shape c))
    (h : (F.sub fun i => wiring (k.term i)) = wiring t) :
    ∃! t' : Term x c, wiring t' = F ∧ sub t' k.term k.apart = t := by
  have undo (s : Term y c) :
      sub (sub s p.term p.apart) k.term k.apart = s := by
    refine (sub_sub _ _ _ _ _ (k ≫ p).apart).trans ?_
    change sub s (k ≫ p).term (k ≫ p).apart = s
    rw [id]
    exact sub_vars _ _
  have key (u : Term x c) :
      sub u (p ≫ k).term (p ≫ k).apart = sub t p.term p.apart ↔
        sub u k.term k.apart = t := by
    rw [show sub u (p ≫ k).term (p ≫ k).apart = _
      from (sub_sub u _ k.apart _ p.apart (p ≫ k).apart).symm]
    exact (show Injective (fun s => sub s p.term p.apart) from
      (show LeftInverse (fun s => sub s k.term k.apart) _ from undo).injective).eq_iff
  have z : (F.sub fun i => wiring ((p ≫ k).term i)) = wiring (sub t p.term p.apart) := by
    rw [wiring_sub, ← h, Wiring.sub_sub]
    exact congrArg F.sub (funext fun i => wiring_sub (k.term i) p.term p.apart)
  simpa only [key] using rewire (p ≫ k) hk _ F hF z

end

variable {A : Type a} [Category.{b} A]
  {B : Type a'} [Category.{b'} B]
  (C : A → Type u) [∀ i, SubstitutionSystem.{v} (C i)] [∀ i, StrandGrammar (C i)]
    [IndexedSubstitution C]
  (D : B → Type u') [∀ i, SubstitutionSystem.{v'} (D i)] [∀ i, StrandGrammar (D i)]
    [IndexedSubstitution D]

class FunctorialWiring : Prop where
  shape_carry {i j : A} (f : i ⟶ j) (c : C i) :
    shape (IndexedSubstitution.carry f c) = shape c
  wiring_carry {i j : A} (f : i ⟶ j) {x : TermContext (C i)} {c} (t : Term x c) :
    wiring ((IndexedSubstitution.rename f).term t) = wiring t

variable {C D} {F : A ⥤ B}

structure PreservesWiring (rev : Bool) (R : IndexedSubstitution.Map C D F) : Prop where
  shape_send {i} (c : C i) :
    shape (R.send i c) = if rev then (shape c).mirror else shape c
  wiring_send {i} {x : TermContext (C i)} {c} (t : Term x c) :
    wiring ((R.map i).term t) = if rev then (wiring t).mirror else wiring t

end StrandGrammar

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function OAI.CategoryTheory.DG

open _root_.CategoryTheory Category
universe v v' u u' w

structure ActionDiagram (J : Type u) [Category.{v} J] [HasProjections J] where
  site : J
  strand : J
  nil : J
  pair : J
  empty_slots : IsEmpty (Slot nil)
  unit : nil ⟶ strand
  toSite : pair ⟶ site
  toStrand : pair ⟶ strand
  drop : site ⟶ nil
  fill : site ⟶ pair
  active : Active fill
  cuts : Cuts toSite toStrand
  base_cuts : Cuts (𝟙 site) drop
  fill_toSite : fill ≫ toSite = 𝟙 site
  fill_toStrand : fill ≫ toStrand = drop ≫ unit

namespace ActionDiagram
variable {J : Type u} [Category.{v} J] [HasProjections J] (S : ActionDiagram J)

theorem active_unit : Active S.unit := fun i => (S.empty_slots.false i).elim

def map {K : Type u'} [Category.{v'} K] [HasProjections K] {F : J ⥤ K}
    (h : PreservesCuts F) : ActionDiagram K where
  site := F.obj S.site
  strand := F.obj S.strand
  nil := F.obj S.nil
  pair := F.obj S.pair
  empty_slots := h.blank _ S.empty_slots
  unit := F.map S.unit
  toSite := F.map S.toSite
  toStrand := F.map S.toStrand
  drop := F.map S.drop
  fill := F.map S.fill
  active := h.active S.active
  cuts := h.cuts S.cuts
  base_cuts := F.map_id S.site ▸ h.cuts S.base_cuts
  fill_toSite := by rw [← F.map_comp,S.fill_toSite,F.map_id]
  fill_toStrand := by rw [← F.map_comp,S.fill_toStrand,F.map_comp]

end ActionDiagram

namespace StrandInsertion
open OAI.CategoryTheory.DG.SubstitutionSystem
variable {C : Type u} [SubstitutionSystem.{v} C]

abbrev single (c : C) : TermContext C := ⟨1, fun _ => c⟩

abbrev nil (c : C) : TermContext C := ⟨0, fun _ => c⟩

abbrev pair (d : Fin 2 → C) : TermContext C := ⟨2, d⟩

/-- Arrow from a term. -/
def asArrow {x : TermContext C} {c : C} (t : Term x c) : x ⟶ single c where
  term _ := t
  apart := fun i j _ _ _ => @Subsingleton.elim (Fin 1) _ i j

variable (d : Fin 2 → C)

abbrev proj (i : Fin 2) : pair d ⟶ single (d i) := asArrow (var (pair d) i)

theorem proj_projects (i : Fin 2) : Projects (proj d i) :=
  TermContext.projects_pick (x := pair d) (fun _ : Fin 1 => i)
    (fun _ _ h => False.elim (ne_of_lt h (Subsingleton.elim _ _)))

theorem live_proj (i : Fin 2) : live (proj d i) = {i} :=
  (TermContext.pick_live (x := pair d) (fun _ : Fin 1 => i)
      (fun _ _ _ => Subsingleton.elim _ _)).trans
    range_const

def drop : single (d 0) ⟶ nil (d 1) :=
  TermContext.select _ _ Fin.elim0 (by intro i; exact i.elim0) (fun i => i.elim0)

variable (u : Term (nil (d 1)) (d 1))

def weak : Term (single (d 0)) (d 1) := sub u (drop d).term (drop d).apart

theorem used_weak : used (weak d u) = ∅ := by
  rw [weak, used_sub]
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ => i.elim0

private theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j => exact Or.inr (congrArg Fin.succ (Subsingleton.elim j 0))

def fill : single (d 0) ⟶ pair d where
  term := Fin.cases (var (single (d 0)) (0 : Fin 1)) <| Fin.cases (weak d u) (fun i => i.elim0)
  apart := by
    intro i j t h k
    have nope : t ∉ used (weak d u) := by rw [used_weak]; simp
    rcases two i with rfl|rfl
    · rcases two j with rfl|rfl
      · rfl
      · exact (nope k).elim
    · exact (nope h).elim

theorem fill_active : Active (fill d u) :=
  (TermContext.active_iff _).mpr fun i => ⟨(0 : Fin 2),
    show i ∈ used (var (single (d 0)) (0 : Fin 1)) from
      (used_var (single (d 0)) (0 : Fin 1)).symm ▸ show i ∈ ({0} : Set (Fin 1)) from
        @Subsingleton.elim (Fin 1) _ _ _⟩

theorem fill_p : fill d u ≫ proj d 0 = 𝟙 _ := by
  apply TermContext.hom_ext
  intro i
  obtain rfl := @Subsingleton.elim (Fin 1) _ i 0
  exact var_sub (x := pair d) (0 : Fin 2) _ (fill d u).apart

theorem fill_q : fill d u ≫ proj d 1 = drop d ≫ asArrow u :=
  TermContext.hom_ext fun _ => var_sub (x := pair d) (1 : Fin 2) _ (fill d u).apart

def actionDiagram : ActionDiagram (TermContext C) where
  site := single (d 0)
  strand := single (d 1)
  nil := nil (d 1)
  pair := pair d
  empty_slots := inferInstanceAs (IsEmpty (Fin 0))
  unit := asArrow u
  toSite := proj d 0
  toStrand := proj d 1
  drop := drop d
  fill := fill d u
  active := fill_active d u
  cuts := ⟨proj_projects d 0, proj_projects d 1, by
    rw [live_proj, live_proj]
    exact Set.ext fun i => (show ∀ j : Fin 2, (j = 1 ↔ j ≠ 0) by decide) i⟩
  base_cuts := ⟨Projects.id_mem _, TermContext.projects_select _
    (by intro i; exact i.elim0) _, by
      ext a
      rw [drop, TermContext.select_live]
      exact iff_of_false (fun ⟨i, _⟩ => i.elim0) (fun k => k ⟨a, slotMap_id a⟩)⟩
  fill_toSite := fill_p d u
  fill_toStrand := fill_q d u

section
variable {D : Type u'} [SubstitutionSystem.{v'} D] {p : C → D} (r : SubstitutionMap p)

theorem raw_asArrow {x : TermContext C} {c} (t : Term x c) :
    r.raw.map (asArrow t) = asArrow (r.term t) := rfl

theorem raw_proj (i) : r.raw.map (proj d i) = proj (p ∘ d) i :=
  TermContext.hom_ext fun _ => r.variable_eq (pair d) i

theorem raw_drop : r.raw.map (drop d) = drop (p ∘ d) :=
  TermContext.hom_ext fun i => Fin.elim0 i

theorem raw_weak : r.term (weak d u) = weak (p ∘ d) (r.term u) := by
  have e := r.raw.map_comp (drop d) (asArrow u)
  rw [raw_drop, raw_asArrow] at e
  exact congrArg (fun g : single (p (d 0)) ⟶ single (p (d 1)) => g.term (0 : Fin 1)) e

theorem raw_fill : r.raw.map (fill d u) = fill (p ∘ d) (r.term u) := by
  refine TermContext.hom_ext fun i => ?_
  rcases two i with rfl|rfl
  · exact r.variable_eq (single (d 0)) (0 : Fin 1)
  · exact raw_weak d u r

end

open PortShape

def inputSupport (s : PortShape) (n : ℕ) : Wiring (Fin 2) where
  used := univ
  root m :=
    if m = n then
      if s.outgoing m then [⟨0, m⟩, ⟨1, 0⟩] else [⟨1, 0⟩, ⟨0, m⟩]
    else if m < s.count then [⟨0, m⟩] else []
  joinsInputs := ∅

theorem mem_inputSupport {s n} (h : n < s.count) (a) (m) :
    a ∈ (inputSupport s n).root m ↔ (m < s.count ∧ a = ⟨0, m⟩) ∨ (m = n ∧ a = ⟨1, 0⟩) := by
  by_cases k : m = n
  · subst m; cases e : s.outgoing n <;> simp [inputSupport, e, h, or_comm]
  · by_cases w : m < s.count <;> simp [inputSupport, k, w]

theorem valid_inputSupport {x : Fin 2 → PortShape} {n} (h₀ : x 0 ≠ PortShape.strand) (h₁ : x 1 = PortShape.strand)
    (hn : n < (x 0).count) : (inputSupport (x 0) n).Valid x (x 0) where
  pure h := (h₀ h).elim
  past {m} h := by
    have k : m ≠ n := by rintro rfl; exact h hn
    simp [inputSupport, k, h]
  validPort := by
    rintro (_|m) _ e a p
    · cases e
    cases e
    rcases (mem_inputSupport hn _ _).mp p with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨trivial, by assumption⟩
    · exact ⟨trivial, by simp [h₁, PortShape.strand]⟩
  locate := by
    rintro ⟨i, m⟩ ⟨_, k⟩
    rcases two i with rfl|rfl
    · exact ⟨_, _, Wiring.root_line _ m, (mem_inputSupport hn ..).mpr (Or.inl ⟨k, rfl⟩)⟩
    · obtain rfl : m = 0 := by simpa [h₁,PortShape.strand] using k
      exact ⟨_, _, Wiring.root_line _ n, (mem_inputSupport hn ..).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  nodup := by
    rintro (_|m) _ e
    · cases e
    cases e; simp only [inputSupport]; split_ifs <;> simp
  «only» := by
    rintro (_|m) _ e
    · cases e
    cases e
    rintro (_|m') _ e' a p q
    · cases e'
    cases e'
    have pick (m) (p : a ∈ (inputSupport (x 0) n).root m) :
        (if a.slot = 0 then a.num else n) = m := by
      rcases (mem_inputSupport hn ..).mp p with ⟨_,rfl⟩|⟨rfl,rfl⟩ <;> simp
    cases (pick m p).symm.trans (pick m' q)
    exact ⟨rfl, rfl⟩
  order := by
    rintro (_|m) _ e
    · cases e
    cases e
    simp only [inputSupport]
    split
    · cases w : (x 0).outgoing m <;> simp [Wiring.Before, InputPort.Pin, Pin, w, h₁]
    · split <;> simp
  bit := by
    rintro (_|m) _ e r
    · cases e
    cases e
    constructor
    · intro p
      exact ⟨_, (mem_inputSupport hn ..).mpr (Or.inl ⟨p.2.1, rfl⟩), p⟩
    · rintro ⟨a, h, p⟩
      rcases (mem_inputSupport hn ..).mp h with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact p
      · exact (p.1 h₁).elim

private theorem inputSupport_sub {s : PortShape} {n} (hn : n < s.count)
    (f : Fin 2 → Wiring (Fin 1))
    (f₀ : f 0 = Wiring.var (fun _ => s) 0) (f₁ : f 1 = Wiring.strands []) :
    (inputSupport s n).sub f = Wiring.var (fun _ => s) 0 := by
  refine Wiring.ext (Set.ext fun i => ?_) (funext fun m => ?_)
    (Set.ext fun l => iff_of_false ?_ (by intro h; cases h))
  · obtain rfl := Subsingleton.elim i 0
    exact iff_of_true ⟨0, trivial, f₀.symm ▸ (show _ ∈
          (Wiring.var (fun _ => s) (0 : Fin 1)).used from rfl)⟩ rfl
  · change Wiring.expand _ _ = _
    by_cases k : m = n
    · subst m
      cases e : s.outgoing n <;>
        simp [Wiring.expand, inputSupport, e, Wiring.substitutedPort, f₀, f₁, Wiring.var,
            Wiring.strands, hn]
    · by_cases w : m < s.count <;>
        simp [Wiring.expand, inputSupport, k, w, Wiring.substitutedPort, f₀, Wiring.var]
  · rintro (⟨_,h,_⟩|⟨i,_,h⟩)
    · cases h
    · rcases two i with rfl|rfl
      · rw [f₀] at h; cases h
      · rw [f₁] at h; cases h

open StrandGrammar
variable [StrandGrammar C]

variable (hs : shape (d 0) ≠ PortShape.strand) (ha : shape (d 1) = PortShape.strand)
  (n : ℕ) (hn : n < (shape (d 0)).count)

abbrev zeroTerm := nullaryTerm (nil (d 1)) ha

include hs hn in
theorem letters :
    ∃! t : Term (pair d) (d 0), wiring t = inputSupport (shape (d 0)) n ∧
      sub t _ (fill d (zeroTerm d ha)).apart = var (single (d 0)) (0 : Fin 1) := by
  refine recover (fill d (zeroTerm d ha)) (proj d 0) (fill_p _ _) ?_ _ _
    (valid_inputSupport (x := shape ∘ d) hs ha hn) ?_
  · intro i hi
    rcases two i with rfl|rfl
    · exact var_sub (x := single (d 0)) (0 : Fin 1) _ (proj d 0).apart
    · exact (hi ha).elim
  · rw [wiring_var]
    refine inputSupport_sub hn _ (wiring_var (single (d 0)) (0 : Fin 1)) ?_
    change wiring (weak d (zeroTerm d ha)) = _
    rw [eq_nulla ha _ (used_weak _ _), wiring_nulla]

def portInsertion : Term (pair d) (d 0) := (letters d hs ha n hn).exists.choose

theorem wiring_portInsertion : wiring (portInsertion d hs ha n hn) = inputSupport (shape (d 0)) n :=
  (letters d hs ha n hn).exists.choose_spec.1

theorem used_portInsertion : used (portInsertion d hs ha n hn) = univ := by
  rw [← StrandGrammar.support, wiring_portInsertion];rfl

/-- The section reading. -/
abbrev read : pair d ⟶ single (d 0) := asArrow (portInsertion d hs ha n hn)

theorem active_read : Active (read d hs ha n hn) :=
  (TermContext.active_iff _).mpr fun _ => ⟨(0 : Fin 1),
    show _ ∈ used (portInsertion d hs ha n hn) by rw [used_portInsertion]; trivial⟩

theorem fill_read :
    fill d (zeroTerm d ha) ≫ read d hs ha n hn = 𝟙 _ := by
  refine TermContext.hom_ext fun i => ?_
  obtain rfl := @Subsingleton.elim (Fin 1) _ i 0
  exact (letters d hs ha n hn).exists.choose_spec.2

end StrandInsertion

namespace StrandInsertion
open OAI.CategoryTheory.DG.SubstitutionSystem StrandGrammar PortShape
universe w'

variable {I : Type w} [Category.{w'} I]
  {C : I → Type u} [∀ i, SubstitutionSystem.{v} (C i)] [IndexedSubstitution C]
  {i : I} (d : Fin 2 → C i)

abbrev totalActionDiagram (u : Term (nil (d 1)) (d 1)) : ActionDiagram (TotalContext C) :=
  (actionDiagram d u).map (Grothendieck.strictOnSlots_fiberInclusion
      (IndexedSubstitution.indexedCat C) i).preservesSlots.toPreservesCuts

variable [∀ i, StrandGrammar (C i)]
  (hs : shape (d 0) ≠ PortShape.strand) (ha : shape (d 1) = PortShape.strand)
  (n : ℕ) (hn : n < (shape (d 0)).count)

abbrev unitAction : ActionDiagram (TotalContext C) := totalActionDiagram d (zeroTerm d ha)

abbrev inducedOp : (unitAction d ha).pair ⟶ (unitAction d ha).site :=
  (Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat C) i).map (read d hs ha n hn)

theorem active_inducedOp : Active (inducedOp d hs ha n hn) :=
  (Grothendieck.strictOnSlots_fiberInclusion (IndexedSubstitution.indexedCat C)
      i).preservesSlots.active (active_read d hs ha n hn)

theorem fill_inducedOp : (unitAction d ha).fill ≫ inducedOp d hs ha n hn = 𝟙 _ := by
  let F := Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat C) i
  change F.map (fill d (zeroTerm d ha)) ≫ F.map (read d hs ha n hn) = 𝟙 (F.obj _)
  rw [← F.map_comp, fill_read, F.map_id]

end StrandInsertion

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
