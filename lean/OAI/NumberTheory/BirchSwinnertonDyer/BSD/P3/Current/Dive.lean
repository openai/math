module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Time
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES

/-!
# Division through a buffer

A slot calculation used to prove actual incidence/approximant
factorizations, not just rank inequalities or annihilation implications.
Given a stripe for sum width q+p, with p sequence regular,
we can prove Sat divisibility on the q slot using
a buffered divisibility certificate on the sum slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat QSlot
open scoped SharedCat.Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
variable {F : T ⥤ C} {p q : Cut T} {qs us : List (Cut T)} {i j k : T}

/-- Factoring through another arrow, landing in its graded image. -/
def Enters (b : Sat F F j) (a : Sat F F i) : Prop :=
  ∃ f : Sat F F (j-i), (f.comp a).relax (sub_add_cancel ..).le = b

attribute [local irreducible] QSlot

abbrev Ray (F : T ⥤ C) (qs : List (Cut T)) := Sat (QSlot F qs) (QSlot F qs)

lemma Enters.descend {a : Ray F qs i} {b : Ray F qs j} (h : Enters b a)
    (r : Restr F qs us) : Enters (b.descend r r) (a.descend r r) := by
  obtain ⟨f, rfl⟩ := h
  refine ⟨f.descend r r, ?_⟩
  rw [Sat.descend_relax, Sat.descend_comp _ _ r r r]

namespace Dive

local notation "Big" => ((q+p)::us)
local notation "Tap" => (q::us)
local notation "Ear" => (p::us)

lemma rear : Move F Tap Big p := by
  refine ⟨p.2, fun u hu => ?_⟩
  rcases List.mem_cons.mp hu with rfl | h
  · exact killed F List.mem_cons_self
  · exact (killed F (List.mem_cons_of_mem _ h)).mono le_self_add

lemma tap : Restr F Big Tap := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | h
  · exact (killed F List.mem_cons_self).mono le_self_add
  · exact killed F (List.mem_cons_of_mem _ h)

lemma ear : Restr F Big Ear := by
  rw [add_comm q p]
  exact tap

variable (reg : Regular F (p::us))
include reg

private lemma ses (t : T) :
    IsSES ((rear (q := q)).sat.app t (t+p) le_rfl) ((res F Big Ear ear).app (t+p)) := by
  have h : Stripe t (t+p) Tap Big Ear := .tail rfl rfl
  have e := h.ses reg
  rw [Step.hom_eq_res, Step.hom, Move.sat_app _ rear _ _ _ le_rfl] at e
  exact e

/-- Lift off the buffer after descent to the buffer slot vanishes. -/
private lemma lift (w : Ray F Big k) (van : w.descend ear ear = 0) (eq : i + p = k) :
    ∃ g : Sat (QSlot F Big) (QSlot F Tap) i,
      ∀ x y h, g.app x y h ≫ rear.sat.app y (y+p) le_rfl =
        w.app x (y+p) (by rw [←eq, ←add_assoc]; exact add_le_add_left h _) := by
  rw [Sat.descend_eq_zero_iff] at van
  let g x y (h : x + i ≤ y) :=
    (ses reg y).lift _ (van x (y+p) (by rw [←eq, ←add_assoc]; exact add_le_add_left h _))
  have fac x y h : g x y h ≫ rear.sat.app y (y+p) le_rfl =
      w.app x (y+p) (by rw [←eq, ←add_assoc]; exact add_le_add_left h _) := IsSES.lift_f ..
  refine ⟨⟨g, ?_, ?_⟩, fac⟩
  · intro x y z h le
    have := (ses (q := q) reg z).mono
    rw [← cancel_mono ((rear (F := F) (p := p) (q := q) (us := us)).sat.app z _ le_rfl),
      Category.assoc, fac _ _ le, fac _ _ ((add_le_add_left h.le i).trans le), w.pre]
  · intro x y z le h
    have := (ses (q := q) reg z).mono
    rw [← cancel_mono ((rear (F := F) (p := p) (q := q) (us := us)).sat.app z _ le_rfl),
      Category.assoc, fac _ _ (le.trans h.le), Sat.pre, ← Sat.post _ le_rfl (homOfLE (add_le_add_left h.le p.val)),
      ←Category.assoc, fac _ _ le, Sat.post]

/-- Dive: pay p up front and cancel in a buffer. -/
lemma enter (b : Ray F Big j) (a : Ray F Big i) (w : Ray F Big k)
    (deg : k + i = j + p)
    (van : w.descend ear ear = 0)
    (eq : w.comp a = b.relax ((le_add_of_nonneg_right p.2).trans deg.ge)) :
    Enters (b.descend tap tap) (a.descend tap tap) := by
  have h₀ : j-i + p = k := add_right_cancel (b := i) (by rw [deg]; abel)
  obtain ⟨g, hg⟩ := lift reg w van h₀
  refine ⟨(res_isQuotient tap).descSat g (fun _ _ _ _ h => (killed F h).comp_zero ..), ?_⟩
  apply Sat.ext'
  intro t
  let s := t + (j-i)
  have h₁ : s + i = t+j := by unfold s; rw [add_assoc, sub_add_cancel]
  rw [← cancel_epi ((res F Big Tap tap).app t), Sat.relax_app, Sat.comp_app _ _ le_rfl h₁.le,
    IsQuotient.fac_descSat_assoc, Sat.res_descend]
  have r := Restr.refl F Big
  have h₂ : s+p+i ≤ t+j+p := (add_right_comm ..).le.trans (add_le_add_left h₁.le _)
  have := (ses (q := q) reg (t+j)).mono
  rw [← cancel_mono ((rear (F := F) (p := p) (q := q) (us := us)).sat.app _ _ le_rfl),
    Category.assoc, ← rear.sat_descend rear a tap tap r r _ _ _ _ le_rfl h₂ h₁.le le_rfl,
    Sat.descend_self, ←Category.assoc, hg t s le_rfl, Category.assoc, rear.res_sat tap r]
  rw [res_self, NatTrans.id_app, Category.id_comp, Sat.post,
    ←Sat.comp_app (h := by rw [deg, add_assoc]), eq]
  rfl

omit reg in
lemma ear_killed {s} (h : Killed (QSlot F Ear) s) : Killed (QSlot F Big) (s + q) := by
  rw [add_comm q p]
  exact rear.killed h

end Dive

variable {ps : List (Cut T)}

/-- Tower operator, optionally increased to a given fee. -/
abbrev beam (l : Live F ps qs) (d : Cut T) (a : TowerEnd F ps) : Ray F qs d :=
  (Sat.ofNat (TowerEnd.slot _ l a).coeHom).relax d.2

lemma beam_app (l : Live F ps qs) (d : Cut T) (a : TowerEnd F ps) (x y h) :
    (beam l d a).app x y h =
      (TowerEnd.slot _ l a).coeHom.app x ≫
        (QSlot F qs).map (homOfLE ((le_add_of_nonneg_right d.2).trans h)) := rfl

lemma beam_post (l : Live F ps qs) (d : Cut T) (a : TowerEnd F ps) (x y h) :
    (beam l d a).app x y h =
      (QSlot F qs).map (homOfLE ((le_add_of_nonneg_right d.2).trans h)) ≫
        (TowerEnd.slot _ l a).coeHom.app y := by rw [beam_app, NatTrans.naturality]

lemma beam_descend (l : Live F ps qs) (d) (a : TowerEnd F ps) (r : Restr F qs us) :
    (beam l d a).descend r r = beam (l.res r) d a := by
  unfold beam
  rw [Sat.descend_relax, ←Sat.ofNat_nat (Sat.descend _ _ _), Sat.nat_descend,
    Sat.nat_ofNat, ←TowerEnd.descend_slot a l r]
  rfl

lemma beam_enters_descend (l : Live F ps qs) {a b : TowerEnd F ps} {d e}
    (h : Enters (beam l d b) (beam l e a)) (r : Restr F qs us) :
    Enters (beam (l.res r) d b) (beam (l.res r) e a) := by
  rw [← beam_descend l _ _ r, ← beam_descend l _ _ r]
  exact h.descend r

namespace Dive

local notation "Big" => ((q+p)::us)
local notation "Tap" => (q::us)
local notation "Ear" => (p::us)

lemma upper (reg : Regular F Ear) (l : Live F ps Big) (b)
    (van : TowerEnd.slot _ (l.res ear) b = 0) :
    Enters (beam (l.res tap) 0 b) (beam (l.res tap) p 1) := by
  rw [← beam_descend l _ _ tap, ← beam_descend l _ _ tap]
  apply enter reg _ _ (beam l 0 b) rfl
  · rw [beam_descend, beam, van, End.coeHom_zero]
    ext
    simp
  · apply Sat.ext
    intro x y h
    rw [Sat.comp_app', beam_app _ _ 1, _root_.map_one, End.coeHom_one, NatTrans.id_app,
      Category.id_comp, Sat.post]
    rfl

lemma lower (reg : Regular F Ear) (l : Live F ps Big) (d : Cut T)
    (a b w : TowerEnd F ps) (y : End (QSlot F Big)) (read : Reads y p)
    (van : beam (l.res ear) d w = 0)
    (eq : TowerEnd.slot _ l a * TowerEnd.slot _ l w = TowerEnd.slot _ l b * y) :
    Enters (beam (l.res tap) d b) (beam (l.res tap) 0 a) := by
  obtain ⟨g, (hg : Sat.IsInvertible _), hy⟩ := read
  rw [← beam_descend l _ _ tap, ← beam_descend l _ _ tap]
  refine enter reg _ _ (hg.inverse.comp (beam l d w)) ?_ ?_ ?_
  · change - -p.val + d.val + 0 = _
    abel
  · rw [Sat.descend_comp _ _ ear ear ear, beam_descend, van, Sat.comp_zero]
  · apply Sat.ext
    intro t u h
    let s := t + - -p.val
    have hs : s + d ≤ u := by
      unfold s; simpa [← add_assoc] using h
    rw [Sat.comp_app _ _ (by rw [←add_assoc]; exact hs) (add_zero u).le,
      Sat.comp_app _ _ le_rfl hs, Category.assoc,
      beam_post _ _ w, Category.assoc, beam_app _ _ a]
    rw [show homOfLE (le_refl u) = 𝟙 u from rfl, CategoryTheory.Functor.map_id, Category.comp_id,
      ← NatTrans.comp_app, ← End.coeHom_mul, eq, End.coeHom_mul, NatTrans.comp_app, ←hy,
      Sat.nat_app, Sat.relax_app, g.pre_assoc, hg.inverse_app_assoc,
      Sat.relax_app, beam_post]

end Dive
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
