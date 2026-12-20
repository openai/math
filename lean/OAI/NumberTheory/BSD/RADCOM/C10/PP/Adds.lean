module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Joint

/-!
# Adding a pin list to a desk

`Desk.Adds` exhibits a desk as the result of installing a specified
pin list on the same anchors (up to color-preserving reindexing).
This is the general configuration for comparing covariance, projecting
the new pins by a critical exit, and transporting PP expressions.
For an installation pair of contexts, see `PinSplit.Pair.adds`.

This file develops three syntactic facts:
* This is a joint with the added pins, up to anchor reindexing
  (`jointIso`).
* The same with a test atom: it combines with the added pins by
  `Atom.withPins` (`jointIsoWith`).
* Also, for the test atom unchanged, these two joints compare by an
  embedding whose complement is the added pins (even if the test
  and the pins are displayed on different anchors).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I : Type} [Finite I]

namespace Desk

/-- Installation at the level of desks. -/
structure Adds (d d' : Desk) (f : I ↪ d.I) (R : Pins I) (α : R.J ↪ ℕ)
    extends Emb d d' where
  anc_surj : Function.Surjective anc
  new : PinEmb R d'.P
  new_anc : new.anc = f.trans anc
  paint_new (j) : d'.paint (new.pin j) = α j
  split : Split pin new.pin

attribute [simp] Adds.new_anc Adds.paint_new

variable {d d' : Desk} {f : I ↪ d.I} {R : Pins I} {α : R.J ↪ ℕ}

namespace Adds

variable (k : d.Adds d' f R α)

include k in
theorem sep : Sep d.paint α := by
  intro i j
  rw [← k.paint_eq i, ← k.paint_new j]
  exact d'.paint.injective.ne (k.split.disj i j)

include k in
theorem tint_sep : Sep (pinTint d.paint) (pinTint α) :=
  fun _ _ => Sum.inl_injective.ne (k.sep _ _)

def joint : d.Joint f (R.atom (pinTint α)) (d.combine f (R.atom (pinTint α))) :=
  d.joint _ _ k.tint_sep

section

variable {A : Atom d.I} (j : d.Joint f (R.atom (pinTint α)) A)

/-- Joint with added pins = new desk up to color-preserving reindexing. -/
def jointIso : AtomEmb k.anc A d'.atom :=
  j.glue k.toEmb.atom (k.new.atom _ _) k.new_anc.symm k.split.disj

theorem preserving_jointIso : (k.jointIso j).Preserving :=
  j.preserving_glue (l := k.toEmb.atom) (r := k.new.atom _ _) k.new_anc.symm k.split.disj k.toEmb.preserving_atom
    (k.new.preserving_atom fun i => congrArg Sum.inl (k.paint_new i))

theorem full_jointIso : (k.jointIso j).Full :=
  j.full_glue k.new_anc.symm k.split Function.surjective_id

end

section WithPins

variable {B : Atom I} {g : I ↪ d'.I} {A' : Atom d'.I}

include k in
theorem sep_new (h : Sep (pinTint d'.paint) B.tint) : Sep (pinTint α) B.tint := by
  intro i j
  change Sum.inl (α i) ≠ _
  rw [← k.paint_new i]
  exact h _ _

include k in
theorem sep_withPins (h : Sep (pinTint d'.paint) B.tint) :
    Sep (pinTint d.paint) (B.withPins R (pinTint α)).tint := by
  rintro i (j | j) <;> change Sum.inl _ ≠ stitch' (pinTint α) B.tint _
  · rw [stitch'_inl]
    exact k.tint_sep i j
  · rw [stitch'_inr (k.sep_new h), ← k.paint_eq i]
    exact h _ _

variable (j' : d'.Joint g B A')

def pinsJoint (hg : f.trans k.anc = g) :
    AtomEmb g (B.withPins R (pinTint α)) A' :=
  ((k.new.atom (pinTint α) _).trans j'.desk).sumPins j'.atomEmb
    (k.new_anc.trans hg) (fun _ _ => j'.split.disj _ _)

variable (hg : f.trans k.anc = g)

theorem preserving_pinsJoint : (k.pinsJoint j' hg).Preserving := by
  apply AtomEmb.preserving_sumPins
  · exact (k.new.preserving_atom fun i => congrArg Sum.inl (k.paint_new i)).trans j'.desk_colors
  · exact j'.atom_colors

theorem split_pinsJoint :
    Split (k.toEmb.atom.trans j'.desk).spr (k.pinsJoint j' hg).spr := by
  constructor
  · rintro i (r | b)
    · exact j'.desk.spr.injective.ne (k.split.disj i r)
    · exact j'.split.disj _ _
  · intro a
    rcases j'.split.cover a with ⟨i,rfl⟩ | ⟨b,rfl⟩
    · rcases k.split.cover i with ⟨i,rfl⟩ | ⟨r,rfl⟩
      · exact .inl ⟨i,rfl⟩
      · exact .inr ⟨.inl r,rfl⟩
    · exact .inr ⟨.inr b,rfl⟩

variable {A : Atom d.I} (j : d.Joint f (B.withPins R (pinTint α)) A)

/-- Joint with pins + test atom = joint on new desk with test atom,
up to color-preserving reindexing. -/
def jointIsoWith : AtomEmb k.anc A A' :=
  j.glue (k.toEmb.atom.trans j'.desk) (k.pinsJoint j' hg) hg (k.split_pinsJoint j' hg).disj

theorem preserving_jointIsoWith : (k.jointIsoWith j' hg j).Preserving := by
  apply Joint.preserving_glue
  · exact k.toEmb.preserving_atom.trans j'.desk_colors
  · exact k.preserving_pinsJoint j' hg

theorem full_jointIsoWith : (k.jointIsoWith j' hg j).Full :=
  j.full_glue hg (k.split_pinsJoint j' hg) j'.surj

end WithPins

end Adds

section Compare

variable {J : Type} [Finite J] {u : J ↪ d.I} {v : J ↪ d'.I}
    {B : Atom J} {A : Atom d.I} {A' : Atom d'.I}
    (j : d.Joint u B A) (j' : d'.Joint v B A')

namespace Emb

variable (e : Emb d d')

/-- Compare joints with the same test atom at nested desks. -/
def compare (h : u.trans e.anc = v) : AtomEmb e.anc A A' :=
  j.glue (e.atom.trans j'.desk) j'.atomEmb h (fun _ _ => j'.split.disj _ _)

variable (h : u.trans e.anc = v)

theorem preserving_compare : (e.compare j j' h).Preserving := by
  apply Joint.preserving_glue
  · exact e.preserving_atom.trans j'.desk_colors
  · exact j'.atom_colors

@[simp] theorem compare_spr_left (i) :
    (e.compare j j' h).spr (j.desk.spr i) = j'.desk.spr (e.pin i) := by
  rw [compare, Joint.glue_spr_left]; rfl

@[simp] theorem compare_spr_right (i) :
    (e.compare j j' h).spr (j.atomEmb.spr i) = j'.atomEmb.spr i := by
  rw [compare, Joint.glue_spr_right]

@[simp] theorem compare_ind (i) :
    (e.compare j j' h).ind (j.atomEmb.ind i) = j'.atomEmb.ind i := by
  rw [compare, Joint.glue_ind]

theorem surj_compare : Function.Surjective (e.compare j j' h).ind := by
  intro a
  obtain ⟨i, rfl⟩ := j'.surj a
  exact ⟨_, e.compare_ind j j' h i⟩

theorem split_compare {K : Type} {w : K ↪ d'.P.J} (sp : Split e.pin w) :
    Split (e.compare j j' h).spr (w.trans j'.desk.spr) := by
  constructor
  · intro i k
    induction i using j.split.eliminate with
    | left i =>
      rw [compare_spr_left]
      exact j'.desk.spr.injective.ne (sp.disj i k)
    | right =>
      rw [compare_spr_right]
      exact j'.split.symm.disj _ _
  · intro a
    rcases j'.split.cover a with ⟨i, rfl⟩ | ⟨b, rfl⟩
    · rcases sp.cover i with ⟨i, rfl⟩ | ⟨k, rfl⟩
      · exact .inl ⟨_, e.compare_spr_left j j' h i⟩
      · exact .inr ⟨k, rfl⟩
    · exact .inl ⟨_, e.compare_spr_right j j' h b⟩

end Emb
end Compare

end Desk

namespace PinSplit.Pair

variable {P R Q : Pins I} {t : PinSplit P R Q} {α : R.J ↪ ℕ}
    {c : Ctx P} {d : Ctx Q} (j : t.Pair α c d)

theorem incl_anc : c.incl.anc.trans j.anc = d.incl.anc := by
  simpa using congrArg PinEmb.anc j.comm

theorem pin_incl (k) :
    j.pin (c.incl.pin k) = d.incl.pin (t.left.pin k) :=
  congrArg (fun e => e.pin k) j.comm

def adds : c.toDesk.Adds d.toDesk c.incl.anc R α where
  toEmb := j.toEmb
  anc_surj := j.anc_surj
  new := t.right.trans d.incl
  new_anc := by simpa using j.incl_anc.symm
  paint_new := by rw [j.colors]; intro; rfl
  split := j.split

include j in
theorem fresh : c.Fresh α := j.adds.sep

include j in
theorem colors_left : c.colors = t.left.pin.trans d.colors := by
  ext k
  change c.paint _ = d.paint (d.incl.pin (t.left.pin k))
  rw [← j.pin_incl k, j.paint_eq]

include j in
theorem sep : Sep c.colors α := fun _ _ => j.fresh _ _

end PinSplit.Pair

end OAI.NumberTheory.BSD.RADCOM.C10
