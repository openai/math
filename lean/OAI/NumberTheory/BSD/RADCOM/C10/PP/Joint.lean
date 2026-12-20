module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Split
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Term

/-!
# Combinatorics of joint atoms

A `Desk.Joint` puts a desk and an atom on one common anchor system.
The two parts embed with colors preserved; spread slots are partitioned;
all individuals come from the right part. This is a pushout-style
operation on syntax, unique up to reindexing.

A joint atom exists iff the two parts' spread colors are separate.
In particular, for a clean atom this always holds. Use `d.combine`
for a concrete joint atom, `d.joint` for the witness.
For the universal property see `Desk.Joint.glue`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I I' I₁ I₂ : Type}

namespace PinEmb

variable [Finite I] {P : Pins I} {P' : Pins I'}

/-- Verify column compatibility on one part of a pin list. -/
theorem compat_part {R : Pins I₁} [Finite I₁]
    (r : PinEmb R P) (r' : PinEmb R P')
    {g : I ↪ I'} {k : P.J ↪ P'.J}
    (ha : r.anc.trans g = r'.anc) (hp : r.pin.trans k = r'.pin) (i j) :
    (P'.mat * (QMat.select k).adj) i (r.pin j) =
      ((QMat.select g).adj * P.mat) i (r.pin j) := by
  rw [← QMat.mul_adj_select_apply, ← QMat.mul_adj_select_apply,
    QMat.mul_assoc, QMat.mul_assoc, r.compat, ← QMat.mul_assoc _ _ R.mat,
    ← QMat.adj_mul, ← QMat.adj_mul, QMat.select_mul, QMat.select_mul]
  change (P'.mat * (QMat.select (r.pin.trans k)).adj) i j =
    ((QMat.select (r.anc.trans g)).adj * R.mat) i j
  rw [ha, hp, r'.compat]

variable [Finite I₁] [Finite I₂] {L : Pins I₁} {R : Pins I₂}

/-- Combine two pin embeddings following a partition of pins (not
necessarily of anchors). -/
def glue (l : PinEmb L P) (r : PinEmb R P) (h : Split l.pin r.pin)
    (l' : PinEmb L P') (r' : PinEmb R P') (hs : Sep l'.pin r'.pin)
    (g : I ↪ I') (hl : l.anc.trans g = l'.anc) (hr : r.anc.trans g = r'.anc) :
    PinEmb P P' where
  anc := g
  pin := h.glue _ _ hs
  compat := QMat.ext fun i j => by
    induction j using h.eliminate with
    | left =>
      exact compat_part l l' hl (by ext j; exact h.glue_left _ _ hs j) _ _
    | right =>
      exact compat_part r r' hr (by ext j; exact h.glue_right _ _ hs j) _ _

variable (l : PinEmb L P) (r : PinEmb R P) (h : Split l.pin r.pin)
    (l' : PinEmb L P') (r' : PinEmb R P') (hs : Sep l'.pin r'.pin)
    (g : I ↪ I') (hl : l.anc.trans g = l'.anc) (hr : r.anc.trans g = r'.anc)

theorem trans_glue_left : l.trans (glue l r h l' r' hs g hl hr) = l' :=
  PinEmb.ext hl (by ext j; exact h.glue_left _ _ hs j)

theorem trans_glue_right : r.trans (glue l r h l' r' hs g hl hr) = r' :=
  PinEmb.ext hr (by ext j; exact h.glue_right _ _ hs j)

end PinEmb

theorem Atom.Clean.sep {B : Atom I} (h : B.Clean) (d : Desk) :
    Sep (pinTint d.paint) B.tint := fun _ _ => Ne.symm (h _ _)

namespace Desk

variable [Finite I]

/-- Concrete joint atom (when tints are separate). -/
@[instance_reducible]
def combine (d : Desk) (f : I ↪ d.I) (B : Atom I) : Atom d.I :=
  (B.map f).withPins d.P (pinTint d.paint)

def joint (d : Desk) (f : I ↪ d.I) (B : Atom I)
    (h : Sep (pinTint d.paint) B.tint) : d.Joint f B (d.combine f B) where
  desk := (B.map f).inclPins _ _
  atomEmb := (B.mapEmb f).trans ((B.map f).toWithPins _ _)
  desk_colors := Atom.preserving_inclPins ..
  atom_colors := (B.preserving_mapEmb f).trans (Atom.preserving_toWithPins h)
  split := Split.inl_inr _ _
  surj := Function.surjective_id

namespace Joint

variable {d : Desk} {f : I ↪ d.I} {B : Atom I} {A : Atom d.I}
  (j : d.Joint f B A)

include j in
theorem sep : Sep (pinTint d.paint) B.tint := by
  intro l r
  change d.atom.tint l ≠ B.tint r
  rw [← j.desk_colors.tint, ← j.atom_colors.tint]
  exact A.tint.injective.ne (j.split.disj l r)

/-- Reindexing of individuals. -/
def indEquiv : B.K ≃ A.K :=
  Equiv.ofBijective j.atomEmb.ind ⟨j.atomEmb.ind.injective, j.surj⟩

@[simp] theorem indEquiv_apply (k) : j.indEquiv k = j.atomEmb.ind k := rfl

@[simp] theorem indEquiv_symm_ind (k) :
    j.indEquiv.symm (j.atomEmb.ind k) = k := j.indEquiv.symm_apply_apply k

section

variable {C : Atom I'} {g : d.I ↪ I'} {u : I ↪ I'}
    (l : AtomEmb g d.atom C) (r : AtomEmb u B C)
    (h : f.trans g = u) (hs : Sep l.spr r.spr)

/-- Glue embeddings out of both parts to a common embedding. -/
def glue (l : AtomEmb g d.atom C) (r : AtomEmb u B C)
    (h : f.trans g = u) (hs : Sep l.spr r.spr) :
    AtomEmb g A C where
  spr := j.split.glue _ _ hs
  ind := j.indEquiv.symm.toEmbedding.trans r.ind
  cols := (PinEmb.glue j.desk.pins j.atomEmb.pins j.split
    l.pins r.pins hs g rfl h).compat
  verts k := by
    obtain ⟨k, rfl⟩ := j.surj k
    change C.ind (r.ind (j.indEquiv.symm _)) = _
    rw [indEquiv_symm_ind, r.verts, j.atomEmb.verts, ← Ind.map_trans, h]
  edges k k' := by
    obtain ⟨k, rfl⟩ := j.surj k
    obtain ⟨k', rfl⟩ := j.surj k'
    change C.bg (r.ind (j.indEquiv.symm _)) (r.ind (j.indEquiv.symm _)) = _
    rw [indEquiv_symm_ind, indEquiv_symm_ind, r.edges, j.atomEmb.edges]

@[simp] theorem glue_spr_left (k) :
    (j.glue l r h hs).spr (j.desk.spr k) = l.spr k :=
  j.split.glue_left _ _ hs k

@[simp] theorem glue_spr_right (k) :
    (j.glue l r h hs).spr (j.atomEmb.spr k) = r.spr k :=
  j.split.glue_right _ _ hs k

@[simp] theorem glue_ind (k) :
    (j.glue l r h hs).ind (j.atomEmb.ind k) = r.ind k :=
  congrArg r.ind (j.indEquiv_symm_ind k)

variable {l r}

theorem preserving_glue (hl : l.Preserving) (hr : r.Preserving) :
    (j.glue l r h hs).Preserving where
  tint k := by
    induction k using j.split.eliminate with
    | left => rw [glue_spr_left, hl.tint, j.desk_colors.tint]
    | right => rw [glue_spr_right, hr.tint, j.atom_colors.tint]
  ink k := by
    obtain ⟨k, rfl⟩ := j.surj k
    rw [glue_ind, hr.ink, j.atom_colors.ink]

theorem full_glue (hs : Split l.spr r.spr) (hi : Function.Surjective r.ind) :
    (j.glue l r h hs.disj).Full where
  spr k := by
    induction k using hs.eliminate with
    | left k => exact ⟨_, j.glue_spr_left _ _ h hs.disj k⟩
    | right k => exact ⟨_, j.glue_spr_right _ _ h hs.disj k⟩
  ind k := by
    obtain ⟨k, rfl⟩ := hi k
    exact ⟨_, j.glue_ind _ _ h hs.disj k⟩

end

variable {A' : Atom d.I} (j' : d.Joint f B A')

/-- Any two joints differ only by (color-preserving) reindexing. -/
def iso : AtomEmb (.refl _) A A' :=
  j.glue j'.desk j'.atomEmb rfl j'.split.disj

theorem preserving_iso : (j.iso j').Preserving :=
  j.preserving_glue rfl j'.split.disj j'.desk_colors j'.atom_colors

theorem full_iso : (j.iso j').Full :=
  j.full_glue rfl j'.split j'.surj

@[simp] theorem iso_spr_left (k) :
    (j.iso j').spr (j.desk.spr k) = j'.desk.spr k :=
  j.glue_spr_left _ _ rfl j'.split.disj k

@[simp] theorem iso_spr_right (k) :
    (j.iso j').spr (j.atomEmb.spr k) = j'.atomEmb.spr k :=
  j.glue_spr_right _ _ rfl j'.split.disj k

@[simp] theorem iso_ind (k) :
    (j.iso j').ind (j.atomEmb.ind k) = j'.atomEmb.ind k :=
  j.glue_ind _ _ rfl j'.split.disj k

end Joint
end Desk

namespace PinEmb

variable [Finite I] {P : Pins I} {Q : Pins I'} (e : PinEmb P Q)

/-- A pin embedding yields an embedding of pin-only atoms. -/
def atom (t : P.J ↪ Shade) (u : Q.J ↪ Shade) :
    AtomEmb e.anc (P.atom t) (Q.atom u) where
  spr := e.pin
  ind := .refl _
  cols := e.compat
  verts k := Empty.elim k
  edges k := Empty.elim k

@[simp] theorem atom_spr (t : P.J ↪ Shade) (u : Q.J ↪ Shade) :
    (e.atom t u).spr = e.pin := rfl

theorem preserving_atom {t : P.J ↪ Shade} {u : Q.J ↪ Shade}
    (h : ∀ j, u (e.pin j) = t j) : (e.atom t u).Preserving :=
  ⟨h, fun k => Empty.elim k⟩

theorem full_atom (t : P.J ↪ Shade) (u : Q.J ↪ Shade)
    (h : Function.Surjective e.pin) : (e.atom t u).Full :=
  ⟨h, Function.surjective_id⟩

end PinEmb

namespace AtomEmb

variable [Finite I] {P : Pins I} {A : Atom I} {B : Atom I'}
    {t : P.J ↪ Shade} {f g : I ↪ I'}
    (l : AtomEmb f (P.atom t) B) (r : AtomEmb g A B)

/-- Combine pins and an atom on common anchors. -/
def sumPins (ha : f = g) (hs : Sep l.spr r.spr) :
    AtomEmb g (A.withPins P t) B where
  spr := stitch _ _ hs
  ind := r.ind
  cols := ha ▸ (l.pins.sum r.pins ha hs).compat
  verts := r.verts
  edges := r.edges

variable (ha : f = g) (hs : Sep l.spr r.spr)

@[simp] theorem sumPins_spr_inl (k) :
    (l.sumPins r ha hs).spr (.inl k) = l.spr k := rfl

@[simp] theorem sumPins_spr_inr (k) :
    (l.sumPins r ha hs).spr (.inr k) = r.spr k := rfl

@[simp] theorem sumPins_ind :
    (l.sumPins r ha hs).ind = r.ind := rfl

variable {l r}

theorem preserving_sumPins (hl : l.Preserving) (hr : r.Preserving) :
    (l.sumPins r ha hs).Preserving := by
  have h : Sep t A.tint := by
    intro j k
    change (P.atom t).tint j ≠ A.tint k
    rw [← hl.tint, ← hr.tint]
    exact B.tint.injective.ne (hs j k)
  constructor
  · rintro (j | k)
    · exact (hl.tint j).trans (stitch'_inl _ _ _).symm
    · exact (hr.tint k).trans (stitch'_inr h _).symm
  · exact hr.ink

end AtomEmb

namespace Desk

def Emb.atom {d d' : Desk} (e : d.Emb d') : AtomEmb e.anc d.atom d'.atom :=
  e.toPinEmb.atom _ _

def Iso.atom {d d' : Desk} (e : d.Iso d') : AtomEmb e.anc d.atom d'.atom :=
  e.toPinEmb.atom _ _

theorem Emb.preserving_atom {d d' : Desk} (e : d.Emb d') : e.atom.Preserving :=
  e.toPinEmb.preserving_atom fun j => congrArg Sum.inl (e.paint_eq j)

theorem Iso.full_atom {d d' : Desk} (e : d.Iso d') : e.atom.Full :=
  e.toPinEmb.full_atom _ _ e.pin_surj

end Desk

end OAI.NumberTheory.BSD.RADCOM.C10
