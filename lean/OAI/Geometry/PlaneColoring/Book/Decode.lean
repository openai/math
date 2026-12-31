module

public import OAI.Geometry.PlaneColoring.Pipes.Turn
public import OAI.Geometry.PlaneColoring.Book.Core
public import OAI.Geometry.PlaneColoring.PaletteMask

/-!
# Interpretation of Book indices

`Sound` specifies correctness of the finite lookup tables; this is a
hypothesis here, verified separately.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book
open Pipes

def GI.frame (g : GI) : Frame where
  perm := Classical.epsilon fun f => ∀ m, paletteOf (g.color m) = (paletteOf m).image f
  rev := g.rev

@[simp]
lemma GI.rev_frame (g : GI) : g.frame.rev = g.rev := rfl

/-- Standard signature. -/
def Ty.sig (t : Ty) : Sig where
  pal := paletteOf t.pal
  next i j := t.next (BitVec.ofNat 3 i.val) (BitVec.ofNat 3 j.val)
  mark := paletteOf t.mark

def Q.here (p : Q) : Half where
  sig := p.ty.sig
  letter b := paletteOf (p.letter b)
  recv a := p.recv.getLsbD a.mask.toNat
  hot b := p.heat b

def Q.decode (p : Q) : Pipe where
  here := p.here
  near := paletteOf p.near
  there := if p.on then some (p.back.here.turn p.g.frame) else none

lemma Q.decode_on (p : Q) : p.decode.On ↔ p.on := by
  simp [Pipe.On, Q.decode]

class Sound : Prop where
  frame_inj {g h : GI} : g.valid → h.valid → g.frame = h.frame → g = h
  frame_surj (f : Frame) : ∃ g : GI, g.valid ∧ g.frame = f
  frame_color (g : GI) (m : Mask) :
    paletteOf (g.color m) = g.frame.pal (paletteOf m)
  valid_comp (g h : GI) : (g.comp h).valid
  frame_comp (g h : GI) : (g.comp h).frame = g.frame * h.frame
  valid_inv (g : GI) : g.inv.valid
  frame_inv (g : GI) : g.inv.frame = g.frame⁻¹
  frame_zero : (0 : GI).frame = 1
  stab_iff {g : GI} {t : Ty} :
    g.stab t ↔ g.valid ∧ t.sig.turn g.frame = t.sig
  sig_turn_inj {f : Frame} {t t' : Ty} :
    t.sig.turn f = t'.sig → t = t'
  decode_inj {p q : Q} : p.valid → q.valid → p.decode = q.decode → p = q
  valid_q {g : GI} {p : Q} : p.valid → g.stab p.ty → (g.q p).valid
  decode_q {g : GI} {p : Q} :
    p.valid → g.stab p.ty → (g.q p).decode = p.decode.turn g.frame
  valid_on {p : Q} : p.on → p.valid
  valid_g (p : Q) : p.g.valid
  rev_g (p : Q) : p.g.rev = false
  on_back {p : Q} : p.on → p.back.on
  decode_back {p : Q} :
    p.on → p.back.decode = p.decode.spin.turn p.g.frame⁻¹
  pal_eq {p : Q} : p.on → p.pal = p.g.color p.back.ty.pal
  spent_iff {p : Q} (hp : p.valid) (a : Palette) :
    p.spent.getLsbD a.mask.toNat ↔ p.on ∧ (p.back.here.turn p.g.frame).recv a
  valid_sp (p : Q) : p.sp.valid
  sp_q {g : GI} {p : Q} : p.on → g.stab p.ty → (g.q p).sp = p.sp
  sp_back {p : Q} : p.on → p.back.sp = p.sp
  on_pivot {s : Spine} (hs : s.valid) (r : Bool) : (s.pivot r).on
  sp_pivot {s : Spine} (hs : s.valid) (r : Bool) : (s.pivot r).sp = s
  pivot_true {s : Spine} :
    s.valid → s.pivot true = (s.pivot false).back ∧ s.g true = (s.pivot false).g
  pivot_exists {p : Q} :
    p.on → ∃ (r : Bool) (g : GI), g.stab p.ty ∧ g.q p = p.sp.pivot r

lemma GI.valid_zero : (0 : GI).valid := by decide

lemma GI.ty_q (g : GI) (p : Q) : (g.q p).ty = p.ty := by
  unfold GI.q Q.ty
  exact BitVec.extractLsb'_append_eq_left

attribute [simp] GI.valid_zero GI.ty_q
  Sound.valid_comp Sound.frame_comp Sound.valid_inv Sound.frame_inv Sound.frame_zero
  Sound.valid_g Sound.rev_g Sound.valid_sp

end OAI.Geometry.PlaneColoring.Book
