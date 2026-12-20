module

public import OAI.NumberTheory.BSD.C06.XP.RelSplit
public import OAI.NumberTheory.BSD.C06.XP.Reassociate
import OAI.NumberTheory.BSD.C06.Lex.WidthThrough

/-! Compatibility of reassociation with links. -/

public section

namespace OAI.NumberTheory.BSD
open ShaFiniteness Stage AG
open RankCircuits.EC (Geo)
open LexMod

variable {C D : Stage} [C.Tensor] [D.Tensor] {E : Geo}
variable {s1 s2 s3 s12 s23 t : Scope} {P : AddFun C D} [P.LExact] [P.Monoidal]
variable [stage.GradeAPI] (h : BoxAssoc s1 s2 s3 s12 s23 t)
variable {F1 : LexMod (widthChart E s1) C}
variable {F2 : LexMod (widthChart E s2) C}
variable {F3 : LexMod (widthChart E s3) C}
variable {F12 : LexMod (widthChart E s12) C}
variable {F23 : LexMod (widthChart E s23) C}
variable {L R : LexMod (widthChart E t) C}
variable {x : IsBox₂ F1 F2 F12} {y : IsBox₂ F2 F3 F23}
  {l : IsBox₂ F12 F3 L} {r : IsBox₂ F1 F23 R}
variable {F1' : LexMod (widthChart E s1) D}
variable {F2' : LexMod (widthChart E s2) D}
variable {F3' : LexMod (widthChart E s3) D}
variable {F12' : LexMod (widthChart E s12) D}
variable {F23' : LexMod (widthChart E s23) D}
variable {L' R' : LexMod (widthChart E t) D}
variable {x' : IsBox₂ F1' F2' F12'} {y' : IsBox₂ F2' F3' F23'}
  {l' : IsBox₂ F12' F3' L'} {r' : IsBox₂ F1' F23' R'}
variable {a1 : Link P F1 F1'} {a2 : Link P F2 F2'} {a3 : Link P F3 F3'}
  {a12 : Link P F12 F12'} {a23 : Link P F23 F23'}
  {b : Link P L L'} {c : Link P R R'}

variable (d : BoxTriple s1 s2 s3)

@[xfer] theorem LexMod.BoxAssoc.rel_rotate
    (hx : XP₂.Rel a1 a2 a12 x x') (hy : XP₂.Rel a2 a3 a23 y y') :
    ((a12.evalLink d.p).tens (a3.evalLink d.w)).relIso
      ((a1.evalLink d.u).tens (a23.evalLink d.q))
      (h.rotate x y d) (h.rotate x' y' d) :=
  ((hx.splitTo h.h12 _ _ _ d.hu d.hv d.hp).tens (a3.evalLink d.w).rel_refl).trans
    (((a1.evalLink d.u).rel_assoc (a2.evalLink d.v) (a3.evalLink d.w)).trans
      ((a1.evalLink d.u).rel_refl.tens (hy.splitTo h.h23 _ _ _ d.hv d.hw d.hq)).symm)

theorem LexMod.BoxAssoc.rel_splitL (hl : XP₂.Rel a12 a3 b l l') :
    (b.evalLink d.z).relIso ((a12.evalLink d.p).tens (a3.evalLink d.w))
      (h.splitL l d) (h.splitL l' d) :=
  hl.splitTo h.left ..

theorem LexMod.BoxAssoc.rel_splitR (hr : XP₂.Rel a1 a23 c r r') :
    (c.evalLink d.z).relIso ((a1.evalLink d.u).tens (a23.evalLink d.q))
      (h.splitR r d) (h.splitR r' d) :=
  hr.splitTo h.right ..

@[xfer] theorem LexMod.BoxAssoc.rel_around
    (hx : XP₂.Rel a1 a2 a12 x x') (hy : XP₂.Rel a2 a3 a23 y y')
    (hl : XP₂.Rel a12 a3 b l l') (hr : XP₂.Rel a1 a23 c r r') :
    (b.evalLink d.z).relIso (c.evalLink d.z) (h.around x y l r d) (h.around x' y' l' r' d) :=
  ((h.rel_splitL d hl).trans (h.rel_rotate d hx hy)).trans (h.rel_splitR d hr).symm

variable [stage.SetupAPI]

@[xfer] theorem LexMod.BoxAssoc.rel_assocIso [LexCogenAPI] [EncodeAPI] [MarkAPI]
    (hx : XP₂.Rel a1 a2 a12 x x') (hy : XP₂.Rel a2 a3 a23 y y')
    (hl : XP₂.Rel a12 a3 b l l') (hr : XP₂.Rel a1 a23 c r r') :
    b.relIso c (h.assocIso x y l r) (h.assocIso x' y' l' r') := by
  apply Link.relIso_of_grid h.gridZ
  rintro _ ⟨d,rfl⟩
  rw [h.assocIso_eval, h.assocIso_eval]
  exact h.rel_around d hx hy hl hr

variable [XPUpgradeAPI]

variable {h} in
theorem LexMod.BoxAssoc.Coherent.rel_iff {r : IsBox₂ F1 F23 L} {r' : IsBox₂ F1' F23' L'}
    (co : h.Coherent x y l r) (co' : h.Coherent x' y' l' r')
    (hx : XP₂.Rel a1 a2 a12 x x') (hy : XP₂.Rel a2 a3 a23 y y') :
    XP₂.Rel a12 a3 b l l' ↔ XP₂.Rel a1 a23 b r r' := by
  constructor
  · intro hl
    suffices e : r.pushAlong a1 a23 b = r' from e ▸ r.rel_pushAlong a1 a23 b
    refine h.splitR_ext fun d => (h.rel_splitR d (r.rel_pushAlong a1 a23 b)).unique ?_
    rw [← co d, ← co' d]
    exact (h.rel_splitL d hl).trans (h.rel_rotate d hx hy)
  · intro hr
    suffices e : l.pushAlong a12 a3 b = l' from e ▸ l.rel_pushAlong a12 a3 b
    refine h.splitL_ext fun d => (h.rel_splitL d (l.rel_pushAlong a12 a3 b)).unique ?_
    rw [h.coherent_left_iff] at co co'
    rw [co d, co' d]
    exact (h.rel_splitR d hr).trans (h.rel_rotate d hx hy).symm

variable [EncodeAPI] [MarkAPI]

theorem LexMod.BoxAssoc.rel_assocLeft
    (hx : XP₂.Rel a1 a2 a12 x x') (hy : XP₂.Rel a2 a3 a23 y y')
    (hr : XP₂.Rel a1 a23 c r r') (f g f' g') :
    XP₂.Rel a12 a3 c (h.assocLeft x y r f g) (h.assocLeft x' y' r' f' g') :=
  ((h.assocLeft_coherent _ _ _ _ _).rel_iff (h.assocLeft_coherent _ _ _ _ _) hx hy).mpr hr

theorem LexMod.BoxAssoc.rel_assocRight
    (hx : XP₂.Rel a1 a2 a12 x x') (hy : XP₂.Rel a2 a3 a23 y y')
    (hl : XP₂.Rel a12 a3 b l l') (f g f' g') :
    XP₂.Rel a1 a23 b (h.assocRight x y l f g) (h.assocRight x' y' l' f' g') :=
  ((h.assocRight_coherent _ _ _ _ _).rel_iff (h.assocRight_coherent _ _ _ _ _) hx hy).mp hl

end OAI.NumberTheory.BSD
