module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Defs
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Base
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.Tactic.Wt
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Frames
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Setup

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Coords] (E : Curve)

/-- Horizontal sections. Use on positive definite widths. -/
public def horiz (A : HMat ℕ) : W.C.Ob :=
  WidthFrames.realize (X := E.world) ⟨E.frame⟩ W A

/-- Induced map on sections. Use on bounded-cost operations. -/
public def hsend (A B : HMat ℕ) (f : ℕ → E.world.Fn →ₗ[KB] E.world.Fn) : W.G.Arr :=
  WidthFrames.send ⟨E.frame⟩ W A B f

public lemma hsend_on (A B) (f) :
    W.hsend E A B f :ₒ W.η.ob (W.horiz E A) ⟶ W.η.ob (W.horiz E B) :=
  WidthFrames.send_on ⟨E.frame⟩ W A B f

/-- Multiplication. Use for admissible multipliers of width B−A. -/
@[expose] public def act (A B : HMat ℕ) (m : LitMult E) : W.G.Arr :=
  W.hsend E A B (fun D => LinearMap.mulLeft KB (m D))

public lemma act_on (A B) (m) :
    W.act E A B m :ₒ W.η.ob (W.horiz E A) ⟶ W.η.ob (W.horiz E B) :=
  W.hsend_on ..

@[simp, wt] public lemma src_hsend (A B f) :
    (W.hsend E A B f).src = W.η.ob (W.horiz E A) := (W.hsend_on ..).src

@[simp, wt] public lemma tgt_hsend (A B f) :
    (W.hsend E A B f).tgt = W.η.ob (W.horiz E B) := (W.hsend_on ..).tgt

@[simp, wt] public lemma src_act (A B m) :
    (W.act E A B m).src = W.η.ob (W.horiz E A) := (W.act_on ..).src

@[simp, wt] public lemma tgt_act (A B m) :
    (W.act E A B m).tgt = W.η.ob (W.horiz E B) := (W.act_on ..).tgt

end OAI.NumberTheory.BSD.RADCOM.Coh
