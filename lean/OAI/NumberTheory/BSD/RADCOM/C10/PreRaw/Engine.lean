module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Seated
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ExtLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Presentation
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Shape

/-!
# Parameters for the Gateway construction
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory]

structure Engine where
  ι : Type 1
  U : Ultrafilter ι
  [free : FreeUl U]
  W : Coh
  [w : W.Here]
  V : Coh
  [v : V.Here]
  D : Coh
  [d : D.Here]
  F : W.Strong V
  L : Joint U V D
  [shift : Shifted L]
  G : QGroup
  N : Sheet
  [ten : N.Tensor]
  Φ : N.Map D.G
  [sym : Φ.Sym]
  [pp : Φ.PP]
  S : Slots Φ
  ext : Φ.Link → Pack F L
  r : Realize G F L ℍ
  external : ExtLaw ext
  law : S.Law
  seated : S.Seated ext r

namespace Engine

attribute [instance] free w v d shift ten sym pp

variable (E : Engine)

abbrev Mode := Cfg E.G E.ι
abbrev P (C : Type) := Pr E.Φ E.S.M C

variable {C A : Type} [Fintype C]

def whole (y : E.Φ.Link) (c : C → E.Mode) (t : ℝ) :=
  (E.D.place none).shift t (E.r.letterObj c (E.ext y))

def packs (y : E.Φ.Link) (c : C → E.Mode) (t : ℝ) :=
  (E.r.letterPack c (E.ext y)).shift t

def obj (p : E.P C) (c : C → E.Mode) (t : ℝ) : E.D.C.Ob :=
  E.D.shapes.slice (E.whole p.y c t) p.s

def pack (p : E.P C) (c : C → E.Mode) (t : ℝ) : Pack E.F E.L :=
  (E.packs p.y c t).slice p.s

/-- Visible on the carrier of the interval. -/
def Vis (p : E.P C) (u : E.D.G.Cut) : Prop :=
  u ≤ p.s.obj.full ∧ E.S.Vis C p.y (p.s.pull u)

variable [Fintype A]

def Regular (p : E.P C) (a : A ↪ C) (u : E.D.G.Cut) : Prop :=
  u ≤ p.s.obj.full ∧ (E.S.read a p.y).OK (p.s.pull u)

def vertical (p : E.P C) (a : A ↪ C) (g : HMat A) : Deg E.D.G.Cut (HMat A) where
  Reg := E.Regular p a
  deg u := (E.S.read a p.y).q (p.s.pull u) - (E.S.read a p.y).q p.s.lo - len u • g

structure Live (p : E.P C) (a : A ↪ C) : Prop extends p.Good where
  lo : (E.S.read a p.y).OK p.s.lo
  hi : (E.S.read a p.y).OK p.s.hi

abbrev pad (a : A ↪ C) (x : QCol A) := (QMat.select a).adj * x

def At (a : A ↪ C) (c : C → E.Mode) (x : QCol A) : Prop :=
  Cfg.probe E.U c = pad a x

end Engine
end OAI.NumberTheory.BSD.RADCOM.C10
