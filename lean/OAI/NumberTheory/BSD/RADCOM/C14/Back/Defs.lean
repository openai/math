module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Cut
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
namespace Sheet

variable {C : Sheet} [C.Tensor] [C.Rectangle]

/-- Typed dual rectangle, by the intersection of cylinders. -/
def Ob.rmul (X Y : C.Ob) (U V : C.Back.Cut) : C.Back.Cut :=
  (X*Y).perp (X.orth U * Y.full ⊔ X.full * Y.orth V)

/-- Dual rectangle (not necessarily additive!). -/
def Cut.rmul (U V : C.Back.Cut) : C.Back.Cut :=
  Cut.extend (fun X u => Cut.extend (fun Y v => X.front.rmul Y.front u v) V) U

scoped infixl:70 " ⊛ " => OAI.NumberTheory.BSD.RADCOM.Sheet.Cut.rmul

end Sheet

namespace Coh
open Sheet

variable (W : Coh)

/-- Generic dual host. -/
def H (A : W.C.Ob) : W.G.Back.Ob := (W.η.ob A).back

/-- Generic arrow of a dual coherent arrow. -/
def Harr (f : W.C.Back.Arr) : W.G.Back.Arr := (W.η.arr f.front).back

/-- Length on dual torsion cuts. -/
def bmass : W.C.Back.Charge := W.charge.back

/-- A dual cut in generic fiber of a bundle. -/
structure BHost (A : W.C.Ob) (X : W.G.Back.Cut) : Prop where
  bundle : W.Bundle A
  le : X ≤ (W.H A).full

/-- A rational dual cut in a bundle. -/
structure Regular (A : W.C.Ob) (X : W.G.Back.Cut) : Prop extends W.BHost A X where
  reg : W.Reg A ((W.η.ob A).orth X)

/-- Cost, i.e. degree of the associated primal quotient if regular. -/
def cost (A : W.C.Ob) (X : W.G.Back.Cut) : ℝ :=
  W.d A - W.deg A ((W.η.ob A).orth X)

/-- A neutral cut in a neutral bundle. -/
structure Free (A : W.C.Ob) (X : W.G.Back.Cut) : Prop extends W.Regular A X where
  neutral : W.Neutral A
  cost : W.cost A X = 0

/-- Nonzero neutral bundle. -/
structure Register (A : W.C.Ob) : Prop where
  neutral : W.Neutral A
  pos : 0 < W.r A

/-- Dual saturated subobject (a primal quotient). -/
def bpre (A : W.C.Ob) (X : W.G.Back.Cut) : W.C.Ob :=
  W.post A ((W.η.ob A).orth X)

def binc (A : W.C.Ob) (X : W.G.Back.Cut) : W.C.Back.Arr :=
  (W.proj A ((W.η.ob A).orth X)).back

def bpost (A : W.C.Ob) (X : W.G.Back.Cut) : W.C.Ob :=
  W.pre A ((W.η.ob A).orth X)

def bproj (A : W.C.Ob) (X : W.G.Back.Cut) : W.C.Back.Arr :=
  (W.inc A ((W.η.ob A).orth X)).back

namespace Place
variable {W} (v : W.Place)

/-- Normalized place with extended specialization. -/
structure Normal : Prop extends v.Extended where
  one : v.weight = 1

/-- Dual interval. -/
def bred (h : ℝ) (A : W.C.Ob) : W.C.Back.Ob :=
  (v.red h A).back

def bredArr (h : ℝ) (f : W.C.Back.Arr) : W.C.Back.Arr :=
  (v.redArr h f.front).back

/-- Specialization. -/
def bar (h : ℝ) (A : W.C.Ob) (X : W.G.Back.Cut) : W.C.Back.Cut :=
  (v.red h A).perp (v.spec h A ((W.η.ob A).orth X))

/-- Modification with a cut target. Cost increases by length of
specialization outside the target. -/
def toward (h : ℝ) (A : W.C.Ob) (U : W.C.Back.Cut) : W.C.Ob :=
  v.shift h (v.modif h A ((v.red h A).orth U))

/-- Line shift in dual growing direction. -/
def bline (s : ℝ) : W.C.Back.Ob := (v.line (-s)).back

/-- Include a prefix of duration s. -/
def paste (s h : ℝ) (A : W.C.Ob) : W.C.Back.Arr :=
  (v.down h s A).back

/-- Remove a prefix of duration s. Target:
`v.bline s * v.bred (h-s) A`. -/
def tail (s h : ℝ) (A : W.C.Ob) : W.C.Back.Arr :=
  (v.up (h-s) h A).back

/-- Intersection on prefix-duration interval, via paste preimage. -/
def frontPart (s h : ℝ) (A : W.C.Ob) (U : W.C.Back.Cut) : W.C.Back.Cut :=
  (v.paste s h A).comap U

/-- Image on suffix-duration interval, removing the line shift. -/
def tailPart (s h : ℝ) (A : W.C.Ob) (U : W.C.Back.Cut) : W.C.Back.Cut :=
  (v.bline (-s)).full ⊛ (v.tail s h A).map U

/-- Lift suffix cut (allowing the whole prefix). -/
def tailPre (s h : ℝ) (A : W.C.Ob) (V : W.C.Back.Cut) : W.C.Back.Cut :=
  (v.tail s h A).comap ((v.bline s).full ⊛ V)

end Place

theorem Register.bundle {W : Coh} {A : W.C.Ob} (h : W.Register A) : W.Bundle A :=
  h.neutral.bundle

end Coh
end OAI.NumberTheory.BSD.RADCOM
