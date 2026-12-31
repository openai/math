module

public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.Point


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RegularStages

open Analysis.AsymptoticField
open scoped FastCol

/-- Base and velocity. We use these for ports and traces (witness data for a run
of several stages). Base-only computation is the special case of zero velocities. -/
abbrev Dot (X : Type) := X × X

namespace Dot
variable {X Y : Type}

abbrev val (x : Dot X) : X := x.1
abbrev vel (x : Dot X) : X := x.2

def rest [Zero X] (x : X) : Dot X := (x, 0)

def pair (x : Dot X) (y : Dot Y) : Dot (X × Y) := ((x.1, y.1), (x.2, y.2))

def l (p : Dot (X × Y)) : Dot X := (p.1.1, p.2.1)
def r (p : Dot (X × Y)) : Dot Y := (p.1.2, p.2.2)

end Dot

public meta section
open Lean in
/-- Pair or tuple of dotted values, e.g. `⦗x, y, z⦘`. -/
scoped macro "⦗" xs:term,+ "⦘" : term => do
  let xs := xs.getElems
  let mut p := xs.back!
  for x in xs.pop.reverse do
    p ← `(Dot.pair $x $p)
  return p
end

variable [Scale]

/-- An asymptotic space of values used in stage calculus.
Typically `DCol` of some raw sequence of spaces, or a product.
`X` is the carrier type. -/
structure VS where
  X : Type
  raw : RepresentativeSequence Type
  [model : Model X raw]
  [norms : NormedAddCommGroup X]
  [space : NormedSpace 𝓡 X]
  [mv : ModelVectorSpace X raw]

namespace VS

attribute [instance] model norms space mv

variable {A : VS}
instance : CompleteSpace A.X := ModelVectorSpace.complete
instance : IsUltrametricDist A.X := ModelVectorSpace.ultraDist

abbrev of (X : Type) {raw : RepresentativeSequence Type} [Model X raw] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [ModelVectorSpace X raw] : VS := { X, raw }

abbrev r : VS := of 𝓡

@[implicit_reducible] def prod (A B : VS) : VS := of (A.X × B.X)

end VS

variable {A : VS} in
fast_space 𝓡 A.X

scoped infixr:35 " ×ₚ " => VS.prod

/-- A partially defined stage with intended tangent lift.
Laws are separate, in `Arrow.Reg`. -/
structure Arrow (A B : VS) where
  Ok : A.X → Prop
  out : A.X → B.X
  push : A.X → A.X → B.X

scoped infixr:25 " ⇝ " => Arrow

namespace Arrow

variable {A B C : VS}

section
variable (f : A ⇝ B)

/-- Tangent lift. -/
def run (x : Dot A.X) : Dot B.X := (f.out x.val, f.push x.val x.vel)

/-- Stage equation. -/
def At (x : Dot A.X) (y : Dot B.X) : Prop :=
  f.Ok x.val ∧ f.run x = y

/-- Stability and regularity laws with price L. The Taylor remainder cost
is stated as the **square** of L, making prices multiplicative under composition. -/
structure Reg (L : ℝ) : Prop where
  one : 1 ≤ L
  ni : NearlyInternalOn f.out {x | f.Ok x}
  safe {x y} : f.Ok x → ‖y - x‖ ≤ L⁻¹ → f.Ok y
  slope {x} : f.Ok x → ∃ d : A.X →L[𝓡] B.X, f.push x = d ∧ ‖d‖ ≤ L
  taylor {x y} : f.Ok x → ‖y - x‖ ≤ L⁻¹ →
    ‖f.out y - f.out x - f.push x (y - x)‖ ≤ L ^ 2 * ‖y - x‖ ^ 2

end

/-- Composition. -/
def comp (g : B ⇝ C) (f : A ⇝ B) : A ⇝ C where
  Ok x := f.Ok x ∧ g.Ok (f.out x)
  out x := g.out (f.out x)
  push x v := g.push (f.out x) (f.push x v)

/-- Parallel evaluation on the same input. -/
def prod (f : A ⇝ B) (g : A ⇝ C) : A ⇝ B ×ₚ C where
  Ok x := f.Ok x ∧ g.Ok x
  out x := (f.out x, g.out x)
  push x v := (f.push x v, g.push x v)

/-- Stage with linear output (unrestricted). -/
def clm (u : A.X →L[𝓡] B.X) : A ⇝ B where
  Ok _ := True
  out := u
  push _ := u

def id : A ⇝ A where
  Ok _ := True
  out x := x
  push _ v := v

def const (b : B.X) : A ⇝ B where
  Ok _ := True
  out _ := b
  push _ _ := 0

def fst : A ×ₚ B ⇝ A where
  Ok _ := True
  out x := x.1
  push _ v := v.1

def snd : A ×ₚ B ⇝ B where
  Ok _ := True
  out x := x.2
  push _ v := v.2

end Arrow


end StableCascade.RegularStages

end

end OAI.MathematicalPhysics.NavierStokes
