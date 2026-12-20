module
public import OAI.NumberTheory.HeckeWeil.EN.Ops
public import OAI.NumberTheory.HeckeWeil.EN.Value

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open Filter AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}
variable [EmAPI] [ProjLaw G]

/-- Difference presentation: write a simultaneous reading in
coordinates `(b − f(a), a)`. -/
def twist (f : Value A B) (x : Em G A) (y : Em G B) : Em G (B ×ₑ A) :=
  Em.ofState ((Gate.difference f).act (x.val ⊗ₑ y.val))

/-- Pull at floor `a`. Automatically clips from below. -/
def pull (a : ℝ) (f : Value A B) (y : Em G B) : Em G A :=
  (twist f (anchor a) y).ker

/-- Push with ceiling `b`. Automatically clips from above. -/
def push (b : ℝ) (f : Value A B) (x : Em G A) : Em G B :=
  (twist f x (anchor b)).port

/-- Quotient grade for surjections. -/
def project (p : Value A B) (x : Em G A) : Em G B :=
  letI : Nonempty (Em G B) := ⟨0⟩
  limUnder atTop fun b => push b p x

/-- Restriction grade for inclusions. -/
def restrict (i : Value A B) (y : Em G B) : Em G A :=
  letI : Nonempty (Em G A) := ⟨0⟩
  limUnder atBot fun a => pull a i y

/-- Short exact seq, via quasi-additive maps. -/
structure ShortExact (i : Value A B) (p : Value B C) : Prop where
  monoMap : MonoMap i
  onto : Onto p
  tiny : Tiny (p ∘ₑ i)
  rate_eq : B.rate = A.rate + C.rate

/-- A short exact sequence presented in section coordinates. -/
structure SectionCoords (i : Value A B) (p : Value B C) (g : Gate (C ×ₑ A) B) : Prop where
  add_i : ∀ j x y, i j (x + y) = i j x + i j y
  add_p : ∀ j x y, p j (x + y) = p j x + p j y
  quo : ∀ j c a, p j (g j (c, a)) = c
  incl : ∀ j c a b, g j (c, a) + i j b = g j (c, a + b)

end OAI.NumberTheory.HeckeWeil.Ent
