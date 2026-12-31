module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Splice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rise
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Sight

/-!
# Comparing wedge sights

Requirements on the sight panel at a station of a steady rise.
Whole vs finite mesh; fiber mesh (thin) vs EP; cross over
between endpoints.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace Tyrol
open Alps LatticeModifications

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type}

/-- A ruler thickness (patched at bad islands). -/
def thickness (r : ℝ) : Span :=
  if h : 0 < r then ⟨r,h⟩ else ⟨1,one_pos⟩

inductive Ruler
  | shallow
  | second
  | deep
  | extra

namespace Ruler

abbrev e : Ruler → Bool | .second => true | _ => false

abbrev raw (d : Ruler) (z : Island l y) :=
  match d with
  | .shallow => z.h₃
  | .second => z.h₂
  | .deep => z.h₁
  | .extra => z.h₁ - z.h₃

abbrev scale (d : Ruler) (z : Island l y) := d.raw z / z.h₁

abbrev span (d : Ruler) (z : Island l y) := thickness (d.raw z)

variable (d : Ruler) (x : Rise l y I)
abbrev full := Splice.whole x.cabin (chart p) d.e (d.span ∘ x.isle)
abbrev thin := Splice.thin x.cabin (chart p) d.e (d.span ∘ x.isle)
abbrev thick := Splice.thick x.cabin (chart p) d.e (d.span ∘ x.isle)

end Ruler


open Ruler Wedge

/-- Requirements on the sight panel. Only needed on good islands with Span.

Direction: shallow (total) cross to second (other endpoint) to deep,
quotient extra. Length units set at deep.
-/
structure Angles (z : Island l y) (c : Cabin)
    {A : Ac.{0}} (v : (steady z c I).Reads → Sight A) : Prop where
  weave (d : Ruler) (n : ℕ) :
    ∃ a, (v (d.full (steady z c I))).Weave (v a) ∧
      (v a).Thin (fun _ : Unit => v (Splice.native c (chart p) d.e (fun _ => d.span z) (fun _ => n)))
  thin (d : Ruler) :
    (v (d.thin (steady z c I))).Thin (fun σ => v (.ep d.e σ))
  cross :
    let x := steady z c I
    (v (shallow.full x)).Cross (v (second.full x)) (v (deep.full x)) (v (extra.full x))
      (shallow.scale z) (second.scale z) 1 (extra.scale z)

end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
