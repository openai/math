module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Quote
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Shoot

/-!
# Actual valuation

Signature of the salary route, after reaching a full palette.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Rush Filter Topology

variable {E : Type} [Field E] [NumberField E] {L : Ac.{0}} [Tensor L]
variable {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
variable {I J : Type} {U : UFrame I}
variable {S : Script}

variable {R : Theme I} {x : Years L R} {V : UFrame J} {b : U.Branch (Rush.stage V)}
variable [Serre.Available.{0}]

variable (q : Film l L S) (D : Depot L)

/-- After reading from a rank palette, expose and apply
a schedule of fees at stills. -/
structure Reads (e : x.Buttons) (d : q.Dials) (s : ℕ → ℕ)
    (F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U)
    (fee : ∀ j, (q.terminal D F F (T j) (W j)).C.Obj → ℂ)
    (salary : (D.hub x F i).C.Obj → ℂ) : Prop where
  cash : (q.collection D V F F T W).Cash fee
  path :
    ∃ f, Projects q D e d s F T W k i f 1 ∧
      ∀ X, Quote _ fee (f.h.obj X) (salary X)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
