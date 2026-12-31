module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Shoot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Letter

/-!
Spelling out the target and arrow to activate
the sampling criterion on a Shooting.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission Rush

variable {E : Type} [Field E] [NumberField E] {L : Ac.{0}} [Tensor L]
variable {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
variable {J : Type} {S : Script} [Serre.Available.{0}]
variable (q : Film l L S)
variable (V : UFrame J) (F : Face) (T : J → Terrain l y) (W : J → ℝ)

lemma still_eq_terminal (j : J) :
    stills (q.finalYears W) (W := V) (Z := fun _ => Rush.frame) (.id _)
      F (q.finalPad V F T).data .direct j =
      q.terminal (bareDepot L .direct) F F (T j) (W j) := rfl

lemma prints_eq_scan (D : Depot L) :
    prints q D V F T W =
      D.scan (W := V) (Z := fun _ => Rush.frame) (q.finalYears W) (.id _)
        F (q.finalPad V F T).data := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
