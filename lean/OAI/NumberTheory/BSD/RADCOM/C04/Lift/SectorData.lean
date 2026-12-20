module

public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Sector

/-!
# Numerical specialization data
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift

/-- Reduced pair intersection lengths at sectors over finite primes.
On inputs `x,y` and duration `t ≥ 0`, returns length of intersection of
reductions of x and y (not reduction of their intersection).
Here length is local length, i.e. degree divided by place weight. -/
abbrev SectorData (L : Type*) :=
  (p : Nat.Primes) → (F : NF) → Sector F (some p) → ℝ → L → L → ℝ

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
