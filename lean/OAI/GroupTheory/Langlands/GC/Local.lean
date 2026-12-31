module

public import OAI.GroupTheory.Langlands.GC.GMod.Pair.Adj
public import OAI.GroupTheory.Langlands.GC.Roots
public import OAI.GroupTheory.Langlands.GC.Perfect
public import OAI.NumberTheory.Langlands.QZ
public import OAI.NumberTheory.Langlands.LocalFieldIntegers

/-!
# Local finite-module duality: interface
-/

@[expose] public section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable (p : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K]

/-- Local duality data on continuous group cohomology with finite p-primary coefficients.
Here archimedean cohomology is ordinary, so the H² pairing is only asserted
nondegenerate on one side. Intended for p prime. -/
structure LocalTheory where
  /-- Local invariant. -/
  inv : (roots K p).H 2 →+ QZ
  finite {A : GMod (AbsGal K)} : A.FiniteP p → A.cx.FiniteLow
  dual_one {A B} (e : GMod.Pair A B (roots K p)) :
    A.FiniteP p → B.FiniteP p → Nondegenerate e.mul →
      Nondegenerate (post inv (e.cup (show 1+1=2 from rfl)))
  dual_two {A B} (e : GMod.Pair A B (roots K p)) :
    A.FiniteP p → B.FiniteP p → Nondegenerate e.mul →
      SeparatesLeft (post inv (e.cup (show 2+0=2 from rfl)))
  euler [IsUltrametricDist K] {A B} (e : GMod.Pair A B (roots K p)) :
    A.FiniteP p → B.FiniteP p → Nondegenerate e.mul →
      Nat.card (A.H 1) = Nat.card (A.H 0) * Nat.card (B.H 0) *
        Nat.card A ^ (if (resChar K).val = p then absDegree K else 0)
  euler_arch [IsArch K] {A B} (e : GMod.Pair A B (roots K p)) :
    A.FiniteP p → B.FiniteP p → Nondegenerate e.mul →
      Nat.card (A.H 1) * Nat.card A ^ absDegree K = Nat.card (A.H 0) * Nat.card (B.H 0)

/-- Interface to be proved. -/
class LocalPT : Prop where
  exists_theory (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K] [LocalFld K] :
    Nonempty (LocalTheory p K)

end OAI.GroupTheory.Langlands.GC
