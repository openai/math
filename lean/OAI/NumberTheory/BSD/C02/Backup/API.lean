module

public import OAI.NumberTheory.BSD.C02.Fixed.Base

@[expose] public section
namespace OAI.NumberTheory.BSD.C02.Backup
open Assign

/-- Test closure under heterogeneous binary sums, on constant rows. -/
def Hetero {B : Bench} {R : Run B} {D : Catalog Arena2}
    (s : Shoe R D) (test : TestPred s.web) : Prop :=
  ∀ {A L : Slot} (x : Paths s.web A.row) (y : Paths s.web L.row),
    test x → test y → test (A := (A+L).row)
      (fun ω t => (s.coda ω).W.sum (R := 1) (.const A L) (x ω t) (y ω t))

class Release : Prop where
  amplify {B : Bench} {R : Run B} {D : Catalog Arena2}
      (s : Shoe R D) [∀ ω, (s.web ω).Orthogonal]
      (ρ : Roster Time) (test : TestPred s.web) (vow : VowPred s.web) :
    s.LenBase →
    TestLaws s.web ρ test → VowLaws s.web ρ test vow → Hetero s test →
    Comparison s.web ρ s.base test vow s.mesh.Compare →
    Comparison s.web ρ s.common test vow s.mesh.Compare

end OAI.NumberTheory.BSD.C02.Backup
