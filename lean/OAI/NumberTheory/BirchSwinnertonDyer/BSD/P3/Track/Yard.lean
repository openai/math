module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Frame

/-!
# Setting the meter

View the measured reserved slot as a wallet. This will also supply the
wallets needed on its retracts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

namespace Track

open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Selvage
open scoped Cut RootOrder ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The free axes within the block with a seat. -/
def workset (I : Type) [Fintype I] [LinearOrder I] : Finset (Option I) :=
  Finset.univ.erase none

@[simp]
theorem mem_workset {I : Type} [Fintype I] [LinearOrder I] {u : Option I} :
    u ∈ workset I ↔ u ≠ none := by simp [workset]

theorem workset_card (I : Type) [Fintype I] [LinearOrder I] :
    (workset I).card = Fintype.card I := by
  simp [workset, Finset.card_erase_of_mem]

namespace Stage
variable {I : Type} [Fintype I] [LinearOrder I] {p : Nat.Primes} {b : ℝ}
variable {A : Type*} [Category* A] [Abelian A] [LengthInf A]
variable {C : Type*} [Category* C] [Preadditive C]
variable {X : Sh (Option I) (Root I) (Obj C)}
variable {r : Pole} {c : ℝ} {P : Obj C ⥤ A}
variable [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
variable {a : RayData (Option I) ℝ (Root I)}

/-- Measured seat slot sheaf. -/
abbrev yard (b : ℝ) (p : Nat.Primes) (X : Sh (Option I) (Root I) (Obj C)) (P : Obj C ⥤ A) :=
  (Sh.push P).obj (QSlot X [seat p b])


variable (h : Stage b X r c P a)
include h

theorem fund (p : Nat.Primes) :
    Fund (workset I) (yard b p X P) (c * b) := by
  have e : wet p b = RefinesPole.pinCut Pole (.finite p) ⟨b,h.pos.le⟩ :=
    Subtype.ext (wet_val _ h.pos.le)
  have f := frame_fund h.priced (h.priced.frame.gates_regular h.sh)
    (vs := [none]) (by simp) (fun _ => wet p b)
    (fun _ _ => ⟨_,_,e.le⟩)
  have hw : Finset.univ \ ({none} : Finset (Option I)) = workset I := by
    ext; simp [workset]
  simpa [yard, gates, seat_wet, mass_wet _ h.pos.le, hw] using f

end Stage
end Track
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
