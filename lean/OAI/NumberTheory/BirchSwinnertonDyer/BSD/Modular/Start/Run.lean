module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Short
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Visible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Dispatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Ferry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.API

/-! # Modular launch theorems -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start

open Auto

variable {p : Nat.Primes} {X : Start p} {ρ η : GRep Gℚ ℤ_[p]}

/-- Octahedral seed to multiplicative output packet, p=3. -/
theorem run_three (hp : p.val = 3) (hr : X.Launch ρ)
    (D : Finset Nat.Primes) (hd : ∀ q ∈ D, 5 < q.val)
    (hm : ∀ q ∈ D, ρ.Multiplicative q) : X.Short ρ D := by
  exact (L.dispatch_three hp (fun _ => L.fleet) (X.octahedral hp) hr D hd hm).short
    hr.restore hd hm

/-- Aligned seed transfer with jumps allowed at designated set D, p=5. -/
theorem run_five (hp : p.val = 5) (hr : X.Launch ρ) (hs : X.Launch η)
    (D : Finset Nat.Primes) (hd : ∀ q ∈ D, 5 < q.val)
    (ha : X.Aligned ρ η D)
    (hv : ∃ K : Level, (∀ q ∈ D, iw q ≤ K q) ∧ X.Visible K η) : X.Short ρ ∅ := by
  exact (L.dispatch_five hp (fun _ => L.fleet) hr hs D hd ha hv).short
    hr.restore (by simp) (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
