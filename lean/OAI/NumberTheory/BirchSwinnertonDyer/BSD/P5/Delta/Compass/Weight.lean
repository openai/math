module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Gauge

/-!
# Adic determinant on the pin
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory Log P2 P3.Vol P4

variable {R : Realization} {s : Setting} {p : Nat.Primes}
variable {X Y : Wallet R.W} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- On the pin the period differential at weight zero reads
as the arithmetic crystalline operator. -/
theorem Compass.mu {X : s.A} {phi : X ⟶ X} {op : s.J → (X ⟶ X)}
    (h : Compass s X phi op) (hdet : LinearMap.det (1 - s.φ) ≠ 0) :
    let F := ((Wallet.see s.W).map (𝟙 X - phi)).adic s.p
    IsIso F ∧ logDet F = Real.log ‖LinearMap.det (1 - s.φ)‖ := by
  exact h.mu_aux hdet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
