module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Values
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Dyad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Receipt

/-!
# Laurent module realization

Specialize to the Mahler measure and dyadic shifts.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible

open Vol

theorem Desk.laurent {T : Probe} [T.Saturated] {W : Lat T} {d : ℕ}
    (D : Desk W.A d) (h : D.Healthy) : D.LaurentLaw mahler :=
  laurent_of (mahlerBills_of D mahler (D.det_formula h)) (fun p => mahler_nat d p.val p.property.pos)

theorem laurent (R : P2.Realization) {d : ℕ} (f : Fin d ↪ ℝ) :
    R.W.arch.dim = 1 ∧ (fleet R f).LaurentLaw mahler :=
  ⟨R.W_dim, Desk.laurent _ (fleet_healthy R f)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible
