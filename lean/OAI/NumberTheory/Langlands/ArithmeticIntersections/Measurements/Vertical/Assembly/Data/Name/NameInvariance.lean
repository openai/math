module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name

/-!
# Equivariance proof for names
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {d : Data p N L} [Law d]

namespace Data.Name

lemma invariance {w v t} {x : d.Name w t} {X}
    (hv : w ≤ v) (hx : d.Live v t X) (he : x.res hv = val v t X)
    {ρ} (hf : d.Fixes ρ w) (hr : w ≤ d.renameW ρ v) :
    x.res hr = val (d.renameW ρ v) t (d.renameZ ρ X) := by
  have k : (x.res hv).Rep v X := he.symm ▸ rep_val hx
  exact (k.2.rename hf).res_eq

end Data.Name
end Assembly

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
