module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire

/-!
# Metric field accessors for checkpointing

At a step, the input checkpoint (after step zero) supplies, among other
things, the soft metric and the nomination metric. Here we specify raw
(real) accessors for these fields. They are not literally single fields
of the state: their reconstruction will incorporate cutting and blending
of pieces (to retain e.g. agreement through annular and far masks).
These classes giving them as functions let us organize the checkpoint
formulas while keeping the details of the reconstructions separate.

The bus argument here is the **state**, not the token or environment.
For K-valued fields see `TrayBed` (incoming soft metric), `OutBed`
(outgoing), `NomNow` (current nomination), `NomNext`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Stage

/-- Reconstruction of the nomination field (for a stage after stage zero);
also supplies the two masks used on main in preparing it. -/
class Archive [Request] [Design] [Forecast] [Block] where
  nominal : Input → Bus → Cloth ℝ
  upper : Input → Bus → (Fin 4 → ℝ) → ℝ
  lower : Input → Bus → (Fin 4 → ℝ) → ℝ

/-- Reconstruction of the bed, i.e., soft metric. Also for raw convergence. -/
class Home [Request] [Design] [Forecast] [Block] where
  bed : Input → Bus → Cloth ℝ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
