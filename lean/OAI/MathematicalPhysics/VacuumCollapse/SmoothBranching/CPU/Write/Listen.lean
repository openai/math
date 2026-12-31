module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Tones
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBase

/-!
# Reader at writes

Cr, Cs. A writer program uses the normalized field over a window
starting well before the sensing cycle. We package this localization
map as `rd`.

We use dark telemetry `hear` also in the normalized variables,
writing `listen` for the same recipe in this use. Homogeneity and locality
give an exact change-of-variables identity. This enables calibrating
linear response to the physical field read by the writer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param Cal Feas Low Filter
open scoped Topology

/-- Read field localized to the writing job (dividing by wavelength). -/
def rd [Device] : Hy (ℤ → Lane → Fld →ₗ[ℝ] Fld) :=
  fun k l => writeRead (h k) (ear k l) (start k)

/-- Telemetry, used with normalized field inputs. -/
abbrev listen [Meter] : Hy (ℤ → Lane → Fld → ℝ) := hear

class ListenAPI [Device] [Meter] : Prop where
  valid_reads [Scale] {n : Hy Fld} (hn : ValidN n) {k : Hy ℤ} {l : Hy Lane} :
    Reads k l nCost n
  rd_cost [Scale] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l) {a : Hy ℝ} {n : Hy Fld}
    (hn : Reads k l a n) : ReadCost (a - 1) (rd k l n)
  rd_plateau [Scale] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l)
    {x : Hy (V 4)} (hx : Ev (rad (sp x) ≤ 0.131)) (ht : Lim (x 0 - start k)) (n : Hy Fld) :
    Ev (h k • (rd k l n) =ᶠ[𝓝 x] n)
  rd_exec [Session] {W : Work} {k : Var ℤ} (hk : PrintHere W k)
    {l : Hy Lane} (hl : Ev (l ∈ active)) {n : Var Fld} (hn : FieldExec W (start k) n) :
    ReadExec .low W (start k) (h k • (rd k l n))
  listen_cost [Scale] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l) (hd : Ev (l.2 ≠ none))
    {a : Hy ℝ} {m : Hy Fld} (hm : ReadCost a m) :
    listen k l m ≲[sub] hh ^ a
  listen_smul [Scale] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l) (hd : Ev (l.2 ≠ none))
    (c : Hy ℝ) (m : Hy Fld) :
    Ev (listen k l (c • m) = c * listen k l m)
  hear_listen [Scale] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l) (hd : Ev (l.2 ≠ none))
    (n : Hy Fld) :
    Ev (hear k l n = h k * listen k l (rd k l n))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write
