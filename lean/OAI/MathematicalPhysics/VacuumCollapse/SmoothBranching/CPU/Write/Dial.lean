module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Listen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Update
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Paint

/-!
# Reader at write terminals

Cr, Cs. `dial` is an additional localization map at the end of the job:
how the writer computes the terminal wire's field input from its own
field input. Thus two nested cutoffs, agreeing exactly with reading at
the terminal wire. Dark sensing is unaffected since the cutoffs are
one along the relevant bridges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param Cal Code Feas Low Pass

/-- Inner reader cutoff. -/
def dial [Device] : Hy (ℤ → Lane → Fld →ₗ[ℝ] Fld) :=
  fun k l => h k • wireRead (h k) (cal.time (cal.ending k l)) (start k)

class DialAPI [Device] [WriterMap] [Built] [Annual] [Paint] [Meter] : Prop where
  dial_cost [Scale] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l) {a : Hy ℝ} {m : Hy Fld}
    (hm : ReadCost a m) :
    ReadCost a (dial k l m)
  dial_exec [Session] {W : Work} {k : Var ℤ} (hk : PrintHere W k)
    {l : Hy Lane} (hl : Ev (l ∈ active)) {m : Var Fld}
    (hm : ReadExec .low W (start k) m) :
    ReadExec .low W (cal.time (cal.ending k l)) (dial k l m)
  dial_eq [Scale] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l)
    (i : Hy (Fin 4)) (m : Hy Fld) :
    Ev (dial k l m =
      Spec.wireReader (jobWire k l i) (cal.ending k l) (cal.yearOfStack k) (h k • m))
  dial_rd [Scale] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l)
    (i : Hy (Fin 4)) (n : Hy Fld) :
    Ev (dial k l (rd k l n) =
      Spec.wireReader (jobWire k l i) (cal.ending k l) (cal.yearOfStack k) n)
  listen_sensor [Scale] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l)
    (hd : Ev (l.2 ≠ none)) (m : Hy Fld) :
    Ev (listen k l m = Paint.sensor (actual (cal.label (cal.ending k l)))
      (jobGate k l) (cal.sense k l) (dial k l m))
  hear_sensor (k : Hy ℤ) (l : Hy Lane) (n : Hy Fld) :
    Ev (hear k l n = Paint.sensor (actual (cal.label (cal.ending k l)))
      (jobGate k l) (cal.sense k l) n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write
