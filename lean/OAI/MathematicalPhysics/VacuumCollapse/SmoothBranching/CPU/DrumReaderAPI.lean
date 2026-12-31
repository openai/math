module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCleanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderPoly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# The clean drum on reader input

Budgeted readers give voices and hence allow use of linear extensions
on the whole field. In particular we have polynomial dependence,
with no radius or time restriction on the output.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

open Stab Ultra Param
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable [Scale] {a : Hy ℝ} {m : Hy Fld}

lemma ReadCost.voice (h : ReadCost a m) {x : Hy (V 4)} :
    Voice (kReader - 2) a m x :=
  ⟨by upar, (h x).of_le (by upar), fun y _ => (h y).of_le (by upar)⟩

namespace CleanTicket
variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope] [DrumClean]
  {tk : Hy Station} (h : CleanTicket tk)
include h

lemma dstate_read (e : ReadCost a m) : Ev (dstateExtT tk m = dstateT tk m) := by
  apply Ev.mono _ (fun e => funext e)
  rw [ev_forall]
  intro x
  exact (h.dstate_ext (x := x) e.voice).mono fun g => g.eq_of_nhds

lemma dstate_poly : ReadPoly (dstateT tk) :=
  fun _ p => (p.1.map (dstateExtT tk)).congr fun t b => h.dstate_read (p.2 t b)

lemma dlin_read (e : ReadCost a m) : Ev (dlinExtT tk m = dlinT tk m) := by
  apply Ev.mono _ (fun e => funext e)
  rw [ev_forall]
  intro x
  exact (h.dlin_ext (x := x) e.voice).mono fun g => g.eq_of_nhds

lemma dlin_poly : ReadPoly (dlinT tk) :=
  fun _ p => (p.1.map (dlinExtT tk)).congr fun t b => h.dlin_read (p.2 t b)

lemma daccel_read (e : ReadCost a m) : Ev (daccelExtT tk m = daccelT tk m) := by
  apply Ev.mono _ (fun e => funext e)
  rw [ev_forall]
  intro x
  exact (h.daccel_ext (x := x) e.voice).mono fun g => g.eq_of_nhds

lemma daccel_poly : ReadPoly (daccelT tk) :=
  fun _ p => (p.1.map (daccelExtT tk)).congr fun t b => h.daccel_read (p.2 t b)

end CleanTicket

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
