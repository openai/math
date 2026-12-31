module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Glow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.LaunchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCkMarker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Write job scales

Cr, Ck9. The coat for the first leaf contains the whole page amplitude
variation; in particular it pays the necessary envelope penalty.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section
open scoped Ultra.UPar

open Ultra Param Cal Code Low Write Bridge

variable [Device] [WriterMap]

lemma Write.K_pos [Ribbons] [Playback] [UIdx] (k : ℤ) (l : Lane) (p : ℤ) :
    0 < K k l p :=
  Real.exp_pos _

omit [WriterMap] in
private lemma caps [UIdx] (k : ℤ) : h k ∈ Set.Ioc 0 1 :=
  ⟨cal.h_pos _, cal.h_le_one _⟩

omit [WriterMap] in
private lemma caps_dark (k : Hy ℤ) (l : Hy Lane) :
    Ev (darkScale k l ∈ Set.Ioc 0 1) := by
  filter_upwards [show Ev (0 ≤ 1 - ι) by upar] with _ h
  rw [darkScale]
  split
  · exact ⟨one_pos, le_rfl⟩
  · obtain ⟨p, u⟩ := caps k
    exact ⟨Real.rpow_pos_of_pos p _, Real.rpow_le_one p.le u h⟩

namespace Job

variable [Built] [WriterOK] [Scale] {k : Hy ℤ} {l : Hy Lane} (j : Job k l)
include j

lemma stamp : StampOn .write (jobGate k l) (cal.write k) :=
  ⟨⟨j.gate_mem, j.write⟩, j.kind.mono fun e => ite_eq_left e⟩

lemma wave_eq [Cal.Program] [Annual] [AnnualOK] :
    Ev (gateH (jobGate k l) (cal.write k) = h k) :=
  j.stamp.alive.gateH_eq (.of_forall (Or.inl (cal.year_write _))) j.bank

variable [Ribbons] [StampOK]

lemma time_cycle : Ev (cal.cycle (gateTime k l) = cal.write k) :=
  j.stamp.here (.refl _)

lemma unique {k' : Hy ℤ} {l' : Hy Lane} (j' : Job k' l')
    (e : Mic 0 (gateMark k l) (gateMark k' l')) :
    Ev (k = k' ∧ l = l') := by
  filter_upwards [j.stamp.apart j'.stamp.toStamp e, WriterOK.valid] with _ g w
  have hk : k = k' :=
    (cal.stackOfCycle_write k).symm.trans <|
      (congrArg _ g.2).trans (cal.stackOfCycle_write _)
  have hg : jobGate k' l = jobGate k' l' :=
    (congrArg (jobGate · l) hk.symm).trans g.1
  exact ⟨hk, congrArg Prod.snd (w.inj (cal.stackBank k') hg)⟩

variable [DeviceOK]

lemma time_lim : Lim (gateTime k l - start k) :=
  .trans (.of_ev_eq (j.time_cycle.mono fun e =>
    congrArg (fun i => gateTime k l - cal.time i) e.symm))
    (cycle_delay _)

variable [Playback] [Pitch] {p : Hy ℤ} {q : Hy ℝ}

protected lemma K (hq : PageExp k p q) :
    K k l p ≐[sub] hh ^ (-q) :=
  Pitch.page j.year hq j.time_lim

protected lemma inkScale (hp : Ev (p ∈ pages (dest k))) (hq : PageExp k p q) :
    inkScale k l p ≲[sub] hh ^ (q * S - 15) := by
  have w : Ev (0 ≤ q ∧ q ≤ 1) := by
    have ww := Pitch.window j.year hp hq
    simp only [Set.mem_Icc] at ww
    upar [ww]
  have amp := Pitch.amplitude (AliveStack.plate j.year)
    (.of_forall (K_pos ..)) (j.K hq) w
  have d : darkScale k l ≲[sub] 1 :=
    .of_le ((caps_dark ..).mono fun h => h.1.le) ((caps_dark ..).mono fun h => h.2)
  have b : h k ≲[sub] 1 :=
    .of_le (.of_forall (caps k).1.le) (.of_forall (caps k).2)
  have pay := (amp.1.mul d).mul b
  simp only [mul_one] at pay
  exact pay.trans (j.year.ok.rpow_le (by upar))

protected lemma coat (hp : Ev (p ∈ pages (dest k))) (hq : PageExp k p q) :
    coat k l p ≲[sub] hh ^ ((σE - (1 - q)) * S + 160) := by
  have s : Std YY (-(4 * aW + 12)) := by upar
  have pay := (j.inkScale hp hq).mul ((j.year.same_rpow s).1.mono level_le_sub)
  refine .trans (.of_ev_eq ?_) (pay.trans (.trans (.of_ev_eq ?_)
    (j.year.ok.rpow_le (show Ev (_ ≤ (q * S - 15) + -(4 * aW + 12)) by upar))))
  · exact .of_forall (by
      intro
      rw [coat, div_eq_mul_inv, ← Real.rpow_neg (caps k).1.le]
      rfl)
  · exact j.year.ok.pos.mono fun e => (Real.rpow_add e _ _).symm

end Job

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
