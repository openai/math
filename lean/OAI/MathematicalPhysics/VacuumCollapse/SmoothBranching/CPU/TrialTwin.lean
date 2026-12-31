module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecTwin

/-!
# Twin session for comparing nearby tickets

To prove coherence of e.g. wire recipes across adjacent plates, we
can appeal to their computability in FEAS (Vn–Vo). Use
`letI := Session.twin h`. The scale in this session is definitionally
the scale at which we wanted to prove coherence. By `Exec.Twin`,
in the blank workload in this session, feasibility at high precision means
moderate + coherence.

* Some convenience wrappers specializing to this scale: `twin_put`,
  `twin_get`, `twin_const`.
* Provide feasible trials for these arguments. `AlivePlate.feasible`
  for adjacent plates.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

open Ultra Feas Param

variable [Scale]

section
open scoped Ultra.Grow
variable (h : Huge TicketLvl hh⁻¹)
variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

/-- Get coherence from feasibility. -/
lemma twin_get (x : Family (Bool → E))
    (hx : letI := Session.twin h; Comp (plan .high) blank (x side)) :
    ‖x false - x true‖ ≺[powb] 1 := by
  let := Session.twin h
  let : Point := ⟨0⟩
  have r := Comp.twin (plan .high) (Session.twin_full h) x hx
  rw [Precision.high_poly] at r
  exact r

/-- Provide a feasible input from bounds and coherence. -/
lemma twin_put (x : Family (Bool → E)) (b : ‖x false‖ ≲[powb] 1)
    (d : ‖x false - x true‖ ≺[powb] 1) :
    letI := Session.twin h; Comp (plan .high) blank (x side) := by
  let := Session.twin h
  refine Comp.of_twin (plan .high) (Session.twin_full h) x (fun _ => ?_) (fun _ => ?_)
  · rw [Precision.high_poly]; exact b
  · rw [Precision.high_poly]; exact d

lemma twin_const (x : Family E) (b : ‖x‖ ≲[powb] 1) :
    letI := Session.twin h; Comp (plan .high) blank x := by
  let := Session.twin h
  refine Comp.full_fixed (P := plan .high) (Session.twin_full h) (fun _ => ?_)
  rw [Precision.high_poly]
  exact b

lemma twin_get_real (x : Hy (Bool → ℝ))
    (hx : letI := Session.twin h; Comp (plan .high) blank (x side)) :
    x false - x true ≺[powb] 1 := by
  have r := twin_get h x hx
  simp only [Real.norm_eq_abs] at r
  ugrow [r]

lemma twin_put_real (x : Hy (Bool → ℝ)) (b : x false ≲[powb] 1)
    (d : x false - x true ≺[powb] 1) :
    letI := Session.twin h; Comp (plan .high) blank (x side) := by
  refine twin_put h x b.abs ?_
  simp only [Real.norm_eq_abs]
  ugrow [d]

lemma twin_const_real (x : Hy ℝ) (b : x ≲[powb] 1) :
    letI := Session.twin h; Comp (plan .high) blank x :=
  twin_const h x b.abs

end

variable [Cal.Device]

lemma AlivePlate.atSide {p : Hy (Bool → Plate)}
    (hf : AlivePlate (p false)) (ht : AlivePlate (p true)) [Point] :
    AlivePlate (p side) := by
  rcases side_cases with e|e
  · exact hf.congr (e.mono fun e => congrArg p e.symm)
  · exact ht.congr (e.mono fun e => congrArg p e.symm)

lemma AliveYear.yearHere [Cal.DeviceOK] {y : Hy ℕ} (h : AliveYear y) :
    letI := Session.twin h.huge_ticket; YearHere blank y := by
  let := Session.twin h.huge_ticket
  have b : ↑y ≲[CPU.sub] 1 := (h.same_year.1.mono level_le_sub).trans h.ok.L_sub.1
  exact ⟨fun _ => h, (twin_const_real _ ↑y (b.mono sub_le_powb)).safe⟩

variable [Cal.Program] [Built]

lemma Trial.Live.atSide {t : Hy (Bool → Trial)}
    (hf : Live (t false)) (ht : Live (t true)) [Point] : Live (t side) := by
  rcases side_cases with e|e
  · exact hf.congr (e.mono fun e => congrArg t e.symm)
  · exact ht.congr (e.mono fun e => congrArg t e.symm)

lemma Trial.On.atSide {t : Hy (Bool → Trial)} {y : Hy ℕ}
    (hf : On (t false) y) (ht : On (t true) y) [Point] : On (t side) y := by
  rcases side_cases with e|e
  · exact hf.congr (e.mono fun e => congrArg t e.symm) (.of_forall rfl)
  · exact ht.congr (e.mono fun e => congrArg t e.symm) (.of_forall rfl)

variable [Cal.DeviceOK] [Cal.ProgramOK]

lemma Trial.Close.feasible {t : Hy (Bool → Trial)}
    (hc : Close (t false) (t true)) (hf : Live (t false)) (ht : Live (t true)) :
    letI := Session.twin hf.huge_ticket; Feasible .high blank (t side) := by
  let h := hf.huge_ticket
  let := Session.twin h
  have g : ∀ [Point], Active blank → Live (t side) := fun _ => hf.atSide (t := t) ht
  let : Point := ⟨0⟩
  have c := hf.costs .high
  have le : (plan .high).poly ≤ powb := Precision.le_powb .high
  refine ⟨g, ⟨fun _ => Session.twin_full h, fun a => (g a).tiny, fun a => (g a).h_pos,
    fun a => (g a).big, fun a => (g a).wide, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact twin_put_real h (fun b => (t b).req.h) (c.h.1.mono le) hc.h
  · exact twin_put_real h (fun b => (t b).req.alpha1) (c.alpha1.mono le) hc.alpha1
  · exact twin_put_real h (fun b => (t b).req.pin) (c.pin.mono le) hc.pin
  · exact fun n => twin_put_real h (fun b => (t b).req.slip n)
      ((c.slip n).1.mono le) (hc.slip n)
  · exact fun i => twin_put_real h (fun b => (t b).req.tilt i)
      ((c.reqTilt i).mono le) (hc.reqTilt i)
  · exact fun k => twin_put_real h (fun b => (t b).wave k) ((c.wave k).1.mono le) (hc.wave k)
  · exact fun k => twin_put_real h (fun b => (t b).N k) ((c.N k).1.mono le) (hc.N k)
  · exact fun k => twin_put_real h (fun b => (t b).Q k) ((c.Q k).mono le) (hc.Q k)
  · exact fun {e} he => twin_put_real h (fun b => ((t b).focus e).shift)
      ((c.shift he).mono le) (hc.shift he)
  · exact fun {e} he => twin_put_real h (fun b => ((t b).focus e).dil)
      ((c.dil he).mono le) (hc.dil he)
  · exact fun {e} he => twin_put h (fun b => (t b).tilt e)
      ((c.tilt he).mono le) (hc.tilt he)

variable [Annual] [AnnualOK]

lemma AlivePlate.feasible {p : Hy (Bool → Plate)}
    (hf : AlivePlate (p false)) (ht : AlivePlate (p true))
    (he : Ev (cal.Adj (p false) (p true))) :
    letI := Session.twin hf.year.huge_ticket
    Trial.Feasible .high blank (actual (p side)) :=
  (hf.close ht he).feasible (t := fun b => actual (p b)) hf.live ht.live

lemma AlivePlate.feasible_aux {p : Hy (Bool → Plate)}
    (hf : AlivePlate (p false)) (ht : AlivePlate (p true))
    (he : Ev (cal.Adj (p false) (p true))) :
    letI := Session.twin hf.year.huge_ticket
    Trial.Feasible .high blank (aux (p side)) :=
  (hf.aux_close ht he).feasible (t := fun b => aux (p b)) hf.aux_live ht.aux_live

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
