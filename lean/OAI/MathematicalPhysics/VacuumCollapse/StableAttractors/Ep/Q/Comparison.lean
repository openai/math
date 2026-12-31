module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Render
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear

/-!
# Comparing signals

Physical signals in the pair experiment are dark at nominal, up to
very small errors. At a sharply perturbed input (a **line** perturbation,
not a nonlinear solution), they resolve launch responses after the
changes of polarization frames. Here all statements are single-session.

* Calibration and clean filtration: `Launch.dark_wake`, `dimmed_wake`.
* Nominal interference, backwards datum, and tail: `Dark.nominal`.
* `Ticket`s: signals identified at print time zero. `triple_ticket`
  sees the measured column of the reduced symbol.
* `Edge`: short-interferometer comparison. In transporting a change
  of emission frame by conjugation, a derivative is really the
  **operator** derivative (`leibniz` applied in `adjust_defect`).
  `edge_ticket` sees the final mismatch column on the backwards
  datum (returned to time zero).

`Ticket.read` in
`Q.Detection` finishes the argument.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open scoped Price VDom

open Set PS Packet ER Fifth
open scoped Matrix.Norms.Elementwise
open scoped Accelerate FastAdditive FastComplex EstAuto MatrixEst MatrixEntries Auto

-- See Ground

attribute [-instance] instTopologicalSpaceMatrix

variable [Epoch]

/-- Additional inputs for sharp perturbations. -/
class Sharp : Prop extends Ready, ResetKit where
  print : PrintKit
  clean : CleanKit

attribute [local instance] Sharp.print

variable {P : Probe} {prev : Bool} {i : ℋ ℤ} {f : ℋ LF} {h : ℋ TenF}
variable {ι : Type} [Fintype ι]
variable {m n d : ℝ} {y : ℋ (X 3)} {w : ℋ Z3} {t : ℋ ℝ}

/-! ## Two normalizations of the experiment -/

/-- The line sampling at which we propagate sharp physical information. -/
def reach [Cur] : ℝ := planGain⁻¹ * printGain

omit [Epoch] in
lemma reach_zero [Cur] (l : LF) : printLine l 0 = 0 := by simp [printLine]

lemma reach_input [Cur] (h : TenF) :
    printLine (linLowLF h) reach = input h := by
  have : printGain ≠ 0 := (Real.rpow_pos_of_pos K.pos 10).ne'
  rw [printLine, reach, mul_div_cancel_right₀ _ this]
  rfl

lemma reach_mag : K.Mag (-v + 10) reach :=
  planGain_mag.inv.mul (K.pow_mag 10)

/-- Regularity of the arc for launches, generators etc. -/
lemma drive_input [PrintKit] (hh : Clean h) : Drive (printLine (linLowLF h)) :=
  ⟨fun _ ht => PrintKit.line (PrintKit.clean_dir hh) ht, PrintKit.line_plot (PrintKit.clean_dir hh)⟩

lemma good_input [Ladder] [PrintKit] (hh : Clean h) : Good (input h) := by
  simp only [← reach_input]
  exact (drive_input hh).good _ (reach_mag.bd.mono (by price))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Economic analytic expansion in one direction (Plot instead of actual differentiation). -/
structure Trial (h : ℋ TenF) (g : ℋ (LF → E)) : Prop where
  plot : K.Plot .arc (fun t => g (printLine (linLowLF h) t))
  bd (t : ℋ ℝ) (ht : K.Bd 0 t) : K.Bd 60 (g (printLine (linLowLF h) t))

namespace Trial
variable {g : ℋ (LF → E)} (hg : Trial h g)
include hg

lemma map {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L : E →L[ℝ] E') : Trial h (fun f => L (g f)) :=
  ⟨hg.plot.map L, fun _ ht => by estonly [hg.bd _ ht]⟩

variable [Ladder]

lemma lip : K.Bd (-v + 70) (g (input h) - g 0) := by
  have hd := hg.plot.lip hg.bd (reach_mag.bd.mono (by price)) Scale.Bd.zero
    (by simpa using reach_mag.bd)
  simp only [reach_zero, reach_input] at hd
  exact hd.mono (by price)

lemma expansion :
    K.Bd (-2*b) (g (input h) - (g 0 + planGain⁻¹ • printVar (linLowLF h) g)) := by
  have hd := hg.plot.linear hg.bd reach_mag.bd (by price)
  simp only [reach_zero, reach_input] at hd
  simp only [printVar, smul_smul, ← sub_sub]
  exact hd.mono (by price)

end Trial
end

variable {D : Labels} {u : ℋ (PlaneV ι)} in
lemma Sup.zoom (hu : Sup D m u) (le : -v + m ≤ n) : Sup D n (planGain⁻¹ • u) :=
  fun y hy => (inv_planGain.smul (hu y hy)).mono le

/-! ## Calibration -/

-- Clean filtration costs on nominal and slightly perturbed metric, respectively.

@[price_unfold] def dark := -1.9*b
@[price_unfold] def dimmed := -1.75*b

variable [Ladder]

lemma dark_filters [Sharp] : Filters 0 dark :=
  ⟨_, Sharp.clean.nominal20.toEulerClean, by price⟩

lemma dimmed_filters [Sharp] (hh : Clean h) : Filters (input h) dimmed :=
  ⟨_, (Sharp.clean.line (by price) (by price) inv_planGain hh).toEulerClean, by price⟩

/-- Block of launching symbol. -/
abbrev piece [Cur] (ρ : ι → BIndex) (P : Probe) (prev : Bool) (i : ℤ) (f : LF) :=
  fun w => (ink P prev i f w).submatrix ρ id

/-- Physical part of a wake. -/
abbrev ray [Cur] (P : Probe) (prev : Bool) (i : ℤ) (f : LF) :=
  sel .y (wake P prev i f)

/-- Combined profile. -/
abbrev both [Cur] (P : Probe) (i : ℤ) (f : LF) :=
  wake P false i f + wake P true i f

omit [Ladder] in
lemma dressed_both [Cur] (P : Probe) (i : ℤ) (f : LF) :
    dressed P i f (both P i f) = pair P i f :=
  dressed_add ..

namespace Launch
variable [Sharp] (P prev)

omit [Ladder] in
lemma cal (i : ℋ ℤ) : Aim.Nominal (aimQ P prev) .Q 0 i :=
  (report P prev).early (by decide) i

omit [Ladder] in
lemma response : Aim.Response (aimQ P prev) .Q :=
  ScreenKit.response (aims P prev) (by decide)

variable (i)

lemma sel_init (ρ : ι → BIndex) (hf : Good f) :
    Silent Y (part (sel ρ (wake P prev i f)) (timeQ prev) -
      (route P).T (timeQ prev) (piece ρ P prev i f) (payload P prev)) := by
  intro y hy
  refine ((init P prev i hf).sel ρ _ hy).congr ?_
  evt []
  unfold sel launched
  rw [Pi.sub_apply, map_sub, Route.row_T]
  rfl

lemma filter (hf : Good f) (hq : Filters f n)
    (ha : Bound P (timeQ prev) n (piece .c P prev i f)) :
    Filtered P i f (wake P prev i f) n :=
  (tracks P prev i hf).filtered hq
    ((sel_init P prev i .c hf).sup.strip
      (((payload_on P prev).sup.T ha (launch P prev).safe).mono (by price)))

lemma constraint : Bound P (timeQ prev) dark (piece .c P prev i 0) :=
  fun _ hw => ((cal P prev (emit prev i)).constraint hw.zone).mono (by price)

lemma dark_wake : Filtered P i 0 (wake P prev i 0) dark :=
  filter _ _ _ zero_good dark_filters (constraint P prev i)

variable {P prev} in
lemma trial (ρ : ι → BIndex) (hh : Clean h) (hw : Cell P (timeQ prev) w) :
    Trial h (fun f => piece ρ P prev i f w) := by
  have main : Trial h (fun f => ink P prev i f w) :=
    ⟨plot i (drive_input hh) hw, fun _ ht =>
      (stamp P prev i ((drive_input hh).good _ ht)).bound _ hw⟩
  exact main.map (submatrixL ρ id)

/-- Constraint first variation is small; thus we retain enough filtration. -/
lemma dimmed_wake (hh : Clean h) : Filtered P i (input h) (wake P prev i (input h)) dimmed := by
  refine filter _ _ _ (good_input hh) (dimmed_filters hh) (fun w hw => ?_)
  have hd : K.Bd (-0.065*b)
      (printVar (linLowLF h) (fun f => piece .c P prev i f w)) :=
    (asym_bd ((response P prev).constraint (emit prev i) hh hw.zone) :)
  have hr := ((constraint P prev i w hw).mono (show dark ≤ dimmed by price)).add
    ((inv_planGain.smul hd).mono (by price))
  simpa only [sub_add_cancel] using (((trial i .c hh hw).expansion.mono (by price)).add hr)

abbrev echo [Cur] (P : Probe) (prev : Bool) :=
  if P.trip && !prev then 0 else payload P prev

/-- On the nominal metric the launched physical signal equals the echo (up to negligible). -/
lemma nominal :
    Sup Y n ((route P).T (timeQ prev) (piece .y P prev i 0) (payload P prev) - echo P prev) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := if P.trip && !prev then 0 else 1
  have hb : Blank P (timeQ prev) (piece .y P prev i 0 - (fun _ => A)) :=
    fun _ hw => (cal P prev (emit prev i)).physical hw.core
  have hp := payload_on P prev
  have ht := (launch P prev).safe
  apply Sup.trans (by simpa only [Route.T_sub_left] using (hb.T hp.sup ht).sup)
  intro y hy
  refine (hp.constant_T ht hy (Scale.const_m A) n).congr ?_
  evt []
  rw [Pi.sub_apply]
  unfold echo A
  split <;> simp

lemma dark_init :
    Sup Y n (part (ray P prev i 0) (timeQ prev) - echo P prev) :=
  (sel_init P prev i .y zero_good).sup.trans (nominal P prev i)

/-- First order response, to tolerance `-v + d` allowing some error on the symbol. -/
lemma respond (hh : Clean h) (lo : -2*b ≤ -v + d) {a : ℋ (Sym3 (Fin 2) (Fin 2))}
    (ha : Bound P (timeQ prev) d ((aimQ P prev).dPhys (emit prev i) (linLowLF h) - a)) :
    Sup Y (-v + d) (part (ray P prev i (input h)) (timeQ prev) -
      (echo P prev + planGain⁻¹ • (route P).T (timeQ prev) a (payload P prev))) := by
  have hb : Bound P (timeQ prev) (-v + d)
      (piece .y P prev i (input h) - (piece .y P prev i 0 + planGain⁻¹ • a)) := by
    intro w hw
    have ha' : K.Bd d (printVar (linLowLF h) (fun f => piece .y P prev i f w) - a w) := ha w hw
    refine (((trial i .y hh hw).expansion.mono lo).add (inv_planGain.smul ha')).congr ?_
    evt []
    rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_sub]
    abel
  have hs := (payload_on P prev).sup.T hb (launch P prev).safe
  simp only [add_zero, Route.T_sub_left, Route.T_add_left, Route.T_smul_left] at hs
  refine (sel_init P prev i .y (good_input hh)).sup.trans (hs.trans ?_)
  simpa only [add_sub_add_right_eq_sub] using! nominal P prev i

lemma triple_prev (hf : Good f) (hp : P.trip = true) (ht : Safe P t) :
    Silent Y (part (ray P true i f) t) := by
  suffices hs : Silent Y (part (wake P true i f) t) from hs.sel .y
  apply (tracks _ _ _ hf).negl (.launch ht true)
  simpa [launched, payload, hp, Route.T_zero] using init P true i hf

lemma dark_edge (hp : P.trip = false) :
    Sup Y dark (part (ray P prev i 0) (timeQ prev) - payload P prev) := by
  simpa [echo, hp] using dark_init (n := dark) P prev i

end Launch

/-! ## Nominal interference and darkness -/

abbrev doubleRay [Cur] (P : Probe) (i : ℤ) (f : LF) := sel .y (both P i f)

/-- Physical profile of `back`. -/
abbrev undisturbed [Cur] (P : Probe) := sel .y (back P)

section
omit [Ladder]

lemma prev_edge [Cur] (hp : P.trip = false) :
    payload P true = part (undisturbed P) (-Δ) := by
  simp only [payload, hp, Bool.false_eq_true, ite_false, ite_true]; rfl

lemma now_edge [Cur] (hp : P.trip = false) : payload P false = -seedP P := by
  simp [payload, hp]

def shortHop (t : ℋ ℝ) := Ev (t ∈ uIcc (-Δ) 0)

end

variable [Sharp]

lemma shortHop.safe (P : Probe) (ht : shortHop t) : Safe P t :=
  (launch P true).safe.segment (launch P false).safe ht

omit [Ladder] in
lemma shortHop.core (ht : shortHop t) : Core t :=
  (Core.launch true).segment (Core.launch false) ht

lemma shortHop.test (P : Probe) (ht : shortHop t) :
    Tested .y P Y 0 0 dark t (undisturbed P) :=
  (Back.filtered P dark_filters).test_y (ht.safe P) ht.core

/-- Comparing a model `u` to the previous solution. -/
lemma carry_prev {u : ℋ (Profile (Fin 2))}
    (prev : Filtered P i f (wake P true i f) m) (le : m ≤ n)
    (test : ∀ t : ℋ ℝ, shortHop t → Tested .y P Y i f n t u)
    (before : Sup Y n (part (ray P true i f) (-Δ) - part u (-Δ))) :
    Sup Y n (part (ray P true i f) 0 - part u 0) :=
  TestedOn.phys (u := ray P true i f - u) (t := 0) (s := -Δ) (fun t (ht : shortHop t) =>
    ((prev.test_y (ht.safe P) ht.core).mono le).sub (test t ht)) before

omit [Ladder] in
lemma nominal_gen (i : ℋ ℤ) : Ev (diagonal .y i 0 = Gap.base 1) := by
  evt [FilmKit.data] with data
  unfold diagonal gen current
  rw [data.base]
  rfl

namespace Dark
variable (P i)

lemma edge_prev (hp : P.trip = false) :
    Sup Y dark (part (ray P true i 0) 0 - seedP P) := by
  refine Sup.trans (carry_prev (u := undisturbed P)
    (Launch.dark_wake P true i) le_rfl ?_ ?_) (Back.phys_init P).sup
  · intro t ht
    have hu := ht.test P
    refine ⟨hu.safe, hu.good, hu.joint, hu.defect.congr ?_⟩
    evt [nominal_gen i] with he
    rw [he]; rfl
  · refine (Launch.dark_edge P true i hp).congr ?_
    evt []
    rw [prev_edge hp]; rfl

/-- Physical cancellation at print time zero. -/
lemma now : Sup Y dark (part (doubleRay P i 0) 0) := by
  change Sup Y dark (part (ray P false i 0) 0 + part (ray P true i 0) 0)
  cases hp : P.trip
  · refine ((Launch.dark_edge P false i hp).add (edge_prev P i hp)).congr ?_
    evt []
    rw [now_edge hp, show timeQ false = 0 from rfl]
    abel
  · have hs := Launch.dark_init (n := dark) P false i
    simpa [Launch.echo, hp] using! hs.add
      (Launch.triple_prev P i zero_good hp (launch P false).safe).sup

lemma late (leg : Leg P probeEnd t) : Joint Y t dark (both P i 0) := by
  have hu := (Launch.dark_wake P false i).add (Launch.dark_wake P true i)
  exact hu.toTracks.recharge leg (hu.detect le_rfl (by price) (now P i))

open Filter Topology

def closeTime [Cur] (i : ℤ) (a : X 4) := clock i (a 0) - probeEnd + 2

def fade [Cur] (i : ℤ) (a : X 4) := Real.smoothTransition (closeTime i a)

omit [Ladder] [Sharp] in
lemma fade_sym (i : ℋ ℤ) (a : ℋ (X 4)) : K.Sym 0 0 (fade i) a := by
  simp only [Scale.Sym, Real.rpow_zero]
  apply Gauge.Drift.smoothTransition
  unfold closeTime clock
  refine .add (.sub (.sub ?_ (.const _)) (.const _)) (.const _)
  exact Gauge.Drift.id.clm (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ)

/-- Darkness estimate for the combined wave on a detection tail. -/
theorem nominal (i : ℋ ℤ) : (workV 35).Band root eps0 (-1.8*b) (tail P i) := by
  refine (light_of_variable_cap (d := workV 35) ?_).band
  intro a ha
  by_cases h : Ev (closeTime i a < 0)
  · refine ⟨q, by price, le_rfl, Gauge.Sym.zero.congr ?_⟩
    evt [h]
    have hc : Continuous (closeTime i) := by unfold closeTime clock; fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with x hx
    change Real.smoothTransition (closeTime i x) • _ = 0
    rw [Real.smoothTransition.zero_of_nonpos hx.le, zero_smul]
  have ht : Ev (probeEnd - 2 ≤ toPrint false i a 0) := by
    evt [Ev.not_iff.mpr h, time_rel i a] with h1 h2
    unfold closeTime at h1
    linarith only [h1, h2]
  unfold tail
  simp only [← dressed_both]
  rcases states P ha (i := i) (by
    evt [ht, (flight P).late 2] with h1 h2
    linarith only [h1, h2, Δ_pos]) with hs | ⟨ℓ, pt⟩
  · refine ⟨q, by price, le_rfl, Gauge.Sym.zero.congr ?_⟩
    evt [hs.rest 0 (both P i 0)] with hs
    filter_upwards [hs] with x hx; simp [hx]
  · refine ⟨ℓ, pt.lower, pt.upper, ?_⟩
    change K.Sym _ _ (fun x => fade i x • _) _
    have leg : Leg P probeEnd (toPrint false i a 0) :=
      ⟨(terminal P).safe, pt.safe, by vdom [ht]⟩
    estonly [pt.lower, pt.sym zero_good (late P i leg), fade_sym i a]

end Dark

/-! ## Sharp initial signal at session time zero -/

/-- Bounds carried forward to the detector.

`g` is the *target* exponent of a coefficient we want to read. We
launched its signal with overall factor `planGain⁻¹` (the size of the
sharp variation). The `0.03*q` is slack allowed in the preliminary
bound; this will not need to be propagated back as a loss on the read.
-/
structure Ticket (P : Probe) (i : ℋ ℤ) (h : ℋ TenF) (g : ℝ) (W : ℋ Pol) : Prop where
  clean : Clean h
  floor : -0.448 ≤ g
  now : Sup Y (-v + g + 0.03*q) (part (doubleRay P i (input h)) 0)
  center : K.Bd (-v + g) (doubleRay P i (input h) (0, 0) - planGain⁻¹ • W)

/-- The ticket criterion in terms of a signal symbol acting on the seed. -/
lemma ticket (hh : Clean h) {g : ℝ} (hg : -0.448 ≤ g)
    {a : ℋ (Sym3 (Fin 2) (Fin 2))} (ha : Stamp P 0 (g + 0.03*q) a)
    (he : Sup Y (-v + g) (part (doubleRay P i (input h)) 0 -
      planGain⁻¹ • (route P).T 0 a (seedP P))) :
    Ticket P i h g ((a ((route P).center 0)).mulVec (Pi.single (index P) 1)) := by
  have ht : Safe P 0 := (launch P false).safe
  refine ⟨hh, hg,
    (he.mono (by price)).strip (((seed_on P).sup.T ha.bound ht).zoom (by price)), ?_⟩
  have hc := (seed_on P).center_T ha ht origin
  refine ((he 0 origin).add ((inv_planGain.smul hc).mono (by price))).congr ?_
  evt []
  rw [smul_sub, Pi.sub_apply, Pi.smul_apply, sub_add_sub_cancel]
  simp [seedP, seed_origin, part]

abbrev reduced [Cur] (P : Probe) (prev : Bool) (i : ℤ) (h : TenF) :=
  (aimQ P prev).red .Q (emit prev i) (linLowLF h)

abbrev frame [Cur] (i : ℤ) (h : TenF) :=
  reset q i (linLowLF h) 1

variable (P prev i) in
lemma Launch.sharp_stamp (hh : Clean h) {e : ℝ} (lo : -0.44 ≤ e) (hi : e ≤ 10)
    (sz : SZ e (emit prev i) (linLowLF h)) :
    Stamp P (timeQ prev) (e + 0.001*q) (reduced P prev i h) := by
  intro w hw
  exact asym_mono ((response P prev).sharp (emit prev i) hh lo hi sz hw.core) cap_le_costs le_rfl

/-- Triple: see the first column of the reduced symbol, as there's no reset term. -/
theorem triple_ticket (hp : P.trip = true) (hh : Clean h) {e : ℝ}
    (lo : -0.44 ≤ e) (hi : e ≤ 10)
    (sz : SZ e i (linLowLF h)) :
    Ticket P i h (max (e - 0.02*q) (-0.448))
      ((reduced P false i h ((route P).center 0)).col 0) := by
  have hz : index P = 0 := by cases P <;> simp [Probe.trip, index] at hp ⊢
  have hr : e + 0.001*q ≤ max (e - 0.02*q) (-0.448) + 0.03*q := by price
  have hd : -2*b ≤ -v + max (e - 0.02*q) (-0.448) := by price
  simp only [← Matrix.mulVec_single_one, ← hz]
  refine ticket hh
    (le_max_right (e - 0.02*q) (-0.448))
    ((Launch.sharp_stamp P false i hh lo hi sz).mono hr) ?_
  have h₂ := Launch.triple_prev P i (good_input hh) hp (launch P false).safe
  refine ((Launch.respond P false i (a := reduced P false i h) hh hd ?_).add h₂.sup).congr ?_
  · intro w _
    refine Scale.Bd.zero.congr ?_
    evt []
    rw [Pi.sub_apply, reduced, Aim.red, ite_eq_left (by simp [aimQ, hp]), sub_zero, sub_self]
  · evt []
    rw [Launch.echo, ite_eq_left (by simp [hp]), zero_add, sub_add_eq_add_sub,
      show payload P false = seedP P by simp [payload, hp]]
    rfl

/-! ## Matching the physical waves at a short edge -/

/-- Tolerance for this comparison. -/
@[price_unfold] def matchPrice := -v + (-0.439)

/-- Edge: to tolerance, see `a`, if it's close to the reset; indeed the reduced
component is small and we have `respond`. -/
lemma Launch.edge_sharp (hp : P.trip = false) (hh : Clean h)
    (sz : SZ (-0.44) (emit prev i) (linLowLF h))
    {a : ℋ (Sym3 (Fin 2) (Fin 2))}
    (ha : Bound P (timeQ prev) (-1) (a - slice (frame (emit prev i) h) 0)) :
    Sup Y matchPrice (part (ray P prev i (input h)) (timeQ prev) -
      (payload P prev + planGain⁻¹ • (route P).T (timeQ prev) a (payload P prev))) := by
  have hc : Bound P (timeQ prev) (-0.439) ((aimQ P prev).dPhys (emit prev i) (linLowLF h) - a) := by
    intro w hw
    have hs := (sharp_stamp P prev i hh le_rfl (by norm_num) sz).bound w hw
    refine ((hs.mono (by price)).sub ((ha w hw).mono (by price))).congr ?_
    evt []
    rw [reduced, Aim.red, ite_eq_right (by simp [aimQ, hp]), Pi.sub_apply]
    exact sub_sub_sub_cancel_right ..
  have he : ¬ (P.trip && !prev) := by simp [hp]
  simpa only [echo, ite_eq_right he] using! respond P prev i hh (by price) hc

namespace Edge
open Gap

section
omit [Sharp]

lemma tube_focus (P : Probe) (ht : shortHop t) :
    Focus t (fun t => ∀ w : ℋ Z3, Cell P t w → tube P (timed t w)) := by
  intro r hr w hw
  simp only [tube, timed, X.tail_cons, X.cons_zero]
  refine ⟨hw.x.mono (by price), hw.k.mono (by price), ?_⟩
  have he : Ev (|r - t| ≤ 0.01) := by vdom [hr]
  unfold shortHop at ht
  evt [he, ht]
  rw [uIcc_of_le (neg_nonpos.mpr Δ_pos.le)] at ht
  rw [abs_le] at he
  constructor <;> linarith only [he, one_le_Δ, ht.1, ht.2]

variable {S : ℋ Symb} (test : Test h i P S d)
include test

lemma Test.focus (ht : shortHop t) : Focus t (fun t => Seal P t 200 S) := by
  intro r hr w hw
  refine asym_mono (test.sym (tube_focus P ht r hr w hw)) ?_ le_rfl
  rintro (j|j)
  · change 2*l ≤ xCost; price
  · change -q + 2*l ≤ kCost; price

lemma Test.initial :
    Bound P (-Δ) (-1) (slice S (-Δ) - slice (frame (i - 1) h) 0) := by
  intro w hw
  simpa [timed] using! test.start ((tube_focus P left_ev).here w hw) (Ev.all rfl)

end

/-- Perturbed physical diagonal generator. -/
abbrev G [Cur] (i : ℤ) (h : TenF) := diagonal .y i (input h)

section
variable (ht : shortHop t)
include ht

lemma focus_wave (P : Probe) : Focus t (fun t => Joint Y t 0 (undisturbed P)) :=
  fun _ hr => ((Back.reg P).joint ((ht.safe P).move (hr.mono (by price)))).sel .y

lemma gen_seal (P : Probe) (i : ℋ ℤ) (hf : Good f) : Seal P t q (diagonal .y i f) := by
  obtain ⟨_, st⟩ := (ht.safe P).station
  exact ((st.seal_gen i hf).mono st.upper).block .y .y

variable (i) (hh : Clean h)
include hh

lemma trial (hw : Cell P t w) :
    Trial h (fun f => diagonal .y i f (timed t w)) := by
  obtain ⟨_, st⟩ := (ht.safe P).station
  have main : Trial h (fun f => gen i f (timed t w)) :=
    ⟨st.plot_gen i (drive_input hh) hw, fun r hr =>
      (asym_bd (st.seal_gen i ((drive_input hh).good r hr) _ hw)).mono (by price [st.upper])⟩
  exact main.map (submatrixL BIndex.y BIndex.y)

lemma difference (P : Probe) : Bound P t (-v + 70) (slice (G i h - base 1) t) :=
  fun _ hw => (trial i ht hh hw).lip.congr (by evt [nominal_gen i] with he; rw [he]; rfl)

lemma taylor (P : Probe) :
    Bound P t (-2*b) (slice (G i h - (base 1 + planGain⁻¹ • delta i h 1)) t) := by
  intro w hw
  refine (trial i ht hh hw).expansion.congr ?_
  evt [nominal_gen i] with he
  have e : delta i h 1 (timed t w) =
      printVar (linLowLF h) (fun f => diagonal .y i f (timed t w)) := by
    rw [delta, Pi.smul_apply, Scale.pcoeff_apply]
    rfl
  rw [he, ← e]; rfl

end

section
variable [Cur]

def interaction (c : ℝ) (U G S : Symbol ι ι) : Symbol ι ι :=
  c • bridge U G S - (G - U)

def adjust (P : Probe) (c : ℝ) (S : Symbol ι ι) (u : Profile ι) :=
  u + c • (route P).act S u

end

/-- Model for the previous solution, adjusting `undisturbed` by the evolving test. -/
abbrev model [Cur] (P : Probe) (S : Symb) :=
  adjust P planGain⁻¹ S (undisturbed P)

variable {S : ℋ Symb}

-- Small interaction by first order expansion and test equation.

lemma Test.interaction_bound (test : Test h i P S d) (hh : Clean h) (ht : shortHop t) :
    Bound P t matchPrice (slice (interaction planGain⁻¹ (base 1) (G i h) S) t) := by
  intro w hw
  have hp : K.Bd (-v + 70 + 200)
      (qScope.plan.prod 1 (G i h) S (timed t w) -
        qScope.plan.prod 1 (base 1) S (timed t w)) := by
    simp only [← Plan.prod_sub_left]
    change K.Bd _ (slice (plan.prod 1 (G i h - base 1) S) t w)
    simp only [prod_frozen]
    exact (difference i ht hh P).prod (test.focus ht).here.stamp.bound w hw
  have he := test.evolve ((tube_focus P ht).here w hw)
  refine (((inv_planGain.smul (he.sub (hp.mono (by price)))).mono (by price)).sub
    ((taylor i ht hh P w hw).mono (by price))).congr ?_
  evt []
  simp only [slice, timed, interaction, bridge, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_sub, smul_add, plan]
  abel

/-- The interaction symbol measures the defect incurred by adjustment. -/
lemma adjust_defect {U G S : ℋ (Symbol ι ι)} {u : ℋ (Profile ι)} {r : ℝ} {c : ℋ ℝ}
    (ht : Safe P t)
    (hu : Focus t (fun t => Joint Y t m u))
    (hS : Focus t (fun t => Seal P t n S))
    (hU : Seal P t d U) (hG : Seal P t d G) (hc : K.Bd r c)
    (hy : Y.has y) :
    K.Negl (
      (route P).defect G (adjust P c S u) (t, y) -
        (adjust P c S ((route P).defect U u) (t, y) +
          (route P).act (interaction c U G S) u (t, y))) := by
  have h := leibniz ht hu hS hU hG hy
  refine (hc.modt.smul_negl h).congr ?_
  have hs := hu.here.act hS.here ht
  evt [hu.here.reg hy, hs.reg hy] with hur hsr
  simp only [Route.defect_eq, adjust, interaction, Route.act_sub_left, Route.act_smul_left,
    Route.act_add, Route.act_smul, Pi.sub_apply, Pi.smul_apply, Pi.add_apply]
  rw [Route.diff_add _ hur (hsr.const_smul _), Route.diff_smul _ hsr]
  simp only [smul_sub]
  abel

namespace Test
variable (test : Test h i P S d) (hh : Clean h)
include test hh

/-- Physical stability test for the transported signal. -/
lemma tested (ht : shortHop t) :
    Tested .y P Y i (input h) matchPrice t (model P S) := by
  have hu := focus_wave ht P
  have hs := test.focus ht
  have safe := ht.safe P
  refine ⟨safe, good_input hh, fun _ hy => ?_, ?_⟩
  · unfold model adjust
    estonly [hu.here _ hy, hu.here.act hs.here safe _ hy, inv_planGain]
  · have hm := (hu.here.part.sup.T (test.interaction_bound hh ht) safe).mono
      (show _ ≤ matchPrice by price)
    have hd : Sup Y dark (part ((route P).defect (base 1) (undisturbed P)) t) :=
      (ht.test P).defect
    have hd' : Sup Y matchPrice
        (part (adjust P planGain⁻¹ S ((route P).defect (base 1) (undisturbed P))) t) :=
      (hd.mono (by price)).add ((hd.T hs.here.stamp.bound safe).zoom (by price))
    refine Sup.strip ?_ (hd'.add hm)
    intro y hy
    exact adjust_defect safe hu hs
      (gen_seal ht P 0 zero_good) (gen_seal ht P i (good_input hh)) inv_planGain hy matchPrice

/-- Previous launch carried to time zero. Here `test` has the correct initial data. -/
lemma edge_prev (hp : P.trip = false) (sz : SZ (-0.44) (i - 1) (linLowLF h)) :
    Sup Y matchPrice
      (part (ray P true i (input h)) 0 -
        (seedP P + planGain⁻¹ • (route P).T 0 (slice S 0) (seedP P))) := by
  refine (carry_prev (Launch.dimmed_wake P true i hh) (by price)
    (fun _ ht => test.tested hh ht) ?_).trans ?_
  · refine (Launch.edge_sharp (prev := true) (i := i) hp hh sz test.initial).congr ?_
    evt []
    rw [prev_edge hp]; rfl
  · have hz := (test.focus right_ev).here
    have hx : Silent Y (part (undisturbed P) 0 - seedP P) := Back.phys_init P
    refine (hx.sup.add ((hx.T hz.stamp.bound (launch P false).safe).sup.zoom
      (show -v + dark ≤ matchPrice by price))).congr ?_
    evt []
    rw [Route.T_sub, smul_sub, sub_add_sub_comm]
    rfl

/-- The combined physical profile carries the mismatch. -/
lemma both_launch (hp : P.trip = false) (before : SZ (-0.44) (i - 1) (linLowLF h))
    (now : SZ (-0.44) i (linLowLF h)) :
    Sup Y matchPrice
      (part (doubleRay P i (input h)) 0 -
        planGain⁻¹ • (route P).T 0 (slice (mismatch h i S) 0) (seedP P)) := by
  refine ((Launch.edge_sharp (prev := false) (i := i)
    (a := slice (frame i h) 0) hp hh now ?_).add (test.edge_prev hh hp before)).congr ?_
  · intro w _
    simp only [emit, Bool.false_eq_true, ite_false, sub_self]
    exact Scale.Bd.zero
  · evt []
    rw [sub_add_sub_comm, now_edge hp, show timeQ false = 0 from rfl]
    rw [← zero_sub (seedP P), Route.T_sub, Route.T_zero, smul_sub, smul_zero]
    rw [add_add_add_comm, sub_add_cancel, zero_add, zero_sub, neg_add_eq_sub,
      ← smul_sub, ← Route.T_sub_left]
    rfl

omit test in
lemma reset_stamp : Stamp P 0 2 (slice (frame i h) 0) := by
  let st := launch P false
  have hw : Canon.World st.patch.z.1 := by
    change K.Bd (-0.8*l) (X.cons 0 ((route P).center (timeQ false)).1)
    estonly [show K.Bd (-0.8*l) (0 : ℋ ℝ) from .zero, center_small P false]
  have hr := ResetKit.est (Or.inr rfl) hw le_rfl st.base
  exact (st.seal_of (hr.sym i (PrintKit.clean_dir hh) one_small)).stamp

-- Renew the symbol cost by the preliminary bound in `test`.

lemma mismatch_stamp : Stamp P 0 d (slice (mismatch h i S) 0) := by
  have hm : Stamp P 0 200 (slice (mismatch h i S) 0) :=
    (test.focus right_ev).here.stamp.sub ((reset_stamp hh).mono (by norm_num))
  exact hm.renew (fun _ hw => test.finish ((tube_focus P right_ev).here _ hw) (Ev.all rfl))

/-- The signal we want to read: the column of the mismatch at center. -/
theorem edge_ticket (hp : P.trip = false) (before : SZ (-0.44) (i - 1) (linLowLF h))
    (now : SZ (-0.44) i (linLowLF h)) :
    Ticket P i h (max (d - 0.02*q) (-0.434))
      ((mismatch h i S (point P)).mulVec (Pi.single (index P) 1)) := by
  have hl : d ≤ max (d - 0.02*q) (-0.434) + 0.03*q := by price
  have hm : matchPrice ≤ -v + max (d - 0.02*q) (-0.434) := by price
  exact ticket hh ((le_max_right _ _).trans' (by norm_num)) ((test.mismatch_stamp hh).mono hl)
    ((test.both_launch hh hp before now).mono hm)

end Test
end Edge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q
