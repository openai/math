module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Ripple
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseRealizes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohPrelude
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.GasPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

/-!
# Metrics and regularity in cylinder coordinates

The setting for D13. We simultaneously allow a further approximation
of the corrected metric for the final smoothing step. We record symbol
bounds for the metrics on both cylinders and the chart change, including
a slight buffer around the cylinders (for localizations), and safety
for metric values.

* In punctured coordinates: macro `deck.g`, rough `raw.g`, and `actual`.
  The last is very close to the rough metric (can also be equal).
  Both have the same approximation `deck.g + wave / N`.
* Cylinder coordinates: these become `base`, `proto`, `hull` respectively
  (with conformal change). Unit derivative cost at macro; actual
  increment `jump` of size `1/N` with derivative cost N.
* Around the stick: normalized chart coefficients, and mapping
  offsets linearly up to sub-wavelength errors (`beam_close`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section

open scoped Dominance Price
open Cyl
open scoped Accelerate

attribute [local instance] Run.curr

/-- Inputs of the ray comparison theorem. -/
class Stage [Cut] [Run] where
  knob : ℋ (X 4)
  raw : ℋ Cell
  wave : ℋ Met
  actual : ℋ Met
  knob_ok : Ev (knob ∈ cube)
  ok : Realizes knob raw wave
  symm_raw : Ev (raw.g.Symm)
  symm_actual : Ev actual.Symm
  regular : Ev (Gear.Has per ↑(100*Cut.M) actual)
  close : Ev (Gear.Bd per ↑(100*Cut.M) (actual-raw.g) (N.val^(-(10:ℝ))))

class Cylinder where
  side : Side

/-- Regularity available for D13. -/
def high [Cut] := 20 * Cut.M

theorem high_large [Cut] : 1000 ≤ high :=
  (by decide : 1000 ≤ 20*10000).trans (Nat.mul_le_mul_left _ Cut.hM)

open Stage Cylinder

/-! ## Punctured estimates -/

section punctured
open scoped EO
variable [Cut] [Run] [Stage]

/-- Macro cell. In particular `deck.g` is the macro metric. -/
def deck : ℋ Cell := wheel knob

/-- Total metric increment in punctured coordinates, times frequency. -/
def punch : ℋ Met := N.val • (actual - deck.g)

private lemma bg : Roll.Background deck := wheel_background knob_ok

variable {x : ℋ (X 4)} (hx : Ev (x ≠ 0))
include hx

theorem deck_sym : N.g.Sym ⊤ deck.g x (fun _ => (len x)⁻¹) 1 := by
  simpa only [one_div] using bg.inputs.metric x hx

theorem deck_stress : N.g.Sym ⊤ deck.S x (fun _ => (len x)⁻¹) 1 :=
  wheel_stress knob_ok hx

theorem wave_sym : N.g.Sym ⊤ wave x (fun _ => N.val / len x) 1 :=
  ok.size x hx

theorem close_sym :
    N.g.Sym high (actual-raw.g) x (fun _ => (len x)⁻¹) (N.val^(-(10:ℝ))) := by
  have h : Ev (DSS.Ub ↑(100*Cut.M) (actual - raw.g) (N.val^(-(10:ℝ)))) := by
    evt [close] with b
    exact DSS.Bd.ub ⟨b.1.2, b.2⟩ per_pos
  exact Red.Sheath.solid_of_ub (by unfold high; price only [Cut.hM]) h x hx

open Gauge

theorem match_wave :
    ∃ e : ℝ, e < 0 ∧
      N.g.Sym high (punch-wave) x (fun _ => N.val / len x) (N.val^e) := by
  obtain ⟨e, he, h⟩ := ok.match_jet
  refine ⟨max e (-9), max_lt he (by norm_num), ?_⟩
  have ha : N.g.Sym high (N.val • (actual-raw.g)) x
      (fun _ => N.val / len x) (N.val^(max e (-9))) :=
    (((Sym.const (a := N.val) .refl).smul (close_sym hx)).cost
      (fun _ => by dominance only)).mono (by dominance only [le_max_right e (-9)])
  have hr : N.g.Sym high (N.val • (raw.g-deck.g) - wave) x
      (fun _ => N.val / len x) (N.val^e) :=
    (h x hx).lower (by
      show (↑high : ℕ∞) ≤ ↑(baseReg - 50)
      unfold high baseReg; have := Cut.hM; have := Cut.hm; enat_omega)
  simpa only [punch, Pi.sub_apply, Pi.smul_apply, ← add_sub_assoc, ← smul_add,
    sub_add_cancel] using!
    ha.add (hr.mono (by dominance only [le_max_left e (-9)]))

theorem punch_sym :
    N.g.Sym high punch x (fun _ => N.val / len x) 1 := by
  obtain ⟨e, he, h⟩ := match_wave hx
  simpa only [Pi.sub_apply, sub_add_cancel] using
    (h.mono (by dominance only [he])).add ((wave_sym hx).lower le_top)

theorem actual_inc_sym :
    N.g.Sym high (actual - deck.g) x (fun _ => N.val / len x) N.val⁻¹ := by
  have p := (Sym.const (a := N.val⁻¹) .refl).smul (punch_sym hx)
  simp only [mul_one] at p
  refine p.congr (Ev.all (Filter.Eventually.of_forall fun _ => ?_))
  exact (inv_smul_smul₀ (show N.val ≠ 0 from freq_pos.ne') _).symm

private theorem plus_deck {g : ℋ Met}
    (i : N.g.Sym high (g - deck.g) x (fun _ => N.val / len x) N.val⁻¹) :
    N.g.Sym high g x (fun _ => N.val / len x) 1 := by
  simpa only [Pi.sub_apply, sub_add_cancel] using
    (i.mono (by dominance only)).add
      (((deck_sym hx).lower le_top).cost fun _ => by dominance only)

theorem actual_sym :
    N.g.Sym high actual x (fun _ => N.val / len x) 1 :=
  plus_deck hx (actual_inc_sym hx)

theorem raw_inc_sym :
    N.g.Sym high (raw.g - deck.g) x (fun _ => N.val / len x) N.val⁻¹ := by
  simpa only [Pi.sub_apply, sub_sub_sub_cancel_left] using!
    (actual_inc_sym hx).sub
      (((close_sym hx).cost fun _ => by dominance only).mono (by dominance only))

theorem raw_sym :
    N.g.Sym high raw.g x (fun _ => N.val / len x) 1 :=
  plus_deck hx (raw_inc_sym hx)

end punctured

/-! Safe metric values -/

def temps : Set (Mat 4) := {g | Temporal g}
def nonsing : Set (Mat 4) := {g | g.det ≠ 0}

theorem temps_nonsing : temps ⊆ nonsing := fun _ (h : Temporal _) => h.lorentz.det

section
variable [Run]

private theorem safe_temp {g : ℋ (Mat 4)}
    (h : Ev (Temporal g ∧ temporalSize g ≤ bank)) : Safe temps g :=
  ⟨Trial.b, fun f => Scale.Bd.zero_iff.mp (N_prev (fun t => f t.b)),
    fun (i : ℕ) => {g | Temporal g ∧ temporalSize g ≤ ↑i+1},
    fun _ => ⟨isCompact_temporal 3 _, fun _ h => h.1⟩, h⟩

variable [Cut] [Stage] {x : ℋ (X 4)} (hx : Ev (x ≠ 0))
include hx

theorem deck_safe : Safe temps (deck.g x) := by
  refine safe_temp ?_
  evt [bg.climate.temporal, hx] with ht hx
  exact ⟨(ht x hx).1, (ht x hx).2.trans
    (Real.rpow_le_self_of_one_le one_le_bank (by norm_num))⟩

theorem raw_safe : Safe nonsing (raw.g x) := by
  refine safe_near ((deck_safe hx).mono temps_nonsing) Mat.isOpen_det ?_
  have h : N.g.Dom (raw.g x - deck.g x) N.val⁻¹ := (raw_inc_sym hx).val
  dominance only [h]

end

/-! ## Changing charts -/

section
variable [Cylinder]
open Set

/-- Cylinder unit length in punctured coordinates. -/
def unit (x : X 4) := Real.exp (ell side x)

/-- Unit-normalized chart Jacobian. -/
def frame (x : X 4) := (unit x)⁻¹ • jac (pun side) x

theorem unit_pos (x : X 4) : 0 < unit x := Real.exp_pos _

theorem ell_echo (x : X 4) (L : ℝ) : ell side (echo side L x) = ell side x - L := by
  simpa only [one_mul] using (ell_good ⊤ L).shift side x

theorem unit_echo (x : X 4) (L : ℝ) :
    unit (echo side L x) = unit x * Real.exp (-L) := by
  rw [unit, ell_echo, sub_eq_add_neg, Real.exp_add]; rfl

theorem frame_echo (x : X 4) (L : ℝ) : frame (echo side L x) = frame x := by
  rw [frame, unit_echo, jac_pun_echo, mul_inv, mul_smul, inv_smul_smul₀ (Real.exp_pos _).ne']
  rfl

theorem frame_nonsing {x : X 4} (hx : x ∈ chart) : frame x ∈ nonsing := by
  show (frame x).det ≠ 0
  rw [frame, Mat.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (unit_pos _).ne')) (pun_det _ hx)

theorem unit_cAt (x : X 4) : CAt ⊤ unit x := (ell_cAt _ _).exp

theorem frame_cAt (x : X 4) : CAt ⊤ frame x :=
  ((unit_cAt x).inv (unit_pos x).ne').smul (jac_reg (pun_cAt _ _ x))

theorem pair_eq (g : Met) (x : X 4) :
    toPair g side x = (g (pun side x)).pull (frame x) := by
  rw [frame, Mat.pull, Mat.tp_smul, Mat.smul_mm, Mat.mm_smul, Mat.mm_smul, smul_smul,
    unit, ← Real.exp_neg, ← Real.exp_add]
  rw [show -ell side x + -ell side x = -2 * ell side x by ring]
  rfl

theorem pair_sub (g h : Met) : toPair (g-h) side = toPair g side - toPair h side := by
  funext x
  simp only [Pi.sub_apply, pair_eq, Mat.pull, Mat.sub_mm, Mat.mm_sub]

/-- Punctured length at cylinder position. -/
def span (x : X 4) := len (pun side x)

theorem span_pos (x : X 4) : 0 < span x := len_pos.mpr (pun_ne_zero _ _)

theorem len_scaled (y : X 4) (L : ℝ) :
    len (pun side (echo side L y)) = Real.exp (-L) * len (pun side y) := by
  rw [pun_echo, len_smul, abs_of_pos (Real.exp_pos _)]

private theorem span_cAt (x : X 4) : CAt ⊤ span x :=
  (contDiffAt_len (pun_ne_zero side x)).comp _ (pun_cAt _ _ _)

/-! By scaling it suffices to work at time 0, safely within the chart. -/

private def reset (x : X 4) := side.sign * x 0

private theorem reset_eq (x : X 4) : echo side (reset x) x = X.cons 0 (X.tail x) := by
  have z : echo side (reset x) x 0 = 0 := by
    rw [echo_time, reset]
    cases side <;> simp [Side.sign]
  simpa only [z, echo_tail] using (X.cons_tail (echo side (reset x) x)).symm

open Gauge

variable [Run] {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1.4))
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E}

private theorem echo_sym {L : ℋ ℝ} (hs : Safe chart (echo side L x)) (hf : COn ⊤ f chart) :
    N.g.Sym ⊤ (fun y => f (echo side L y)) x 1 1 := by
  simp only [echo_eq]
  apply Sym.translate
  simpa only [echo_eq] using! hs.sym hf

include hx

private theorem safe_reset : N.g.Safe chart (echo side (reset x) x) := by
  have h : N.g.Safe (ball 1.4) (X.tail x) := .of_compact (ball_compact _) hx
  have c : Continuous (X.cons (d := 3) 0) :=
    X.continuous_cons.comp (continuous_const.prodMk continuous_id)
  simp only [reset_eq]
  exact h.map c.continuousOn (fun _ h => lt_of_le_of_lt h (by norm_num : (1.4:ℝ) < 1.5))

theorem frame_safe : Safe nonsing (frame x) :=
  ((safe_reset hx).map (f := frame)
    (fun x _ => (frame_cAt x).continuousAt.continuousWithinAt)
    (fun _ h => frame_nonsing h)).congr (Ev.all (frame_echo _ _))

theorem invariant_sym (hf : COn ⊤ f chart) (i : ∀ x L, f (echo side L x) = f x) :
    N.g.Sym ⊤ f x 1 1 := by
  simpa only [i] using echo_sym (safe_reset hx) hf

theorem frame_sym : N.g.Sym ⊤ frame x 1 1 :=
  invariant_sym hx (fun _ _ => frame_cAt _) frame_echo

private theorem length_safe : Safe (Ioi 0) (Real.exp (-reset x) * len (pun side x)) :=
  ((safe_reset hx).map (f := span)
    (fun _ _ => (span_cAt _).continuousAt.continuousWithinAt)
    (fun _ _ => span_pos _)).congr (Ev.all (len_scaled ..))

theorem ratio_safe : Safe (Ioi 0) (unit x / len (pun side x)) := by
  have r (x : X 4) : CAt ⊤ (fun y => unit y / span y) x :=
    (unit_cAt x).div (span_cAt x) (span_pos x).ne'
  refine ((safe_reset hx).map (fun _ _ => (r _).continuousAt.continuousWithinAt)
    (fun _ _ => mem_Ioi.mpr (div_pos (unit_pos _) (span_pos _)))).congr (Ev.all ?_)
  intro
  rw [span, len_scaled, unit_echo, mul_comm (unit x), mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem pun_sym : N.g.Sym ⊤ (pun side) x 1 (len (pun side x)) := by
  have g := echo_sym (safe_reset hx) (f := pun side) (fun _ _ => pun_cAt _ _ _)
  refine (((Sym.const (a := (Real.exp (-reset x))⁻¹) .refl).smul g).mono ?_).congr ?_
  · dominance only [(length_safe hx).dom_one_left]
  · evt []; refine Filter.Eventually.of_forall fun _ => ?_
    simp only [pun_echo, inv_smul_smul₀ (Real.exp_pos _).ne']

theorem ell_drift : N.g.Drift ⊤ (ell side) x 1 1 := by
  have g := echo_sym (safe_reset hx) (f := ell side) (fun _ _ => ell_cAt _ _)
  refine (g.drift.add (Drift.const (reset x))).congr ?_
  evt []; refine Filter.Eventually.of_forall fun _ => ?_
  simp only [ell_echo, sub_add_cancel]

variable {P : ℋ ℝ} (hP : N.g.Dom (1 : ℋ ℝ) P)
include hP

theorem pun_drift :
    N.g.Drift ⊤ (pun side) x (fun _ => P) (len (pun side x) / P) := by
  have h : N.g.Sym ⊤ (pun side) x (fun _ => 1) (len (pun side x)) := pun_sym hx
  apply Drift.of_pd_top h.uc
  intro i
  exact ((h.pd i le_top).cost (fun _ => hP)).mono (by dominance only [hP])

variable {k : ℕ∞} {d : ℋ ℝ}

theorem via_pun {f : ℋ (X 4 → E)}
    (hf : N.g.Sym k f (pun side x) (fun _ => P / len (pun side x)) d) :
    N.g.Sym k (fun y => f (pun side y)) x (fun _ => P) d :=
  hf.comp (f := pun side) (((pun_drift hx hP).lower le_top).fits (fun _ => by dominance only))

theorem via_pair {g : ℋ Met}
    (hg : N.g.Sym k g (pun side x) (fun _ => P / len (pun side x)) d) :
    N.g.Sym k (toPair g side) x (fun _ => P) d := by
  refine (((via_pun hx hP hg).pull (((frame_sym hx).lower le_top).cost fun _ => hP)).mono
    (by dominance only)).congr ?_
  exact Ev.all (Filter.Eventually.of_forall (pair_eq g))

end

/-! ## Macro and increments in the cylinder -/

section
variable [Cut] [Run] [Stage] [Cylinder]

/-- Macro metric on the cylinder. -/
def base : ℋ Met := toPair deck.g side
/-- Actual metric on the cylinder. -/
def hull : ℋ Met := toPair actual side
/-- Raw metric on the cylinder. -/
def proto : ℋ Met := toPair raw.g side
/-- Actual increment on the cylinder. -/
def jump : ℋ Met := hull - base

theorem base_symm : Ev base.Symm := by
  evt [bg.inputs.symm] with h
  intro x; rw [base, pair_eq]
  exact (h _ (pun_ne_zero _ x)).pull _

theorem hull_symm : Ev hull.Symm := by
  evt [symm_actual] with h
  intro x; rw [hull, pair_eq]; exact (h _).pull _

theorem proto_symm : Ev proto.Symm := by
  evt [symm_raw] with h
  intro x; rw [proto, pair_eq]; exact (h _).pull _

theorem base_per : Ev (Periodic base period) := by
  evt [bg.inputs.per_g] with h
  apply toPair_periodic; rw [exp_period]; exact h

theorem hull_per : Ev (Periodic hull period) := by
  evt [regular] with h
  apply toPair_periodic; rw [exp_period]; exact h.2.per

variable {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1.4))
include hx

theorem base_sym : N.g.Sym ⊤ base x 1 1 := by
  apply via_pair hx .refl
  simp only [one_div]
  exact deck_sym (Ev.all (pun_ne_zero _ _))

theorem jump_sym : N.g.Sym high jump x (fun _ => N.val) N.val⁻¹ := by
  simp only [jump, hull, base, ← pair_sub]
  exact via_pair hx (by dominance only) (actual_inc_sym (Ev.all (pun_ne_zero _ _)))

theorem jump_tiny : Tiny (jump x) := by dominance only [(jump_sym hx).val]

theorem proto_jump_sym : N.g.Sym high (proto-base) x (fun _ => N.val) N.val⁻¹ := by
  simp only [proto, base, ← pair_sub]
  exact via_pair hx (by dominance only) (raw_inc_sym (Ev.all (pun_ne_zero _ _)))

theorem proto_close :
    N.g.Sym high (hull-proto) x 1 (N.val^(-(10:ℝ))) := by
  simp only [hull, proto, ← pair_sub]
  apply via_pair hx .refl
  simp only [one_div]
  exact close_sym (Ev.all (pun_ne_zero _ _))

theorem base_safe : Safe nonsing (base x) := by
  simp only [base, pair_eq]
  apply ((deck_safe (Ev.all (pun_ne_zero _ _))).prod (frame_safe hx)).map
    Mat.smooth_pull.continuous.continuousOn
  intro y h
  show (y.1.pull y.2).det ≠ 0
  rw [Mat.det_pull]
  exact mul_ne_zero (temps_nonsing h.1) (pow_ne_zero _ h.2)

theorem hull_safe : Safe nonsing (hull x) :=
  safe_near (base_safe hx) Mat.isOpen_det (jump_tiny hx)

theorem proto_safe : Safe nonsing (proto x) := by
  have h : N.g.Dom (proto x - base x) N.val⁻¹ := (proto_jump_sym hx).val
  exact safe_near (base_safe hx) Mat.isOpen_det (by dominance only [h])

omit hx in
theorem hull_cAt : Ev (CAt high hull x) :=
  ((actual_sym (Ev.all (pun_ne_zero side x))).uc.ev_nat).mono fun h =>
    toPair_cAt _ _ h

omit hx in
theorem proto_cAt : Ev (CAt high proto x) :=
  ((raw_sym (Ev.all (pun_ne_zero side x))).uc.ev_nat).mono fun h =>
    toPair_cAt _ _ h

end

/-! Localization slightly outside -/

open Filter

/-- One inside radius r, zero outside radius r+0.05. -/
def trim (r : ℝ) (x : X 4) := Real.smoothTransition ((r+0.05-rad x)*20)

theorem trim_off {r} {x} (h : r+0.05 < rad x) :
    trim r =ᶠ[nhds x] (fun _ => 0) :=
  (continuous_rad.continuousAt.eventually (le_mem_nhds h)).mono
    fun _ h => Real.smoothTransition.zero_of_nonpos (by price only [h])

theorem trim_on {r} {x} (h : rad x < r) :
    trim r =ᶠ[nhds x] (fun _ => 1) :=
  (continuous_rad.continuousAt.eventually (ge_mem_nhds h)).mono
    fun _ h => Real.smoothTransition.one_of_one_le (by price only [h])

theorem trim_cAt {r : ℝ} (hr : 0 < r) (x) : CAt ⊤ (trim r) x := by
  rcases lt_or_ge (rad x) r with h|h
  · exact contDiffAt_const.congr_of_eventuallyEq (trim_on h)
  exact Real.smoothTransition.contDiff.contDiffAt.comp x
    ((contDiffAt_const.sub (rad_cAt (hr.trans_le h))).mul contDiffAt_const)

theorem trim_sym [Run] {r : ℝ} (hr : 0 < r) {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1.4)) :
    N.g.Sym ⊤ (trim r) x 1 1 := by
  let : Cylinder := ⟨.inner⟩
  apply invariant_sym hx (fun _ _ => trim_cAt hr _)
  intro x L; simp only [trim, rad_echo]

section
variable [Cut] [Run] [Stage] [Cylinder]

/-- Localized jump. -/
def swell : ℋ Met := fun x => trim 1.2 x • jump x

theorem swell_symm : Ev swell.Symm := by
  evt [base_symm, hull_symm] with h k
  exact fun x => ((k x).sub (h x)).smul _

theorem swell_per : Ev (Periodic swell period) := by
  evt [base_per, hull_per] with h k
  intro x
  simp only [swell, trim, jump, Pi.sub_apply, k x, h x, rad, X.tail_add, X.tail_cons, add_zero]

theorem swell_on [Cur] {x : X 4} (h : rad x < 1.2) :
    swell =ᶠ[nhds x] jump :=
  (trim_on h).mono fun _ h => by simp only [swell, h, one_smul]

theorem swell_sym (x : ℋ (X 4)) : N.g.Sym high swell x (fun _ => N.val) N.val⁻¹ := by
  by_cases hx : Ev (x ∈ tube 1.4)
  · have t := trim_sym (by norm_num : (0:ℝ) < 1.2) hx
    refine (((t.lower le_top).cost ?_).smul (jump_sym hx)).mono (by dominance only)
    intro _
    simp only [Pi.one_apply]
    dominance only
  · refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hx] with h
    have : 1.4 < rad x := lt_of_not_ge h
    exact (trim_off (show 1.2+0.05 < rad x by price only [this])).mono fun _ h => by
      simp only [swell, h, zero_smul]

end

/-! ## Safety on the full tube

Temporality margins in cylinder coordinates are not immediate from
temporal safety in punctured coordinates alone. Here we go back to the
slow family, where we can test at arbitrary points and obtain limits.
-/

private def clockCov (x : X 4) := jac (cross .inner) x 0

private theorem clockCov_cv {x : ℋ (X 4)} {y : X 3} (h : Cv (X.tail x) y)
    (hy : 0 < len y) : Cv (clockCov x) (clockCov (X.cons 0 y)) := by
  have c : Cv (X.cons 0 (X.tail x)) (X.cons 0 y) :=
    Cv.post (cv_const.prodMk_nhds h) X.continuous_cons.continuousAt
  have d : CAt ⊤ (jac (cross .inner)) (X.cons 0 y) :=
    jac_reg (cross_cAt hy)
  have cd : ContinuousAt clockCov (X.cons 0 y) :=
    (continuous_apply _).continuousAt.comp d.continuousAt
  refine (c.post cd).congr_ev ?_
  evt []
  let : Cylinder := ⟨.inner⟩
  let L := reset x
  have e : echo .inner L x = X.cons 0 (X.tail x) := reset_eq x
  have jac : fderiv ℝ (cross .inner) (echo .inner L x) = fderiv ℝ (cross .inner) x := by
    rw [echo_eq, ← fderiv_comp_add_right]
    simp only [← echo_eq, cross_echo]
    rw [show (fun y => echo Side.inner.other L (cross .inner y)) = _ from
      funext fun y => echo_eq _ _ _, fderiv_add_const]
  unfold clockCov StableAttractors.jac
  rw [← e, jac]

-- The last condition also keeps the two time orientations aligned.

private def Warm (s : Side) (x : X 4) (B : ℝ) (a : Mat 4) :=
  (Temporal a ∧ temporalSize a ≤ B) ∧
    (s = .inner → 0.45 ≤ rad x → IsTime a dtCov (clockCov x))

private def Margin (s : Side) (B : ℝ) (g : GField) :=
  ∀ x ∈ tube 1, ∀ a : Mat 4, a.Symm → dist (g x) a ≤ B⁻¹ → Warm s x B a

private theorem margin_of_twin (s : Side) (w : ℋ Cell)
    (ht : ∀ t : ℋ ℝ, ∃ g₀, Twin w t g₀)
    {B : ℋ ℝ} (hB : Tendsto @B curU atTop) :
    Ev (Margin s B (toPair w.g s)) := by
  simp only [Margin, Ev.forall_iff, Ev.imp_iff]
  intro x hx a ha hd
  -- Take a limit around the time of this test point.
  obtain ⟨g₀, good, met⟩ : ∃ g₀, Cyl.Good 20 g₀ ∧ MetCmp 10 (toPair w.g s) (x 0) (g₀ s) := by
    cases s
    · obtain ⟨_, good, left, _⟩ := ht (x 0)
      exact ⟨_, good, left⟩
    · obtain ⟨_, good, _, right⟩ := ht (-x 0)
      simp only [neg_neg] at right
      exact ⟨_, good, right⟩
  have hy : Ev (X.tail x ∈ ball 1) := hx
  obtain ⟨y, hy₀, cv⟩ := exists_cv_mem (ball_compact _) hy
  let a₀ := g₀ s (X.cons 0 y)
  have temp : Temporal a₀ := (good.good s (X.cons 0 y) hy₀).temporal
  have cvg : Cv (toPair w.g s x) a₀ := by
    simpa only [X.cons_tail] using
      (met (t := x 0) (t₀ := 0) (by simp only [sub_self]; exact cv_const) cv hy).val
  have ca : Cv a a₀ :=
    cvg.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hd
      (tendsto_inv_atTop_zero.comp hB))
  -- Use openness at the limiting metric value.
  simp only [Warm, Ev.and_iff, Ev.imp_iff]
  refine ⟨⟨?_, ?_⟩, fun e h => ?_⟩
  · evt [ca.ev (Temporal.eventually temp), ha] with h ha; exact h ha
  · obtain ⟨C, hC⟩ := exists_gt (temporalSize a₀)
    have ub : Ev (temporalSize a ≤ C) :=
      (ca.post temp.temporalSize_cont).ev (ge_mem_nhds hC)
    have lb : Ev (C ≤ B) := hB.eventually (eventually_ge_atTop C)
    evt [ub, lb]; exact ub.trans lb
  · obtain rfl := Ev.const_iff.mp e
    have h₀ := ge_of_tendsto (cv.post continuous_len.continuousAt) h
    have gt : 0 < len y := lt_of_lt_of_le (by norm_num) h₀
    have it : IsTime a₀ dtCov (clockCov (X.cons 0 y)) := good.both _ hy₀ h₀
    exact Cv.ev (ca.prodMk_nhds (cv_const.prodMk_nhds (clockCov_cv cv gt))) it.eventually

private theorem margin [Cut] (s : Side) :
    UsuallyT (∀ u ∈ cube, Margin s bank (toPair (wheel u).g s)) := by
  apply lastly
  apply Eventually.mono wheel_bundle
  intro tr h b p hb hp
  rw [Ev.forall_iff]
  intro u
  rw [Ev.imp_iff]
  intro hu
  exact margin_of_twin s _ ((h b p hb hp).twin hu)
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hb))

section
variable [Cut] [Run] [Stage] [Cylinder]

private theorem base_margin : Ev (Margin side bank base) := by
  evt [Run.ap (P := ∀ u ∈ cube, Margin side bank (toPair (wheel u).g side)) (margin side),
    knob_ok] with h hu
  exact h _ hu

variable {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1))
include hx

private theorem warm_near {a : ℋ (Mat 4)} (ha : Ev a.Symm) (d : Tiny (a - base x)) :
    Safe temps a ∧ Ev (Warm side x bank a) := by
  have bd : Ev (‖a - base x‖ ≤ bank⁻¹) := by
    dominance only [d, N_bank, Ev.all bank_pos]
  have w : Ev (Warm side x bank a) := by
    evt [base_margin, hx, ha, bd] with h hx ha bd
    exact h _ hx _ ha (by rw [dist_comm, dist_eq_norm]; exact bd)
  exact ⟨safe_temp (w.mono And.left), w⟩

theorem base_temp : Safe temps (base x) :=
  (warm_near hx (base_symm.mono fun h => h x) (by simp only [sub_self]; dominance only)).1

private theorem warm_hull : Safe temps (hull x) ∧ Ev (Warm side x bank (hull x)) :=
  warm_near hx (hull_symm.mono fun h => h x)
    (jump_tiny (hx.mono fun h => (show rad _ ≤ 1 from h).trans (by norm_num)))

theorem hull_temp : Safe temps (hull x) := (warm_hull hx).1

end

section
variable [Cut] [Run] [Stage]

private theorem warm (s : Side) :
    Ev (∀ x ∈ tube 1, Warm s x bank (toPair actual s x)) := by
  rw [Ev.forall_iff]
  intro x
  rw [Ev.imp_iff]
  let : Cylinder := ⟨s⟩
  exact fun hx => (warm_hull hx).2

theorem actual_good : Ev (Cyl.Good (10 * Cut.M) (toPair actual)) := by
  have ha : Ev (∀ x : X 4, x ≠ 0 → CAt (10 * Cut.M) actual x) := by
    rw [Ev.forall_iff]
    intro x
    rw [Ev.imp_iff]
    intro hx
    evt [(actual_sym hx).uc.ev_nat] with h
    exact h.lower (by unfold high; exact_mod_cast Nat.mul_le_mul_right Cut.M (by decide : 10 ≤ 20))
  evt [ha, symm_actual, warm .inner, warm .outer] with ha hs L R
  refine good_of_temporal ha (fun x _ => hs x) ?_ (fun _ h => (L _ h).2 rfl)
  intro s x hx
  cases s
  · exact (L _ hx).1.1
  · exact (R _ hx).1.1

end

/-! ## The punctured chart at a stick -/

open Sail.Ride Gauge

section meanValue
open scoped FastAdditive
variable [Run]
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℋ (E → F)} {x y z : ℋ E} {s c : ℋ ℝ}

variable [Axes E ι] [Fintype ι]

theorem dom_diff
    (h : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → N.g.Sym 1 f z (fun _ => c) s) :
    N.g.Dom (f y - f x) (s * c * ‖y-x‖) :=
  Gauge.dom_segment fun z hz =>
    ⟨(h z hz).uc.diff le_rfl, fun i => ((h z hz).pd i (l := 0) (by simp)).val⟩

theorem dom_taylor
    (h : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → N.g.Sym 2 f z (fun _ => c) s) :
    N.g.Dom (f y - f x - fderiv ℝ f x (y-x)) (s * (c * ‖y-x‖)^2) := by
  let L : ℋ (E →L[ℝ] F) := fderiv ℝ f x
  have step : N.g.Dom ((f y - L y) - (f x - L x)) (s*c*c*‖y-x‖*‖y-x‖) := by
    apply Gauge.dom_segment (f := fun t => f t - L t)
    intro z hz
    have hd := (h z hz).uc.diff (by decide)
    refine ⟨hd.mono (fun d => d.sub L.differentiableAt), fun i => ?_⟩
    have hd' : N.g.Dom (pd i f z - pd i f x) (s * c * c * ‖z-x‖) := by
      apply dom_diff
      intro w hw
      refine (h w ?_).pd i (by decide)
      evt [hz, hw]
      exact (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hz hw
    refine (hd'.congr ?_).trans (by dominance only [segment_bound hz])
    evt [hd]
    rw [pd_sub i hd L.differentiableAt]
    simp only [pd, L.fderiv]; rfl
  simp only [map_sub]
  exact (step.congr (Ev.all (sub_sub_sub_comm ..))).trans (by dominance only)

end meanValue

section halo
variable [Run] [Ride]

/-- Horizontal stick. -/
def path : ℋ (I → X 4) := fun t => (z t).1

/-- The power-small halo of the stick. -/
def Halo (x : ℋ (X 4)) := Tiny (x - path 0)

theorem halo (t : ℋ I) : Halo (path t) := by
  unfold Halo path
  dominance only [Ride.base t]

theorem Beach.halo {x : ℋ W} (hx : Beach x) : Halo x.1 := by
  have d := hx.diff_tiny (beach 0)
  exact d.image (bounded (ContinuousLinearMap.fst ℝ _ _))

variable {x y : ℋ (X 4)}

theorem Halo.add (hx : Halo x) (hy : Tiny y) : Halo (x+y) :=
  ((show Tiny _ from hx).add hy).congr (Ev.all (sub_add_eq_add_sub ..))

theorem Halo.move (hx : Halo x) (hy : Tiny (y-x)) : Halo y :=
  (hy.add (show Tiny _ from hx)).congr (Ev.all (sub_add_sub_cancel ..))

theorem Halo.sub (hx : Halo x) (hy : Halo y) : Tiny (x-y) :=
  ((show Tiny _ from hx).sub hy).congr (Ev.all (sub_sub_sub_cancel_right ..))

theorem Halo.seg {w : ℋ (X 4)} (hx : Halo x) (hy : Halo y) (hw : Ev (w ∈ segment ℝ x y)) : Halo w :=
  hx.move ((hy.sub hx).segment hw)

theorem Halo.rad (hx : Halo x) {r : ℝ} (hr : 1 < r) : Ev (Cyl.rad x < r) := by
  have h : Safe (ball 1) (X.tail (path 0)) :=
    .of_compact (ball_compact _) (shape.mono fun h => (h 0).1)
  have m : ball 1 ⊆ {z | len z < r} := fun _ hz => lt_of_le_of_lt hz hr
  refine (safe_near (y := X.tail x) (h.mono m) (isOpen_lt continuous_len continuous_const) ?_).mem
  simpa only [map_sub] using! (show Tiny _ from hx).image (bounded (X.tailL 3))

theorem Halo.room (hx : Halo x) : Ev (x ∈ tube 1.4) :=
  (hx.rad (r := 1.4) (by norm_num)).mono fun h => h.le

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Smooth macro coefficient on the halo. -/
def Still (f : ℋ (X 4 → E)) :=
  ∀ ⦃x : ℋ (X 4)⦄, Halo x → N.g.Sym ⊤ f x (fun _ => 1) 1

theorem still_base [Cut] [Stage] [Cylinder] : Still base := fun _ hx => base_sym hx.room

namespace Still
variable {f g : ℋ (X 4 → E)}

theorem bound (h : Still f) (hx : Halo x) : Bound (f x) :=
  Scale.Bd.zero_iff.mpr (h hx).val

theorem diff (h : Still f) (hx : Halo x) (hy : Halo y) : Tiny (f y - f x) := by
  have hd := dom_diff (x := x) (y := y) fun _ hz => (h (hx.seg hy hz)).lower le_top
  dominance only [hd, hy.sub hx]

theorem pd (h : Still f) (i : Fin 4) : Still (pd i f) :=
  fun _ hx => ((h hx).pd i le_top).mono (by dominance only)

theorem flat (h : Still f) {a : ℋ (I → X 4)} (ha : ∀ t : ℋ I, Halo (a t)) :
    Flat (fun t => f (a t)) :=
  ⟨fun t => h.bound (ha t), fun _ _ => h.diff (ha _) (ha _)⟩

theorem add (h : Still f) (k : Still g) : Still (fun x => f x + g x) :=
  fun _ hx => (h hx).add (k hx)

theorem const {a : ℋ E} (ha : Bound a) : Still (fun _ => a) :=
  fun _ _ => .const (Scale.Bd.zero_iff.mp ha)

theorem smul {a : ℋ (X 4 → ℝ)} (h : Still a) (k : Still f) :
    Still (fun x => a x • f x) :=
  fun _ hx => ((h hx).smul (k hx)).mono (by dominance only)

theorem mul {a b : ℋ (X 4 → ℝ)} (h : Still a) (k : Still b) :
    Still (fun x => a x * b x) := h.smul k

theorem map (h : Still f) (L : E →L[ℝ] F) : Still (fun x => L (f x)) :=
  fun _ hx => (h hx).clm L

theorem apply {α : Type} [Fintype α] {f : ℋ (X 4 → α → E)} (h : Still f) (i : α) :
    Still (fun x => f x i) :=
  h.map (ContinuousLinearMap.proj i)

end Still

variable [Cylinder]

theorem Halo.base_warm [Cut] [Stage] (hx : Halo x) : Safe temps (base x) :=
  (warm_near (shape.mono fun h => (h 0).1)
    (base_symm.mono fun h => h x) (still_base.diff (halo 0) hx)).1

theorem Halo.hull_warm [Cut] [Stage] (hx : Halo x) : Safe temps (hull x) := by
  refine (warm_near (shape.mono fun h => (h 0).1) (hull_symm.mono fun h => h x) ?_).1
  exact ((jump_tiny hx.room).add (still_base.diff (halo 0) hx)).congr
    (Ev.all (sub_add_sub_cancel ..))

/-- Reference unit. -/
def knot : ℋ ℝ := span (path 0)
theorem knot_pos [Cur] : 0 < knot := span_pos _

theorem still_span : Still (fun x => span x / knot) := by
  intro x hx
  let L : ℋ ℝ := reset (path 0)
  have near : Tiny (echo side L x - echo side L (path 0)) := by
    simp only [echo_eq, add_sub_add_right_eq_sub]
    exact hx
  have hs : Safe chart (echo side L x) := safe_near (safe_reset (halo 0).room) isOpen_chart near
  have h := echo_sym hs (fun _ _ => span_cAt _)
  have b : N.g.Dom (Real.exp (-L) * knot)⁻¹ 1 := by
    have : Safe (Set.Ioi 0) (Real.exp (-L) * knot) := length_safe (halo 0).room
    dominance only [this.dom_one_left]
  refine ((h.mul (.const b)).mono (by dominance only)).congr ?_
  evt []
  refine Eventually.of_forall fun _ => ?_
  simp only [span, len_scaled, ← div_eq_mul_inv,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem span_ratio (hx : Halo x) : Tiny (span x / knot - 1) :=
  (still_span.diff (halo 0) hx).congr (Ev.all (by intro; rw [knot, div_self (span_pos _).ne']))

theorem span_dom (hx : Halo x) : N.g.Dom (span x) knot := by
  dominance only [span_ratio hx, Ev.all knot_pos]

theorem dom_span (hx : Halo x) : N.g.Dom knot (span x) := by
  dominance only [span_ratio hx, Ev.all knot_pos]

theorem halo_pun (hx : Halo x) : N.g.Sym ⊤ (pun side) x (fun _ => 1) knot :=
  (pun_sym hx.room).mono (span_dom hx)

theorem still_frame : Still frame := fun _ hx => frame_sym hx.room

/-- Normalized punctured column. -/
def column (i : Fin 4) : ℋ (X 4 → X 4) :=
  fun x => knot⁻¹ • pd i (pun side) x

theorem still_column (i : Fin 4) : Still (column i) :=
  fun _ hx => ((Sym.const (a := knot⁻¹) .refl).smul ((halo_pun hx).pd i le_top)).mono
    (by dominance only)

/-- Linearization of the punctured chart into wavelength coordinates. -/
def beam : ℋ (X 4 → X 4 → X 4) :=
  fun x v => (N.val / span x) • fderiv ℝ (pun side) x v

variable {w : ℋ (X 4)}

private theorem beam_compare (hx : Halo x) :
    N.g.Dom (beam x w) (N.val * ‖w‖) ∧ N.g.Dom (N.val * ‖w‖) ‖beam x w‖ := by
  have h := frame_safe hx.room
  have a := h.dom_of_continuousOn (f := Mat.clm) Mat.clmEquiv.continuous.continuousOn
  have b := h.dom_of_continuousOn (f := fun a => a.inv.clm)
    (Mat.clmEquiv.continuous.comp_continuousOn fun _ hy =>
      (Mat.continuousAt_inv hy).continuousWithinAt)
  have c := a.eval (y := w) .self_norm
  have d : N.g.Dom w (1*‖(frame x).clm w‖) := by
    refine (b.eval (y := (frame x).clm w) .self_norm).congr ?_
    evt [h.mem] with hm
    rw [Mat.clm_apply, Mat.clm_apply, ← Mat.mm_mv, Mat.inv_mm_self hm, Mat.one_mv]
  have e : Ev (beam x w = (N.val * (unit x / span x)) • (frame x).clm w) := by
    evt []
    rw [Mat.clm_apply, frame, Mat.smul_mv, jac_mv, smul_smul,
      show N.val * (unit x / span x) * (unit x)⁻¹ = N.val / span x by
        field_simp [(unit_pos x).ne']]
    rfl
  have t : Safe (Set.Ioi 0) (unit x / span x) := ratio_safe hx.room
  exact ⟨by dominance! only [c, e, t.dom], by dominance only [d, e, t.dom_one_left]⟩

theorem beam_step (hx : Halo x) : N.Mag 0.001 (beam x Ride.step) := by
  obtain ⟨a, b⟩ := beam_compare hx (w := Ride.step)
  dominance only [a, b, stepMag]

theorem beam_offset (hx : Halo x) (hw : N.Bd (-0.56) w) : N.Bd 0.44 (beam x w) := by
  dominance only [(beam_compare hx (w := w)).1, hw]

theorem beam_tiny (hx : Halo x) (hw : N.Bd (-1.5) w) : Tiny (beam x w) := by
  dominance only [(beam_compare hx (w := w)).1, hw]

theorem pun_affine (hx : Halo x) (hy : N.Bd (-0.56) (y-x)) :
    Tiny ((N.val / span x) • (pun side y - pun side x) - beam x (y-x)) := by
  have hh := hx.move (show Tiny (y-x) by dominance only [hy])
  have t := dom_taylor (x := x) (y := y) fun _ hz => (halo_pun (hx.seg hh hz)).lower le_top
  simp only [beam, ← smul_sub]
  dominance! only [hy, t, dom_span hx]

/-- At tiny translate `b`, and allowing a somewhat larger-than-stick
offset, the chart transformation is affine up to errors that are
tiny even in wavelength units. -/
theorem beam_close {a : ℋ (X 4)} (ha : Tiny a) (hw : N.Bd (-0.56) w) (t : ℋ I) :
    let b : ℋ (X 4) := path 0 + a
    Tiny ((N.val / span b) • (pun side (path t+a+w) - pun side b)
      - (beam b w + (t:ℝ) • beam b Ride.step)) := by
  intro b
  have hb : Halo b := (halo 0).add ha
  let e : ℋ (X 4) := path t - path 0 - (t:ℝ) • Ride.step
  have j : N.Bd (-0.56) (path t+a+w-b) := by
    have h : N.Bd (-0.999) (path t - path 0) := Ride.base t
    have k : N.Bd (-0.56) (path t - path 0 + w) := by dominance only [h, hw]
    refine k.congr ?_
    evt []; dsimp only [b]; abel
  have h := beam_tiny (w := e) hb (stepClose t)
  refine ((pun_affine hb j).add h).congr ?_
  evt []
  rw [show path t+a+w-b = w + (t:ℝ) • Ride.step + e by dsimp only [e, b]; abel]
  unfold beam
  rw [map_add, map_add, map_smul, smul_add, smul_add, smul_comm _ (t:ℝ)]
  abel

end halo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
