module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Theater
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Geometry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.InputTuning
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Transmission
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Panels
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.LowPass.Window
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Manifest
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CastSchedule
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PressureCalendar.Steps
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Gust
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Tags.Lattice
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Hold.Relief
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.DirectionalJets


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LocalControl.Mercury

open Analysis.AsymptoticField ChamberPackets Cargo Set Experiment PressureFeedback
open scoped FastVector FastCol

section

/-! ## The model via the cargo forecast

The desired model momentum need not itself be eligible for
forecasting. Apply cargo instead to the replica furnished by D.
Their values are indistinguishable in Col, so get the agreement
`Matches` at the same cargo price.
-/

variable [Params] [Scale]

/-- With a proxy granted pilot access, get the Col forecast with
agreement for the *original* model wind, on the inviscid model itself. -/
public theorem film {s : RepresentativeSequence VX.Schedule}
    {c : Cameras} {f : RepresentativeSequence Staff} {S : Scene}
    (hm : Ev i, ChamberPersistence.Models (s i) (c i) (f i)) (hp : Pilots S c f)
    {π : RepresentativeSequence (R3 → R3)} {h g : RepresentativeSequence WallField} {q : Invitation}
    {W : RepresentativeSequence ℝ} {r : 𝓡}
    (hi : Ev i, ChamberPersistence.Impulse (c i) (π i))
      (ha : Ev i, ChamberPersistence.Aboard (c i) (π i))
    (hw : Ev i, ChamberPersistence.TestWind (bills i) (s i) (h i))
    (hr : Represents W r) (hg : Ev i, ChamberPersistence.Proxy (bills i) (s i) (h i) (W i) (g i))
    (hq : q.Granted S c f π g) :
    let ζ := (‖r‖ ^ 2)⁻¹
    ∃ M, Forecast S q ζ M ∧
      Matches f (fun i => ChamberPersistence.model (c i) (f i) (π i) (h i)) ζ M := by
  let m i := ChamberPersistence.model (c i) (f i) (π i) (h i)
  have he : Ev i, ∃ n, ChamberPersistence.Replica (s i) (c i) (f i) (π i) (h i) (m i) n := by
    filter_upwards [hm, hi, hw, ha] with _ hh hi' hw' ha' using hh.aboard hi' hw' ha'
  obtain ⟨n, hn⟩ := holds_exists.mp he
  have hl : Ev i, Loaded (c i) (f i) (W i) (π i) (g i) (n i) := by
    filter_upwards [hn, hg] with _ hn' hg' using hn'.loaded hg'
  obtain ⟨M, hf, hh⟩ := hp.grants W hr π g n hl q hq
  refine ⟨M, hf, ?_⟩
  intro T t Y y ht hy
  obtain ⟨a, hx, d⟩ := hh ht hy
  refine ⟨a, Hold.x_same hx (q := 1.11) (by norm_num) ?_, d⟩
  filter_upwards [hn] with i hn'
  rw [norm_sub_rev]
  exact hn'.placed _ _

end

/-!
## Splitting the rating problem

We do not superpose actual chamber calls. The inviscid *model* impulse
and wind superpose, including where we need to separate or truncate the
histories to gain a better price. Thus our two problems here:

* casting given the actuator signal, tested with zero wind,
* paying for ambient wind with zero impulse.

Reserve a factor two in the estimates to make this split entirely real.
-/

section
open _root_.MeasureTheory

variable [Params] {u : Index} (R : Rig u)

structure Half (v : VX.Field) (offset : ℝ → Port) : Prop where
  toward : ∀ t ∈ R.B.obs \ u.tags, ∀ c, ‖R.inward v c t + offset t‖ ≤ u.tol / 2
  through : ∀ t ∈ R.B.obs, ∀ c, ‖R.inward v c t‖ ≤ u.F ^ (0.6 : ℝ) / 2
  away : ∀ t ∈ u.span \ u.tags, ‖R.outward v t‖ ≤ u.old / 2
  peak : ∀ t ∈ u.span, ‖R.outward v t‖ ≤ u.F ^ (0.6 : ℝ) / 2

def Casting :=
  ∀ β, Target u β →
    ∃ z, ‖z‖ ≤ 1 ∧
      ∀ k r, R.Visit z k r →
        ∃ π, ChamberPersistence.Qualified R.s R.c R.f k r π ∧ Half R (R.self π 0) (-β)

def Solo (g : ℝ → Ports₂) := ∀ t, (g t).1 = 0

def tally (u : Index) (g : ℝ → Ports₂) :=
  ∫ t in u.start..u.E, ‖(g t).2‖

/-- Finer return estimate in absence of actuator and regular wind.
Uses *total* singular mass; truncate later for payments to date. -/
def Accent (v : VX.Field) (g : ℝ → Ports₂) :=
  Solo g → ∀ t ∈ u.span \ u.tags, ‖R.outward v t‖ ≤ u.old * tally u g + u.tol

def Ambient :=
  ∀ g, R.Inputs g →
    R.QuietLP g ∧ Half R (R.self 0 (R.wind g)) (R.lp g) ∧
      Accent R (R.self 0 (R.wind g)) g

variable {R} {g : ℝ → Ports₂}

theorem stop (hg : R.Inputs g) (hs : Solo g) (t : ℝ) :
    R.Inputs ((Iic t).indicator g) ∧ Solo ((Iic t).indicator g) := by
  have solo : Solo ((Iic t).indicator g) := by
    intro v
    rw [indicator]
    split
    · exact hs v
    · rfl
  have small := norm_indicator_le_norm_self (s := Iic t) g
  refine ⟨?_, solo⟩
  refine
    { measurable := hg.measurable.indicator measurableSet_Iic
      start := fun v hv => indicator_apply_eq_zero.mpr fun _ => hg.start v hv
      singular := ?_
      gauge := ?_
      bound := fun v => (small v).trans (hg.bound v)
      tag := fun v hv => (small v).trans (hg.tag v hv)
      quiet := le_trans (measure_mono (fun v hv => lt_of_lt_of_le hv (small v))) hg.quiet }
  · intro v hv
    rw [indicator]
    split
    · exact hg.singular v hv
    · rfl
  · intro v hv
    rw [solo, ← hs v]
    exact hg.gauge v hv

theorem tally_stop (g : ℝ → Ports₂) {t : ℝ} (ht : t ∈ u.span) :
    tally u ((Iic t).indicator g) = ∫ s in u.start..t, ‖(g s).2‖ := by
  have ef : (fun s => ‖((Iic t).indicator g s).2‖) =
      (Iic t).indicator (fun s => ‖(g s).2‖) :=
    (indicator_comp_of_zero (g := fun x : Ports₂ => ‖x.2‖) norm_zero).symm
  rw [tally, intervalIntegral.integral_of_le (ht.1.trans ht.2),
    intervalIntegral.integral_of_le ht.1, ef, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, min_eq_right ht.2]

theorem self_past (hm : ChamberPersistence.Models R.s R.c R.f) (hi : ChamberPersistence.Impulse R.c 0)
    {h h' : VX.Field} (hh : ChamberPersistence.TestWind u.bank R.s h)
      (hh' : ChamberPersistence.TestWind u.bank R.s h')
    {t} (ht : t ∈ R.s.I) (eq : EqOn h h' (Icc R.s.a t)) :
    R.self 0 h t = R.self 0 h' t := by
  have e := hm.causal (hm.plays hi hh) (hm.plays hi hh') t ht eq
  unfold Rig.self ChamberPersistence.selfField
    ChamberPersistence.wave ChamberPersistence.zeta Cargo.place
  rw [e]

theorem full {x : Port} {r : ℝ} (h : ‖x‖ ≤ r / 2) : ‖x‖ ≤ r := by
  linarith [norm_nonneg x]

theorem dark_score (room : R.Room) (hm : ChamberPersistence.Models R.s R.c R.f)
    (hi : ChamberPersistence.Impulse R.c 0) (hc : R.Climate) (ha : Ambient R)
    (hg : R.Inputs g) :
    R.Score 0 g (R.self 0 (R.wind g)) := by
  have half := (ha g hg).2.1
  refine
    { toward := ?_
      through := fun _ ht c => full (half.through _ ht c)
      away := fun _ ht => full (half.away _ ht)
      return_fee := ?_
      peak := fun _ ht => full (half.peak _ ht) }
  · intro t ht c
    rw [Pi.zero_apply, sub_zero]
    exact full (half.toward _ ht c)
  intro _ solo t ht
  -- Truncate at t, still a valid challenge with the same response at t.
  obtain ⟨hg', solo'⟩ := stop hg solo t
  have h := (ha _ hg').2.2 solo' t ht
  rw [tally_stop _ ht.1] at h
  rw [Rig.outward, self_past hm hi (hc.permitted hg).2.model
    (hc.permitted hg').2.model (room.hours ht.1)]
  · exact h
  · intro v hv
    simp only [Rig.wind, indicator_of_mem (show v ∈ Iic t from hv.2)]

theorem sum_half {x y : Port} {r : ℝ} (h : ‖x‖ ≤ r / 2) (k : ‖y‖ ≤ r / 2) :
    ‖x + y‖ ≤ r :=
  (norm_add_le_of_le h k).trans_eq (add_halves r)

theorem combine (room : R.Room) (hm : ChamberPersistence.Models R.s R.c R.f)
    (hi : ChamberPersistence.Impulse R.c 0) (hc : R.Climate) (cast : Casting R) (air : Ambient R)
    (dark : ∀ k r, R.Visit 0 k r → ChamberPersistence.Qualified R.s R.c R.f k r 0)
    (mix : R.Mix) :
    R.Pressure := by
  refine ⟨fun hg => (air _ hg).1, ?_⟩
  intro β hb
  by_cases h : β = 0
  -- In this case choose exact zero actuator, exact zero model launch.
  · subst β
    exact ⟨0, by simp, fun _ => rfl, fun k r hv =>
      ⟨0, dark k r hv, fun _ => rfl, fun _ => dark_score room hm hi hc air⟩⟩
  obtain ⟨z, hz, offer⟩ := cast β hb
  -- Otherwise add air response with wind to actuated model.
  refine ⟨z, hz, fun e => (h e).elim, ?_⟩
  intro k r hv
  obtain ⟨π, hq, left⟩ := offer k r hv
  refine ⟨π, hq, fun e => (h e).elim, ?_⟩
  intro g hg
  have right := (air g hg).2.1
  obtain ⟨_, -, pairs, -⟩ := hq
  obtain ⟨out, inn⟩ := mix.split π
    (ChamberPersistence.Pairs.impulse _ pairs) _ (hc.permitted hg).2.model
  constructor
  · intro t ht c
    rw [inn _ ht.1, sub_eq_add_neg, add_right_comm _ _ (-β t), add_assoc]
    exact sum_half (left.toward _ ht c) (right.toward _ ht c)
  · intro t ht c
    rw [inn _ ht]
    exact sum_half (left.through _ ht c) (right.through _ ht c)
  · intro t ht
    rw [out _ ht.1]
    exact sum_half (left.away _ ht) (right.away _ ht)
  · exact fun e => (h e).elim
  · intro t ht
    rw [out _ ht]
    exact sum_half (left.peak _ ht) (right.peak _ ht)

end

/-!
## Publishing real pressure ratings

Given an approved bill in Col, reading comparisons, and small error
in the desired offset, lift the estimates to a `Half` rating. Common
to air (ambient wind) and casting (launched impulse). Includes lift
of the finer relative bound for solo singular histories.
-/

section

variable [Scale]

/-! ### Transferring costs -/

/-- Price arithmetic. x represents a nonnegative scalar of valuation norm p.
Keep positivity data for the return estimate, where we actually add prices
(so we want + to lift max); one summand can have zero value. -/
def Value (x : RepresentativeSequence ℝ) (p : ℝ) : Prop :=
  ∃ b : 𝓡, Represents x b ∧ 0 ≤ b ∧ ‖b‖ = p

section
variable {x y : RepresentativeSequence ℝ} {p q : ℝ}

theorem Value.halve (h : Value x p) : Value (fun i => x i / 2) p := by
  obtain ⟨a, ha, ha₀, rfl⟩ := h
  exact ⟨_, ha.div (Represents.natCast 2) two_ne_zero, div_nonneg ha₀ two_pos.le,
    by rw [norm_div, Nat.cast_ofNat, norm_ofNat_col, div_one]⟩

theorem Value.add (hx : Value x p) (hy : Value y q) :
    Value (fun i => x i + y i) (max p q) := by
  obtain ⟨_, ha, ha₀, rfl⟩ := hx
  obtain ⟨_, hb, hb₀, rfl⟩ := hy
  exact ⟨_, ha.add hb, add_nonneg ha₀ hb₀, norm_add_of_nonneg ha₀ hb₀⟩

theorem Value.mul (hx : Value x p) (hy : Value y q) :
    Value (fun i => x i * y i) (p * q) := by
  obtain ⟨_, ha, ha₀, rfl⟩ := hx
  obtain ⟨_, hb, hb₀, rfl⟩ := hy
  exact ⟨_, ha.mul hb, mul_nonneg ha₀ hb₀, norm_mul ..⟩

theorem Value.exit {X Y : Type} [Model X (fun _ => Y)]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace 𝓡 X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [ModelNorm X (fun _ => Y)]
    {v : RepresentativeSequence Y} {a : X} {r : ℝ}
    (hf : Value x p) (h : ValNear v a r) (hr : r < p) (ha : ‖a‖ < p) :
    Ev i, ‖v i‖ ≤ x i := by
  obtain ⟨b, hb, hb₀, rfl⟩ := hf
  obtain ⟨c, hc, d⟩ := h
  refine (hc.cmag.lt hb ?_).mono fun _ hi => hi.le
  have : ‖cmag c‖ < ‖b‖ := by
    rw [norm_cmag]
    exact um_pass_lt (d.trans_lt hr) ha
  exact lt_of_not_ge fun bad => this.not_ge (norm_mono hb₀ bad)
end

variable [p : Params]

abbrev floorFee := (PressureLaw.cost 580)⁻¹
abbrev oldFee := PressureLaw.cost 556
abbrev topFee := Real.exp (p.B 690 * 1.0001 * 0.6)
abbrev dust := (PressureLaw.cost 800)⁻¹

theorem floor_value : Value (fun i => (index i).tol) floorFee :=
  ⟨_, (represents_P 580).inv (cpowN_pos _).ne', inv_nonneg.mpr (cpowN_pos _).le,
    by rw [norm_inv, norm_cpowN]⟩

theorem old_value : Value (fun i => (index i).old) oldFee :=
  ⟨_, represents_P 556, (cpowN_pos _).le, norm_cpowN _⟩

theorem top_value : Value (fun i => (index i).F ^ (0.6 : ℝ)) topFee := by
  refine ⟨_, (represents_cpowN (p.B 690 * 1.0001 * 0.6)).congr ?_, (cpowN_pos _).le, norm_cpowN _⟩
  internal i
  change (index i).T ^ _ = (((index i).T ^ p.B 690) ^ (1.0001 : ℝ)) ^ (0.6 : ℝ)
  rw [Real.rpow_mul (index i).T_pos.le, Real.rpow_mul (index i).T_pos.le]

theorem tally_value {g : RepresentativeSequence (ℝ → Ports₂)} {a : 𝓡}
    (h : Represents (fun i => tally (index i) (g i)) a) :
    Value (fun i => tally (index i) (g i)) ‖a‖ := by
  refine ⟨_, h, Represents.zero.le h ?_, rfl⟩
  internal i
  exact intervalIntegral.integral_nonneg
    ((index i).start_lt.trans (index i).one_lt_E).le (fun _ _ => norm_nonneg _)

variable [Separated p]

/-! ### Checking slack

Away from tags, the inward residual has valuation norm strictly under
the floor. This includes both Mast rent and our generic reading
(or target or LP) error dust. Across all tags, the same holds with
the top fee instead of floor. For outward readings we have in
addition cost 553 * m, strictly under the old fee as m ≤ 1.
-/

open PressureFeedback.LocalProgram (cavity)
open PressureCalendar (rent)
open VX.Theater

section
omit [Scale]
theorem dust_floor : dust < floorFee := by tfast
theorem floor_old : floorFee < oldFee := by tfast
theorem old_top : oldFee < topFee := by tfast
theorem price_old : PressureLaw.cost 553 < oldFee := by tfast
end

theorem rent_floor {t} (hi : ¬ PressureLaw.Active t) : PressureCalendar.rent t < floorFee := by
  rw [PressureCalendar.rent, ite_eq_right hi]
  tfast

theorem rent_top (t : 𝓡) : PressureCalendar.rent t <
    topFee := by unfold PressureCalendar.rent; split <;> tfast

omit [Separated p] in
theorem obs_span {R : ∀ i, Rig (index i)} {T : RepresentativeSequence ℝ}
    (ht : Ev i, T i ∈ (R i).B.obs) : Ev i, T i ∈ (index i).span :=
  ht.mono fun _ hi => Rig.obs_span hi

/-! ### Publication -/

theorem inactive {T t} (rt : Represents T t) (off : Ev i, T i ∈ (index i).span \ (index i).tags) :
    ¬ PressureLaw.Active t := by
  intro active
  obtain ⟨i, hi, cover⟩ := (off.and (Tags.shield rt active)).exists
  refine hi.2 (cover _ hi.1 ?_)
  simpa using inv_nonneg.mpr ((index i).P_pos 999).le

-- Parameters of the scene, as in Geometry; we do not need the full layout hypothesis here.
wvariable Geometry Tests.Cuts.OK PressureCalendar.Dates PressureCalendar.Clears
omit [Geometry]

variable {v : RepresentativeSequence VX.Field} {M : Stream} {β : Ports.Line} {m : ℝ}
  (reads : Reception M v) (clear : PressureCalendar.Clear scene M β m)

include reads clear

/-- The estimates in Col are phrased for the forecast (Clear);
one has agreement (Reception) on model *readings*, plus agreement
on prescribed response through `offset`. Just test the estimate at
arbitrary observation times; use representability and the slack.
Active times are covered by real tags through `Tags.shield`. -/
theorem half (price : m ≤ 1)
    (size : ∀ t, t ∈ LocalProgram.cavity → t ∈ PressureLaw.span → ‖β t‖ < topFee)
    {k : RepresentativeSequence (ℝ → Port)}
    (offset : ∀ {T t}, Represents T t → (Ev i, T i ∈ (rig i).B.obs) →
      ValNear (fun i => k i (T i)) (-β t) dust) :
    Ev i, Half (rig i) (v i) (k i) := by
  have dustTop := dust_floor.trans (floor_old.trans old_top)
  have old := lt_of_le_of_lt (mul_le_of_le_one_right (Real.exp_pos _).le price) price_old
  have build := holds_of_all fun i => @Half.mk p (index i) (rig i) (v i) (k i)
  rw [holds_imp, holds_imp, holds_imp, holds_imp] at build
  apply build
  · refine holds_all.mpr fun T => holds_imp.mpr fun ht => holds_all_fin.mpr fun c => ?_
    have obs : Ev i, T i ∈ (rig i).B.obs := ht.mono fun _ h => h.1
    obtain ⟨t, tc, rt⟩ := capture_obs obs
    have off := inactive rt
      (((obs_span obs).and ht).mono fun _ h => ⟨h.1, h.2.2⟩)
    refine floor_value.halve.exit
      ((reads.toward rt obs c).add (offset rt obs)) dust_floor ?_
    rw [← sub_eq_add_neg]
    exact (clear.toward _ tc).trans_lt (rent_floor off)
  · refine holds_all.mpr fun T => holds_imp.mpr fun ht => holds_all_fin.mpr fun c => ?_
    obtain ⟨t, tc, rt⟩ := capture_obs ht
    exact top_value.halve.exit (reads.toward rt ht c) dustTop
      (um_pass_lt ((clear.toward _ tc).trans_lt (rent_top t))
        (size _ tc (mem_span rt (obs_span ht))))
  · refine holds_all.mpr fun T => holds_imp.mpr fun ht => ?_
    have on := ht.mono fun _ h => h.1
    obtain ⟨t, ts, rt⟩ := capture_span on
    refine old_value.halve.exit (reads.away rt on) (dust_floor.trans floor_old) ?_
    exact (clear.away _ (PressureCalendar.span_aft ts)).trans_lt
      (max_lt old ((rent_floor (inactive rt ht)).trans floor_old))
  · refine holds_all.mpr fun T => holds_imp.mpr fun ht => ?_
    obtain ⟨t, ts, rt⟩ := capture_span ht
    refine top_value.halve.exit (reads.away rt ht) dustTop ?_
    exact (clear.away _ (PressureCalendar.span_aft ts)).trans_lt
      (max_lt (old.trans old_top) (rent_top t))

theorem accent {g : RepresentativeSequence (ℝ → Ports₂)}
    (sharp : (Ev i, Solo (g i)) →
      ∃ a : 𝓡, Represents (fun i => tally (index i) (g i)) a ∧ m ≤ ‖a‖) :
    Ev i, Accent (rig i) (v i) (g i) := by
  refine holds_imp.mpr fun solo => holds_all.mpr fun T => holds_imp.mpr fun ht => ?_
  obtain ⟨a, ha, hm⟩ := sharp solo
  have on := ht.mono fun _ h => h.1
  obtain ⟨t, ts, rt⟩ := capture_span on
  have floor := le_max_right (oldFee * ‖a‖) floorFee
  refine ((old_value.mul (tally_value ha)).add floor_value).exit
    (reads.away rt on) (dust_floor.trans_le floor) ?_
  refine (clear.away _ (PressureCalendar.span_aft ts)).trans_lt
    (max_lt ?_ ((rent_floor (inactive rt ht)).trans_le floor))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
  rcases (norm_nonneg a).eq_or_lt with h | h
  · refine lt_of_lt_of_le ?_ floor
    rw [← h, mul_zero]
    positivity
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right price_old h) (le_max_left ..)

end

/-!
## Pressure response from ambient and actuated forecasts

To obtain a receipt, ask the pressure mechanism with the appropriate
clean invitation; access the momentum forecast via the pilot rule.
The other crossings:

* tuning the target or inputs;
* the reading through the model movie;
* in the ambient case also wind pickup and real LP.
-/

open LayerGeneration
open VX.Theater

section

variable [p : Params] [Scale]

wvariable Awake

theorem models :
    Ev i, ChamberPersistence.Models (rig i).s (rig i).c (rig i).f :=
  Awake.persistent.mono fun _ h => h.models

theorem zero_impulse : Ev i, ChamberPersistence.Impulse (rig i).c 0 := by
  filter_upwards [Awake.rates] with _ h
  exact .zero

wvariable HarmonicTransfer.FarApart Afloat Readings

/-- A Col receipt cashed on a forecast with the reading agreement. -/
theorem endorse {q : Invitation} {P : Stream → Prop}
    {π : RepresentativeSequence VF} {w g : RepresentativeSequence WallField}
    (hi : Ev i, ChamberPersistence.Impulse (rig i).c (π i))
      (ha : Ev i, ChamberPersistence.Aboard (rig i).c (π i))
    (hw : Ev i, ChamberPersistence.TestWind (bills i) (rig i).s (w i))
    (hg : Ev i, ChamberPersistence.Proxy (bills i) (rig i).s (w i) ((bills i).a 998) (g i))
    (hq : q.Granted scene Scenery.c Scenery.f π g)
    (receipt : PressureCalendar.Receipt scene LocalProgram.here q P) :
    ∃ M, Reception M (fun i => (rig i).self (π i) (w i)) ∧ P M := by
  obtain ⟨M, forecast, matchesModel⟩ := film models Afloat.pilots hi ha hw
    (represents_cpowN (p.B 998)) hg hq
  refine ⟨M, ?_, (receipt ⟨by positivity, by tfast⟩ forecast.price).2⟩
  exact Readings.listen hi hw ⟨by positivity, by tfast⟩ forecast matchesModel

wvariable LocalProgram.Rated Tests.Cuts.OK PressureCalendar.Dates PressureCalendar.Clears

section
wvariable Geometry Outdoor Blowing PressureCalendar.Caution Anchor.Valid

theorem ambient [HarmTheory] [HarmCol] [HarmColShift] : Ev i, Ambient (rig i) := by
  refine holds_all.mpr fun g => holds_imp.mpr fun inp => ?_
  obtain ⟨f, H, J, m, tune⟩ := InTune.input inp
  obtain ⟨valid, faces, receipt⟩ := PressureCalendar.air tune.clean tune.fineH tune.fineJ
    (fun _ nt => not_ne_iff.mp fun h => nt (Ioo_subset_Icc_self (tune.supportH h)))
    (fun _ nt => not_ne_iff.mp fun h => nt (Ioo_subset_Icc_self (tune.supportJ h)))
  have aboard : Ev i, ChamberPersistence.Aboard (rig i).c 0 := holds_of_all fun _ => .zero
  have test := (Outdoor.climate.and inp).mono fun _ h => (h.1.permitted h.2).2.model
  obtain ⟨proxy, wind⟩ := Blowing.toward tune faces
  obtain ⟨M, reads, clear, low⟩ := endorse
    zero_impulse aboard test proxy ⟨valid, holds_of_all (fun _ => rfl), wind⟩ receipt
  obtain ⟨quiet, lp⟩ := LowPass.crossing Geometry.layout inp tune low
  refine holds_and.mpr ⟨quiet, holds_and.mpr
    ⟨Mercury.half reads clear tune.clean.price ?_ ?_, accent reads clear tune.sharper⟩⟩
  · intro t ht _
    rw [Pi.neg_apply, norm_neg]
    exact (low.sup t ht).trans_lt (by tfast)
  intro T t rt obs
  rw [Pi.neg_apply, neg_neg]
  exact lp rt obs

end
section
wvariable Cast.Headliner Minted

theorem casting [HarmCol] : Ev i, Casting (rig i) := by
  -- Target drives headliner, offering a column to play.
  refine holds_all.mpr fun β => holds_imp.mpr fun want => ?_
  obtain ⟨b, tune⟩ := InTune.tune want
  obtain ⟨small, _, k, kv, column, -⟩ := Cast.Headliner.offer tune.play
  let z : VX.Keys := FinalInsertion.Gallery.Register.encode (LocalProgram.Panelist.knob b)
  obtain ⟨Z, rz⟩ := exists_represents z
  -- Use this real actuation Z. At each visit we can issue it from Minted.
  refine holds_exists_dep.mpr ⟨Z, holds_and.mpr ⟨?_, ?_⟩⟩
  · have h := rz.eventually_lt (r := 0) (by rwa [Real.exp_zero])
    rw [scalePower_zero] at h
    exact h.mono fun _ hi => hi.le
  refine holds_all.mpr fun v => holds_all.mpr fun r => holds_imp.mpr fun visit => ?_
  obtain ⟨π, qual, aboard, launches⟩ := Minted.issue rz visit column
  -- Issued impulse. The model pressure forecast in zero wind will
  -- recognize this launch and give the cast receipt.
  refine holds_exists.mpr ⟨π, holds_and.mpr ⟨qual, ?_⟩⟩
  have impulse : Ev i, ChamberPersistence.Impulse (rig i).c (π i) := by
    refine qual.mono fun _ q => ?_
    obtain ⟨_, -, pairs, -⟩ := q
    exact ChamberPersistence.Pairs.impulse _ pairs
  have test : Ev i, ChamberPersistence.TestWind (bills i) (rig i).s 0 := by
    filter_upwards [Awake.rates] with i h
    change (bills i).Ready at h
    exact ChamberPersistence.TestWind.zero
  have proxy : Ev i, ChamberPersistence.Proxy (bills i) (rig i).s 0 ((bills i).a 998) 0 := by
    filter_upwards [Awake.rates] with i h
    change (bills i).Ready at h
    exact ChamberPersistence.Proxy.zero ⟨le_rfl, by spend []⟩
  obtain ⟨M, reads, clear, -⟩ := endorse impulse aboard test proxy
    ⟨column.valid, launches, fun _ _ _ _ _ _ _ => ⟨fun _ => .zero, fun _ => .zero⟩⟩
    (PressureCalendar.activate k kv tune.play)
  refine Mercury.half reads clear le_rfl (fun t _ ht => (tune.play.size t ht).trans_lt (by tfast)) ?_
  intro T t rt obs
  obtain ⟨a, ra, h⟩ := tune.near rt (obs_span obs)
  exact ⟨_, ra.neg, by rwa [← neg_sub', norm_neg]⟩

end
end

public theorem rated [HarmTheory] [HarmCol] [HarmColShift] :
    WStep (HarmonicTransfer.FarApart Awake Afloat Geometry Outdoor Minted
      LocalProgram.Rated Tests.Cuts.OK PressureCalendar.Dates
        PressureCalendar.Clears PressureCalendar.Caution
      Cast.Headliner Anchor.Valid Readings Blowing) (: Rated) := by
  filter_upwards
  intros
  constructor
  filter_upwards [Geometry.layout, models, zero_impulse, Outdoor.climate, Minted.dark,
    ambient, casting, Readings.mix] with _ l m z c d air cast mix
  exact combine l.toRoom m z c cast air d mix

end PressureFeedback.LocalControl.Mercury

end

end OAI.MathematicalPhysics.NavierStokes
