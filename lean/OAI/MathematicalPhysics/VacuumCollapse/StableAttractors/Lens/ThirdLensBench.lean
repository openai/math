module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitTrialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutPlanBook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Evap

/-!
# Applying lens optics to trial legs: setup

Internal interface from the ribbon construction for invoking the
single-leg estimates. `Bench` collects inputs; `CanTest` records
properties, including the hypotheses `Lab.Ready`, in a test of one
leg. Actual field can be either uncut nice or (after tuning only)
`g0`. `LabDay`: all tests successful.

Also shows how this leads to the single-leg mimic and stability
estimates used for tuning.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate

open scoped Epoch
open Ep Filter Topology Gauge

epoch_bundle Bench where
  ladder_ok := ladder
  stations := station_bounds
  room := station_roomy
  rims_ready := rims
  kit := Kit.spacing
  trials := txTrials
  uncut := uncutBook
  tapes := tapeBook
  plans := planBook
  workshop_ready := workshop
  reels_ready := reels

@[expose] section

def scope (p : Port) (i : ℕ) : Kit.Lens := ⟨p, i, 0⟩

variable [Epoch]

/-- Aperture exponent in H, a single number through an entire
(hyper) wire. Agrees virtually with `lensPrice`. -/
def gaugeH (p : ℋ Port) : ℝ :=
  open Classical in if Ev (board.thick p) then 0.80 else 0.98

lemma gaugeH_mem (p : ℋ Port) : gaugeH p ∈ Set.Icc 0.80 0.98 := by
  unfold gaugeH; split <;> constructor <;> norm_num

/-- Ribbon data and model for the lab. -/
@[instance_reducible] def desk (k : ℋ Knob) (p : ℋ Port) (i : ℋ ℕ) (g : ℋ Field) : Lab where
  design := (txWire k.1 p).leg i
  model := stationI
  host := ER.tensor (gHostNiceOn k)
  realG := g
  priceH := gaugeH p
  price := gaugeH_mem p
  tube := uTubeOn k (scope p i)
  fields := uFieldsOn k (scope p i)
  aim := (uPlan k (scope p i)).focus

def specimen [Cur] (k : Knob) : Field := ER.tensor (gUNiceOn k)

/-- A trial leg on the bench. -/
structure Test (k : ℋ Knob) (p : ℋ Port) (i : ℋ ℕ) : Prop where
  small : Ev (‖k‖ ≤ 1)
  wire : Ev (board.IsWire p)
  valid : Ev (i < (txWire k.1 p).n)

/-- Room for ordinary flight comparisons and uncut equations. -/
structure SafeSeat (x : ℋ (X 4)) : Prop where
  away : ordinary.Dom (1 : ℋ ℝ) (dist x (station.orbit.ray (x 0)))
  work_in : Ev (x ∈ work 1)
  macro_at {k : ℋ Knob} : Ev (‖k‖ ≤ 1) → EuMacro k x

/-- Admissible actual metric for the test: agrees with the nice uncut
metric around the relevant seats. -/
def InPlay (k : ℋ Knob) (g : ℋ Field) : Prop :=
  ∀ {x : ℋ (X 4)}, SafeSeat x → Ev (g =ᶠ[𝓝 x] specimen k)

lemma inPlay (k : ℋ Knob) : InPlay k (specimen k) :=
  fun _ => .all EventuallyEq.rfl

structure CanTest (k : ℋ Knob) (p : ℋ Port) (i : ℋ ℕ) (g : ℋ Field) : Prop where
  ready : letI := desk k p i g; Lab.Ready
  armed : letI := desk k p i g; Lab.Armed
  safe {x : ℋ (X 4)} : letI := desk k p i g; Lab.Halo x → SafeSeat x
  nominal {u θ : ℋ ℝ} :
    let l : ℋ Leg := (txWire k.1 p).leg i
    let m : ℋ Leg := (wire p).leg i
    Ev (l.Stage u θ) → Ev (m.Stage u θ) ∧
      ¬ K.Lo 0 (l.pose stationI u θ - m.pose stationI u θ)
  halo_tip {x : ℋ (X 4)} :
    letI := desk k p i g
    Lab.Halo x → Kit.Close (x 0) Lab.design.t → Kit.Close x (scope p i).pt

/-- The pocket adapter. -/
class LabDay : Prop where
  bench : Bench
  test {k p i g} : Test k p i → InPlay k g → CanTest k p i g

lemma gaugeH_eq (p : ℋ Port) : Ev (gaugeH p = lensPrice p) := by
  unfold gaugeH
  split_ifs with h
  · evt [h]; rw [lensPrice, ite_eq_left h]
  · evt [Ev.not_iff.mpr h] with g
    rw [lensPrice, ite_eq_right g]

lemma aperture_eq (p : ℋ Port) :
    Ev (aperture (lensPrice p) = aperture (gaugeH p)) :=
  (gaugeH_eq p).mono fun e => congrArg _ e.symm

end

attribute [scoped instance] Bench.trials Bench.stations Bench.ladder_ok LabDay.bench

namespace Test

variable [Epoch] {k : ℋ Knob} {p : ℋ Port} {i : ℋ ℕ}

lemma norm {u : ℋ Knob} (h : Ev (‖u‖ ≤ 1)) : Ev (‖u.1‖ ≤ 1) := by
  evt [h]
  exact (norm_fst_le u).trans h

variable [Bench] (t : Test k p i)
include t

lemma trial : TxTrial k.1 p := TxTrials.trial (norm t.small) t.wire

lemma index : Ev (i < (Ep.wire p).n) := by
  evt [t.valid, t.trial.n] with h g
  rwa [g] at h

lemma change_knob {v : ℋ Knob} (d : Ev (‖v‖ ≤ 1)) : Test v p i :=
  ⟨d, t.wire, by evt [t.index, (TxTrials.trial (norm d) t.wire).n] with h g; rwa [g]⟩

lemma uncut : UncutBook k := Bench.uncut k t.small

private lemma diff (x : ℋ (X 4)) : Ev (DifferentiableAt ℝ (specimen k) x) :=
  t.uncut.nice.u.regular.mono fun h => (h x).1.smooth.diff (by decide)

end Test

/-! ### Common estimates -/

open ER

lemma tensor_sym {P : Gauge} {n : ℕ∞} {f : ℋ TenF} {x : ℋ (X 4)}
    {c : ℋ (X 4)} {a : ℋ ℝ}
    (h : P.Sym n f x c a) :
    P.Sym n (tensor f) x c a :=
  Sym.pi fun _ => Sym.pi fun _ => h.apply _

variable [Epoch]

lemma U_temporal {P : Gauge} {k : ℋ Knob} {G U : ℋ TenF}
    (h : UBook k G U) (x : ℋ (X 4)) :
    P.Adm (tensor U x) := by
  refine ⟨h.regular.mono (fun d => (d x).1.eventually_temporal.self_of_nhds), ?_⟩
  obtain ⟨c, e⟩ := h.compact
  exact .of_temporalSize_le (C := c) (e.mono fun h => h x)

/-! ### Mimic and stability -/

namespace Test
open scoped Dominance EvRW
variable [LabDay] {k v : ℋ Knob} {p : ℋ Port} {i : ℋ ℕ} {g : ℋ Field}
variable (t : Test k p i)
include t

private lemma mimic0 (a : InPlay k g) :
    Leg.Mimic ((txWire k.1 p).leg i) g stationI (aperture (gaugeH p)) ∧
      Gentle (((txWire k.1 p).leg i).realAp g (aperture (gaugeH p))) := by
  let := desk k p i g
  have : Lab.Ready := (LabDay.test t a).ready
  exact ⟨Lab.mimic, Lab.aperture_gentle⟩

lemma mimic (a : InPlay k g) :
    Leg.Mimic ((txWire k.1 p).leg i) g stationI (aperture (lensPrice p)) := by
  evrw [aperture_eq p]; exact (t.mimic0 a).1

private lemma neighbor (s : Test v p i) (d : K.Negl (k-v)) (a : InPlay v g) :
    letI := desk k p i (specimen k)
    Lab.Neighbor g := by
  let := desk k p i (specimen k)
  refine ⟨t.uncut.nice.u.regular.mono (fun d => ⟨_, d⟩), ?_⟩
  intro x h
  have b := (LabDay.test t (inPlay k)).safe h
  evrw [(a b).mono (fun g => g.self_of_nhds), (a b).mono fun g => g.fderiv_eq (𝕜 := ℝ)]
  have d' : K.Negl (v-k) := by simpa only [neg_sub] using d.neg
  have sym (r : ℝ) : K.g.Sym ⊤ (specimen v-specimen k) x (fun _ => 1) (K.val ^ r) :=
    tensor_sym (((s.uncut.stable_nice t.small d').u_high (b.macro_at s.small)).power _)
  refine ⟨U_temporal s.uncut.nice.u x, fun r => .of_dom (sym r).val, fun r =>
    .of_dom (((sym r).D_one 0).val.congr ?_)⟩
  evt [s.diff x, t.diff x] with u v
  exact (u.hasFDerivAt.sub v.hasFDerivAt).fderiv

/-- Stability across tests: from the nice specimen to any metric in play
in a negligibly close knob setting. -/
lemma stability (sv : Ev (‖v‖ ≤ 1)) (d : K.Negl (k - v)) (a : InPlay v g) :
    Leg.Indistinguishable ((txWire k.1 p).leg i) ((txWire v.1 p).leg i)
      (specimen k) g (aperture (lensPrice p)) := by
  evrw [aperture_eq p]
  let := desk k p i (specimen k)
  have : Lab.Ready := (LabDay.test t (inPlay k)).ready
  have s := t.change_knob sv
  have q := TxTrials.stable (norm t.small) (norm s.small) t.wire t.index
  refine (t.neighbor s d a).stability q.start q.stop ?_ (s.mimic0 a).1 (s.mimic0 a).2
  have h : K.Negl (k.1-v.1) := by change K.Negl (k-v).1; dominance only [d]
  change K.Negl (((txWire k.1 p).leg i).z - _)
  dominance only [h, q.z]

end Test

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
