module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorRack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorLawProof
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorUtilities
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsAir
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.VReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

/-!
# Forward estimates: decomposition of L

This file, with Interior.LawProof
and Interior.Rack, is about the structure of the operator being
inverted, not referring yet to replies or solvers.
For all three jobs (`nominal`, rough `red`uced, rough `c`onstraint),
we work out L in three pieces:

* core: local single wave, frozen readings
* share: sensor part, including scale feedback / the scale residual
* packet: slots and frames.

Having justified this split (negligible change of local wave),
we check how each of core and share handles

* through-time tests
* linearity
* halo tests: time localized to within bounded distance

in addition to global band tests. The packet part, when present,
has its own interface (see Rack) and in particular doesn't need
the halo tests here. Both nonlocal parts can take input on just
the wedge for output on the full cylinder.

See Interior.NominalEnd for assembly and
for applications to restoring feedback and lifting solutions
from the wedge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

public section
noncomputable section

open scoped Price Tactic.Generic

open Ep ER Set Filter Topology

/-! ## Pieces -/

variable [Epoch]

namespace Job
@[expose] section

variable [Cur]

/-- Local wave acceleration problem used in Interior.Local. -/
def core (j : Job) (u : j.St) : j.St := State.field (j.op u.h)

/-- Scale reading if applicable. -/
def dial : (j : Job) → j.Field → (ℤ → ℝ)
  | .red | .nominal => scaleCoeff
  | .c => fun _ => 0

def divUnit (x : X 4) := Inp.divForm (jetStar x)

def icJet (f : VecF) (x : X 4) := (law.ic f x, grad4 (law.ic f) x)

/-- Contribution of readings, with scale input independent. -/
def feed : (j : Job) → j.Field → (ℤ → ℝ) → j.Field
  | .red | .nominal => fun h m x => Df x ((varFreeze h m).input 0 x)
  | .c => fun f _ x => -(divUnit x (icJet f x))

/-- Sensor part. Use endogenous scale in rough problems;
in nominal problem feed the scale stream in and price the discrepancy.
On rough jobs pass both streams through unchanged. -/
def share (j : Job) (u : j.St) : j.St :=
  if j.rough then (j.feed u.h (j.dial u.h), u.F, u.M)
  else (j.feed u.h u.M, 0, u.M - j.dial u.h)

/-- Local wave used in the inversion: the cavity/region model. -/
def regionWave (j : Job) := j.shape.wave Region.interior.frozen Region.interior.actual

/-- Local wave with actual star settings. -/
def starWave (j : Job) := j.shape.wave frozenStar gStar

end
end Job

open Job (divUnit icJet)

/-- Main bundle of facts in force. Adds coefficient comparisons
on work 55, and tighter local bounds on the sensor patch,
to the Sensors API. Pair it with Rack in statements involving
the packet piece. -/
structure Cabin : Prop extends Sensors fine where
  coeff (j : Job) : CoeffBand j
  stars (j : Job) : (workV 55).Null (j.starWave - j.regionWave)
  div : (workV 55).Band root (2*p) fine divUnit
  soft_df : (View.of K readPatch).Band root slowCut (2*fine) Df
  soft_div : (View.of K readPatch).Band root slowCut (2*fine) divUnit

/-! ## Coefficients -/

section
/-- Locally the same equation data except the feedback base f is set to zero. -/
private def reset (j : Inp ℝ) : Inp ℝ := fun
  | .data (.f _) => 0
  | i => j i

omit [Epoch] in
private lemma reset_regular : Inp.VReg reset := by
  refine .pi fun i => Inp.Regular.vReg ?_
  unfold reset
  split <;> first | exact .const _ | exact .slot _

omit [Epoch] in
lemma at55 : Ev (55 ∈ levels) := levEv 55

omit [Epoch] in
private lemma region_jet :
    Usually (Ev (∀ x ∈ work 55,
      Region.interior.frozen.input gStar =ᶠ[𝓝 x] reset ∘ jetStar)) := by
  generic e =>
    have : Ground := ⟨demand% Ep.wedges⟩
    obtain ⟨_, c⟩ := Ground.wedges.geom
    have aux := demand% aux_frozen
    have s := demand% sensors 1 zero_lt_one
    evt [aux, c, at55, s.scene] with aux c level scene
    intro x hx
    have h : Cyl.rad x ≤ 0.3 := (c.toRimAt.work _ level).small hx
    have tube : ∀ᶠ y in 𝓝 x, Cyl.rad y < 1 :=
      Cyl.continuous_rad.continuousAt.eventually (gt_mem_nhds (by price only [h]))
    have a : Region.interior.frozen.a =ᶠ[𝓝 x] frozenStar.a :=
      tube.mono fun y hy => aux hy.le
    filter_upwards [a, a.eventuallyEq_nhds] with y ey ey'
    have l : Region.interior.frozen.lam = frozenStar.lam := (scene.tuned.freeze_lam _).symm
    rw [Function.comp_apply, jetStar, Frozen.input, Frozen.data, grad4_congr ey', l, ey]
    funext i
    cases i with
    | data i => cases i <;> rfl
    | _ => rfl

private lemma reset_null (s : TunedFIR) :
    (View.all K (X 4)).Null (fun y => reset (jetStar y) - jetStar y) := by
  refine View.Null.pi (a := fun i y => reset (jetStar y) i - jetStar y i) (fun i => ?_)
  simp only [reset]
  cases i with
  | data i =>
    cases i with
    | f k =>
      simp only [zero_sub]
      exact (s.f.eval k).neg
    | _ =>
      simp only [sub_self]
      exact .zero
  | _ =>
    simp only [sub_self]
    exact .zero

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {f : Inp ℝ → F}

omit [Epoch] in
/-- Region-input coefficients. Use the jet-estimate calculus *also*
for the composition with reset; this gives the band directly.
Nullity of difference then needs checking only at values. -/
private lemma wave_coeff (hf : Inp.VReg f) :
    Usually (
      let c : ℋ (X 4 → F) := f ∘ Region.interior.frozen.input gStar
      (workV 55).Band root (2*p) fine c ∧ (workV 55).Null (f ∘ jetStar - c)) := by
  generic e =>
    have : Ground := ⟨demand% Ep.wedges⟩
    have z := reset_null (demand% tunedFIR)
    have b := demand% hf.jetStar' (ε := fine) (by price)
    have rb := demand% (hf.comp reset_regular (fun j => rfl)).jetStar' (ε := fine) (by price)
    have lip := demand% hf.jetStar_lip zero_lt_one
    have reg : (workV 55).Reg (2*p) := by
      rw [← full.zero]
      exact (full_domain Weight.zero at55).reg
    let c : ℋ (X 4 → F) := f ∘ Region.interior.frozen.input gStar
    have rc := demand% region_jet
    have germ (x : ℋ (X 4)) (hx : Ev (x ∈ work 55)) :
        Ev (c =ᶠ[𝓝 x] fun y => f (reset (jetStar y))) :=
      (rc.and hx).mono fun h => (h.1 _ h.2).mono fun _ => congrArg f
    have bc := rb.germ (g := c) fun x hx => (germ x hx).mono fun h => h.symm
    refine ⟨bc, View.Null.symm (reg.null (bc.cap.sub b.cap) (fun a => View.bd_of.mpr ?_))⟩
    intro x hx
    let t := min (-2) (a-1)
    have t1 : t ≤ -2*1 := by rw [mul_one]; exact min_le_left _ _
    have t2 : t + 1 ≤ a := (le_sub_iff_add_le).mp (min_le_right ..)
    have bound := (lip hx t1 (j := reset (jetStar x)) ((z.bd t).all_val x)).2
    refine (bound.mono t2).congr ((germ x hx).mono fun h => ?_)
    exact congrArg (· - f (jetStar x)) h.self_of_nhds.symm

lemma soft_cut [Ladder] : Region.interior.soft ≤ slowCut := by
  change Ep.a * Epoch.tiny 70000000 / 10000 / 10000 ≤ slowCut
  price

omit [Epoch] in
private lemma soft_coeff (hf : Inp.VReg f) :
    Usually ((View.of K readPatch).Band root slowCut (2*fine) (f ∘ jetStar)) := by
  generic e =>
    have := demand% ladder
    have h := demand% hf.jetStar_patch (ε := fine) (by price)
    exact ((h.widen soft_cut).trade root).grow
      (by rw [Nat.sub_zero, max_eq_left (by price)]; price)

end

omit [Epoch] in
theorem cabin : Usually Cabin := by
  generic e =>
    have b := demand% wave_coeff Inp.vreg_eCoeff
    have c := demand% wave_coeff Inp.vreg_cCoeff
    exact {
      toSensors := demand% sensors fine (by price)
      coeff := fun
        | .nominal | .red => b.1
        | .c => c.1
      stars := fun
        | .nominal | .red => b.2
        | .c => c.2
      div := demand% Inp.vreg_divForm.jetStar' (ε := fine) (by price)
      soft_df := demand% soft_coeff Inp.vreg_localF.fderiv
      soft_div := demand% soft_coeff Inp.vreg_divForm }

/-! ## Splitting off the local operator -/

omit [Epoch] in
lemma cF_eq (s : Law) (g : TenF) (f : VecF) (x : X 4)
    (ht : Temporal (unpack (g x))) (hc : CAt 2 f x) :
    s.cF g f x =
      Twin.single ((s.freeze g).cWave g) f x -
        ((s.freeze g).input g x).divForm (s.ic f x, grad4 (s.ic f) x) := by
  rw [Law.cF, Frozen.cF_eq_acc _ ht hc, Inp.divForm_apply]
  rfl

namespace Scene

variable [Cur] (s : Scene) {x : X 4}
include s

/-- Global split of the variation: metric part + readings part. -/
lemma varF_split (h : TenF) (m : ℤ → ℝ) :
    varF h m = frozenStar.linF gStar h + Job.red.feed h m := by
  funext x
  rw [varF, Frozen.varF_lin, Pi.add_apply]
  exact congrArg (_ + ·) (Inp.fderiv_localF (s.good x) _).symm

/-- Thus after accounting separately for all the nonlocal terms we get a
local wave (where regular). -/
lemma split {j : Job} (u : j.St) (hc : CAt 2 u.h x) :
    (j.L u).h x = Twin.single j.starWave u.h x + (j.share u).h x + (j.packet u).h x := by
  cases j with
  | nominal =>
    change varF _ _ x - _ = _
    rw [s.varF_split, Pi.add_apply, frozenStar.linF_eq_acc (s.temporal x) hc]
    exact sub_eq_add_neg ..
  | red =>
    change law.linF gStar _ x = _ + 0
    rw [s.tuned.linF, s.varF_split, Pi.add_apply, frozenStar.linF_eq_acc (s.temporal x) hc, add_zero]
    rfl
  | c =>
    change law.cF gStar _ x = _ + 0
    rw [add_zero]
    exact (cF_eq law _ _ x (s.temporal x) hc).trans (sub_eq_add_neg ..)

end Scene

variable {j : Job}

lemma Job.streams [Cur] (u : j.St) :
    (j.L u).F = ((j.share u).F + (j.packet u).F) ∧
    (j.L u).M = ((j.share u).M + (j.packet u).M) := by
  cases j with
  | nominal => exact ⟨(zero_add _).symm, (add_zero _).symm⟩
  | _ => exact ⟨(add_zero _).symm, (add_zero _).symm⟩

namespace Cabin
variable (s : Cabin) {x : ℝ} {z : SView} {u : ℋ j.St}
include s

/-- Execute the change of wave operator in powers. -/
lemma swap_star {f : ℋ j.Field} {d : View K (X 4)}
    (b : d.bare.Sub (workV 55)) (h : d.Cap x f) :
    d.Null (Twin.single j.starWave f - j.op f) := by
  apply (h.acc_null ((s.stars j).symm.restrict b)).congr
  evt []
  funext y
  change (_ - j.starWave y).acc f y = Twin.single j.starWave f y - Twin.single j.regionWave f y
  rw [Wave.Coeff.sub_acc, Twin.single, Twin.single]
  abel

/-- Main decomposition in powers. The cap on just the field suffices. -/
lemma split (b : z.bulk.bare.Sub (workV 55)) (h : z.bulk.Cap x u.h) :
    z.Null (j.L u - (j.core u + j.share u + j.packet u)) := by
  constructor
  · refine (s.swap_star b h).germ ?_
    intro y hy
    evt [s.scene, h.uc y hy 2 le_top] with S hc
    filter_upwards [hc.ev_nat] with w wc
    change _ = (j.L u).h w - ((j.op u.h + _ + _) w)
    rw [S.split u wc, Pi.add_apply, Pi.add_apply,
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    rfl
  · refine View.Tiny.zero.congr ?_
    evt []
    change 0 = (j.L u).F - (0 + _ + _)
    rw [(Job.streams u).1, zero_add, sub_self]
  · refine View.Tiny.zero.congr ?_
    evt []
    change 0 = (j.L u).M - (0 + _ + _)
    rw [(Job.streams u).2, zero_add, sub_self]

/-! ## Local wave -/
variable {c : ℝ} {v : ℋ j.St}

lemma core_band [Ladder] (b : z.bulk.bare.Sub (workV 55)) (lo : 2*p ≤ x)
    (h : z.Band j.order x c u) :
    z.Band j.order x (c+fine+2*x) (j.core u) :=
  .field ((s.coeff j).op b lo h.h)

lemma core_null (b : z.bulk.bare.Sub (workV 55)) (h : z.Null u) :
    z.Null (j.core u) := .field ((s.coeff j).op_null b h.h)

omit s in
lemma core_add (hu : z.bulk.Cap x u.h) (hv : z.bulk.Cap x v.h) :
    z.Null (j.core (u+v) - (j.core u + j.core v)) := by
  simp only [Job.core, ← State.field_add, ← State.field_sub]
  exact SView.Null.field (op_add hu hv)

/-- A compatibility across two rates: here v need not be capped
at the new rate, nor r of moderate cost. -/
lemma core_scale (b : z.bulk.bare.Sub (workV 55))
    (reg : ∀ y : ℋ (X 4), z.bulk.has y → Ev (CAt 2 v.h y))
    {r : ℋ ℝ} (eq : z.Null (u - r • v)) :
    z.Null (j.core u - r • j.core v) := by
  simp only [Job.core, ← State.field_smul, ← State.field_sub]
  apply SView.Null.field
  apply (s.core_null b eq).h.germ
  intro y hy
  evt [reg _ hy, eq.h.uc _ hy 2 le_top] with cv ce
  filter_upwards [cv.ev_nat, ce.ev_nat] with y cv ce
  have rv : CAt 2 (r • v.h) y := cv.const_smul r
  change Twin.single j.regionWave (u.h - r • v.h) y =
    Twin.single j.regionWave u.h y - r • Twin.single j.regionWave v.h y
  rw [← Twin.single_smul _ _ cv]
  have e := Twin.single_add j.regionWave (u := u.h - r • v.h) ce rv
  rw [sub_add_cancel] at e
  exact (sub_eq_of_eq_add e).symm

end Cabin

/-! ## Sharing scales and settings -/

namespace Window

@[expose] section

/-- The discrete frame timestamp is relevant only for through-time tests.
For halo restriction it is convenient just to track the mark itself. -/
def frame : Window → ℋ (ℤ → ℝ)
  | .halo _ => mark
  | _ => earlyTime

/-- Windowed wedge at level 20. -/
def W (w : Window) (γ : ℋ ℝ) : SView :=
  ⟨w.cut (wed 20 γ), w.timed w.frame (streamV γ), w.stream γ⟩

/-- Windowed full cylinder at level 20. -/
def Z (w : Window) (γ : ℋ ℝ) : SView :=
  ⟨w.cut (full 20 γ), w.timed w.frame (streamV γ), w.stream γ⟩

/-- Regularity *through* the window at reading points. For a halo
we'll just have this from a global cap, possibly at a different rate. -/
def Reads {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : Window)
    (u : ℋ (X 4 → E)) : Prop :=
  ∀ t : ℋ ℝ, w.has t → Ev (ReadsThrough t u)

end

variable {w : Window} {γ : ℋ ℝ}

lemma Z_sub : (w.Z γ).Sub (zone γ) :=
  ⟨cut_sub, fun _ _ => ⟨trivial, .refl⟩, stream_sub⟩

lemma WZ [Ground] : (w.W γ).Sub (w.Z γ) :=
  ⟨mono wedge20, .refl, .refl⟩

lemma Z55 : (w.Z γ).bulk.bare.Sub (workV 55) :=
  Z_sub.bulk.bare.trans bare55

lemma W55 [Ground] : (w.W γ).bulk.bare.Sub (workV 55) :=
  WZ.bulk.bare.trans Z55

lemma Z_space : (w.Z γ).bulk.Sub (w.space γ) :=
  mono (fun _ _ => ⟨trivial, .refl⟩)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.Cabin.global {f : ℋ j.Field} {x : ℝ} (s : Cabin)
    (hc : (wed 20 γ).Cap x f) : w.Reads f :=
  fun _ _ => (s.toSensors.reads hc).mono fun h y hy _ => h y hy

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.Cabin.prefixReads {f : ℋ j.Field} {x : ℝ} (s : Cabin)
    {t : ℋ ℝ} (hc : ((past t).W γ).bulk.Cap x f) : (past t).Reads f :=
  fun _ ht => s.toSensors.reads_through (hc.restrict (through_mono ht))

end Window

/-- Feeding just the settings variation (scale input disabled) through
a pointwise linear map gives a field supported on the read patch. -/
lemma patch_feed [Cur] (e : VariationExact) (h : TenF)
    (L : X 4 → Inp ℝ →L[ℝ] Ten ℝ) :
    tsupport (fun x => L x ((varFreeze h 0).input 0 x)) ⊆ readPatch := by
  intro x hx
  by_contra k
  have germ : (varFreeze h 0).input 0 =ᶠ[𝓝 x] 0 := by
    rw [← withData_zero]
    exact withData_congr .rfl (e.off h k)
  refine notMem_tsupport_iff_eventuallyEq.mpr (germ.mono ?_) hx
  intro y hy
  simp [hy]

namespace Scene

variable [Cur] (s : Scene) {x : X 4}
include s

private lemma red_part_add {h g : TenF}
    (hh : ReadsThrough (x 0) h) (hg : ReadsThrough (x 0) g) (m n : ℤ → ℝ) :
    Job.red.feed (h+g) (m+n) =ᶠ[𝓝 x] Job.red.feed h m + Job.red.feed g n := by
  have e := input_add (h := 0) (g := 0) (CAt.const _) (CAt.const _) (s.data_add m n le_rfl hh hg)
  rw [add_zero] at e
  filter_upwards [e] with y e
  simp only [Job.feed, Pi.add_apply, e, map_add]

/-- Feed respects addition near x given through-time regularity on the patch. -/
lemma feed_add {h g : j.Field}
    (hh : ReadsThrough (x 0) h) (hg : ReadsThrough (x 0) g) (m n : ℤ → ℝ) :
    j.feed (h+g) (m+n) =ᶠ[𝓝 x] j.feed h m + j.feed g n := by
  cases j with
  | nominal | red => exact s.red_part_add hh hg m n
  | c =>
    have e : law.ic (h+g) =ᶠ[𝓝 x] law.ic h + law.ic g := s.ic.germ_add
      (fun y hy => (hh y hy.1 hy.2.2).continuousAt.continuousWithinAt)
      (fun y hy => (hg y hy.1 hy.2.2).continuousAt.continuousWithinAt)
    filter_upwards [e.eventuallyEq_nhds] with y ey
    have d (h) : CAt 1 (law.ic h) y := (s.ic.cd h).contDiffAt.of_le (by decide)
    have : icJet (h+g) y = icJet h y + icJet g y :=
      Prod.ext ey.self_of_nhds ((grad4_congr ey).trans (grad4_add (d h) (d g)))
    simp only [Pi.add_apply, Job.feed, this, map_add, neg_add]

/-- Charge an adjustment in the scale input. -/
lemma feed_change {h : j.Field} (r : COn 2 h readPatch) (m n : ℤ → ℝ) :
    j.feed h m - j.feed h n = j.feed 0 (m-n) := by
  apply sub_eq_of_eq_add
  have e : j.feed (0+h) ((m-n)+n) = j.feed 0 (m-n) + j.feed h n :=
    funext fun _ => (s.feed_add (fun _ _ _ => CAt.const _) (fun x hx _ => r x hx) _ _).self_of_nhds
  simpa only [zero_add, sub_add_cancel] using e

lemma feed_smul (h : j.Field) (m : ℤ → ℝ) (r : ℝ) :
    j.feed (r • h) (r • m) = r • j.feed h m := by
  funext y
  cases j with
  | nominal | red =>
    have e := input_smul 0 (s.data_smul m h r)
    rw [smul_zero] at e
    simp only [Job.feed, Pi.smul_apply, e, map_smul]
  | c =>
    have e : icJet (r • h) y = r • icJet h y := by
      rw [Job.icJet, s.ic.smul, grad4_smul]
      rfl
    simp only [Job.feed, e, map_smul, Pi.smul_apply, smul_neg]

/-- Spatial support restriction with the scale stream set to zero. -/
lemma feed_support (h : j.Field) : tsupport (j.feed h 0) ⊆ readPatch := by
  cases j with
  | nominal | red => exact patch_feed s.exact h Df
  | c =>
    intro x xp
    by_contra hx
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ xp
    filter_upwards [(s.ic_off h hx).eventuallyEq_nhds] with y e
    have a : icJet h y = 0 :=
      Prod.ext e.self_of_nhds ((grad4_congr e).trans (congrFun grad4_zero y))
    simp [Job.feed, a]

lemma dial_add [ScaleOK] {h g : j.Field} {i}
    (hh : ReadsThrough (scaleStamp i) h) (hg : ReadsThrough (scaleStamp i) g) :
    j.dial (h+g) i = j.dial h i + j.dial g i := by
  cases j with
  | nominal | red => exact s.scale_add hh hg le_rfl
  | c => exact (add_zero _).symm

end Scene

lemma dial_smul [Cur] (f : j.Field) (r : ℝ) : j.dial (r • f) = r • j.dial f := by
  cases j with
  | nominal | red => exact scaleCoeff_smul ..
  | c => exact (smul_zero _).symm

namespace Cabin

open Window

variable (s : Cabin)
include s

variable {v w : Window} {γ : ℋ ℝ} {c : ℝ}

lemma dial_band (wt : Weight γ) {h : ℋ j.Field} (hh : (w.W γ).bulk.Bd c h) :
    (w.stream γ).Bd (c - 0.01) (j.dial h) := by
  cases j with
  | nominal | red => exact s.toSensors.scale wt (hh.restrict s.toSensors.patch_wed)
  | c => exact View.Bd.zero

/-- Common test of feed. Use on all of level 20 to get band control;
use just on the patch, with m zero and allowing a time gain, to get
a delayed slow source. -/
private lemma test [Ladder]
    (wt : Weight γ) (e : v.Extends w)
    {h : ℋ j.Field} {m : ℋ (ℤ → ℝ)}
    (hh : (w.W γ).bulk.Low 2 c h) (hm : (w.stream γ).Bd c m)
    {z : View K (X 4)} (sub : z.Sub (v.space γ))
    {x b : ℝ}
    (df : z.bare.Band root x b Df)
    (div : z.bare.Band root x b divUnit) :
    z.Band root x (c+fine+b) (j.feed h m) := by
  have hp := hh.restrict s.toSensors.patch_wed
  rw [add_comm]
  cases j with
  | nominal | red =>
    have a := (s.toSensors.setting wt e hp hm).1
    exact (View.Band.zero.input (a.restrict sub).of_slow).apply df
  | c =>
    have a := (reader_lag s.fir.ic wt e hp.bd).restrict sub
    have i : z.Band root x c (icJet h) :=
      a.of_slow.prod (.pi (a.of_slow.pd_free ·))
    exact ((i.grow (by price)).apply div).neg

/-- Special estimate with no scale input. This is suited to the cheap
correction solves: narrow enough for the slow cutoff, and in rough jobs
it provides a delay (take v slightly longer than w). -/
lemma feed_zero [Ladder] (wt : Weight γ) (e : v.Extends w)
    {h : ℋ j.Field} (hh : (w.W γ).bulk.Low 2 c h) :
    (v.Z γ).bulk.Band j.order slowCut (c+3*fine) (j.feed h 0) := by
  let z := (v.Z γ).bulk.restrict (fun y => Ev (y ∈ tsupport (j.feed h 0)))
  have zb : z.bare.Sub (View.of K readPatch) :=
    fun _ hy => ⟨(s.scene.and hy.2).mono (fun k => k.1.feed_support _ k.2), .refl⟩
  have h := s.test wt e hh View.Bd.zero (z := z)
    (fun y hy => Z_space y hy.1)
    (s.soft_df.restrict zb) (s.soft_div.restrict zb)
  exact .of_support ((h.lower (order_range j).2).grow (by price))

variable [Ladder]

lemma feed_band (wt : Weight γ) {h : ℋ j.Field} {m : ℋ (ℤ → ℝ)}
    (hh : (w.W γ).bulk.Low 2 c h) (hm : (w.stream γ).Bd c m) :
    (w.Z γ).bulk.Band j.order (2*p) (c+2*fine) (j.feed h m) := by
  have b := s.test wt Window.refl hh hm Z_space
    (s.df.restrict Z55) (s.div.restrict Z55)
  exact (b.lower (order_range j).2).grow (by price)

lemma feed_null (wt : Weight γ) {h : ℋ j.Field} {m : ℋ (ℤ → ℝ)}
    (hh : (w.W γ).bulk.Null h) (hm : (w.stream γ).Tiny m) :
    (w.Z γ).bulk.Null (j.feed h m) := by
  refine (View.null_iff_band j.order (2*p)).mpr fun c =>
    (s.feed_band wt (hh 2 (c-2*fine)) (hm _)).grow (by price)

variable {u y : ℋ j.St} {x : ℝ}

/-- Ordinary band estimate. In fact the field need only have low control:
feed doesn't include the local wave acting directly on the field. -/
lemma share_band (wt : Weight γ) (h : (w.W γ).Band j.order x c u) :
    (w.Z γ).Band j.order (2*p) (c+2*fine) (j.share u) := by
  have a := (s.dial_band wt h.h.bd).mono (show c-0.01 ≤ c by price)
  have l := h.h.low.lower (order_range j).1
  by_cases r : j.rough
  · simp only [Job.share, ite_eq_left r]
    exact ⟨s.feed_band wt l a, h.F.mono (by price), h.M.mono (by price)⟩
  · simp only [Job.share, ite_eq_right r]
    exact ⟨s.feed_band wt l h.M, View.Bd.zero, (h.M.sub a).mono (by price)⟩

lemma share_null (wt : Weight γ) (h : (w.W γ).Null u) :
    (w.Z γ).Null (j.share u) :=
  (SView.null_iff_band j.order (2*p)).mpr fun c =>
    (s.share_band wt (h.band (x := 1) (a := c-2*fine))).grow (by price)

variable {f g : ℋ j.Field} {m n : ℋ (ℤ → ℝ)} {r : ℋ ℝ}

lemma feed_scale (wt : Weight γ) (rf : w.Reads f) (rg : w.Reads g)
    (hh : (w.W γ).bulk.Null (f - r • g)) (hm : (w.stream γ).Tiny (m - r • n)) :
    (w.Z γ).bulk.Null (j.feed f m - r • j.feed g n) := by
  apply (s.feed_null wt hh hm).germ
  intro y hy
  evt [s.scene, rf _ (mem.mp hy).2, rg _ (mem.mp hy).2] with S F G
  have R : ReadsThrough (y 0) ((-r) • g) :=
    fun x h k => (G x h k).const_smul (-r)
  have e := S.feed_add F R m ((-r) • n)
  rw [S.feed_smul] at e
  simpa only [neg_smul, ← sub_eq_add_neg] using e

omit [Ladder] in
lemma dial_scale (wt : Weight γ) (rf : w.Reads f) (rg : w.Reads g)
    (hh : (w.W γ).bulk.Null (f - r • g)) :
    (w.stream γ).Tiny (j.dial f - r • j.dial g) := by
  have := s.toScaleOK
  intro c i hi
  apply ((s.dial_band wt (hh.bd c)).mono (show _ ≤ c by price only) i hi).congr
  evt [s.scene, rf _ (stream_mem.mp hi), rg _ (stream_mem.mp hi)] with S F G
  have R : ReadsThrough (scaleStamp i) ((-r) • g) := fun x h k => (G x h k).const_smul (-r)
  have e := S.dial_add F R
  rw [dial_smul] at e
  rw [neg_smul, neg_smul, ← sub_eq_add_neg] at e
  exact e

/-- Spatially nonlocal analogue of `core_scale`: input regularity
through a window and null discrepancy on just the wedge in that window
suffice for agreement on the full cylinder in it. Indeed for halos, only the
regularity assumption asks to look arbitrarily far back. -/
lemma share_scale (wt : Weight γ) (ru : w.Reads u.h) (ry : w.Reads y.h)
    (hh : (w.W γ).Null (u - r • y)) :
    (w.Z γ).Null (j.share u - r • j.share y) := by
  have a := s.dial_scale wt ru ry (r := r) hh.h
  by_cases t : j.rough
  · simp only [Job.share, ite_eq_left t]
    exact ⟨s.feed_scale wt ru ry (r := r) hh.h a, hh.F, hh.M⟩
  · simp only [Job.share, ite_eq_right t]
    refine ⟨s.feed_scale wt ru ry (r := r) hh.h hh.M, ?_, (hh.M.sub a).congr ?_⟩
    · change (w.Z γ).frame.Tiny (0 - r • 0)
      simp only [smul_zero, sub_zero]
      exact View.Tiny.zero
    · evt []
      change _ = _ - r • (y.M - j.dial y.h)
      rw [smul_sub]
      exact sub_sub_sub_comm ..

lemma share_congr (wt : Weight γ) (ru : w.Reads u.h) (ry : w.Reads y.h)
    (hh : (w.W γ).Null (u - y)) :
    (w.Z γ).Null (j.share u - j.share y) := by
  simpa only [one_smul] using s.share_scale wt ru ry (r := 1) (by simpa only [one_smul] using hh)

omit [Ladder] in
lemma share_add (hu : (wed 20 γ).Cap x u.h) (hy : (wed 20 γ).Cap x y.h) :
    Ev (j.share (u+y) = j.share u + j.share y) := by
  have := s.toScaleOK
  evt [s.scene, s.toSensors.reads hu, s.toSensors.reads hy] with S ru ry
  have r (t) : ReadsThrough t u.h := fun x h _ => ru x h
  have t (t) : ReadsThrough t y.h := fun x h _ => ry x h
  have a : j.dial (u+y).h = j.dial u.h + j.dial y.h :=
    funext fun _ => S.dial_add (r _) (t _)
  have f (m n) : j.feed (u+y).h (m+n) = j.feed u.h m + j.feed y.h n :=
    funext fun _ => (S.feed_add (r _) (t _) _ _).self_of_nhds
  unfold Job.share
  rw [a]
  split
  · exact Prod.ext (f ..) rfl
  · exact Prod.ext (f ..) (Prod.ext (zero_add _).symm (add_sub_add_comm ..))

end Cabin

/-! ## Global band and toll estimates -/

open Window

namespace Cabin
variable [Ladder] (k : Cabin)
include k
variable {γ : ℋ ℝ} {u : ℋ j.St} {x c : ℝ}

omit [Ladder] in
lemma zone_split (h : (zone γ).Cap x u) :
    (zone γ).Null (j.L u - (j.core u + j.share u + j.packet u)) :=
  k.split (Z55 (w := .all)) h.h

/-- Global band estimate from the three pieces. -/
lemma band [Ground] (r : Rack j) (wt : Weight γ) (lo : 2*p ≤ x) (hi : x ≤ j.top)
    (h : (zone γ).Band j.order x c u) :
    (zone γ).Band j.order x (c + 0.001*b) (j.L u) := by
  have a := k.core_band (Z55 (w := .all)) lo h
  have hw := (h.restrict wedge20S).widen hi
  have l := (k.share_band wt (w := .all) hw).widen lo
  have p := (r.band wt hw).1.widen lo
  refine ((a.grow ?_).add (l.grow (by price)) |>.add (p.grow (by price))).of_null
    (k.zone_split h.cap).symm
  have : j.top ≤ Epoch.big 700000 := by unfold Job.top Job.limit; split <;> price
  price only [hi.trans this]

/-- Cost of restoring the scale feed, gaining from the small scale functional. -/
lemma feed_toll (wt : Weight γ) {f : ℋ j.Field}
    (hh : (wed 20 γ).Cap x f) (hb : (wed 20 γ).Bd c f) :
    (full 20 γ).Band j.order (2*p) (c - 0.009) (j.feed f (j.dial f) - j.feed f 0) := by
  have b := k.feed_band wt (j := j) (h := 0) View.Low.zero (k.dial_band wt (w := .all) hb)
  apply (b.grow (by price)).congr
  evt [k.scene, k.toSensors.reads hh] with s r
  rw [s.feed_change r, sub_zero]

end Cabin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
