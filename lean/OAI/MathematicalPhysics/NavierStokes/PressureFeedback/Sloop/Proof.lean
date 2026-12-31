module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Reset
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Listen
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VerificationOfFullPathDepthClocks
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Pull

/-!
# Crossing a dip; conclusion of the geometry for the short solver

The two-companion trick:

* `upper`: resetting companion — paid at the flat depth, even
  during the dip.
* `bob`: dip companion — a suitable placement at the dipped depth;
  used to pay for the dipping room only.
* `cross`: actual placement — uses the thread off the active lanes as
  well, and there gets a weaker paired price.

Both `upper` and `bob` are full-width companions; thus they give us
extensions through the whole offset workspace for each active placement.
We just need the right identifications and equality on open rooms.

Conclusions `Dive.sail` and `Helm.plot`.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters Signature
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Sloop
open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open VorticityClearance NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise
@[expose] public section
variable [Scale] [p : Params]

wvariable LaunchLabels.Address Material.Farm

wvariable Day Act Encore Hall Interlude

/-! ## Fake-reset to genuine placement, through the dip

On an ordinary leg the placement is just `reroute`. Through the dip
we assume a ball traversal `M` (shared by all offsets) as specified
below. We weld the resetting traversal, away from the support of
the thread, to the genuine traversal via M on labels fed to it
**after** application of the thread. Compatible by the ball
transport law.
-/

open Metric

variable {I : Type}

/-- Assumption: ball traversal. -/
structure SoundSide (j : ℕ) (w : Scroll I) (M : Path) : Prop where
  tame : Tame (reel.band j ×ˢ lee) (closedBall 0 spanT ×ˢ closedBall 0 (neckL ^ 2)) M 1
  det {t x} : t ∈ reel.band j → x ∈ lee → ‖(MovingDomain.frame M (t, x)).det‖ = 1
  close {t x} : t ∈ reel.band j → x ∈ lee →
    ‖M (t, x) - (reel.play j).f t x‖ ≤ Real.exp (0.02 * Cadence.delta) / splitDepth ^ 2
  inj {t} : t ∈ reel.band j → InjOn (MovingDomain.freeze M t) lee
  start : EqOn (MovingDomain.freeze M (reel.cut j)) id lee
  stop : EqOn (MovingDomain.freeze M (reel.cut (j + 1))) (reel.endpoint j) lee
  transport :
    let Y := reroute (atSea j) w
    ∀ t ∈ reel.band j, ∀ x ∈ stage I, Y (reel.cut j, x) ∈ lee →
      Y (t, x) = M (t, Y (reel.cut j, x))

/-- The actual motion. -/
def cross (j : ℕ) (w : Scroll I) (M : Path) : Scroll I :=
  fun p => if clen (reel.dock p.2.2) < reel.core / 2 then
    M (p.1, reel.anchor j (p.2.2 + w (reel.cut j, p.2)))
  else reroute (atSea j) w p

variable [Fintype I] [DecidableEq I] {J : ℕ} (b : Banner I J)

/-- Dip receipt. `Wear` claimed only inside the dip.
We claim aperture only in the active lanes. As in `OnCourse` we need not include
injectivity here (recover by trajectory uniqueness). -/
structure OnDip (j : ℕ) (w : Scroll I) (M : Path) (Y : Scroll I) : Prop where
  reg : RegularOn Y (reel.band j ×ˢ stage I)
  size : ∀ x ∈ reel.band j ×ˢ stage I, ‖Y x‖ ≤ 1
  wear {t} : t ∈ reel.band j → t ∈ Ioo dipStart dipEnd → ∀ σ τ,
    Wear workspace t2.m (sectionAt Y σ) (sectionAt Y τ) t
  near {t} : t ∈ reel.band j → ∀ σ c, ∀ x ∈ workspace ∩ lanes c,
    Near (sectionAt Y σ) (Function.uncurry (reel.run j)) t x (d₂ c t2.m t)
  tack {t} : t ∈ reel.band j → Tack b front t2.m (sectionAt Y) t
  start : ∀ x ∈ stage I,
    Y (reel.cut j, x) = reel.anchor j (x.2 + w (reel.cut j, x))
  stop : ∀ x ∈ stage I,
    Y (reel.cut (j + 1), x) = reel.anchor (j + 1) (x.2 + w (reel.cut (j + 1), x))
  agree {t} : t ∈ reel.band j → ∀ σ, ∀ x ∈ workspace ∩ lanes true,
    Y (t, σ, x) = reroute (atSea j) w (t, σ, x)
  traj : ∀ x ∈ stage I,
    (∀ t ∈ reel.band j, Y (t, x) = reroute (atSea j) w (t, x)) ∨
    ∃ y ∈ lee, ∀ t ∈ reel.band j, Y (t, x) = M (t, y)

/-- Paid slip and ball traversal for crossing a dipping step. -/
structure Helm.Dive (j : ℕ) (w : Scroll I) (M : Path) : Prop
    extends Skiff (atSea j) (reel.play j) neckL where
  step : j ∈ reel.dipSteps
  named : Named b
  slip : Carried b (atSea j) w
  float : Sloop.SoundSide j w M

end

namespace Helm

-- Working in a fixed environment.

open Metric

variable [Scale] [p : Params]

wvariable HarmonicTransfer.FarApart YardLaws ReferenceMotion.Plate.OnScreen LaunchLabels.AddressOK
wvariable GridOK ArcOK Optics Recorded Depth₂

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}
variable {j : ℕ} {q : Seat I} {t : 𝓡} {x : AsymptoticVector3}

section Companions

/-!
## On a dipping leg

The second companion extends the active placement in the dipping room.
Here we follow the ball traversal over the auxiliary dock; use the slip
frozen at the initial date. Compared with the resetting companion,
the depth for normalization dips (but the prices of the slip don't
change).
-/

def below (j : ℕ) : Voyage :=
  { atSea j with
    S := Function.uncurry (reel.runAux j)
    R := reel.depth j }

def floatAux (j : ℕ) (M : Path) : Path :=
  fun q => M (q.1, reel.aux j q.2)

/-- The dip companion follows M at the auxiliary dock with the slip
as frozen at the first cut of the leg. -/
def bob (j : ℕ) (w : Scroll I) (M : Path) : Scroll I :=
  shift (still (floatAux j M)) (fun q => w (reel.cut j, q.2))

abbrev upper (j : ℕ) := (reroute (I := I) (atSea j))

section

omit [FarApart] [Material.Farm] [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [GridOK] [ArcOK] [Optics] [Depth₂]

lemma half : reel.core / 2 ≤ reel.core :=
  div_le_self cabin.pos.le one_le_two

lemma overlap : reel.core / 4 + 1 < reel.core / 2 := by
  linarith only [Recorded.core_ge]

lemma quarter : reel.core / 4 < reel.core / 2 :=
  (lt_add_one _).trans overlap

end

namespace Dive

variable {w : Scroll I} {M : Path} (h : Helm.Dive b j w M)
include h

section

omit [FarApart] [YardLaws] [Day] [Hall] [JoinedLayer.Page] [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [Encore] [Act] [GridOK] [ArcOK] [Optics] [LaunchDepth.Cabinet] [Recorded] [Depth₂]

lemma first : reel.cut j ∈ reel.band j := h.time.start

lemma entering (x) : (atSea j).S (reel.cut j, x) = reel.dock x := by
  rw [h.dock]
  exact congrFun h.start _

lemma auxiliary (x) : (below j).S (reel.cut j, x) = reel.aux j x :=
  congrFun h.start _

lemma cut : j ∈ reel.dipCuts := ⟨h.step.1, h.step.2.le⟩

lemma entry_aux : (fun p : 𝓡 × AsymptoticVector3 => reel.aux j p.2) =
    reeve (below j).S (reel.cut j) := funext fun _ => (h.auxiliary _).symm

end

omit [FarApart] [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma index : j < reel.m := h.step.2.trans Recorded.timing.exit_lt

omit [FarApart] [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma last : reel.cut (j + 1) ∈ reel.band j :=
  subset_thicken (Real.exp_pos _)
    (right_mem_Icc.mpr (Recorded.timing.cut_le (Nat.le_succ _) h.index))

omit h [FarApart] [Material.Farm] [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma shallower (j) : (below j).R ≤ (atSea j).R :=
  Recorded.timing.depth_le_base

omit [FarApart] [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma base : (atSea j).R ≤ R₂ t2.m := (Recorded.timing.base_bounds h.index.le).2

omit [FarApart] [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma floor : (below j).R ≤ R₂ t2.m := (shallower j).trans h.base

section

omit [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [ArcOK] [Optics] [Depth₂]

lemma bottom : dipDepth ≤ (below j).R := Recorded.timing.depth_lo h.index.le

lemma warp : Warp (reel.thread j) tilt := by
  refine (Recorded.warp h.cut).symm.mono ?_
  change (splitDepth / (below j).R) ^ 2 ≤ tilt
  trop [h.bottom]

lemma smooth : Smooth (below j) := by
  have c := Recorded.pane_aux h.step
  have dp : 1 ≤ (below j).R := le_trans (by tfast) h.bottom
  exact ⟨h.time,
    ⟨c.reg.mono (prod_mono (subset_univ _) .rfl), fun _ => c.at' trivial,
      fun _ => c.ode trivial⟩,
    dp, h.wax, le_trans (by trop [dp, (shallower j)]) h.wide⟩

end

omit [FarApart] [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [GridOK] [ArcOK] [Optics] in
lemma clock (ht : t ∈ reel.band j) : d₂ true t2.m t = (atSea j).R := by
  rcases Depth₂.band true le_rfl h.index ht with e | e
  · exact e
  have m : reel.enter ≤ j + 1 := h.cut.1.trans (Nat.le_succ j)
  simpa [knot, Reel.base, m, show j + 1 ≤ reel.exit from h.step.2, h.depth] using e

omit [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [ArcOK] [Optics] in
lemma clock_dip (ht : t ∈ reel.band j) : Buckled (below j) (d₂ false t2.m t) := by
  rcases Depth₂.band false le_rfl h.index ht with e | e
  · rw [e]
    exact h.smooth.buckle_self
  · rw [e]
    exact ⟨Recorded.timing.depth_next h.index, Recorded.timing.depth_prev h.index⟩

omit [FarApart] [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma ceiling : (below j).R ≤ splitDepth := (shallower j).trans_eq h.depth

section

omit [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [ArcOK] [Optics] [Depth₂]

/-- The tolerance margins. This is why the dipped companion
can afford a slip from the undipped resetting placement. -/
lemma slip_budget :
    rate 494 / ((atSea j).R * (below j).R) ≤ error (below j) := by
  rw [h.depth, error, gear, show (below j).Z = exitRate from rfl]
  trop [h.bottom]

lemma float_budget :
    Real.exp (0.02 * Cadence.delta) / splitDepth ^ 2 ≤ error (below j) := by
  rw [error, gear, show (below j).Z = exitRate from rfl]
  trop [h.bottom, h.ceiling]

lemma aux_width :
    rowDirs (below j).Z ⊆ Geo.box (below j).R ((below j).R / rate 430) :=
  fun _ m => ⟨m.1.trans (by trop [h.smooth.deep]),
    m.2.trans (by trop [h.smooth.deep, h.smooth.wide])⟩

end

omit [YardLaws] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma moors (mx : x ∈ workspace) : reel.aux j x ∈ lee := by
  exact cabin.safe_of_le ((Recorded.aux_left h.cut (work_disk mx)).trans (quarter.le.trans half))

omit [ArcOK] [Optics] [Depth₂] in
lemma aux_map (t) (mx : x ∈ workspace) :
    PositiveOrderJetBound (broad (below j).Z) (fun q => (q.1, reel.aux j q.2)) (t, x) berth := by
  have g := h.smooth
  have zero := mem_of_mem_nhds g.region.nhds
  have a : (reel.cut j, x) ∈ (below j).leg.J ×ˢ workspace := ⟨h.first, mx⟩
  refine PositiveOrderJetBound.prod (PositiveOrderJetBound.id zero .rfl).fst ?_
  rw [h.entry_aux]
  exact (feed (g.broad_tame.jet a).reg
    (((g.frame_tame g.buckle_self).jet a).mono_set g.widths)
    zero g.pos (C := neckL ^ 2) (r := (below j).R / rate 430)
    (by trop [g.pos]) h.aux_width t).1.mono
    (fun _ m => mem_closedBall_zero_iff.mpr m)

omit [ArcOK] [Optics] [Depth₂] in
lemma tame :
    Tame ((below j).leg.J ×ˢ workspace) (broad (below j).Z) (floatAux j M) 1 where
  reg := by
    have r : RegularOn (fun p : 𝓡 × AsymptoticVector3 => reel.aux j p.2)
      ((below j).leg.J ×ˢ workspace) := by
      rw [h.entry_aux]
      exact h.smooth.broad_tame.reg.comp ((RegularOn.const _).prod RegularOn.id.snd)
        (fun _ m => ⟨h.first, m.2⟩)
    exact h.float.tame.reg.comp (RegularOn.id.fst.prod r) (fun _ m => ⟨m.1, h.moors m.2⟩)
  jet {q} m :=
    have hx : (q.1, reel.aux j q.2) ∈ reel.band j ×ˢ lee := ⟨m.1, h.moors m.2⟩
    (h.float.tame.jet hx).comp (f := fun p : 𝓡 × AsymptoticVector3 => (p.1, reel.aux j p.2))
      (x := q) (h.aux_map _ m.2)

omit [ArcOK] [Depth₂] in
theorem dipped : Companion b (below j) (bob j w M) := by
  have y : Companion b (below j) (still (floatAux j M)) := by
    refine companion_still h.named h.smooth h.tame ?_
      (fun _ m => (h.float.close m.1 (h.moors m.2)).trans h.float_budget)
    intro _ mt x mx y my eq
    have e := h.float.inj mt (h.moors mx) (h.moors my) eq
    apply (h.smooth.pane.at' h.first).inj (work_disk mx) (work_disk my)
    exact (h.auxiliary x).trans (e.trans (h.auxiliary y).symm)
  exact y.flex h.toPrices (shallower j) h.slip_budget
    (fund_const h.named h.toPrices (h.slip.spent h.first) _)

omit [ArcOK] [LaunchDepth.Cabinet] [Recorded] [Depth₂] in
theorem flat : Companion b (atSea j) (upper j w) := reset h.named h.toAfloat h.slip

end Dive

omit [FarApart] [Material.Farm] [YardLaws] [JoinedLayer.Page] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK]
  [GridOK] [ArcOK] [Optics] [LaunchDepth.Cabinet] [Interlude] [Recorded] [Depth₂] in
lemma vertical : secZ t2.m = headroom := by simp [secZ, headroom]

omit [Material.Farm] [YardLaws] [JoinedLayer.Page] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK]
  [GridOK] [ArcOK] [Optics] [LaunchDepth.Cabinet] [Interlude] [Recorded] [Depth₂] in
lemma tall : exitRate ≤ secZ t2.m := by rw [vertical]; tfast

end Companions

section Masks

/-!
## Crossing the dip

The two formulae (follow the thread and ball / follow the reset)
agree in an annulus: the thread is trivial and the ball traversal
transports the reset trajectory. At a step's end the ball traversal
is exactly the given pure transition; in particular the slip on
labels in the inner region has returned to its initial value.
-/

def inner : Set AsymptoticVector3 := workspace ∩ {x | clen (reel.dock x) < reel.core / 2}
def outer : Set AsymptoticVector3 := workspace ∩ {x | reel.core / 4 + 1 < clen (reel.dock x)}

def root (j : ℕ) (w : Scroll I) (q : Seat I) := upper j w (reel.cut j, q)
def slot (j : ℕ) (w : Scroll I) (q : Seat I) := reel.thread j (root j w q)

def label (w : Scroll I) (t : 𝓡) (q : Seat I) := q.2 + w (t, q)

omit [FarApart] [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma port {x} (m : x ∈ workspace) : x ∈ inner ∨ x ∈ outer := by
  rcases lt_or_ge (clen (reel.dock x)) (reel.core / 2) with a | a
  · exact .inl ⟨m, a⟩
  exact .inr ⟨m, overlap.trans_le a⟩

omit [FarApart] [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma inner_safe {x} (m : x ∈ inner) : reel.dock x ∈ lee :=
  cabin.safe_of_le (m.2.le.trans half)

namespace Dive

variable {w : Scroll I} {M : Path} (h : Helm.Dive b j w M)
include h

section

omit [FarApart] [YardLaws] [JoinedLayer.Page] [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen] [LaunchLabels.AddressOK] [GridOK] [ArcOK] [Optics] [Depth₂]

lemma anchor (x) : reel.anchor j x = reel.thread j (reel.dock x) := by
  rw [Reel.anchor, Recorded.dock h.cut]; rfl

lemma mooring : slot j w q = reel.anchor j (label w (reel.cut j) q) := by
  rw [h.anchor]
  exact congrArg _ (h.entering _)

/-- On all of the inner mask, the threaded formula. -/
lemma in_formula (m : q.2 ∈ inner) :
    cross j w M (t, q) = M (t, slot j w q) := by
  rw [h.mooring, cross]
  exact ite_eq_left m.2

lemma safe_thread {y} (m : y ∈ lee) : reel.thread j y ∈ lee := by
  by_contra bad
  have big : reel.core / 4 < clen (reel.thread j y) :=
    (quarter.le.trans half).trans_lt
      (lt_of_not_ge fun lo => bad (cabin.safe_of_le lo))
  exact bad (by rw [(reel.thread j).injective (Recorded.small h.cut big)]; exact m)

end

section

omit [Encore] [Act] [GridOK] [ArcOK] [Optics] [LaunchDepth.Cabinet] [Recorded] [Depth₂]

lemma masks : OpenRep inner ∧ OpenRep outer := by
  have r := (seaworthy h.toAfloat).broad_tame.reg
  have d : RegularOn reel.dock workspace := by
    rw [← show (fun x => (atSea j).S (reel.cut j, x)) = reel.dock from funext h.entering]
    exact r.comp ((RegularOn.const _).prod .id) (fun _ m => ⟨h.first, m⟩)
  have l := work_open.inter_preimage d.ni.clen (.Iio (reel.core / 2))
  have r := work_open.inter_preimage d.ni.clen (.Ioi (reel.core / 4 + 1))
  exact ⟨l, r⟩

lemma drift_label (mt : t ∈ reel.band j) (m : q.2 ∈ workspace) :
    ‖reel.dock (label w t q) - reel.dock q.2‖ ≤ slack := by
  rw [← h.entering, ← h.entering]
  exact ((seaworthy h.toAfloat).drift h.toPrices le_rfl h.first m
    ((h.slip.spent mt).bound q ⟨trivial, m⟩)).trans (by rw [h.depth]; tfast)

lemma drift_root (m : q.2 ∈ workspace) :
    ‖root j w q - reel.dock q.2‖ ≤ slack := by
  change ‖(atSea j).S _ - _‖ ≤ _
  rw [h.entering]
  exact h.drift_label h.first m

end

section

omit [GridOK] [ArcOK] [Optics] [Depth₂]

lemma in_root (m : q.2 ∈ inner) : root j w q ∈ lee :=
  lee_spot.near (inner_safe m) ((h.drift_root m.1).trans_lt (by tfast))

lemma in_slot (m : q.2 ∈ inner) : slot j w q ∈ lee := h.safe_thread (h.in_root m)

lemma trailing (mt : t ∈ reel.band j) (m : q.2 ∈ inner) :
    upper j w (t, q) = M (t, root j w q) :=
  h.float.transport _ mt _ ⟨trivial, m.1⟩ (h.in_root m)

lemma shy (mt : t ∈ reel.band j) (m : q.2 ∈ outer) :
    reel.anchor j (label w t q) = reel.dock (label w t q) := by
  let x := reel.dock q.2
  let y := reel.dock (label w t q)
  have near : clen (x - y) < 1 := by
    by_contra! high
    have u := norm_mono zero_le_one high
    rw [norm_one, norm_clen, norm_sub_rev] at u
    exact ((h.drift_label mt m.1).trans_lt (by tfast)).not_ge u
  have move : clen x - clen y < 1 :=
    ((le_abs_self _).trans (abs_clen_sub_clen_le x y)).trans_lt near
  have far : reel.core / 4 + 1 < clen x := m.2
  rw [h.anchor]
  exact Recorded.small h.cut
    (lt_of_add_lt_add_right (far.trans (sub_lt_iff_lt_add'.mp move)))

/-- On all of the outer mask, the unthreaded formula.
In the overlap, the thread is trivial and the resetting placement
is transported by the ball. -/
lemma out_formula (mt : t ∈ reel.band j) (m : q.2 ∈ outer) :
    cross j w M (t, q) = upper j w (t, q) := by
  by_cases n : q.2 ∈ inner
  · rw [h.in_formula n, h.trailing mt n, h.mooring, h.shy h.first m, ← h.entering]
    rfl
  · exact ite_eq_right (fun a => n ⟨m.1, a⟩)

lemma begin (m : q.2 ∈ workspace) :
    cross j w M (reel.cut j, q) = reel.anchor j (label w (reel.cut j) q) := by
  rcases port m with n | n
  · rw [h.in_formula n, ← h.mooring]
    exact h.float.start (h.in_slot n)
  · rw [h.out_formula h.first n, h.shy h.first n]
    exact h.entering _

end

omit [Encore] [Act] [GridOK] [ArcOK] [Optics] [LaunchDepth.Cabinet] [Recorded] [Depth₂] in
lemma relabel (mt : t ∈ reel.band j) (m : q.2 ∈ workspace) :
    label w t q ∈ LaunchLabels.Address.disk :=
  work_disk ((h.slip.spent mt).work h.toPrices _ m)

omit [GridOK] [ArcOK] [Optics] [Depth₂] in
/-- Crucial lock: for an inner label the slip at the final cut
is exactly its initial value. Indeed, apply the pure endpoint map,
use transport and the ball's own endpoint identity, and cancel by
injectivity. This makes successive threaded legs match. -/
lemma lock (m : q.2 ∈ inner) :
    label w (reel.cut (j + 1)) q = label w (reel.cut j) q := by
  apply (h.pane.at' h.last).inj (h.relabel h.last m.1) (h.relabel h.first m.1)
  change upper j w (reel.cut (j + 1), q) = (atSea j).S _
  rw [h.trailing h.last m, h.dock, ← h.entering]
  exact h.float.stop (h.in_root m)

omit [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma finish (m : q.2 ∈ workspace) :
    cross j w M (reel.cut (j + 1), q) = reel.anchor (j + 1) (label w (reel.cut (j + 1)) q) := by
  rw [← Recorded.anchor_next h.index (h.relabel h.last m), Function.comp_apply]
  rcases port m with n | n
  · rw [h.in_formula n, h.lock n, ← h.mooring]
    exact h.float.stop (h.in_slot n)
  · rw [h.out_formula h.last n, h.shy h.last n]
    exact h.dock _ _

omit [ArcOK] [Depth₂] in
lemma regular : RegularOn (cross j w M) (reel.band j ×ˢ stage I) := by
  have ext : workspace = inner ∪ outer :=
    Subset.antisymm (fun _ => port) (union_subset inter_subset_left inter_subset_left)
  have op : OpenRep (reel.band j) := h.time.op
  have r := h.flat.tame.reg
  rw [stage, ext, prod_union, prod_union]
  refine RegularOn.union ?_ ?_ (op.prod (.prod .univ h.masks.1))
    (op.prod (.prod .univ h.masks.2))
  · have u : RegularOn (fun p => M (p.1, slot j w p.2))
        (reel.band j ×ˢ univ ×ˢ inner) := by
      refine h.float.tame.reg.comp (RegularOn.id.fst.prod ?_) (fun _ m => ⟨m.1, h.in_slot m.2.2⟩)
      exact h.warp.reg.comp
        (r.comp ((RegularOn.const (reel.cut j)).prod RegularOn.id.snd)
          (fun _ m => ⟨h.first, trivial, m.2.2.1⟩))
        (mapsTo_univ ..)
    exact u.congr (fun _ m => h.in_formula m.2.2)
  · exact (r.mono (prod_mono .rfl (prod_mono .rfl inter_subset_left))).congr
      (fun _ m => h.out_formula m.1 m.2.2)

omit [ArcOK] [Depth₂] in
lemma size (mt : t ∈ reel.band j) (m : q.2 ∈ workspace) :
    ‖cross j w M (t, q)‖ ≤ 1 := by
  rcases port m with n | n
  · rw [h.in_formula n]
    exact h.float.tame.bound ⟨mt, h.in_slot n⟩
  · rw [h.out_formula mt n]
    exact h.flat.tame.bound ⟨mt, trivial, m⟩

/-! ## Paired Warp -/

open scoped Topology

omit [ArcOK] [Depth₂] in
/-- On all labels, no need for cheapness, just the paired passive price. -/
lemma paired (mt : t ∈ reel.band j) (σ) (m : x ∈ workspace) :
    Paired (sectionAt (cross j w M) σ) t x splitDepth headroom := by
  let Y := sectionAt (upper j w) σ
  have cheap u (mu : u ∈ reel.band j) : Low Y u x splitDepth headroom := by
    rw [← h.depth, ← vertical]
    exact h.flat.low_price _ h.flat.buckle_self tall mu m
  have op : IsOpen (reel.band j) := h.time.op.isOpen
  rcases port m with n | n
  · have a : (t, slot j w (σ, x)) ∈ reel.band j ×ˢ lee := ⟨mt, h.in_slot n⟩
    refine (through_thread h.warp (cheap _ h.first)
      (h.float.tame.jet a) (h.float.det a.1 a.2)).congr ?_
    filter_upwards [(op.prod h.masks.1.isOpen).mem_nhds (show (t, x) ∈ _ from ⟨mt, n⟩)] with p hp
    exact h.in_formula hp.2
  · refine (cheap_pair (cheap _ mt)).congr ?_
    filter_upwards [(op.prod h.masks.2.isOpen).mem_nhds (show (t, x) ∈ _ from ⟨mt, n⟩)] with p hp
    exact h.out_formula hp.1 hp.2

end Dive

end Masks

section Plots

/-!
## Following a disc through the dip

For an inner label, feed the disc of roots to the thread at a physical
width smaller than the reciprocal warp bound. Then use diagonal
evaluation for the ball traversal.
-/

variable {w : 𝓡 → Scroll I} {M : 𝓡 → Path}

omit [ArcOK] [Depth₂] in
public theorem plot (h : ∀ z, ‖z‖ < 1 → Helm.Dive b j (w z) (M z))
    (pw : Sig.Plot (reel.band j ×ˢ stage I) w)
    (pm : Sig.Plot (reel.band j ×ˢ lee) M) :
    Sig.Plot (reel.band j ×ˢ stage I) (fun z => cross j (w z) (M z)) := by
  have c := h 0 (by simp)
  have rst := reset_plot c.named c.toAfloat (fun z hz => (h z hz).slip) pw
  rintro ⟨t, q⟩ ⟨mt, mq⟩
  rcases port mq.2 with l | r
  case inr =>
    exact (rst (t, q) ⟨mt, mq⟩).congr (fun z hz => ((h z hz).out_formula mt r).symm)
  have small : WDisc (root j (w 0) q) slack (fun z => root j (w z) q) := by
    exact ⟨rfl, rst (_, q) ⟨c.first, mq⟩, fun {z} hz =>
      um_trans' ((h z hz).drift_root mq.2) (c.drift_root mq.2)⟩
  have pr : 0 < neckL ^ 2 := by tfast
  have cheap : neckL ^ 2 ≤ 1 := by tfast
  let u (z) := slot j (w z) q
  have p := c.warp.asPrefix
  have warp : WDisc (u 0) (neckL ^ 2) u :=
    p.maps.maps p.pos p.le cheap (lee_spot.sub (c.in_root l)) small
  suffices d : BDisc (fun z => M z (t, u z)) 1 from
    d.disc.congr (fun z hz => ((h z hz).in_formula l).symm)
  refine BDisc.diag (g := fun z s => M z (t, u s)) ?_ ?_
  · intro s hs
    have m : (t, u s) ∈ reel.band j ×ˢ lee := ⟨mt, (h s hs).in_slot l⟩
    exact (pm _ m).bdisc fun z hz => (h z hz).float.tame.bound m
  · intro z hz
    have zero : 0 ∈ berth :=
      ⟨mem_closedBall_self (by tfast), mem_closedBall_self pr.le⟩
    have f := (h z hz).float.tame.right zero mt
    have sub : ball (u 0) (neckL ^ 2) ⊆ lee :=
      (ball_subset_ball cheap).trans (lee_spot.ball (c.in_slot l))
    exact (warp.of_cjet pr (f.reg.mono sub) (fun _ m => f.jet (sub m))).bdisc
      (f.bound (c.in_slot l))

end Plots

section Receipts

/-!
## Checking the dip receipt

Both active placements are escorted across the whole band
(at their respective clocks), checking both their low cost and
the proximity to the reference placements. The gate separation
for their union follows from pure separation by the same proximity.
-/

omit [YardLaws] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma leftward {x} (m : x ∈ room false) : x ∈ inner :=
  ⟨m.1, (Recorded.left ⟨work_disk m.1, m.2⟩).trans_lt quarter⟩

omit [YardLaws] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma rightward {x} (m : x ∈ room true) : x ∈ outer :=
  ⟨m.1, lt_of_le_of_lt
    ((overlap.le.trans half).trans (le_mul_of_one_le_left cabin.pos.le (by norm_num)))
    (Recorded.right ⟨work_disk m.1, m.2⟩)⟩

namespace Dive

variable {w : Scroll I} {M : Path} (h : Helm.Dive b j w M)
include h

omit [YardLaws] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma starboard {t} (m : x ∈ room true) :
    reel.run j t x = (atSea j).S (t, x) := by
  have far : reel.core / 4 < clen (reel.dock x) :=
    (lt_add_one _).trans (rightward m).2
  rw [h.dock, Reel.run, Function.comp_apply, h.anchor, Recorded.small h.cut far]

omit [YardLaws] [GridOK] [ArcOK] [Optics] [Depth₂] in
lemma portside {t} (m : x ∈ room false) :
    reel.run j t x = (below j).S (t, x) :=
  congrArg _ (Recorded.aux_here h.cut ⟨work_disk m.1, m.2⟩).symm

section

omit [Depth₂]

lemma to_right (mt : t ∈ reel.band j) :
    Escort b t2.m (cross j w M) t (room true) (atSea j) (upper j w) :=
  ⟨h.flat, mt, tall, h.base, room_gate _, fun _ _ m => h.out_formula m.1 (rightward m.2)⟩

lemma to_left (mt : t ∈ reel.band j) :
    Escort b t2.m (cross j w M) t (room false) (below j) (bob j w M) := by
  refine ⟨h.dipped, mt, tall, h.floor, room_gate _, ?_⟩
  intro σ p mp
  let q := (σ, p.2)
  let u := label w (reel.cut j) q
  have m : u ∈ lanes false :=
    (h.soft ((h.slip.spent h.first).bound q ⟨trivial, mp.2.1⟩)).lanes mp.2.2
  change cross j w M (p.1, q) = M (p.1, reel.aux j u)
  rw [h.in_formula (leftward mp.2), h.mooring,
    Recorded.aux_here h.cut ⟨h.relabel h.first mp.2.1, m⟩]

lemma tack (mt : t ∈ reel.band j) :
    Tack b front t2.m (sectionAt (cross j w M)) t := by
  have l := h.to_left mt
  have r := h.to_right mt
  rw [rooms]
  refine l.join r (fun _ σ x mx y my => ?_)
  let f := see (cross j w M) t σ
  let p := (below j).S (t, x)
  let q := (atSea j).S (t, y)
  have left : ‖f x - p‖ < (rate 310)⁻¹ :=
    (l.near l.buckle_self σ mx (fun _ _ => rfl)).pos.trans_lt (by trop [l.deep])
  have right : ‖f y - q‖ < (rate 310)⁻¹ :=
    (r.near r.buckle_self σ my (fun _ _ => rfl)).pos.trans_lt (by trop [r.deep])
  have gap : gapW ≤ ‖p - q‖ :=
    Recorded.apart_aux h.step t ⟨work_disk mx.1, mx.2⟩ ⟨work_disk my.1, my.2⟩
  by_contra! fail
  rw [norm_sub_rev] at left
  exact (gap.trans (um_trans left.le (um_trans fail.le right.le))).not_gt (by tfast)

end

/-- On each active lane at every date the actual placement agrees
with an appropriate companion, while the pure transition agrees there
with the same companion's panel. -/
lemma holds (mt : t ∈ reel.band j) (c) :
    ∃ v X, Escort b t2.m (cross j w M) t (room c) v X ∧
      Buckled v (d₂ c t2.m t) ∧
      EqOn (Function.uncurry (reel.run j)) v.S (v.leg.J ×ˢ room c) := by
  cases c with
  | false => exact ⟨_, _, h.to_left mt, h.clock_dip mt, fun _ m => h.portside m.2⟩
  | true =>
    rw [h.clock mt]
    exact ⟨_, _, h.to_right mt, h.flat.buckle_self, fun _ m => h.starboard m.2⟩

public theorem sail : OnDip b j w M (cross j w M) where
  reg := h.regular
  size _ m := h.size m.1 m.2.2
  wear mt inside σ τ := {
    active := by
      intro c x m
      obtain ⟨_, _, e, bk, _⟩ := h.holds mt c
      exact e.cheap bk σ m
    shift := by
      intro c x m
      obtain ⟨_, _, e, bk, _⟩ := h.holds mt c
      exact e.steady bk σ τ m
    flat := fun n => (n inside).elim
    warp := by
      rw [h.clock mt, h.depth, vertical]
      exact h.paired mt σ }
  near mt σ c x mx := by
    obtain ⟨_, _, e, bk, u⟩ := h.holds mt c
    exact e.near bk σ mx u
  tack := h.tack
  start _ m := h.begin m.2
  stop _ m := h.finish m.2
  agree mt _ _ m := h.out_formula mt (rightward m)
  traj q m := by
    rcases port m.2 with n | n
    · exact .inr ⟨slot j w q, h.in_slot n, fun _ _ => h.in_formula n⟩
    · exact .inl fun _ mt => h.out_formula mt n

end Dive

end Receipts

end Helm

end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
