module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.AndVelocityEstimates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Afterburn
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.SliceFeed
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Line
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Display

/-!
# Main receipts through snapshots

Paper IV, §GV. Let the two rooms play (see `Screening.Pair`) and
assess a body feed before posing. Thus bill each through-time
snapshot of the Main chamber; match at the raw assignment;
allow the proxy to be queried across time slices; prove exterior
agreement against the reference; run the engine on each interval
in its own intrinsic coordinates. The pose fees used here are
needed just to identify speed and viscosity.

`Deals` is what lets us do this for both intervals/takes, e.g.,
through the time of assignment and also from it onward with the
edited value.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.CavityDisplay

open Set Filter Topology Metric
open scoped FastVector ContDiff

open HarmonicTransfer.Asymptotic Mesh PhysicalCascade Calendar PressureFeedback Cage ChamberPackets
open AmbientField (Climate)
open Activation (Screens)
open PoseLine (bundle)

-- Let the pair of rooms play from landing through the entire slot.
namespace Screening

section

variable [Scale] {i : ℕ} {k : Take} {t : ℝ}

abbrev dura (i) (k : Take) := Icc k.mainStart (k.mainStop i)

lemma closed : k.main i ⊆ dura i k := by
  cases k
  · exact Subset.rfl
  · exact Ico_subset_Icc_self

lemma bounds : 0.13 ≤ k.mainStart ∧ k.mainStop i ≤ lastTime i := by
  cases k
  · exact ⟨le_rfl, (Activation.R.life_lt i).le⟩
  · exact ⟨by norm_num [Take.mainStart], le_rfl⟩

lemma range : dura i k ⊆ wakes i := Icc_subset_Icc (bounds (i := i)).1 bounds.2
lemma half : k.spin i ⊆ FrameRegistration.Raw.main i := Ico_subset_Ico (bounds (i := i)).1 bounds.2

variable [p : Params]

def rad (i : ℕ) : Take → ℝ
  | .pre => writerRad i
  | .post => postRad i

def tariff (i : ℕ) : Take → ℝ
  | .pre => high 947 i
  | .post => high 947.6 i

abbrev pass := high 947.9

lemma margin [Separated p] [Tropical.Funded i] : Margin i (tariff i k) (pass i) := by
  cases k <;> rw [tariff] <;> constructor <;> bank

variable [Almanac] [Stamped i] [Separated p] [Tropical.Funded i]

def seat (i : ℕ) (t : ℝ) (x : R3) := 0.2 < D i t x

omit [Almanac] in
lemma radius (i) [Tropical.Funded i] : Usable i (rad i k) := by
  cases k <;> rw [rad] <;> constructor <;> bank

lemma small (ht : t ∈ dura i k) {x} (hx : seat i t x) : ‖x‖ ≤ cabin i :=
  (Stamped.d.small (range ht)
    (le_trans (by norm_num) (le_of_lt hx))).trans (by bank)

lemma nearby (ht : t ∈ dura i k) {x y} (hx : ‖x‖ ≤ 0.39 * cash 218 i)
    (h : ¬ seat i t x) (hy : y ∈ closedBall x (rad i k)) :
    y ∈ Activation.R.region i ∧ D i t y ≤ 0.32 := by
  constructor
  · exact fun j => (PiLp.norm_apply_le y j).trans ((radius i).inside hx hy).le
  · rw [mem_closedBall, dist_eq_norm] at hy
    apply le_trans (b := D i t x + 0.01)
    · cases k
      · exact writer_guard (range ht) ht.2 hy
      · exact post_guard (range ht) hy
    · linarith only [show D i t x ≤ 0.2 from not_lt.mp h]

end

section

variable [Scale] [p : Params] [Calendar] [SlotSession] [Almanac]
variable [Width] [Screens] [Lilt.Pilot] [Overture] [ClimateLine] [Midpoint]
variable [Lighthouse] [Command] [Afterburn] [Valve] [Climate] [Main.Downbeat] [ReelClock] [Castle]

/-- For the film: exact identification of Main's feed with
the reports through writing and from assignment. -/
public class Contributes [MainFeed] : Prop where
  pre {i} (s : SlotSession.Session i) : MainFeed.mainQ s .pre = (Burner.span s).q i
  post {i} (s : SlotSession.Session i) : MainFeed.mainQ s .post = (Afterburn.span s).q i

variable {i : ℕ}

def room (s : Session i) : Take → Span
  | .pre => Burner.span s
  | .post => Afterburn.span s

def tape (s : Session i) : Take → RawFax i
  | .pre => Burner.proxy s
  | .post => Afterburn.proxy s

@[implicit_reducible] def feed : MainFeed where
  mainQ {i} s k := (room s k).q i

attribute [local instance] feed

structure Pair (i : ℕ) : Prop where
  table : Table i
  pre : Burner.Given i
  post : Afterburn.Given i

namespace Pair

variable (P : Pair i)
include P

lemma charge (s : Session i) (k) :
    (room s k).Fee i k.mainStart (k.mainStop i) (tariff i k) (rad i k) (tape s k) := by
  cases k
  · exact P.pre.fee s
  · exact (P.post.ticket s).fee

variable [Separated p] [Tropical.Funded i]

lemma warm (s : Session i) (k) :
    (room s k).Warm i k.mainStart (k.mainStop i) (pass i) :=
  P.table.warm margin (P.charge s k).toLoaded

variable [Stamped i]

lemma sealed (s : Session i) (k) :
    (room s k).Sealed i k.mainStart (k.mainStop i) (rad i k) (seat i) := by
  apply P.table.sealedKit margin (P.charge s k).toLoaded
  refine ⟨radius i, fun _ ht _ hx => small ht hx, fun t ht x hx h y hy => ?_⟩
  obtain ⟨hy₁, hy₂⟩ := nearby ht hx h hy
  apply le_trans (b := chilly 0.011 i) _ (by bank)
  cases k
  · exact (P.post.ticket s).prior_tail _ ht _ hy₁ hy₂
  · exact (P.post.ticket s).tail _ ht _ hy₁ hy₂

/-! ## Display, thermal and cargo bills -/

lemma snapshots [Swept] : MainFeed.Good i where
  snapshot {s} _ k t ht := by
    have h := P.warm s k
    have h' := closed ht
    exact ⟨h.smooth t h', h.sol t h',
      fun _ hx => le_trans (b := cut i) (c := 0.8 * acr 1067 i) (h.support t h' hx)
        (by unfold cut; linarith only [show 0 ≤ acr 1067 i by bank]),
      h.jet t h', fun x => (h.cheap t h' x).trans (by bank)⟩
  tail {s} _ k t ht x hx :=
    ((P.sealed s k).q_tail t (closed ht) x
      (not_lt.mpr (hx.trans (by norm_num)))).norm_le.trans (by bank)
  marker {s} _ := by
    have h := (P.warm s .pre).holder 0.18
      ⟨by norm_num [Take.mainStart], le_rfl⟩
      (by rw [Take.mainStart]; norm_num; bank)
    exact h.subset (closedBall_subset_closedBall (by bank))
  same {s s' a j k} _ _ h ht hj := by
    refine congrArg (display i) ?_
    cases k
    · exact P.pre.past h _ ht le_rfl
    · have := hj rfl
      have hm : Mature i a j := by unfold Before at this; unfold Mature; omega
      exact P.post.past h hm ⟨ht.1, le_rfl⟩

section

omit [Stamped i]

lemma morning [Swept] [Preselected] : ∀ t ∈ Ico 1 (lastTime i),
    Extra i (mainQ (padRun i) .post t) := by
  have h := P.post.ticket (padRun i)
  intro t ht
  refine P.table.preload (margin (k := .post)) h.fee.toLit
    (h.dawn (Preselected.blank i)) _ ⟨le_trans (by norm_num) ht.1, ht.2.le⟩ ?_
  linarith only [ht.1, show vpow (-3) i ≤ 0.1 by bank]

lemma sew [PoseLine] [Swept] [MemoryGeometry.Roster]
    (hv : Valve.Good i)
    (ha : ∀ g : Lilt.Cargo i, display i (Lilt.launch g) = Helm.Cargo.landed i g) :
    MainFeed.Sewn i where
  open_slot {s} _ := (congrArg (display i) (P.pre.call s).runs).trans (ha _)
  assignment {s} _ := by
    have h := P.post.ticket s
    have f := (P.pre.fee s).whirl.slice 0.18 ⟨by norm_num, le_rfl⟩
    have g := h.fee.whirl.slice 0.18 ⟨le_rfl, (Activation.R.life_lt i).le⟩
    change display i _ - display i _ = _
    rw [room, room, ← P.table.display_sub g.smooth.continuous f.smooth.continuous, ← inv_pow]
    refine Eq.trans ?_ (hv.charge_eq s)
    have hc : Function.support (Valve.charge s) ⊆ {x | ‖x‖ ≤ cabin i} := fun _ hx =>
      (mem_closedBall_zero_iff.mp ((Valve.charge s).support_subset hx)).trans (by bank)
    exact P.table.exact_cargo (g.smooth.continuous.sub f.smooth.continuous) hc h.charge

/-! ## Exterior comparison -/

lemma breeze [KernelTheory] (castle : Castle.Bill i) (s : Session i) (k : Take)
    {t} (ht : t ∈ k.spin i) :
    JetBoundOn 1 1 1 (biotSavart 0 (mainQ s k t) - yRef i t) univ (big 298 i)⁻¹ := by
  have h := P.warm s k
  have ht' := Ico_subset_Icc_self ht
  rcases lt_or_ge t (ReelClock.a i) with ha | ha
  · rw [yRef, ite_eq_right (fun hh => ha.not_ge hh.2), sub_zero]
    apply (h.free t ht' _).weaken (by bank)
    cases k
    · exact fun x => ((P.pre.call s).bound _ ht' x).trans
        (by change (big 990 i)⁻¹ ≤ _; bank)
    · exact (P.post.ticket s).early _ ⟨ht'.1, ha.le⟩
  · cases k
    · exact (ha.not_gt (ht.2.trans_le P.post.times)).elim
    rw [yRef, ite_eq_left ⟨(half ht).1, ha⟩, Castle.wind]
    have hc : Function.support (Castle.ω i t) ⊆ {x | ‖x‖ ≤ cabin i} := fun _ hx =>
      (mem_closedBall_zero_iff.mp (castle.support t hx)).trans (by bank)
    have hs : Function.support (mainQ s .post t) ⊆ closedBall 0 (cut i) :=
      fun _ hx => mem_closedBall_zero_iff.mpr (h.support _ ht' hx)
    have compact {f : VF} {R} (h : Function.support f ⊆ closedBall 0 R) :
        HasCompactSupport f := .of_support_subset_isCompact (isCompact_closedBall _ _) h
    have hq : Continuous (mainQ s .post t) := (h.smooth _ ht').continuous
    rw [← biotSavart_sub hq (castle.smooth _).continuous
      (.inr ⟨compact hs, compact (castle.support t)⟩)]
    apply (P.table.cheap_bs _ _ _).weaken (by bank)
    · refine (Function.support_sub _ _).trans (union_subset ?_ ?_)
      · exact fun _ hx => (mem_closedBall_zero_iff.mp (hs hx)).trans (by bank)
      · exact fun _ hx => le_trans (b := cabin i) (c := rc i) (hc hx) (by bank)
    · exact (((h.jet _ ht').order (by decide)).sub
        ((castle.jet t).order (by decide))).weaken (by bank)
    · intro x
      have e := P.post.ticket s
      exact (P.table.cargo (e.fee.whirl.slice _ ht').smooth.continuous hc
        (e.late _ ⟨ha, ht'.2⟩) x).trans (by bank)

end

/-! ## Through-knot peeps -/

omit [Separated p] [Tropical.Funded i] [Stamped i] in
lemma view (s : Session i) {k : Take} {t} (ht : t ∈ k.spin i) :
    ⇑(Lighthouse.proxy s t) = (room s k).proxy i (rad i k) t := by
  have e : Lighthouse.proxy s t = tape s .pre t + tape s .post t := by
    rw [Afterburn.tape]
    rfl
  rw [e]
  cases k
  · rw [(P.charge s .post).off _ (fun hh => ht.2.not_ge hh.1), add_zero]
    exact (P.charge s .pre).on _ ht
  · rw [(P.charge s .pre).off _ (fun hh => hh.2.not_ge ht.1), zero_add]
    exact (P.charge s .post).on _ ht

omit [Stamped i] in
lemma window (s : Session i) :
    Windowed i (Ico 0.13 (lastTime i)) (Lighthouse.proxy s) := by
  have off (t) (ht : t ∉ Ico 0.13 (lastTime i)) :
      Lighthouse.proxy s t = 0 := by
    rw [Afterburn.tape]
    change tape s .pre t + tape s .post t = 0
    rw [(P.charge s .pre).off _ (fun hh => ht (half hh)),
      (P.charge s .post).off _ (fun hh => ht (half hh)), add_zero]
  refine ⟨off, ?_⟩
  intro a j t _ ht x
  rcases lt_or_ge t 0.13 with hl | hl
  · rw [off _ (fun hh => hl.not_ge hh.1),
      off _ (fun hh => hl.not_ge (hh.1.trans ht.1)), sub_self, norm_zero]
    exact (Real.exp_pos _).le

  have hleft := slice_left (a := a) (slice_positive ht)
  obtain ⟨k, ht₁, ht₂⟩ : ∃ k : Take, t ∈ k.spin i ∧ time i a j ∈ k.spin i := by
    rcases lt_or_ge t 0.18 with he | he
    · refine ⟨.pre, ⟨hl, he⟩, ?_, ht.1.trans_lt he⟩
      exact (slice_after_land hleft).mpr ((slice_after_land ht).mp hl)
    · refine ⟨.post, ⟨he, ht.2.trans (time_lt_last ..)⟩, ?_, time_lt_last ..⟩
      exact (slice_after_assign hleft).mpr ((slice_after_assign ht).mp he)
  rw [P.view s ht₁, P.view s ht₂]
  have h := (P.warm s k).oscillation (radius i (k := k))
    t (Ico_subset_Icc_self ht₁) _ (Ico_subset_Icc_self ht₂) x trivial
  apply h.norm_le.trans
  have hd : |t - time i a j| ≤ chilly 4 i := slice_dist ht
  bank [hd]

lemma peeps [Swept] : MainFeed.Peep i where
  proxy _ := P.window _
  view {s} _ {k} {_ x} ht hx hd := by
    rw [P.view s ht]
    have hx' : ‖x‖ ≤ 10 * rc i :=
      hx.trans (mul_le_mul_of_nonneg_right (by norm_num) (scalePower_pos _ _).le)
    exact ((P.sealed s k).peek _ (Ico_subset_Icc_self ht) _ hx'
      (not_lt.mpr (hd.trans (by norm_num)))).weaken (by bank)

/-! ## Kinematics -/

variable [Intake] [PoseLine] [FrameRegistration.Score] [Helm.Pinpoint]

omit [Stamped i] [Separated p] [Tropical.Funded i] in
lemma posed (s : Session i) (contract : Climate.Contract i) (pose : PoseLine.Given i)
    {k : Take} {t} (ht : t ∈ k.spin i) :
    (room s k).H t = Climate.read s t ∧
      (room s k).σ t = FrameRegistration.Raw.a (bundle s) t ∧
      (room s k).ν t = FrameRegistration.Raw.a (bundle s) t *
        (FrameRegistration.Raw.m (bundle s))⁻¹ ^ 2 * PhysicalCascade.viscosity i := by
  have main := half ht
  have early (hl : t < 1) : FrameRegistration.Raw.a (bundle s) t = 1 := by
    rw [(pose.geared s).rate ⟨le_trans (by norm_num) main.1, main.2⟩, ite_eq_left hl]
  cases k
  · have h : t < 0.18 := ht.2
    rw [early (h.trans (by norm_num))]
    constructor
    · change Lilt.drift _ _ = _
      rw [Climate.read, ite_eq_left h, Lilt.drift, Pi.add_apply, Lilt.breeze, ite_eq_left h]
    refine ⟨rfl, ?_⟩
    change Lilt.visc _ _ = _
    rw [Lilt.visc, contract.sky s, one_mul, mul_comm _ (PhysicalCascade.viscosity i)]
    split <;> rfl
  · have h := P.post.ticket s
    rw [room]
    have rate : (Afterburn.span s).σ t = FrameRegistration.Raw.a (bundle s) t := by
      rw [h.speed, Activation.R.speed, Activation.R.rate]
      rcases lt_or_ge t 1 with hl | hl
      · rw [early hl, ite_eq_right (fun he => hl.not_ge he.1), add_zero]
      · rw [ite_eq_left ⟨hl, main.2⟩, contract.speed s main]
    refine ⟨?_, rate, ?_⟩
    · rw [Climate.read, ite_eq_right (not_lt.mpr (show 0.18 ≤ t from ht.1))]
      exact h.climate ht
    · rw [h.visc, rate, contract.viscosity, mul_comm _ (PhysicalCascade.viscosity i)]
      congr 1
      simp [vpow, PhysicalCascade.viscosity, scalePower, ← Real.rpow_mul_natCast (Scale.pos i).le,
        mul_neg, Real.rpow_neg (Scale.pos i).le]

lemma runs (pose : PoseLine.Given i) (contract : Climate.Contract i)
    (s : Session i) (k : Take) :
    ∃ e : Engine, e.Running i k (mainQ s k) (bundle s) (Climate.read s) := by
  have w := P.warm s k
  have v := P.sealed s k
  have fee := P.charge s k
  refine ⟨⟨(room s k).ν, (room s k).v, (room s k).qdot i⟩, {
    evolves := w.dt.mono closed
    price := fun t ht y => (w.dot t (Ico_subset_Icc_self ht) y).trans (by bank)
    tail := fun t ht y hy =>
      ⟨(v.q_tail t (Ico_subset_Icc_self ht) y (not_lt.mpr hy)).weaken (by bank),
        (v.dot_tail t (Ico_subset_Icc_self ht) y (not_lt.mpr hy)).trans (by bank)⟩
    transport := fun t ht y hy =>
      w.pde t (Ico_subset_Icc_self ht) y (small (Ico_subset_Icc_self ht) hy)
    viscosity := fun _ ht => (P.posed s contract pose ht).2.2
    self_agree := ?_
    ink := ?_ }⟩
  · intro t ht y hy
    have hp := P.posed s contract pose ht
    have ht' := Ico_subset_Icc_self ht
    dsimp only
    rw [← hp.1, ← hp.2.1, fee.wind t ht', add_sub_add_left_eq_sub, ← smul_sub]
    have hv := v.self_fee t ht' y (hy.trans (mul_le_mul_of_nonneg_right
      (by norm_num) (scalePower_pos _ _).le))
    rw [← neg_sub]
    refine (hv.neg.const_smul ((room s k).σ t)).weaken ?_
    apply le_trans (mul_le_mul_of_nonneg_right (fee.rate_le t ht') (Real.exp_pos _).le)
    bank
  · rintro rfl
    exact (P.pre.call s).ink

end Pair

end

public theorem main [KernelTheory] :
    WStep (Deals Classic Burner.Charged Burner.Delivery Afterburn.Glowing
        Preselected PoseLine.Charged Climate.Licensed Valve.Paid Fortified)
      (MainFeed Contributes MainFeed.Clear : MainFeed.Fired) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  let F : MainFeed := feed
  have pair : Ev i, Pair i := by
    filter_upwards [Deals.good, Burner.Charged.good, Afterburn.Glowing.good] with i a b c
    exact ⟨a, b, c⟩
  refine ⟨F, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨?_⟩, ⟨?_⟩⟩
  · filter_upwards [pair, eventually_funded, Classic.good, Valve.Paid.good,
      Burner.Delivery.launch_landed, Fortified.bill] with i P _ _ hv ha h
    exact ⟨P.snapshots, P.sew hv ha, P.peeps,
      ⟨fun _ k _ ht _ _ => P.breeze h _ k ht _ trivial⟩, P.morning⟩
  · filter_upwards [pair, eventually_funded, Classic.good,
      PoseLine.Charged.good, Climate.Licensed.covers] with i P _ _ pose contract
    exact fun s _ k => P.runs pose contract s k

end Screening

end StableCascade.CavityDisplay

end

end OAI.MathematicalPhysics.NavierStokes
