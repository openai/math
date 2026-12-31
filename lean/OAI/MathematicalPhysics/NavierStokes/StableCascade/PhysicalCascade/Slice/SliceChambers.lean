module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Feeds
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Line
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FuseFeed
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.SliceFeed
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Slice.SliceLedger
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calculus
import OAI.Analysis.Calculus.RightDerivative.Calculus


open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PhysicalCascade.Slice

open Analysis.AsymptoticField Set Calendar Mesh Ribbon Filter Topology
open PoseLine (bundle Given)
open FrameRegistration.Raw (Air F Geared mainRide α)
open AmbientField (Climate atWall)
open scoped FastVector

-- Same station warranties throughout each block of the receipt.

/-! ## Shared rules -/

/-- Repricing on a subinterval. -/
theorem narrow {b : Piece} {a₁ a₂ b₁ b₂ p q} (h : b.Good a₁ b₁ p)
    (hs : Icc a₂ b₂ ⊆ Icc a₁ b₁) (ho : Ico a₂ b₂ ⊆ Ico a₁ b₁) (hp : p ≤ q) :
    b.Good a₂ b₂ q where
  moves := h.moves.mono hs
  pose _ ht := (h.pose _ (hs ht)).mono hp
  vel _ ht := ⟨(h.vel _ (ho ht)).1.trans hp, (h.vel _ (ho ht)).2.trans hp⟩
  scale := h.scale.trans hp
  evolves := h.evolves.mono hs
  jet _ ht := (h.jet _ (hs ht)).weaken hp
  dot _ ht y := (h.dot _ (ho ht) y).trans hp

theorem combine {v h u w b c : Flow} {y : R3} {p q : ℝ} (hs : JetBoundAt 1 1 1 (v - (h + b)) y p)
    (he : h =ᶠ[𝓝 y] u + w) (hw : JetBoundAt 1 1 1 (w - c) y q) :
    JetBoundAt 1 1 1 (v - (u + (b + c))) y (p + q) := by
  rw [show v - (u + (b + c)) = (v - (u + w + b)) + (w - c) by abel]
  exact (hs.congr (EventuallyEq.rfl.sub (he.symm.add .rfl))).add hw

section -- per-index lemmas up to invoiceStep

variable [Scale] [params : Params] {i : ℕ} {t : ℝ}
  {a j : ℕ} {k : Take} {x y : R3}

/-! ## Drift conversion at instantaneous poses -/

section
open FrameRegistration.Raw (P)
variable [FrameRegistration.Score] {d : FrameRegistration.Raw.Input}
  {b : FrameRegistration.Raw.Bundle}

private theorem speed_sq (h : Geared i d b) (ht : t ∈ FrameRegistration.Raw.main i) :
    α b t * (P b t).l⁻¹ ^ 2 = FrameRegistration.Raw.a b t * (FrameRegistration.Raw.m b)⁻¹ ^ 2 := by
  rw [h.speed ht, (h.axis ht).2.1, mul_inv, mul_pow]
  have hc : (F b t).l ^ 2 * (F b t).l⁻¹ ^ 2 = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (F b t).ne)]
  rw [mul_mul_mul_comm, hc, one_mul]

theorem diffuse_pose (h : Geared i d b) (ht : t ∈ FrameRegistration.Raw.main i) (ν : ℝ)
    {f : Flow} (hf : ContDiffAt ℝ 2 f y) :
    (α b t * ν) • (mainRide b t).diffuse f y =
      (FrameRegistration.Raw.a b t * (FrameRegistration.Raw.m b)⁻¹ ^ 2 * ν) • coordLaplacian f y := by
  change _ • (P b t).seat.diffuse f y = _
  rw [Frame.seat_diffuse _ hf, smul_smul, mul_right_comm, speed_sq h ht]

/-- For self Biot–Savart: `f` is velocity, posed according to our choice of
vorticity units (so with extra amplitude besides the `Frame.pull`). -/
theorem turn_self (h : Geared i d b) (ht : t ∈ FrameRegistration.Raw.main i)
    {f g : Flow} (he : f = FrameRegistration.Raw.m b ^ 2 • (P b t).symm.pull g) :
    α b t • (P b t).seat.turn f = FrameRegistration.Raw.a b t • g := by
  have hm : FrameRegistration.Raw.m b ≠ 0 := by
    intro hm
    exact (P b t).ne (by rw [(h.axis ht).2.1, hm, mul_zero])
  rw [he, Seat.turn_smul, Frame.seat_turn, Frame.pull_pull_symm,
    smul_comm (FrameRegistration.Raw.m b ^ 2), smul_smul, speed_sq h ht, smul_smul,
    inv_pow, inv_mul_cancel_right₀ (pow_ne_zero _ hm)]

/-- During the trip, deposing this self term uses the *raw*
rate on the inverse side and no residual main coefficient. -/
theorem turn_back (h : Geared i d b) (ht : t ∈ FrameRegistration.Raw.main i) (ht' : t < 1)
    {f g : Flow} (he : f = FrameRegistration.Raw.m b ^ 2 • (P b t).symm.pull g) :
    f = (α b t)⁻¹ • (P b t).seat.symm.turn g := by
  have hs : FrameRegistration.Raw.a b t = 1 :=
    (h.rate ⟨le_trans (by norm_num) ht.1, ht.2⟩).trans (ite_eq_left ht')
  have hr : α b t ≠ 0 := by rw [h.speed ht, hs, mul_one]; exact pow_ne_zero _ (F b t).ne
  have he' := turn_self h ht he
  rw [hs, one_smul] at he'
  rw [← he', Seat.turn_smul, inv_smul_smul₀ hr, ← Seat.trans_turn]
  simp

end

/-! ## Times and apertures -/

variable [Calendar]

theorem through_year (ht : t ∈ slice i 0 j) : t < 1 :=
  ht.2.trans_le (epoch_le_one ..)

variable [Separated params] [Tropical.Funded i]

omit [Calendar] in
theorem tiny_le : Fuse.tiny i ≤ error i := by bank

theorem trip_fit (hx : ‖x‖ ≤ acr 1064 i) : x ∈ fit i 0 j :=
  ⟨hx.trans (by bank), by simp⟩

/-- Minus berth (radius). Everything through the slice, not just
at knots. -/
abbrev berth := acr 1047

theorem minus_fit (hx : ‖x‖ ≤ berth i) : x ∈ fit i 0 j :=
  trip_fit (hx.trans (by bank))

omit [Calendar] in
theorem minus_region : Fuse.region i ≤ berth i := by bank

omit [Calendar] [Tropical.Funded i] in
theorem minus_reach (hx : ‖x‖ ≤ berth i) : ‖x‖ ≤ Fuse.reach i :=
  hx.trans (by bank)

omit [Calendar] [Tropical.Funded i] in
theorem minus_small (hx : ‖x‖ ≤ berth i) : ‖x‖ < 2 * acr 1048 i :=
  hx.trans_lt (by bank)

variable [Almanac] [Stamped i]

section

omit [Calendar] [Tropical.Funded i]

theorem minus_test (hx : 0.4 ≤ S i t x) : ‖x‖ ≤ berth i :=
  (Stamped.s.small trivial (le_trans (by norm_num) hx)).trans (by bank)

theorem main_narrow (ht : t ∈ FrameRegistration.Raw.main i)
    (hs : t < AmbientField.Raw.wideBegin i) (hd : 0.18 ≤ D i t y) :
    ‖y‖ < 2 * FrameRegistration.Raw.rm i := by
  have he : t ≤ 0.30 + (cash 210 i)⁻¹ := by
    refine le_trans hs.le (add_le_add le_rfl ?_)
    exact mul_le_of_le_one_left (by bank) (by norm_num)
  rw [Stamped.rounds ⟨ht.1, ht.2.le⟩ he] at hd
  exact (halo_small (by bank) (lt_of_lt_of_le (by norm_num) hd).ne').trans_lt (by bank)

theorem main_small (ht : t ∈ FrameRegistration.Raw.main i) (hd : 0.18 ≤ D i t y) :
    ‖y‖ < 2 * rc i ∧ ‖y‖ ≤ 3 * rc i :=
  have h := Stamped.d.small ⟨ht.1, ht.2.le⟩ (le_trans (by norm_num) hd)
  ⟨h.trans_lt (by bank), h.trans (by bank)⟩

end

variable [SlotSession] [PoseLine] (s : Session i) {r : Act}

section

variable [FitsMain i]

/-- Read a raw probe at Main scale: within the slightly enlarged
band it is clear for velocity identification. -/
theorem main_fit (ht : t ∈ slice i a j) (hm : t ∈ FrameRegistration.Raw.main i)
    {y : R3} (hd : 0.18 ≤ D i t y) :
    (poseP s t).seat.place y ∈ fit i a j := by
  rw [Frame.seat_place]
  apply Lens.fit_d (first_main ht hm.1)
  linear_combination hd + (abs_le.mp (posed_wave s ht hm y)).1

theorem main_test (ht : t ∈ slice i a j) (hm : t ∈ FrameRegistration.Raw.main i)
    {x : R3} (hd : 0.4 ≤ D i (time i a j) x) :
    0.18 ≤ D i t ((poseP s t).seat.home x) := by
  have h := (abs_le.mp (posed_wave s ht hm ((poseP s t).seat.home x))).2
  rw [← Frame.seat_place, Seat.place_home] at h
  linear_combination hd + h

omit [Calendar] [Tropical.Funded i] [Stamped i] in
/-- A query from a trip band lies in the exterior even
in intrinsic Main coordinates, and within proxy-comparison radius. -/
theorem peep_trip {x : R3} (hm : t ∈ FrameRegistration.Raw.main i)
    (hx : ‖x‖ ≤ acr 1064 i) (hd : D i t x ≤ 0.04) :
    ‖(poseP s t).seat.home x‖ ≤ 3 * rc i ∧
      D i t ((poseP s t).seat.home x) ≤ 0.08 := by
  constructor
  · exact (pose_back s hm (B := acr 1064 i) (by rwa [Seat.place_home]) (by bank)).trans
      (by bank)
  · rw [Frame.seat_home]
    linear_combination hd + (abs_le.mp ((FitsMain.back s hm).mask x)).2

omit [Calendar] [Stamped i] in
theorem main_scale (s : Session i) : ‖poseM s ^ 2‖ ≤ pigment i := by
  have hn : ‖poseM s‖ ≤ 1.01 :=
    abs_le.mpr ⟨le_trans (by norm_num) (FitsMain.rate s).1, (FitsMain.rate s).2⟩
  rw [norm_pow]; bank [hn]

end

variable {s}

-- Lane geometry for main.
namespace Main
variable [MinusFeed] [MainFeed] [TripFeed]

def crosswind (s : Session i) (t : ℝ) : Flow :=
  if t < 1 then biotSavart 0 (tripQ s .issue t) else 0

/-- Lane conditions for doing the main accounts. -/
structure Turn (s : Session i) (a j : ℕ) (r : Act) (k : Take) : Prop where
  closed : span i a j ⊆ k.main i
  half : slice i a j ⊆ k.spin i
  velocity {t : ℝ} : t ∈ slice i a j →
    biotSavart 0 (r.scene s t) = biotSavart 0 (posedMain s k t) + crosswind s t

omit [Separated params] [Tropical.Funded i] [Almanac] [Stamped i] in
theorem stay (hl : Act.During i a j .stay) : Turn s a j .stay .post where
  closed _ ht := Act.stay_span (hl.closed ht)
  half _ ht := Act.stay_era (hl.subset ht)
  velocity ht := by
    have hge : (1 : ℝ) ≤ _ := (hl.subset ht).1
    rw [crosswind, ite_eq_right hge.not_gt, add_zero]; rfl

omit [Separated params] [Tropical.Funded i] [Almanac] [Stamped i] in
theorem Turn.pose (hr : Turn s a j r k) (ht : t ∈ slice i a j) :
    t ∈ FrameRegistration.Raw.main i := is_main (hr.closed (Ico_subset_Icc_self ht))

variable [Swept] [Camera] [Covered i]

omit [Separated params] [Tropical.Funded i] [Almanac] [Stamped i] in
theorem duet (hs : Trial s) (hl : Act.During i a j (.duet k)) : Turn s a j (.duet k) k where
  closed _ ht := (Act.duet_span (hl.closed ht)).1
  half _ ht := (Act.duet_era (hl.subset ht)).1
  velocity ht := by
    rw [Covered.both hs (hl.closed (Ico_subset_Icc_self ht)),
      crosswind, ite_eq_left (Act.duet_era (hl.subset ht)).2.2]

end Main

/-! ## Exact air comparisons -/

variable [Command]

omit [Calendar] [Separated params] [Tropical.Funded i] [Almanac] [Stamped i] in
theorem base_year (s : Session i) (ht : t < 1) :
    base s t = FrameRegistration.Raw.atLarge i
      (FrameRegistration.Raw.regular (bundle s) t) + gust s t := by
  rw [base, Air, FrameRegistration.Raw.singular, ite_eq_left ht, add_zero]

variable [Width] [Intake] [Main.Downbeat]

def wall (s : Session i) (t : ℝ) := atWall (Intake.wall s) t

section
variable [Intake.Charged]

omit [Separated params] [Tropical.Funded i] [Almanac] [Stamped i] [PoseLine] [Command] in
theorem wall_off (s : Session i) (ht : 1 ≤ t) : wall s t = 0 := by
  have h := (Intake.Charged.wall i).support s t fun hn => hn.2.not_ge ht
  rw [wall, AmbientField.atWall]
  split
  · rw [show (Intake.wall s).1 t = 0 from congrArg Prod.fst h]
    rfl
  · rw [show (Intake.wall s).2 t = 0 from congrArg Prod.snd h]
    rfl

variable [TripFeed] [Lighthouse]
open Slice.Main (crosswind)

omit [Separated params] [Tropical.Funded i] [Stamped i] in
/-- Held return-wall comparison extends through later years with no wall. -/
theorem echo (h : TripFeed.Motion s) (ht : t ∈ FrameRegistration.Raw.main i)
    (hd : 0.18 ≤ D i t y) :
    JetBoundAt 1 1 1 (wall s t - speed s t • (poseP s t).seat.turn (crosswind s t))
      y (TripFeed.dust i) := by
  rw [crosswind]
  split
  · exact h.wall t ⟨ht.1, ‹_›⟩ y hd
  · rw [wall_off s (not_lt.mp ‹_›), Seat.turn_zero, smul_zero, sub_zero]
    exact JetBoundAt.zero.weaken (Real.exp_pos _).le

end

variable [FrameRegistration.Score] [Helm.Pinpoint]

section

variable [Valve] [ClimateLine] [Climate] [Overture]

/-- Shared ingredients. -/
structure Licensed (i : ℕ) : Prop where
  P : Given i
  weather : Climate.Contract i
  valve : Valve.Good i

variable (L : Licensed i)
include L

omit [Tropical.Funded i] [Stamped i] in
theorem fog_berth (s : Session i) (ht : t ∈ Ico 0.02 0.055) (hx : ‖x‖ ≤ berth i) :
    Climate.readFog s t =ᶠ[𝓝 x] base s t := by
  rw [base_year s (ht.2.trans (by norm_num)), ← L.valve.minus_eq]
  exact (continuous_norm.continuousAt.eventually
    (gt_mem_nhds (minus_small hx))).mono fun _ hz => L.weather.minus s ht _ hz.le

omit [Tropical.Funded i] in
theorem main_berth (s : Session i) (ht : t ∈ FrameRegistration.Raw.main i) (hd : 0.18 ≤ D i t y) :
    Climate.read s t =ᶠ[𝓝 y]
      (mainRide (bundle s) t).plan (α (bundle s) t • base s t) + wall s t := by
  rw [base, (L.P.geared s).plan_air_add ht, ← L.valve.main_eq s ht]
  rw [add_right_comm]
  rcases lt_or_ge t (AmbientField.Raw.wideBegin i) with h | h
  · exact (continuous_norm.continuousAt.eventually
      (gt_mem_nhds (main_narrow ht h hd))).mono fun _ hz =>
        L.weather.match_main s ht _ (.inl hz.le)
  · exact (continuous_norm.continuousAt.eventually
      (gt_mem_nhds (main_small ht hd).1)).mono fun _ hz =>
        L.weather.match_main s ht _ (.inr ⟨h, hz.le⟩)

/-! ## Minus

One piece, no pose or rate changes. Also two ink reservoirs (on the
two takes). For velocity the Fuse (minus chamber) bill gives self in
the chamber ambient; climate and valve identify that ambient.
-/

namespace Minus

open Fuse (matchTake)

omit [Separated params] [Tropical.Funded i] [Stamped i] in
theorem slow (s : Session i) (ht : t ∈ (Act.hold k).era i) :
    speed s t = 1 :=
  (L.P.geared s).slow ⟨le_trans (by norm_num) (hold_time ht).1,
    (hold_time ht).2.trans (by norm_num)⟩

variable [MinusFeed] [MainFeed] [TripFeed]
variable [Fuse.Tanks] [Fuse.Shown] [Markers] [Departure]
variable (h : Fuse.Licensed i s k)
include h

omit [Stamped i] in
theorem velocity
    (ht : t ∈ (Act.hold k).era i) (hx : ‖x‖ ≤ berth i) :
    JetBoundAt 1 1 1 ((matchTake s k).v t - flow s (.hold k) t) x (error i) := by
  rw [flow, Act.scene, Fuse.Shown.apply]
  have hb := fog_berth L s (hold_time ht) hx
  exact ((h.velocity _ ht _ (minus_reach hx)).weaken tiny_le).congr
    (EventuallyEq.rfl.sub (hb.symm.add .rfl))

omit [Stamped i] in
theorem earns
    (hl : Act.During i a j (.hold k)) :
    Earns s a j (.hold k) (matchTake s k).piece where
  good := narrow h.good
    (fun _ ht => ⟨(hl.closed ht).1, (hl.closed ht).2.1⟩)
    hl.subset (by bank)
  spot t ht x := by
    have ht' := hl.subset ht
    rw [slow L s ht']
    unfold Piece.Fits
    rw [show ((matchTake s k).piece.pose t).home x = x from Seat.refl_home x]
    rcases le_or_gt (Fuse.region i) ‖x‖ with hx | hx
    · exact .inl ((h.tail t ht' x hx).mono tiny_le)
    · obtain rfl : a = 0 := hl.start.year
      have hx' := hx.le.trans minus_region
      right
      refine ⟨minus_fit hx', (matchTake s k).v t, ?_, ?_⟩
      · rw [one_mul]
        exact h.law t ht' x hx
      · rw [one_smul, show (matchTake s k).piece.pose t = .refl from rfl, Ride.plan_refl]
        exact velocity L h ht' hx'

def tank (s : Session i) (k : Take) : Reservoir where
  pose _ := .refl
  κ _ := viscosity i
  v := (matchTake s k).v

theorem ready :
    Ready s (.hold k) (tank s k) (S i) ((Ink.minus k).guards i) where
  well := h.well
  pose _ _ := Seat.Bounds.refl.mono (by norm_num)
  service _ hl := by
    have g := (earns L h hl).good
    refine ⟨g.moves, g.vel, ?_, ?_⟩
    · intro t ht
      rw [slow L s (hl.subset ht), one_mul]
      intro f y hf
      exact congrArg (viscosity i • ·) (Seat.diffuse_refl hf)
    · intro t ht x hx
      have hx' := minus_test hx
      have ht' := hl.subset ht
      rw [slow L s ht', one_smul, show (tank s k).pose t = .refl from rfl,
        Ride.plan_refl, show Ride.refl.home x = x from Seat.refl_home x]
      exact velocity L h ht' hx'

omit [Stamped i] in
theorem page (hl : Act.During i a j (.hold k)) :
    Account s a j (.hold k) (minusQ s k) 1 := by
  refine (Account.piece (earns L h hl)).congr ?_
  rw [Fuse.Shown.apply]
  intro t _
  change (1 : ℝ) • Seat.refl.push ((matchTake s k).q t) = _
  simp

end Minus

/-! ## Main, including the simultaneous interval with Trip -/

namespace Main

variable [MinusFeed] [MainFeed] [TripFeed] {e : Engine}

def ride (s : Session i) := mainRide (bundle s)

def piece (s : Session i) (k : Take) (e : Engine) : Piece where
  pose := ride s
  L := poseM s ^ 2
  g := mainQ s k
  g' := e.dot

def tank (s : Session i) (e : Engine) : Reservoir where
  pose := ride s
  κ := e.κ
  v := e.v

abbrev Runs (s : Session i) (k : Take) (e : Engine) :=
  e.Running i k (mainQ s k) (bundle s) (Climate.read s)

omit [Separated params] [Tropical.Funded i] [Stamped i] in
theorem warm (he : Runs s k e)
    (hr : Turn s a j r k) (ht : t ∈ slice i a j) :
    Warm (tank s e) t (speed s t * viscosity i) := by
    intro _ _ hf
    rw [show (tank s e).κ t = _ from he.viscosity t (hr.half ht)]
    exact diffuse_pose (L.P.geared s) (hr.pose ht) _ hf

variable [Swept] [Camera] [Covered i]

omit [Separated params] [Tropical.Funded i] [Stamped i] in
theorem turn (hr : Turn s a j r k) (ht : t ∈ slice i a j) :
    (ride s t).plan (speed s t • flow s r t) =
      (ride s t).plan (speed s t • base s t) +
      (FrameRegistration.Raw.a (bundle s) t • biotSavart 0 (mainQ s k t) +
        speed s t • (poseP s t).seat.turn (crosswind s t)) := by
  rw [flow, hr.velocity ht, smul_add, Ride.plan_add,
    Seat.turn_smul, Seat.turn_add, smul_add,
    ← turn_self (L.P.geared s) (hr.pose ht) (Covered.posed s k t)]
  rfl

variable [Intake.Charged] [Lighthouse]

/-- Agreement of transport velocity with posed prediction, through
the berth up to self and wall errors. -/
theorem agreement (h : TripFeed.Motion s) (he : Runs s k e)
    (hr : Turn s a j r k) (ht : t ∈ slice i a j)
    (hd : 0.18 ≤ D i t y) :
    JetBoundAt 1 1 1 (e.v t - (ride s t).plan (speed s t • flow s r t)) y (error i) := by
  have hP := hr.pose ht
  rw [turn L hr ht]
  exact (combine
    (he.self_agree t (hr.half ht) y (main_small hP hd).2)
    (main_berth L s hP hd)
    (echo h hP hd)).weaken (by bank)

variable [FitsMain i] [MainFeed.Good i]

omit [Camera] [Covered i] [Intake.Charged] [Lighthouse] [Stamped i] in
theorem good (he : Runs s k e) (hs : Trial s)
    (hr : Turn s a j r k) :
    (piece s k e).Good (time i a j) (time i a (j + 1)) (pigment i) where
  moves := (L.P.geared s).moves.mono (fun _ ht => is_main (hr.closed ht))
  pose _ ht := (FitsMain.there s (is_main (hr.closed ht))).seat.mono (by bank)
  vel t ht := by
    constructor
    · change ‖(0 : Mat 3 3)‖ ≤ _
      rw [norm_zero]
      bank
    · have hP := hr.pose ht
      exact ((L.P.snug s).speed (t := t) ⟨le_trans (by norm_num) hP.1, hP.2⟩).trans
        (by bank)
  scale := main_scale s
  evolves := he.evolves.mono hr.closed
  jet t ht := ((MainFeed.Good.snapshot hs k t (hr.closed ht)).jet.mono
    (by decide) le_rfl le_rfl).weaken (by bank)
  dot t ht := he.price t (hr.half ht)

theorem earns (h : TripFeed.Motion s) (he : Runs s k e)
    (hr : Turn s a j r k) (hs : Trial s) :
    Earns s a j r (piece s k e) where
  good := good L he hs hr
  spot t ht x := by
    let y := (poseP s t).seat.home x
    rcases le_or_gt (D i t y) 0.2 with hd | hd
    · left
      exact Piece.Tail.mono (he.tail t (hr.half ht) y hd) (by bank)
    · right
      have hd' : 0.18 ≤ D i t y := le_trans (by norm_num) hd.le
      have hx := main_fit s ht (hr.pose ht) hd'
      dsimp only [y] at hx
      rw [Seat.place_home] at hx
      refine ⟨hx, e.v t, ?_, agreement L h he hr ht hd'⟩
      have hg := MainFeed.Good.snapshot hs k t (hr.closed (Ico_subset_Icc_self ht))
      have hw :
          (speed s t * viscosity i) • (ride s t).diffuse (mainQ s k t) y =
            e.κ t • coordLaplacian (mainQ s k t) y :=
        warm L he hr ht ((hg.smooth.of_le (by decide)).contDiffAt)
      unfold Piece.Law Seat.rate
      exact (he.transport t (hr.half ht) y hd).trans (congrArg (· - _) hw.symm)

theorem page (h : TripFeed.Motion s) (he : Runs s k e)
    (hr : Turn s a j r k) (hs : Trial s) :
    Account s a j r (posedMain s k) 1 := by
  refine (Account.piece (earns L h he hr hs)).congr fun t _ => ?_
  rw [posedMain, Seat.push_smul]
  rfl

theorem ready (h : TripFeed.Motion s) (he : Runs s .pre e) (hs : Trial s) :
    Ready s (.duet .pre) (tank s e) (D i) where
  well := he.ink rfl
  pose _ ht :=
    (FitsMain.there s (is_main (k := .pre) ht)).seat.mono (by norm_num)
  service _ hl := by
    have hr := duet hs hl
    have g := good L he hs hr
    refine ⟨g.moves, g.vel,
      fun _ => warm L he hr, ?_⟩
    intro t ht x hx
    exact agreement L h he hr ht (main_test s ht (hr.pose ht) hx)

end Main

end

variable [MinusFeed] [MainFeed] [TripFeed] [Lighthouse]

/-! ## Trip pages -/

namespace Voyage
open TripFeed (clear dust drift fromMain)

variable {pass : Passage}

/-- Lane conditions for paying a crew. -/
structure PassageFit (s : Session i) (j : ℕ) (r : Act) (pass : Passage) : Prop where
  closed : span i 0 j ⊆ pass.leg
  half : slice i 0 j ⊆ Ico pass.start pass.stop
  velocity : ∀ t ∈ slice i 0 j, ∀ x, clear i pass t x →
    JetBoundAt 1 1 1 (drift s pass t - flow s r t) x (dust i)

omit [Width] [Intake] [Main.Downbeat] [FrameRegistration.Score]
  [Helm.Pinpoint] [Separated params] [Tropical.Funded i] [Stamped i] in
theorem alone (hl : Act.During i 0 j r) (h₁ : pass.start = r.start)
    (h₂ : pass.stop = r.stop i) (off : TripFeed.across s pass = 0) (hr : r.scene s = tripQ s pass) :
    PassageFit s j r pass where
  closed _ ht := by
    have h := hl.closed ht
    exact ⟨h₁.le.trans h.1, h.2.1.trans h₂.ge⟩
  half := by rw [h₁, h₂]; exact hl.subset
  velocity t ht x _ := by
    rw [flow, drift, base_year s (through_year ht), hr, off, Pi.zero_apply,
      zero_add, sub_self]
    exact JetBoundAt.zero.weaken (Real.exp_pos _).le

omit [Stamped i] in
theorem page (P : Given i) (hs : TripFeed.Motion s) (hf : PassageFit s j r pass) :
    Account s 0 j r (tripQ s pass) (pigment i - 1) := by
  obtain ⟨c, hc⟩ := hs.crew pass
  refine ((Account.sum (A := Finset.univ) (q := fun n => (c.piece n).q)
    (n := fun _ => 1) ?_).congr (hc.sum.mono hf.closed)).mono ?_
  · intro n _
    have g := narrow (hc.good n) hf.closed hf.half le_rfl
    refine .piece ⟨g, fun t ht x => ?_⟩
    have bound : dust i + pigment i ^ 2 * (|speed s t| * dust i) ≤ error i :=
      by bank [speed_le P s t]
    exact ((hc.spot n t (hf.half ht) x).shift (g.pose t (Ico_subset_Icc_self ht))
      (Real.exp_pos _).le (hf.velocity _ ht x)).mono bound fun hx => trip_fit hx.1
  · simpa using hc.card

variable [Swept] [Camera] [MainFeed.Peep i] [FitsMain i] [Covered i]

omit [Command] [Main.Downbeat] [Stamped i] in
/-- Through a trip aperture while both are active, proxy vs actual main:
convert back at the pose. -/
theorem cross (P : Given i) {c : Take} (hs : Trial s)
    (ht : t ∈ c.spin i) (ht' : t < 1)
    (hx : clear i .issue t x) :
    JetBoundAt 1 1 1 (fromMain s t - biotSavart 0 (posedMain s c t)) x (dust i) := by
  have hm := is_main (Take.main_time ht)
  obtain ⟨hb, hd⟩ := peep_trip s hm hx.1 (hx.2 rfl)
  have h := MainFeed.Peep.view hs (k := c) ht hb hd
  rw [← Seat.symm_place] at h
  have ht'' := ((FitsMain.there s hm).seat.symm.turn_jet zero_le_one h).const_smul
    ((speed s t)⁻¹)
  rw [← neg_sub, fromMain, turn_back (P.geared s) hm ht' (Covered.posed s c t),
    ← smul_sub, ← Seat.turn_sub]
  exact ht''.neg.weaken (by bank [(speed_safe P s t).1])

omit [Main.Downbeat] [Stamped i] in
theorem duet (P : Given i) {c : Take} (hs : Trial s) (hl : Act.During i 0 j (.duet c)) :
    PassageFit s j (.duet c) .issue where
  closed _ ht := (Act.duet_span (hl.closed ht)).2
  half _ ht := (Act.duet_era (hl.subset ht)).2
  velocity t ht x hx := by
    obtain ⟨ht₁, ht₂⟩ := Act.duet_era (hl.subset ht)
    rw [drift, flow, base_year s ht₂.2,
      Covered.both hs (hl.closed (Ico_subset_Icc_self ht)),
      add_sub_add_left_eq_sub, add_sub_add_right_eq_sub]
    exact cross P hs ht₁ ht₂.2 hx

end Voyage
end

/-! ## Invoice -/

public theorem invoiceStep : WStep
    (Programs Screened Classic Cabled Profiled PoseLine.Charged
      Valve.Paid Climate.Licensed Intake.Charged
      MainFeed.Clear
      Fuse.Shown Fuse.ShowFee MainFeed.Fired TripFeed.Moving)
    (: Invoiced) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  filter_upwards [eventually_funded, Screened.good, Classic.good,
    Profiled.good, PoseLine.Charged.good, Valve.Paid.good,
    Climate.Licensed.covers, MainFeed.Clear.good,
    Fuse.ShowFee.fee, MainFeed.Fired.good, TripFeed.Moving.good]
    with i hi covered stamped profile P valve weather main minus fired trip
  have := placing P
  rcases main with ⟨main, _, peep, _⟩
  have L : Licensed i := ⟨P, weather, valve⟩
  refine invoice P (fun s hs => ?_)
  specialize minus s
  specialize trip s hs
  choose engines runs using fired s hs
  refine {
    reservoir
      | .minus k => ⟨_, fun _ => rfl, Minus.ready L (minus k)⟩
      | .main => ⟨_, fun h => (h rfl).elim, Main.ready L trip (runs .pre) hs⟩
    covers := ?_
  }
  intro a j r h
  have h1 : 1 ≤ pigment i := by bank
  cases r with
  | hold k => exact (Minus.page L (minus k) h).mono h1
  | stay => exact (Main.page L trip (runs .post) (Main.stay h) hs).mono h1
  | dock | sail =>
    obtain rfl : a = 0 := h.start.year
    exact (Voyage.page P trip (Voyage.alone h rfl rfl rfl rfl)).mono
      (sub_le_self _ zero_le_one)
  | duet k =>
    obtain rfl : a = 0 := h.start.year
    exact ((Main.page L trip (runs k) (Main.duet hs h) hs).add
      (Voyage.page P trip (Voyage.duet P hs h))).mono (add_sub_cancel _ _).le

end StableCascade.PhysicalCascade.Slice

end

end OAI.MathematicalPhysics.NavierStokes
