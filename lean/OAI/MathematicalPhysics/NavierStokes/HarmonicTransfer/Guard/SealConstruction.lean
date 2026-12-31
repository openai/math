module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.ExteriorEstimatesForOneMatchedSlot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Motor
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Hours
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Bands
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Hull
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Trajectory.Stability
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis AsymptoticField.Flow
open AsymptoticField.SeparatedParameters AsymptoticField.Trajectory
open scoped AsymptoticField.Hyperfinite AsymptoticField.StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Guard

open AsymptoticField Set
open scoped FastCol

open Keel Slot BufferedCylinder.Day

namespace Flare

/-!
## Seal propagation tools

We set up

* propagation of a Lipschitz mask by transport,
* comparison prices from guide trajectories,
* time interval bookkeeping.

The core estimates are packaged in the CTrail library; here we fix
budgets so that the transport error is negligible in the final masks,
and the guides give robust stability and confinement.
-/

section FlarePart

lemma one_le_budget [p : Params] : 1 ≤ logBudget :=
  Real.one_le_exp (p.S_pos _).le

lemma near_small [Scale] [Params] [FarApart] {x y : AsymptoticVector3} (n : ‖x - y‖ ≤ micro 281)
    (h : ‖y‖ ≤ smallRad) : ‖x‖ ≤ smallRad :=
  um_transfer h n (by trop [])

lemma toll_nonneg [Params] : 0 ≤ toll := (Real.exp_pos _).le

variable [Scale] {a b t : 𝓡}

/-! ### Time intervals -/

structure Span (a b : 𝓡) : Prop where
  order : a ≤ b
  sub : Icc a b ⊆ life

lemma switch_last : switchTime ≤ last := (switchTime_lt_one.trans one_lt_last).le

namespace Span

lemma left (s : Span a b) : a ∈ Icc a b := ⟨le_rfl, s.order⟩
lemma right (s : Span a b) : b ∈ Icc a b := ⟨s.order, le_rfl⟩

lemma full : Span (-1) last :=
  ⟨(neg_nonpos.mpr zero_le_one).trans last_pos.le, .rfl⟩

lemma time (s : Span a b) : ‖b - a‖ ≤ 1 :=
  clock_span (s.sub s.right) (s.sub s.left)

lemma entry : Span ChargingGeometry.entry last :=
  ⟨entry_le_switchTime.trans switch_last, Icc_subset_Icc_left (by norm_num [ChargingGeometry.entry])⟩

variable [Params] [BufferedCylinder.Day] [Parking]

lemma back : Span TwoRegionControl.tBack switchTime :=
  ⟨(Parking.time.1.trans Parking.time.2).trans entry_le_switchTime,
    Icc_subset_Icc (neg_one_lt_dStart.trans dStart_lt_back).le switch_last⟩

lemma late : Span park last :=
  ⟨Parking.time.2.trans entry.order,
    Icc_subset_Icc_left ((back.sub back.left).1.trans Parking.time.1)⟩

lemma work : Span park ChargingGeometry.entry :=
  ⟨Parking.time.2, (Icc_subset_Icc_right entry.order).trans late.sub⟩

end Span

/-! ### Paths and mask transport -/

local instance life_ord : OrdConnected life := ordConnected_Icc

variable [Params] [Keel] {x : CCurve AsymptoticVector3} {I : Set 𝓡} {ψ : Stamp}

abbrev ExactOn (x : CCurve AsymptoticVector3) (I : Set 𝓡) := x.Tracks I 0 v

lemma exact_toll (h : ExactOn x I) : x.Tracks I toll v :=
  h.weaken toll_nonneg

abbrev Carry (I : Set 𝓡) (ψ : Stamp) := Carried I v ψ (large 275 ^ 4)

namespace Carry

theorem «seal» [FarApart] (h : Carry I ψ) : Seal v I ψ where
  toCMask := h.toCMask.weaken (by trop [])
  holds := by
    intro a b ab
    rw [← uIcc_of_le ab]
    intro sub x hx
    exact (h.drift sub hx).trans_lt (by trop [])

lemma exact_eq {J : Set 𝓡} [ord : OrdConnected J] (h : Carry I ψ)
    (sub : J ⊆ I) (hx : ExactOn x J) (hb : b ∈ J) (ha : a ∈ J) :
    ψ b (x b) = ψ a (x a) :=
  have s := ord.uIcc_subset ha hb
  h.eq (s.trans sub) (hx.mono s)

end Carry

/-- Persistence between any pair of times of an exact or perturbed
trajectory. -/
lemma drifts {J : Set 𝓡} [ord : OrdConnected J] (h : Seal v I ψ)
    (sub : J ⊆ I) (hx : x.Tracks J toll v) (hb : b ∈ J) (ha : a ∈ J) :
    ‖ψ b (x b) - ψ a (x a)‖ < 1 := by
  rcases le_total a b with ab | ba
  · have s := ord.out ha hb
    exact h.holds ab (s.trans sub) (hx.mono s)
  have s := ord.out hb ha
  exact um_symm_lt (h.holds ba (s.trans sub) (hx.mono s))

variable [Seaworthy]

theorem through (sub : I ⊆ life) (ht : t ∈ I) (y : AsymptoticVector3) :
    ∃ x, ExactOn x I ∧ x t = y := by
  have v := Seaworthy.vehicle
  rw [life, ← uIcc_of_le Span.full.order] at v sub
  obtain ⟨x, hx, eq⟩ := v.through (sub ht) y
  exact ⟨x, hx.mono sub, eq⟩

lemma carry (s : Span a b) (ht : t ∈ Icc a b)
    (seed : CMask {t} ψ (large 275))
    (calm : ∀ x, ExactOn x (Icc a b) → ψ t (x t) ∈ Ioo 0 1 →
      x.Calm (Icc a b) 0 v (large 275)) :
    ∃ f, Carry (Icc a b) f ∧ f t = ψ t := by
  have ride := Seaworthy.vehicle.mono s.sub
  rw [← uIcc_of_le s.order] at ride ht calm ⊢
  exact ride.transport one_le_large s.time ht seed calm

/-! ### Shadowing -/

variable [FarApart]

theorem shadow [OrdConnected I] (s : Span a b) {u : Wind} {y : 𝓡 → AsymptoticVector3}
    (sub : I ⊆ Icc a b) (guide : Guide v a b u y)
    (hx : x.Tracks I toll v) (ht : t ∈ I) (e : y t = x t) :
    (∀ r ∈ I, ‖x r - y r‖ ≤ micro 281) ∧ x.Calm I toll v (large 270) := by
  have ride := Seaworthy.vehicle.mono s.sub
  have traj := guide.traj
  have gap := guide.gap
  have err : toll ≤ micro 282 := by trop []
  rw [← uIcc_of_le s.order] at sub ride traj gap
  obtain ⟨near, calm⟩ := ride.shadow traj guide.stable guide.reverse gap s.time
    one_le_large one_le_large (by trop []) sub (hx.weaken err) ht
    (by rw [e, sub_self, norm_zero]; trop [])
  exact ⟨fun _ hr => (near _ hr).trans (by trop []), calm.weaken err le_rfl⟩

theorem shadow_exact [OrdConnected I] (s : Span a b) {y : CCurve AsymptoticVector3}
    (sub : I ⊆ Icc a b) (hy : ExactOn y (Icc a b))
    (calm : y.Calm (Icc a b) 0 v (large 275))
    (hx : x.Tracks I toll v) (ht : t ∈ I) (e : y t = x t) :
    x.Calm I toll v (large 275) := by
  have ride := Seaworthy.vehicle.mono s.sub
  rw [← uIcc_of_le s.order] at sub ride hy calm
  exact (ride.shadow_calm hy calm s.time one_le_large one_le_large (by trop [])
    sub hx ht (by rw [e, sub_self, norm_zero]; trop [])).2

end FlarePart

/-!
## Staying in the room

We transport the initial ellipsoid, using bore clearance as a barrier
to show its transition band has stable paths and stays in the room.
-/

section StayOvalPart

variable [Scale] {x : AsymptoticVector3}

/-! ### Arena barrier -/

/-- Test in unit-bore coordinates. Sublevel 0 stays in the arena. -/
def fence (x : AsymptoticVector3) : 𝓡 :=
  max (area x - (1 / 2 - kd⁻¹ ^ 2 / 500)) (|x 2| - J ^ 3)

lemma fence_ni : NearlyInternal fence := by
  have n : NearlyInternal (fun x : AsymptoticVector3 => x 2) := NearlyInternalOn.eval 2
  exact ((Asymptotic.RegOn.area RegularOn.id).ni.sub (.const _)).max (n.abs.sub (.const _))

lemma inside_fence (h : area x ≤ 1 / 2 - kd⁻¹ ^ 2 / 100)
    (hx : ‖x 2‖ ≤ Bore.je 2) : fence x < 0 := by
  rw [fence, max_lt_iff, sub_neg, sub_neg]
  constructor
  · exact h.trans_lt (sub_lt_sub_left
      (div_lt_div_of_pos_left (pow_pos (inv_pos.mpr (cpowN_pos _)) _)
        (by norm_num) (by norm_num)) _)
  · refine col_lt (pow_pos (cpowN_pos _) _).le ?_
    rw [norm_abs_eq_norm]
    trop [hx]

variable [Params]

lemma stays (h : fence (Rc⁻¹ • x) ≤ 0) : x ∈ arena := by
  rw [fence, max_le_iff, sub_nonpos, sub_nonpos] at h
  exact ⟨h.1, by
    simpa only [norm_abs_eq_norm, norm_pow] using AsymptoticField.norm_mono (abs_nonneg _) h.2⟩

/-! ### Seed and support -/

/-- Slot seal, transported. -/
structure Deck [Keel] (q : Stamp) : Prop where
  carry : Carry life q
  start (x : AsymptoticVector3) : q (-1) x = oval (Rc⁻¹ • x)
  inscribed {t} {x : AsymptoticVector3} : t ∈ life → ‖x‖ ≤ ‖rf * Rc‖ → q t x = 1
  contained {t} {x : AsymptoticVector3} : t ∈ life → 0 < q t x → x ∈ arena

/-- At any point where we never visit the transition band, the level is
time-independent despite any issues of nonuniqueness of paths. -/
lemma vertical [Keel] {q : Stamp} (h : Carry life q)
    (no : ∀ t ∈ life, q t x ∉ Ioo 0 1) {s t} (hs : s ∈ life) (ht : t ∈ life) :
    q t x = q s x := by
  have sub := life_ord.uIcc_subset hs ht
  have ni : NearlyInternalOn (fun u => q u x) (uIcc s t) :=
    h.ni.comp (NearlyInternalOn.id.prod (.const x)) (fun _ hr => ⟨sub hr, trivial⟩)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (band_osc _ ni (h.range hs x) (h.range ht x)
    le_rfl fun r hr high => False.elim (no _ (sub hr) high)))

variable [FarApart]

lemma start_bounds (h : 0 < oval x) :
    area x ≤ 1 / 8 ∧ ‖x 2‖ ≤ Bore.je 2 ∧ fence x < 0 := by
  obtain ⟨a, b⟩ := oval_support h
  have w : ‖x 2‖ ≤ Bore.je 2 := by trop [b]
  refine ⟨(col_lt (by norm_num) (by trop [a])).le, w, inside_fence ?_ w⟩
  rw [le_sub_iff_add_le]
  exact (col_lt (by norm_num) (by trop [a])).le

lemma oval_mask {z : AsymptoticVector3 → AsymptoticVector3} (ni : NearlyInternal z)
    (lip : ∀ x y, ‖z x - z y‖ ≤ large 270 * ‖x - y‖) (I : Set 𝓡) :
    CMask I (fun _ x => oval (z x)) (large 275) where
  ni := oval_ni.after (ni.after NearlyInternalOn.id.snd)
  range _ _ := shade_range _
  lip {t u} _ _ x y :=
    (oval_lip ..).trans (by trop [lip x y])

variable [Keel] [BoreCard]

/-- Stability and clearance of every trajectory out of an intermediate level. -/
lemma band_path {x : CCurve AsymptoticVector3} (hx : ExactOn x life)
    (band : oval (Rc⁻¹ • x (-1)) ∈ Ioo 0 1) :
    x.Calm life 0 v (large 275) ∧ ∀ t ∈ life, x t ∈ arena ∧ ‖rf * Rc‖ < ‖x t‖ := by
  obtain ⟨ha, hw, start⟩ := start_bounds band.1
  have bore s (hs : s ∈ life) (stay : ∀ t ∈ Icc (-1) s, x t ∈ arena) :=
    have sub : Icc (-1) s ⊆ life := Icc_subset_Icc_right hs.2
    BoreCard.room hs.1 sub (hx.mono sub) stay
      ((oval_rim band.2).imp (fun h => lt_of_lt_of_le (by trop []) h)
        (fun h => le_trans (by trop []) h)) ha hw
  -- A first exit contradicts clearance up to there.
  have stay t (ht : t ∈ life) : x t ∈ arena := by
    apply stays
    have ni : NearlyInternalOn (fun u => fence (Rc⁻¹ • x u)) (uIcc (-1) t) :=
      fence_ni.after <| (NearlyInternalOn.const _).smul
        (hx.ni.mono (life_ord.uIcc_subset Span.full.left ht))
    by_contra! over
    obtain ⟨s, hs, hit, before⟩ := ni.hit start.le over.le
    rw [uIcc_of_le ht.1] at hs
    rw [uIcc_of_le hs.1] at before
    have clear := (bore s ⟨hs.1, hs.2.trans ht.2⟩
      (fun u hu => stays (before u hu))).2 s ⟨hs.1, le_rfl⟩
    exact (inside_fence clear.collar clear.width).ne hit
  obtain ⟨calm, clear⟩ := bore last Span.full.right stay
  refine ⟨calm.weaken le_rfl (by trop []), ?_⟩
  intro t ht
  exact ⟨stay t ht, by trop [(clear t ht).away]⟩

theorem room [Seaworthy] : ∃ q, Deck q := by
  have mask : CMask {-1} (fun _ x => oval (Rc⁻¹ • x)) (large 275) :=
    oval_mask ((NearlyInternalOn.const _).smul NearlyInternalOn.id)
      (fun x y => by rw [← smul_sub]; trop []) _
  obtain ⟨q, hq, start⟩ := carry Span.full Span.full.left mask
    (fun _ hx band => (band_path hx band).1)
  -- The collar consists of points on paths as in band_path.
  have collar {s y} (hs : s ∈ life) (band : q s y ∈ Ioo 0 1) :
      y ∈ arena ∧ ‖rf * Rc‖ < ‖y‖ := by
    obtain ⟨x, hx, rfl⟩ := through .rfl hs y
    rw [hq.exact_eq .rfl hx hs Span.full.left, start] at band
    exact (band_path hx band).2 s hs
  refine ⟨q, hq, congrFun start, ?_, ?_⟩
  · intro t y ht hy
    have no s hs band := (collar (y := y) (s := s) hs band).2.not_ge hy
    rw [vertical hq no Span.full.left ht, start]
    exact oval_full (by trop [hy])
  · intro t y ht hy
    by_contra out
    have no s hs band := out (collar (s := s) hs band).1
    rw [vertical hq no Span.full.left ht, start] at hy
    exact out (stays (start_bounds hy).2.2.le)

end StayOvalPart

/-!
## The pocket seal

Through switch, we can transport a pulled-back copy of the seed oval
by the inverse-ellipsoid estimates. From switch on we use a copy of
the room seal. Includes path transfer at and beyond switch.
-/

section StayPocketPart

variable [Scale]

variable {a b s t : 𝓡}


open Zoom

variable [Params]

def child (x : CCurve AsymptoticVector3) := shift (boosted Nscl x)

def launch (q : CTrail) : CTrail :=
  ⟨child q.x, shift q.y, shift q.h⟩

lemma outside_inside (t x) : outside t (inside t x) = x := by
  rw [outside, inside, inv_smul_smul₀ Nscl_pos.ne', add_sub_cancel]

lemma arrive (x : CCurve AsymptoticVector3) (s : 𝓡) :
    outside (phi s) (child x s) = x (phi s) := outside_inside ..

lemma child_d (x : CCurve AsymptoticVector3) (s : 𝓡) :
    (child x).d s = Nscl⁻¹ • (x.d (phi s) + boost) := by
  simp only [child, shift, boosted, rate]
  rw [← mul_smul, sq, mul_inv_rev, mul_assoc, inv_mul_cancel₀ Nscl_pos.ne', mul_one]

variable [Keel]

/-- Disturbed paths in child coordinates. -/
lemma child_tracks {x : CCurve AsymptoticVector3} {I J : Set 𝓡} (hx : x.Tracks I toll v)
    (hw : MapsTo phi J I) :
    (child x).Tracks J toll (inbound v) := by
  refine ⟨reg_shift (reg_boosted _ hx.toReg) hw, fun s hs => ?_⟩
  rw [child_d, inbound, arrive, ← smul_sub, add_sub_add_right_eq_sub]
  trop [hx.err _ (hw hs)]

lemma launch_along {q : CTrail} {I J : Set 𝓡} (h : q.Along I toll v)
    (hw : MapsTo phi J I) :
    (launch q).Along J toll (inbound v) := by
  refine ⟨child_tracks h.track hw, reg_shift h.y_reg hw, reg_shift h.h_reg hw,
    fun _ hs => h.ne _ (hw hs), fun s hs => ?_⟩
  rw [clin, fderiv_inbound, smul_apply]
  simp only [launch, arrive, shift, rate, smul_eq_mul, mul_smul, ← smul_add, ← smul_sub, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by trop [])).trans (h.err _ (hw hs))

/-! ### After the switch -/

/-- Seal of the child in parent coordinates. -/
def bay (q : Stamp) : Stamp :=
  fun t x => q (psi t) (inside t x)

variable {q : Stamp}

omit [Keel] [Params] in
lemma transfer (ht : t ∈ Icc switchTime last) : psi t ∈ life :=
  ⟨phi_le.mp ht.1, (psi_mono ht.2).trans psi_last.le⟩

omit [Keel] [Params] in
lemma rides : MapsTo phi (Icc (psi a) (psi b)) (Icc a b) :=
  fun _ hs => ⟨psi_le.mp hs.1, phi_le.mpr hs.2⟩

omit [Keel] in
lemma bay_eq (x : CCurve AsymptoticVector3) (s) :
    bay q (phi s) (x (phi s)) = q s (child x s) := by
  rw [bay, psi_phi]
  rfl

lemma rim (d : Deck q) (hs : s ∈ life) {x} (low : q s x < 1) :
    ‖rf * Rc‖ < ‖x‖ :=
  lt_of_not_ge fun h => low.ne (d.inscribed hs h)

lemma surface [FarApart] (d : Deck q) : CMask (Icc switchTime last) (bay q) tame where
  range ht _ := d.carry.range (transfer ht) _
  ni := d.carry.ni.comp
    (NearlyInternalOn.prod
      ((NearlyInternalOn.id.fst.sub (.const 1)).mul (.const _))
      ((NearlyInternalOn.const _).smul (NearlyInternalOn.id.snd.sub
        (((NearlyInternalOn.const 1).sub NearlyInternalOn.id.fst).smul (.const _)))))
    (fun _ h => ⟨transfer h.1, trivial⟩)
  lip {t u} ht hu x y := by
    refine (d.carry.lip (transfer ht) (transfer hu) _ _).trans ?_
    rw [psi_sub_psi, inside, inside, ← smul_sub, sub_sub_sub_comm, center_sub_center]
    trop [norm_boost, norm_sub_rev u t]

/-- After the switch, noncrossing on the pocket follows by restricting
to collar paths. These belong to the child's arena by the seam formula.
They're clear of the pole so we have a comparison of slot fields. -/
lemma after_switch [FarApart] [Neighbors] (d : Deck q) :
    Seal v (Icc switchTime last) (bay q) := by
  refine seal_of_band (surface d) ?_
  intro a b ab sub x hx band
  have active : Icc (psi a) (psi b) ⊆ life := life_ord.out
    (transfer (sub (left_mem_Icc.mpr ab))) (transfer (sub (right_mem_Icc.mpr ab)))
  rw [← phi_psi a, ← phi_psi b, bay_eq, bay_eq]
  refine d.carry.seal.holds (psi_mono ab) active ((child_tracks hx rides).vgap ?_)
  intro s hs
  have level := band _ (rides hs)
  rw [bay_eq] at level
  exact (Neighbors.gap (active hs) (d.contained (active hs) level.1)
    (.inr (rim d (active hs) level.2))).symm

/-- Up through issue, we can also transfer variation costs,
without needing clearance within the pocket. -/
lemma bay_log [Neighbors] [BufferedCylinder.Day] [EarlyLog] (d : Deck q) :
    LogZone v (Icc switchTime 1) (fun t x => 0 < bay q t x) toll logBudget := by
  intro a b ab sub p h band
  let J := Icc (psi a) (psi b)
  have times {s} (hs : s ∈ J) : s ∈ life ∧ s ≤ 0 := by
    have t := sub (rides hs)
    constructor
    · rw [← psi_phi s]
      exact transfer ⟨t.1, t.2.trans one_lt_last.le⟩
    · exact phi_strictMono.le_iff_le.mp (t.2.trans phi_zero.ge)
  have room (s) (hs : s ∈ J) : (launch p).x s ∈ arena :=
    d.contained (times hs).1 ((band _ (rides hs)).trans_eq (bay_eq p.x s))
  have follow := (launch_along h rides).vgap fun s hs =>
    (Neighbors.gap (times hs).1 (room s hs) (.inl (times hs).2)).symm
  have early : J ⊆ Icc (-1) sStart := fun _ hs =>
    ⟨(times hs).1.1, (times hs).2.trans sStart_pos.le⟩
  have bill := EarlyLog.early (psi_mono ab) early follow room
  intro s hs t ht
  rw [← phi_psi s, ← phi_psi t]
  exact bill _ (psi_mono.mapsTo_Icc hs) _ (psi_mono.mapsTo_Icc ht)

lemma after_small [FarApart] (d : Deck q) {x}
    (ht : t ∈ Icc switchTime last) (high : 0 < bay q t x) : ‖x‖ ≤ smallRad := by
  have h := transfer ht
  have m := arena_plenty (d.contained h high)
  have l := outside_small h m.le
  rw [phi_psi, outside_inside] at l
  trop [l]

/-! ### Before switch -/

lemma seam_start (d : Deck q) (x : AsymptoticVector3) :
    bay q switchTime x = oval (Rc⁻¹ • inside switchTime x) := by
  rw [bay, switchTime, psi_phi, d.start]

lemma seed [FarApart] (d : Deck q) :
    CMask {switchTime} (fun _ => bay q switchTime) (large 275) := by
  rw [funext (seam_start d)]
  refine oval_mask
    ((NearlyInternalOn.const _).smul
      ((NearlyInternalOn.const _).smul (NearlyInternalOn.id.sub (.const _)))) ?_ _
  intro x y
  rw [← smul_sub, ← smul_sub, sub_sub_sub_cancel_right]
  trop []

open TwoRegionControl (tBack)
variable [Patch]
open Patch

/-- The pocket seal from end of plus onwards. -/
structure Pocket (q e : Stamp) : Prop where
  «seal» : Seal v eSpan e
  patch {x} : 0 < e tBack x → allowed x ∧ ‖dRad‖ < ‖x‖
  seam : EqOn e (bay q) (Icc switchTime last)
  small {t x} : t ∈ eSpan → 0 < e t x → ‖x‖ ≤ smallRad

lemma Pocket.clear (d : Deck q) {e} (p : Pocket q e) {x}
    (ht : t ∈ Icc switchTime last) (low : e t x < 1) : SeePole t x := by
  rw [p.seam ht, bay] at low
  have c := rim d (transfer ht) low
  rw [inside] at c
  unfold SeePole
  trop [c]

variable [FarApart]

variable [BufferedCylinder.Day] [Parking] [Elliptic] [Seaworthy]

/-- Position trajectories ending in the switch ellipse use the
inverse guide. -/
lemma before_guide (d : Deck q) {x : CCurve AsymptoticVector3}
    (hx : ExactOn x (Icc tBack switchTime))
    (high : 0 < bay q switchTime (x switchTime)) :
    x.Calm (Icc tBack switchTime) 0 v (large 275) ∧
    (∀ t ∈ Icc tBack switchTime, ‖x t‖ ≤ smallRad) ∧
    allowed (x tBack) ∧ ‖dRad‖ < ‖x tBack‖ := by
  rw [seam_start d] at high
  obtain ⟨u, y, g, e, m, a⟩ := Elliptic.ending high
  obtain ⟨near, calm⟩ := shadow Span.back le_rfl g (exact_toll hx) Span.back.right e
  exact ⟨calm.weaken toll_nonneg (by trop []),
    fun t ht => near_small (near t ht) (m t ht),
    a _ (near _ Span.back.left)⟩

theorem return_seal [Neighbors] (d : Deck q) : ∃ e, Pocket q e := by
  obtain ⟨f, hf, start⟩ := carry Span.back Span.back.right (seed d)
    (fun _ hx band => (before_guide d hx band.1).1)
  obtain ⟨e, he, left, right⟩ := hf.seal.glue (after_switch d) start
  -- A positive label on the early piece: trace forward to switch.
  have early {t x} (ht : t ∈ Icc tBack switchTime) (high : 0 < e t x) :
      ‖x‖ ≤ smallRad ∧ (t = tBack → allowed x ∧ ‖dRad‖ < ‖x‖) := by
    obtain ⟨y, hx, rfl⟩ := through Span.back.sub ht x
    rw [left ht, hf.exact_eq .rfl hx ht Span.back.right, start] at high
    obtain ⟨_, m, g⟩ := before_guide d hx high
    exact ⟨m t ht, by rintro rfl; exact g⟩
  refine ⟨e, he, fun h => (early Span.back.left h).2 rfl, right, ?_⟩
  intro t x ht high
  rcases le_total t switchTime with h | h
  · exact (early ⟨ht.1, h⟩ high).1
  rw [right ⟨h, ht.2⟩] at high
  exact after_small d ⟨h, ht.2⟩ high

end StayPocketPart

/-!
## Motion after coarse parking

We will show that exact paths in the main chamber, from parking
to last, are tame and small. Here we join the underlying estimates,
without yet transporting the seal.

We also have log-price estimates for arbitrary exterior paths.
-/

section AfterburnPart

variable [Scale] [Params] [Keel]

/-- In view of the pole. Avoidance required strictly after the switch. -/
def free (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  x ∈ arena ∧ (switchTime < t → SeePole t x)

variable {x : CCurve AsymptoticVector3} {M N : ℝ} {a b c : 𝓡}

abbrev Steady (x : CCurve AsymptoticVector3) (I : Set 𝓡) (M : ℝ) :=
  (∀ t ∈ I, ‖x t‖ ≤ smallRad) ∧ x.Calm I toll v M

namespace Steady

lemma join {i j : ℚ} (l : Steady x (Icc a b) (large i)) (r : Steady x (Icc b c) (large j))
    (ab : a ≤ b) (bc : b ≤ c) :
    Steady x (Icc a c) (large i * large j) :=
  ⟨fun t ht => (le_total t b).elim (fun h => l.1 t ⟨ht.1, h⟩)
    (fun h => r.1 t ⟨h, ht.2⟩), append_calm l.2 r.2 ab bc one_le_large one_le_large⟩

lemma weaken {I} (l : Steady x I M) (h : M ≤ N) : Steady x I N :=
  ⟨l.1, l.2.weaken le_rfl h⟩

end Steady

abbrev Price (I : Set 𝓡) (z : 𝓡 → AsymptoticVector3 → Prop) := LogZone v I z toll logBudget

variable {I : Set 𝓡} [FarApart] [Seaworthy]

section Packing
open Aim
variable [BufferedCylinder.Day] [Parking] [Aim] [Work]

/-- From park core to cone. -/
lemma ignite (hx : x.Tracks (Icc park ChargingGeometry.entry) toll v)
    (tiny : ‖x park‖ ≤ ‖dRad‖) :
    Steady x (Icc park ChargingGeometry.entry) (large 270) ∧ cone (x ChargingGeometry.entry) := by
  obtain ⟨u, y, g, e, h⟩ := Work.through Span.work.left (tiny.trans (by trop []))
  obtain ⟨m, c⟩ := h rfl tiny
  obtain ⟨near, calm⟩ := shadow Span.work le_rfl g hx Span.work.left e
  exact ⟨⟨fun t ht => near_small (near t ht) (m t ht), calm⟩, c _ (near _ Span.work.right)⟩

/-- If we ever hit the workspace, we shadow the stable work path
throughout, not just while within that radius. -/
lemma pack [EarlyLog] : Price (Icc park ChargingGeometry.entry) free := by
  intro a b ab sub p hp band
  by_cases h : ∃ t ∈ Icc a b, ‖p.x t‖ ≤ workRad
  · obtain ⟨t, ht, tiny⟩ := h
    obtain ⟨u, y, g, e, _⟩ := Work.through (sub ht) tiny
    obtain ⟨_, calm⟩ := shadow Span.work sub g hp.track ht e
    exact (hp.bill calm).weaken one_le_budget
  push Not at h
  exact EarlyLog.packing ab sub hp fun t ht => ⟨(band t ht).1, h t ht⟩

end Packing

open Film Aim
variable [Film]

def dry (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  x ∈ arena ∧ x ∉ atTime t ∧ (switchTime < t → SeePole t x)

/-- Stable by a film hit; otherwise, we need only test dry trajectories. -/
lemma off_film [Catch] [OrdConnected I] (s : I ⊆ Icc ChargingGeometry.entry last)
    (hx : x.Tracks I toll v)
    (band : ∀ t ∈ I, free t (x t)) :
    Steady x I (large 270) ∨ ∀ t ∈ I, dry t (x t) := by
  by_cases h : ∃ t ∈ I, x t ∈ atTime t
  · obtain ⟨t, ht, hit⟩ := h
    obtain ⟨u, y, g, e, m⟩ := Catch.through (s ht) hit
    obtain ⟨near, calm⟩ := shadow Span.entry s g hx ht e
    exact .inl ⟨fun t ht => near_small (near t ht) (m t (s ht)), calm⟩
  exact .inr fun t ht => ⟨(band t ht).1, fun hit => h ⟨_, ht, hit⟩, (band t ht).2⟩

variable [Aim] [Accelerate] [Catch] [Drift]

lemma coast : Price (Icc ChargingGeometry.entry last) free := by
  have p : Price (Icc ChargingGeometry.entry last) dry := by
    refine LogZone.join (Accelerate.price.restrict .rfl (fun _ _ _ d => ⟨d.1, d.2.1⟩)) ?_
    intro a b ab sub p hp band
    exact (hp.bill (Drift.passage ab sub hp.track band).2).weaken one_le_budget
  intro a b ab sub q h band
  rcases off_film sub h.track band with steady | off
  · exact (h.bill steady.2).weaken one_le_budget
  exact p ab sub h off

open ChamberSolution in
/-- Paths in view of the pole that start in the cone. If there's no film hit,
use acceleration capture through the quiet stage and then late drift. -/
lemma accelerate (hx : x.Tracks (Icc ChargingGeometry.entry last) toll v)
    (band : ∀ t ∈ Icc ChargingGeometry.entry last, free t (x t))
      (start : cone (x ChargingGeometry.entry)) :
    Steady x (Icc ChargingGeometry.entry last) (large 271) := by
  rcases off_film le_rfl hx band with steady | off
  · exact steady.weaken (by trop [])
  have times := entry_seam.le
  have hl := (seam_onset.trans onset_lt_last).le
  have l : Icc ChargingGeometry.entry seam ⊆
    Icc ChargingGeometry.entry last := Icc_subset_Icc_right hl
  have r := Icc_subset_Icc_left (b := last) times
  have left : Steady x (Icc ChargingGeometry.entry seam) (large 270) :=
    Accelerate.capture (hx.mono l) (fun t ht => ⟨(off t (l ht)).1, (off t (l ht)).2.1⟩) start
  obtain ⟨g, calm⟩ := Drift.passage hl .rfl (hx.mono r) (fun t ht => off t (r ht))
  have right : Steady x (Icc seam last) (large 270) :=
    ⟨fun t ht => um_transfer (left.1 seam ⟨times, le_rfl⟩) (g t ht).le (by trop []), calm⟩
  exact (left.join right times hl).weaken (by trop [])

variable [BufferedCylinder.Day] [Parking] [Work]

theorem afterburn [EarlyLog] : Price (Icc park last) free := LogZone.join pack coast

/-- Stable across the motion after parking. -/
theorem cruise (hx : x.Tracks (Icc park last) toll v)
    (band : ∀ t ∈ Icc park last, free t (x t)) (tiny : ‖x park‖ ≤ ‖dRad‖) :
    Steady x (Icc park last) (large 275) := by
  obtain ⟨left, start⟩ := ignite (hx.mono (Icc_subset_Icc_right Span.entry.order)) tiny
  have r := Icc_subset_Icc_left (b := last) Span.work.order
  have right := accelerate (hx.mono r) (fun t ht => band t (r ht)) start
  exact (left.join right Span.work.order Span.entry.order).weaken (by trop [])

end AfterburnPart

/-!
## Main seal

Static through park, then carried like the room seal.
We only need coarse proximity to the center, not a return aim.
After park we have stability throughout the enclosed region.
We also need clearance from the pocket from end of plus;
before park we get that with the help of a *larger* static seal.
-/

lemma lt_one [Scale] {c : 𝓡} (h : ‖c‖ < 1) : c < 1 :=
  col_lt zero_le_one (h.trans_eq norm_one.symm)

section StayMainPart

variable [Scale] [Params] [BufferedCylinder.Day] [Keel] [FarApart] [MainCollar] {q e : Stamp}

/-- Main chamber seal and stability after parking. -/
structure Phase (e d : Stamp) : Prop where
  «seal» : Seal v dSpan d
  parked : EqOn d (fun _ => roundMask dRad) (Icc dStart park)
  transport {a b x} : a ≤ b → Icc a b ⊆ Icc park last →
    CTraj v x (Icc a b) → d b (x b) = d a (x a)
  separation {t x} : t ∈ eSpan → 0 < d t x → ‖e t x‖ < 1
  small {t x} : t ∈ dSpan → 0 < d t x → ‖x‖ ≤ smallRad
  inner : TameZone v (Icc park last) (fun t x => 0 < d t x) toll (large 275)

theorem Phase.band {d} (k : Phase e d) :
    TameZone v dSpan (fun t x => d t x ∈ Ioo 0 1) toll tame := by
  intro a b ab sub x hx band
  have left {a' b' : 𝓡} (h : a' ≤ b') (s : Icc a' b' ⊆ Icc dStart park)
      (t : Icc a' b' ⊆ Icc a b) :=
    MainCollar.ok.band dRad_pos h s (hx.mono t)
      (fun _ ht => by simpa only [k.parked (s ht)] using band _ (t ht))
  have right {a' b' : 𝓡} (h : a' ≤ b') (s : Icc a' b' ⊆ Icc park last)
      (t : Icc a' b' ⊆ Icc a b) :=
    k.inner h s (hx.mono t) (fun _ ht => (band _ (t ht)).1)
  rcases cases_at_cut park ab sub with l | r | ⟨ha, hb, l, r⟩
  · exact (left ab l le_rfl).weaken le_rfl (by trop [])
  · exact (right ab r le_rfl).weaken le_rfl (by trop [])
  exact (append_calm (left ha l (Icc_subset_Icc_right hb))
    (right hb r (Icc_subset_Icc_left ha))
    ha hb one_le_large one_le_large).weaken le_rfl (by trop [])

open TwoRegionControl (tBack)

variable [Parking] [Patch] [Seaworthy]

/-- On the larger seal, ending in the regular seal is an ending at
level one. So the larger seal's starting level was positive, and there
the patch condition excludes overlap with positive pocket. -/
lemma early_clear (p : Pocket q e)
    {t x} (ht : t ∈ Icc tBack park) (high : 0 < roundMask dRad x) :
    ‖e t x‖ < 1 := by
  have a : Icc tBack t ⊆ eSpan := Icc_subset_Icc_right (ht.2.trans Span.late.order)
  have b : Icc tBack t ⊆ Icc dStart park := Icc_subset_Icc dStart_lt_back.le ht.2
  have s : Icc tBack t ⊆ life :=
    Icc_subset_Icc (Span.back.sub Span.back.left).1 (ht.2.trans Span.late.order)
  obtain ⟨x, hx, rfl⟩ := through s ⟨ht.1, le_rfl⟩ x
  have g := exact_toll hx
  have h2 : 0 < 2 * dRad := mul_pos zero_lt_two dRad_pos
  have eq : ‖2 * dRad‖ = ‖dRad‖ := by rw [norm_mul, norm_ofNat_col, one_mul]
  have big := Collar.seal (eq.symm ▸ MainCollar.ok) h2 (by trop [])
  have shift := lt_one (big.holds ht.1 b g)
  rw [round_full h2 ((round_pos dRad_pos).mp high).le, sub_lt_self_iff] at shift
  have size : ‖x tBack‖ ≤ ‖dRad‖ := (round_outer h2 shift).trans_eq eq
  have zero : e tBack (x tBack) = 0 :=
    (p.seal.range (a ⟨le_rfl, ht.1⟩) _).1.antisymm'
      (le_of_not_gt fun h => (p.patch h).2.not_ge size)
  simpa only [zero, sub_zero] using p.seal.holds ht.1 a g

variable [Aim] [Film] [Work] [Accelerate] [Catch] [Drift]

/-- From main at park we are automatically in the room and clear of
the pocket core, so we can do the capture argument. -/
lemma burn (r : Deck q) (p : Pocket q e) {x : CCurve AsymptoticVector3}
    (hx : ExactOn x (Icc park last)) (high : 0 < roundMask dRad (x park)) :
    Steady x (Icc park last) (large 275) ∧
    ∀ t ∈ Icc park last, ‖e t (x t)‖ < 1 := by
  have s := Span.late
  have near := round_outer dRad_pos high
  have owned := r.inscribed (s.sub s.left) (near.trans (by trop []))
  have start := early_clear p ⟨Parking.time.1, le_rfl⟩ high
  have clear t (ht : t ∈ Icc park last) : ‖e t (x t)‖ < 1 := by
    have shift := drifts p.seal (Icc_subset_Icc_left Parking.time.1)
      (exact_toll hx) ht s.left
    exact um_pass_lt shift start
  refine ⟨cruise (exact_toll hx) ?_ near, clear⟩
  intro t ht
  refine ⟨r.contained (s.sub ht) ?_, fun h =>
    p.clear r ⟨h.le, ht.2⟩ (lt_one (clear t ht))⟩
  rw [r.carry.exact_eq s.sub hx ht s.left, owned]
  exact zero_lt_one

theorem main_seal (r : Deck q) (p : Pocket q e) : ∃ d, Phase e d := by
  have s := Span.late
  have big : 1 ≤ ‖dRad‖ := by trop []
  have fixed := MainCollar.ok.seal dRad_pos big
  obtain ⟨f, hf, start⟩ := carry s s.left (static big _ one_le_large)
    (fun _ hx band => (burn r p hx band.1).1.2.weaken toll_nonneg le_rfl)
  obtain ⟨d, hd, left, right⟩ := fixed.glue hf.seal start.symm
  -- Every positive-label point is on a stable path: trace back to park.
  have cruise' {t x} (ht : t ∈ Icc park last) (high : 0 < d t x) :
      ‖x‖ ≤ smallRad ∧ ‖e t x‖ < 1 ∧
      ∃ y, ExactOn y (Icc park last) ∧ y t = x ∧ y.Calm (Icc park last) 0 v (large 275) := by
    obtain ⟨y, hy, rfl⟩ := through s.sub ht x
    rw [right ht, hf.exact_eq .rfl hy ht s.left, start] at high
    obtain ⟨stay, clear⟩ := burn r p hy high
    exact ⟨stay.1 _ ht, clear _ ht, y, hy, rfl, stay.2.weaken toll_nonneg le_rfl⟩
  refine ⟨d, hd, left, ?_, ?_, ?_, ?_⟩
  · intro a b x ab sub hx
    have ni := (Seaworthy.vehicle.mono (sub.trans s.sub)).ni
    have track := CTraj.driven hx ni
    rw [right (sub ⟨ab, le_rfl⟩), right (sub ⟨le_rfl, ab⟩)]
    exact hf.exact_eq sub track ⟨ab, le_rfl⟩ ⟨le_rfl, ab⟩
  · intro t x ht high
    rcases le_total t park with h | h
    · rw [left ⟨dStart_lt_back.le.trans ht.1, h⟩] at high
      exact early_clear p ⟨ht.1, h⟩ high
    exact (cruise' ⟨h, ht.2⟩ high).2.1
  · intro t x ht high
    rcases le_total t park with h | h
    · rw [left ⟨ht.1, h⟩] at high
      exact (round_outer dRad_pos high).trans (by trop [])
    exact (cruise' ⟨h, ht.2⟩ high).1
  · -- Even perturbed paths through such a point are stable, by shadowing.
    intro a b ab sub x hx band
    have ha := left_mem_Icc.mpr ab
    obtain ⟨y, hy, m, c⟩ := (cruise' (sub ha) (band _ ha)).2.2
    exact shadow_exact s sub hy c hx ha m

end StayMainPart

/-! ## Putting the price and seal statements together -/

variable [Scale] [Params] [BufferedCylinder.Day] [Parking]

lemma park_switch : park ≤ switchTime := Parking.time.2.trans entry_le_switchTime

variable [Keel] [Patch] [EarlyLog]
variable {q e : Stamp}

/-- For the main exterior price, we need to reach all the way to
issue **even in the pocket**. We use the child comparison in this
special case. The rest after park just uses the exterior movement
price. -/
lemma reach_issue [Neighbors] (r : Deck q) (p : Pocket q e)
    (paid : Price (Icc park last) free) :
    Price (Icc park 1) (fun _ x => x ∈ arena) := by
  -- Before switch we already have the price.
  refine LogZone.join (paid.restrict (Icc_subset_Icc_right switch_last)
    (fun _ ht _ hx => ⟨hx, fun h => (ht.2.not_gt h).elim⟩)) ?_
  intro a b ab sub z hz path
  have s := sub.trans (Icc_subset_Icc_right one_lt_last.le)
  -- After switch we're either always clear or always in the pocket.
  by_cases low : ∀ t ∈ Icc a b, e t (z.x t) < 1
  · exact paid ab (s.trans (Icc_subset_Icc_left park_switch)) hz fun t ht =>
      ⟨path t ht, fun _ => p.clear r (s ht) (low t ht)⟩
  push Not at low
  obtain ⟨t, ht, high⟩ := low
  have active : Icc a b ⊆ eSpan := s.trans (Icc_subset_Icc_left Span.back.order)
  have positive (u) (hu : u ∈ Icc a b) : 0 < bay q u (z.x u) := by
    rw [← p.seam (s hu)]
    have slip := lt_one (drifts p.seal active hz.track ht hu)
    exact (sub_lt_self_iff ..).mp (slip.trans_le high)
  exact bay_log r ab sub hz positive

end Flare

open Flare

public theorem sealStep :
    WStep (FarApart Parking Seaworthy BoreCard MinusCollar MainCollar Elliptic
      Neighbors Work Catch EarlyLog Accelerate Drift) (Rooms : Shoal) := by
  filter_upwards
  intros
  obtain ⟨q, r⟩ := room
  obtain ⟨e, p⟩ := return_seal r
  obtain ⟨d, k⟩ := main_seal r p
  let chart : Rooms := ⟨q, e, d⟩
  exact ⟨chart, {
    parking := ⟨Parking.time.1, park_switch⟩
    room := r.carry.seal
    minus_seal := MinusCollar.ok.seal sRad_pos (by trop [])
    pocket := p.seal
    main := k.seal
    room_start := r.start
    inscribed := r.inscribed
    contained := r.contained
    minus_small := fun _ h => (round_outer sRad_pos h).trans (by trop [])
    pocket_patch := fun h => (p.patch h).1
    seam := fun ht => congrFun (p.seam ht)
    pocket_clear := p.clear r
    pocket_small := p.small
    parked := fun ht => congrFun (k.parked ht)
    main_small := k.small
    separation := k.separation
    main_transport := k.transport
    main_tame := k.band
    main_inner := fun _ _ ab sub _ hx band =>
      (k.inner ab sub hx band).weaken le_rfl (by trop [])
    post_log := reach_issue r p afterburn
    late_log := afterburn.restrict (Icc_subset_Icc_left (park_switch.trans switchTime_lt_one.le))
      fun _ ht _ h => ⟨h.1, fun g => p.clear r ⟨g.le, ht.2⟩ h.2⟩
  }⟩

end HarmonicTransfer.Guard

end

end OAI.MathematicalPhysics.NavierStokes
