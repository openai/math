module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.Swing
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Airspace.Anchors
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Space
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.SliceFeed
public import OAI.Analysis.VectorCalculus.LieDerivative


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Helm

open Analysis.AsymptoticField MemoryGeometry PacketTravel CascadeTransport CapsuleExposure Ribbon
open Set
open scoped FastVector ContDiff
open PhysicalCascade (high)

section

/-- Smooth compact closed two-form. -/
structure Source (q : Wind) : Prop where
  smooth : ContDiff ℝ ∞ q
  compact : HasCompactSupport q
  sol : coordDivergence q = 0

namespace Source

variable {f g : Wind}

private lemma diff (h : Source f) : Differentiable ℝ f :=
  h.smooth.differentiable (by decide)

private lemma smul (h : Source f) (a : ℝ) : Source (a • f) :=
  ⟨contDiff_const.smul h.smooth,
    h.compact.smul_left (f := fun _ => a),
    funext fun x => (coordDivergence_op.const_smul a f x).trans (by simp [h.sol])⟩

private lemma push (h : Source f) (s : Ribbon.Seat) : Source (s.push f) where
  smooth := s.push_smooth h.smooth
  sol := funext fun x => (s.divg_push (h.diff _)).trans (by simp [h.sol])
  compact := by
    refine HasCompactSupport.of_support_subset_isCompact
      (h.compact.image (s.place_smooth (k := 0)).continuous) ?_
    intro x hx
    refine ⟨_, subset_tsupport f ?_, s.place_home x⟩
    exact fun hz => hx (by rw [Seat.push, hz, map_zero])

private lemma packet {m R} (u : Pkt m R) : Source u :=
  ⟨u.contDiff, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall ..) u.support_subset, u.divg_eq_zero⟩

variable {ι : Type} {v : ι → Wind}

lemma sum (hv : ∀ i, Source (v i)) (s : Finset ι) : Source (∑ i ∈ s, v i) where
  smooth := by
    rw [Finset.sum_fn]
    exact .sum fun i _ => (hv i).smooth
  compact := .finset_sum fun i _ => (hv i).compact
  sol := funext fun x => by
    rw [Finset.sum_fn, coordDivergence_op.sum (fun i _ => (hv i).diff x)]
    exact Finset.sum_eq_zero fun i _ => congrFun (hv i).sol x

variable [KernelTheory]

lemma bs_plus (h : Source f) (k : Source g) :
    biotSavart 0 (f + g) = biotSavart 0 f + biotSavart 0 g :=
  biotSavart_add h.smooth.continuous k.smooth.continuous (.inr ⟨h.compact, k.compact⟩)

lemma bs_sum (hv : ∀ i, Source (v i)) (s : Finset ι) :
    biotSavart 0 (∑ i ∈ s, v i) = ∑ i ∈ s, biotSavart 0 (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [biotSavart_zero]
  | insert i s ne ih => rw [Finset.sum_insert ne, Finset.sum_insert ne,
      (hv i).bs_plus (sum hv s), ih]

end Source

variable [Scale] [P : Params] [Width] {l : Leg} {i : ℕ}

/-- A common tiny jet bill for through positions. -/
abbrev skim (i : ℕ) := (high 934 i)⁻¹

namespace Voyage

variable [Roster] [PacketTravel.Direct] [Reservation] [Gimbal]

section
variable (v : Voyage l i)

def piece (j : Port l i) : Piece where
  pose := v.ride j
  L := ratio j
  g t := v.path j t
  g' := v.dot j

lemma q_sum (t) : v.q t = ∑ j, (v.piece j).q t := rfl

private lemma source_packet (t j) : Source (v.path j t) :=
  .packet ((v.path j).pkt t)

lemma source (t) : Source (v.q t) :=
  .sum (fun j => ((v.source_packet t j).push _).smul _) _

/-- The posed label balls which can be active. -/
def active (t) := ⋃ j, (v.seat t j).place '' Metric.closedBall 0 (radius (CascadeTransport.lands l) i)

omit [Gimbal] in
lemma active_closed (t) : IsClosed (v.active t) :=
  isClosed_iUnion_of_finite (fun _ =>
    ((isCompact_closedBall ..).image (Seat.place_smooth (k := 0) _).continuous).isClosed)

end

variable [FrameRegistration.Score] [Charts i] [Separated P] [Funded i]
variable {v : Voyage l i} {t : ℝ}

lemma Posed.skim [Widths i] (p : v.Posed) (ht : t ∈ span l)
    {m} (hm : m ≤ PhysicalCascade.m + 11)
    (fee : ∀ j, ‖(v.path j t).atOrder m‖ ≤ high 933 i) :
    JetBoundOn m 1 1 (v.q t) univ (skim i) := by
  rw [q, Finset.sum_fn]
  refine JetBoundOn.weaken (JetBoundOn.sum (B := fun _ => (high 935 i)⁻¹) ?_) ?_
  · intro j _ x _
    have hx := (p.bounds ht j).push_jet zero_le_one
      (x := x) (g := v.path j t) (((v.path j t).atOrder m).jet _ |>.weaken (fee j))
    have b : ticketPrice i ^ (4 + m) ≤ ticketPrice i ^ (4 + (PhysicalCascade.m + 11)) :=
      pow_le_pow_right₀ (p.bounds ht j).one_le (by omega)
    refine JetBoundAt.weaken (hx.const_smul (ratio j)) ?_
    bank [ratio_le j, b, pow_nonneg (p.bounds ht j).nonneg (4 + m)]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    bank [Widths.card (i := i) l]

namespace Used

variable (h : v.Used)
include h

lemma jet [Widths i] (ht : t ∈ span l) :
    JetBoundOn PhysicalCascade.m 1 1 (v.q t) univ (skim i) :=
  h.posed.skim ht (by omega)
    (fun j => (h.ready.path_bound j t).trans (by bank))

lemma good (j) : (v.piece j).Good l.start l.stop (high 950.5 i) where
  moves := h.posed.motion j
  pose _ ht := (h.posed.bounds ht j).mono (by bank)
  vel _ ht := by
    obtain ⟨a, b⟩ := h.posed.speed ht j
    exact ⟨a.trans (by bank), b.trans (by bank)⟩
  scale := (ratio_le j).trans (by bank)
  evolves := (h.ready.evolution j).1
  dot t ht u := ((h.ready.evolution j).2 t ht u).1.trans (by bank)
  jet t _ := ((v.path j t).bound.order (by decide)).weaken
    ((h.ready.path_bound j t).trans (by bank))

end Used
end Voyage

/-! ## Actual wet deliveries

The wet computation was crewed for model comparison.
Here we sum in actual slot coordinates. -/

omit [Scale] [Params] in
private lemma port_sum {A : Type*} [AddCommMonoid A] (f : Port l i → A) :
    ∑ j, f j = ∑ k : Group l, ∑ j, f (port k.2 j) := by
  let e (x : Σ k : Group l, Idx k.1 i) := port x.1.2 x.2
  have bij : Function.Bijective e := by
    constructor
    · rintro ⟨k, j⟩ ⟨k', j'⟩ (eq : port _ _ = port _ _)
      have g := congrArg (Width.table i).portCrew eq
      simp only [port, portCrew_board] at g
      obtain rfl : k = k' := Subtype.ext g
      obtain rfl : j = j' := board_injective _ _ eq
      rfl
    · intro j
      obtain ⟨k, r, x, h⟩ := board_covers _ j
      exact ⟨⟨⟨k, r⟩, x⟩, h⟩
  rw [← (Equiv.ofBijective e bij).sum_comp f, Fintype.sum_sigma]
  rfl

namespace Voyage

variable [Roster] [PacketTravel.Direct] [Reservation]

/-- Room for reading a broadcast: including clearance from all crews. -/
def gap (v : Voyage l i) (t d : ℝ) (x : R3) : Prop :=
  ∀ k : Group l, Raw.Gap k.2 (v.seat t) d x

variable [Gimbal]

private abbrev band (v : Voyage l i) (t) (k : Group l) :=
  Raw.emit k.2 (v.seat t) (v.tracks k) t

private lemma q_band (v : Voyage l i) (t) :
    v.q t = ∑ k : Group l, vis i k.1 • v.band t k := by
  rw [q, port_sum]
  simp only [ratio, port, portCrew_board, mul_smul, band, Raw.emit, Finset.smul_sum]
  rfl

lemma support (v : Voyage l i) (t) : Function.support (v.q t) ⊆ v.active t := by
  rw [q_band]
  intro x hx
  rw [Function.mem_support, Finset.sum_apply] at hx
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have g : v.band t k x ≠ 0 := fun e => hk (by rw [Pi.smul_apply, e, smul_zero])
  obtain ⟨j, u, hu, rfl⟩ := Raw.emit_support g
  exact mem_iUnion.mpr ⟨port k.2 j, u, mem_closedBall_zero_iff.mpr hu, rfl⟩

variable [KernelTheory]

private lemma bs_q (v : Voyage l i) (t) :
    biotSavart 0 (v.q t) = ∑ k : Group l, vis i k.1 • biotSavart 0 (v.band t k) := by
  rw [q_band, Source.bs_sum]
  · simp only [biotSavart_smul]
  · exact fun k => (Source.sum (fun j =>
      ((v.source_packet t (port k.2 j)).push _).smul _) _).smul _

variable [Wet]

/-- Decode an emitted datum of the leg. Want: ask about the
Biot–Savart of the whole leg, but get the answer out of the total
wet emission. Suffices to decode each crew contribution the same way
(linear and local in time). -/
private lemma average (v : Voyage l i) (t)
    (extract : Dew l i →ₗ[ℝ] R3) (query : Wind →ₗ[ℝ] R3)
    (h : ∀ k : Group l, extract (drip t (v.plume k)) = query (biotSavart 0 (v.band t k))) :
    extract (v.dew t) = query (biotSavart 0 (v.q t)) := by
  rw [dew_sum, bs_q]
  simp only [map_sum, map_smul, h]

namespace Posed

variable [FrameRegistration.Score] {v : Voyage l i} (p : v.Posed) (wet : Snap i)
include p wet

private lemma near_now {t} (ht : t ∈ spin l) (j) {u} (hu : ‖u‖ ≤ Raw.core i) :
    (v.frame t).l⁻¹ ^ 2 • v.near j t u = (v.seat t j).turn (biotSavart 0 (v.q t)) u := by
  let ex : Dew l i →ₗ[ℝ] R3 := ⟨⟨fun x => x.1 j u, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let query : Wind →ₗ[ℝ] R3 :=
    (v.seat t j).inv.toLinearMap.comp (LinearMap.proj ((v.seat t j).place u))
  refine v.average t ((v.frame t).l⁻¹ ^ 2 • ex) query (fun k => ?_)
  have g := (wet l k.1).lab_pose k.2 (v.tracks k) ht j u (v.frame t)
  rw [(wet l k.1).shade_one hu, one_smul, ← p.seat_pose ht] at g
  exact g

variable [Separated P] [Funded i]

omit [KernelTheory] in
private lemma delivery {t} (ht : t ∈ spin l) (k : Group l) :
    Raw.Delivery k.2 (v.seat t) (biotSavart 0 (v.band t k)) (v.vapor t)
      (drip t (v.plume k)).2 := by
  rw [band, p.seat_pose ht]
  exact (wet l k.1).cast_formula k.2 v.steam (v.tracks k) ht (p.tame ht)

omit wet [Separated P] [Funded i] in
private lemma now {t} (ht : t ∈ spin l) (ex : Dew l i →ₗ[ℝ] R3) (z)
    (h : ∀ k : Group l, (v.main t).seat.lin (ex (drip t (v.plume k))) =
      (1 + (v.vapor t).1) • biotSavart 0 (v.band t k) ((v.main t).space z)) :
    ex (v.dew t) = v.rate t • (v.main t).seat.turn (biotSavart 0 (v.q t)) z := by
  have g := v.average t ((v.main t).seat.lin.toLinearMap.comp ex)
    ((1 + (v.vapor t).1) • LinearMap.proj ((v.main t).space z)) h
  dsimp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    ContinuousLinearMap.coe_coe] at g
  rw [← Seat.inv_lin (v.main t).seat (ex _), g, map_smul, (p.read ht).rate,
    Seat.turn, Frame.seat_place]

private lemma low_now {t} (ht : t ∈ spin l) {z}
    (hz : v.gap t (Raw.lowGap i) ((v.main t).seat.place z)) :
    v.wall.1 t z = v.rate t • (v.main t).seat.turn (biotSavart 0 (v.q t)) z := by
  let ex : Dew l i →ₗ[ℝ] R3 := ⟨⟨fun x => x.2.2.1 z, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [Frame.seat_place] at hz
  refine now p ht ex z fun k => (delivery p wet ht k).low (hz k)

private lemma high_now {t} (ht : t ∈ spin l) {z}
    (hz : v.gap t (Raw.highGap i) ((v.main t).seat.place z)) :
    v.wall.2 t z = v.rate t • (v.main t).seat.turn (biotSavart 0 (v.q t)) z := by
  let ex : Dew l i →ₗ[ℝ] R3 := ⟨⟨fun x => x.2.2.2 z, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [Frame.seat_place] at hz
  refine now p ht ex z fun k => (delivery p wet ht k).high (hz k)

lemma fax_now {t} (ht : t ∈ spin l) {z} (hz : v.gap t (Raw.highGap i) z) :
    v.fax t z = biotSavart 0 (v.q t) z := by
  let ex : Dew l i →ₗ[ℝ] R3 := ⟨⟨fun x => x.2.1 z, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact v.average t ex (LinearMap.proj z) (fun k => (delivery p wet ht k).fax (hz k))

end Posed
end Voyage

end

/-!
# Reach, seals and windows

On a leg we distinguish:
* label queries in a cockpit (the PDE may be active in the
label ball);
* slot-space queries around there, where a far cabin's emitted
fax must also agree;
* exterior (aperture) probes of this cabin's fax;
* Main chamber velocity needs, on a D seal.

These do not require jets of filtered Biot–Savart operators. We
use value clearance with a buffer, obtaining formulae on
neighborhoods.
-/

section

open PhysicalCascade (Almanac high chilly big acr rc D E)

variable [Scale] [P : Params] {l : Leg} {i : ℕ}

variable [Width] [Roster] [PacketTravel.Direct] [Reservation] [Almanac]

open Airspace

variable [Separated P] [Funded i]

namespace Voyage.Posed

variable [FrameRegistration.Score] [Charts i] {v : Voyage l i} (p : v.Posed) {t : ℝ}
include p

omit [Almanac] in
private lemma near_center (ht : t ∈ span l) (j : Port l i) {u} (hu : ‖u‖ ≤ tripWidth i) :
    ‖(v.seat t j).place u - (pod j).center t‖ ≤ (big 410 i)⁻¹ := by
  have h := Charts.pod j
  change ‖(((pod j).seat t).trans _).place u - _‖ ≤ _
  rw [Seat.trans_place, h.place ht]
  let x := (pod j).arm t u + (pod j).center t
  refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
  unfold x
  rw [add_sub_cancel_right]
  refine (add_le_add (p.swing_near ht _) (Raw.pod_radius h ht hu)).trans ?_
  bank [h.center_bound _ ht, Raw.pod_radius h ht hu,
    norm_add_le ((pod j).arm t u) ((pod j).center t)]

variable [Buoy i]

lemma fit (ht : t ∈ span l) (j) {u} (hu : ‖u‖ ≤ tripWidth i) :
    ‖(v.seat t j).place u‖ ≤ acr 1045 i ∧
      (l = .issue → High i t ((v.seat t j).place u)) := by
  have near := p.near_center ht j hu
  constructor
  · refine (norm_le_norm_sub_add _ ((pod j).center t)).trans ?_
    bank [near, (Charts.pod j).center_bound _ ht]
  · rintro rfl
    exact Buoy.issued ht j (.inl (near.trans (by bank)))

lemma at_active (ht : t ∈ span l) {x} (hx : x ∈ v.active t) :
    ‖x‖ ≤ acr 1045 i ∧ (l = .issue → High i t x) := by
  obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.mp hx
  exact p.fit ht j ((mem_closedBall_zero_iff.mp hu).trans Raw.radius_width)

lemma exterior (ht : t ∈ span l) {x} (hx : ‖x‖ ∈ Icc (acr 1169 i) (2 * rc i)) :
    v.gap t (Raw.highGap i) x := by
  intro k
  refine ⟨hx.2.trans (by bank), fun j u hu => ?_⟩
  have hy := p.fit ht (port k.2 j) (hu.trans Raw.radius_width)
  refine le_of_add_le_add_right (a := ‖(v.seat t (port k.2 j)).place u‖)
    (le_trans ?_ (hx.1.trans (norm_le_norm_sub_add ..)))
  bank [hy.1]

end Voyage.Posed

open Topology

namespace Voyage.Posed

variable [FrameRegistration.Score] [Charts i] [Airspace.Buoy i] [PhysicalCascade.Stamped i]
variable {v : Voyage .issue i} (p : v.Posed)
variable {t : ℝ} {y : R3}
include p

private lemma remote (ht : t ∈ spin .issue) (hy : 0.18 ≤ D i t y)
    {d} (hd : d = Raw.highGap i ∨ t ≤ 0.30 ∧ d = Raw.lowGap i) :
    ∀ᶠ z in 𝓝 y, v.gap t d ((v.main t).seat.place z) := by
  have age := wakes_issue i (Ico_subset_Icc_self ht)
  have size := PhysicalCascade.Stamped.d.small age ((show (0.001 : ℝ) ≤ 0.18 by norm_num).trans hy)
  have skew : ‖(v.main t).seat.place y - y‖ < (big 301 i)⁻¹ :=
    (p.main_near ht y).trans_lt (by bank [size])
  have near : ∀ᶠ z in 𝓝 y, ‖(v.main t).seat.place z - y‖ < (big 301 i)⁻¹ :=
    (((v.main t).seat.place_smooth (k := 0)).continuous.sub
      continuous_const).norm.continuousAt.eventually (gt_mem_nhds skew)
  filter_upwards [near] with z hz k
  refine ⟨(norm_le_norm_sub_add _ y).trans (by bank [hz, size]), fun j u hu => ?_⟩
  by_contra! close
  have near := p.near_center (Ico_subset_Icc_self ht) (port k.2 j) (hu.trans Raw.radius_width)
  have g := (norm_sub_le_norm_sub_add_norm_sub y _ _).trans
    (add_le_add ((norm_sub_rev ..).trans_le hz.le)
      ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add close.le near)))
  refine (show (0.001 : ℝ) ≤ 0.18 by norm_num).not_gt
    (hy.trans_lt (Buoy.issued (Ico_subset_Icc_self ht) (port k.2 j) ?_).1)
  rcases hd with rfl | ⟨early, rfl⟩
  · exact .inl (g.trans (by bank))
  · exact .inr ⟨early, g.trans (by bank)⟩

end Voyage.Posed

namespace Voyage.Posed

variable [FrameRegistration.Score] [KernelTheory] [Wet] [Gimbal] [Charts i] [Buoy i] {t : ℝ}

lemma alongside (wet : Snap i)
    {m : Leg} {v : Voyage l i} {w : Voyage m i}
    (p : v.Posed) (s : w.Posed)
    (opp : Raw.opposite l m) (ht : t ∈ spin m) (j) {u} (hu : ‖u‖ ≤ tripWidth i) :
    v.fax t ((w.seat t j).place u) = biotSavart 0 (v.q t) ((w.seat t j).place u) := by
  have ht' : t ∈ spin l := by rcases opp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ht
  have ft := Ico_subset_Icc_self ht
  refine p.fax_now wet ht' fun k => ⟨(s.fit ft j hu).1.trans (by bank), fun j' x hx => ?_⟩
  have gt := Ico_subset_Icc_self ht'
  have a := p.near_center gt (port k.2 j') (hx.trans Raw.radius_width)
  have b := s.near_center ft j hu
  have e := Buoy.apart opp gt (port k.2 j') j
  rw [norm_sub_rev] at a ⊢
  by_contra! h
  apply (not_lt_of_ge e)
  exact ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add a
    ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add h.le b)))).trans_lt (by bank)

end Voyage.Posed

end

/-!
# Local mate for a physical piece

Active points of the motion compare in first jet to planned velocity
with exact through-walls (not the lagged walls).
-/

section

open Mesh Calendar

namespace Voyage

section
variable [Scale] [Params] [Calendar] [Width] [Roster] [PacketTravel.Direct] [Reservation]
variable [Gimbal] [Wet] {l : Leg} {i : ℕ}

private lemma near_close {v : Voyage l i} {far} (h : v.Recycled far) (t) (j) :
    ‖v.near j t - v.water.1 j t‖ ≤ PhysicalCascade.chilly 0.1 i :=
  (pi_norm_le_iff_of_nonempty _).mp (halves (h.close t)).1 j

private lemma far_close {v : Voyage l i} {far} (h : v.Recycled far) (t) :
    ‖far t - v.water.2 t‖ ≤ PhysicalCascade.chilly 0.1 i :=
  (halves (h.close t)).2

end
end Voyage

end

open Filter Topology

open PhysicalCascade (chilly)

private lemma lap_pose (s : Ribbon.Seat) (a : ℝ) {g : Wind} {x}
    (h : ContDiffAt ℝ 2 g x) :
    matrixLap (a • (s.inv * transp s.inv)) g x = a • s.diffuse g x := by
  rw [Seat.diffuse_cross, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have sym (j) : mentry (s.inv * transp s.inv) i j =
      ((s.inv * transp s.inv) (unitVec i)) j := by
    rw [← mentry_transp, transp_mul, transp_transp]; rfl
  simp only [mentry_smul, partialDeriv_partialDeriv_eq_fderiv _ _ h, sym]
  conv_rhs => rw [← sum_unitVec ((s.inv * transp s.inv) (unitVec i))]
  simp only [map_sum, map_smul, Finset.smul_sum, mul_smul]

variable [Scale] [P : Params] [Width] {l : Leg} {i : ℕ}
variable [Roster] [PacketTravel.Direct] [Reservation] [Gimbal]

open PhysicalCascade.TripFeed (dust)

namespace Voyage

variable (v : Voyage l i)

abbrev base (t) := FrameRegistration.Raw.atLarge i (FrameRegistration.Raw.regular v.pose t)
abbrev wallIn (t) := (v.main t).seat.symm.turn (v.beacon t)
def incoming (t) := (v.rate t)⁻¹ • v.wallIn t

/-- Planned physical velocity in slots, on regions where
`far` means the true exterior and `base` applies. -/
def velocity (t) (far : Wind) :=
  v.base t + v.gust t + (v.incoming t + (biotSavart 0 (v.q t) + far))

private abbrev power (t) := v.rate t / (v.frame t).l ^ 2

namespace Used

variable [FrameRegistration.Score] [Separated P] [Funded i] [Charts i] {v : Voyage l i} (h : v.Used)
variable {t : ℝ} {u : R3}
include h

private lemma rhs (ht : t ∈ spin l) (j) (x) :
    ParabolicEvolution.rhs (v.wire j) t (v.path j t) x =
      (v.seat t j).rate (v.rate t * PhysicalCascade.viscosity i) ((v.wire j).1 t) (v.path j t) x := by
  have sol : coordDivergence (v.path j t) x = 0 := by rw [(v.source_packet t j).sol]; rfl
  have diff : ParabolicEvolution.G (v.wire j) t = (v.dial j t).diffusivity (Raw.podData (pod j) t) :=
    (h.ready.ticket j).diffusion ht
  have e : (v.dial j t).α = v.rate t := (h.posed.read ht).rate
  rw [ParabolicEvolution.rhs, diff, Raw.Dial.diffusivity, e, h.posed.inv ht,
    Pi.add_apply, Seat.rate, sub_eq_add_neg,
    neg_lieTwo_of_coordDivergence_zero (Sm.differentiable _ _) (Sm.differentiable _ _) sol,
    lap_pose _ _ (((v.path j t).contDiff.of_le (by decide)).contDiffAt)]

private lemma wind_plus (ht : t ∈ spin l) (j)
    (hu : ‖u‖ ≤ radius (CascadeTransport.lands l) i + 1) :
    (v.wire j).1 t u =
      (v.ride j t).plan ((v.dial j t).wind + v.rate t • v.gust t) u +
      v.power t • v.water.1 j t u := by
  have e : (v.dial j t).near u = v.water.1 j t u +
      (v.frame t).l ^ 2 • (v.seat t j).turn (v.gust t) u := by
    change v.water.1 j t u + v.addend j t u = _
    rw [h.ready.airborne, indicator_of_mem ht, uplift, h.posed.norm_lin ht, Pi.smul_apply]
  have f : (v.wire j).1 t u = (v.dial j t).full (Raw.podData (pod j) t) u :=
    (h.ready.ticket j).drift ht u
  rw [f, Raw.Dial.full, Raw.Dial.dry, (h.ready.ticket j).cloak hu,
    one_smul, add_sub_cancel, h.posed.drift ht, e, h.posed.power ht,
    smul_add, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ (v.frame t).pos.ne'),
    Ride.plan_add, Pi.add_apply, Seat.turn_smul, Pi.smul_apply,
    ← add_assoc, add_right_comm]

omit [Charts i] in
private lemma combine (ht : t ∈ spin l) (j) (far : Wind) :
    v.rate t • v.velocity t far =
      (v.dial j t).wind + v.rate t • v.gust t +
      v.rate t • biotSavart 0 (v.q t) + v.rate t • (far - v.water.2 t) := by
  have e : (v.dial j t).wind = v.rate t • (v.base t + v.water.2 t) + v.wallIn t :=
    h.posed.wind ht j
  rw [e, velocity, incoming]
  simp only [smul_add, smul_sub, smul_inv_smul₀ (h.posed.rate t).pos.ne']
  abel

variable [Wet] [KernelTheory] (wet : Snap i)
include wet

/-- Through formula at an uncut label. -/
private lemma delta (ht : t ∈ spin l) (j) (far : Wind)
    (hu : ‖u‖ ≤ radius (CascadeTransport.lands l) i + 1) (hc : ‖u‖ ≤ Raw.core i) :
    (v.ride j t).plan (v.rate t • v.velocity t far) u - (v.wire j).1 t u =
      v.power t • (v.near j t u - v.water.1 j t u) +
      v.rate t • (v.seat t j).turn (far - v.water.2 t) u := by
  rw [h.wind_plus ht j hu, h.combine ht j far, Ride.plan_add, Ride.plan_add,
    Seat.turn_smul, Seat.turn_smul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply]
  rw [← show v.seat t j = (v.ride j t).toSeat from rfl,
    ← h.posed.near_now wet ht j hc, smul_smul, inv_pow, power, div_eq_mul_inv, smul_sub]
  abel

variable [Calendar]

private lemma value_fee {far : Mesh.RawFax i} (recycle : v.Recycled far)
    (ht : t ∈ spin l) (j)
    {w : Wind} (matches_velocity : ∀ z, ‖z‖ ≤ tripWidth i →
      w ((v.seat t j).place z) = v.velocity t (far t) ((v.seat t j).place z))
    (hu : ‖u‖ ≤ radius (CascadeTransport.lands l) i) :
    JetBoundAt 1 1 1 (⇑((v.wire j).1 t) - (v.ride j t).plan (v.rate t • w)) u (dust i) := by
  have near : JetBoundAt 1 1 1 (fun z => v.near j t z - v.water.1 j t z) u (chilly 0.1 i) :=
    ((Sm.jet _ _).weaken (near_close recycle t j)).order (by decide)
  have fe : JetBoundAt 1 1 1 (⇑(far t) - ⇑(v.water.2 t)) ((v.seat t j).place u) (chilly 0.1 i) :=
    (((far t - v.water.2 t).jetAt _).weaken (far_close recycle t)).order (by decide)
  have fee := (near.const_smul (v.power t)).add (((h.posed.bounds
    (Ico_subset_Icc_self ht) j).turn_jet zero_le_one fe).const_smul (v.rate t))
  rw [← neg_sub]
  apply JetBoundAt.neg
  refine (fee.weaken ?_).congr ?_
  · have a : ‖v.rate t‖ ≤ 2 := by
      rw [Real.norm_of_nonneg (h.posed.rate t).pos.le]; exact (h.posed.rate t).2
    rw [power, norm_div, norm_pow, Real.norm_of_nonneg (v.frame t).pos.le]
    bank [a, (h.posed.safe_l ht).1]
  · have hi : ‖u‖ < radius (CascadeTransport.lands l) i + 1 := hu.trans_lt (lt_add_one _)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hi),
      continuous_norm.continuousAt.eventually (gt_mem_nhds (hu.trans_lt Raw.radius_core))]
      with z hz hc
    have e : (v.ride j t).plan (v.rate t • w) z =
        (v.ride j t).plan (v.rate t • v.velocity t (far t)) z :=
      Ride.plan_congr _ (congrArg (v.rate t • ·)
        (matches_velocity _ (le_of_lt (lt_trans hc Raw.core_width))))
    rw [Pi.sub_apply, e]
    exact h.delta wet ht j _ (le_of_lt hz) (le_of_lt hc)

lemma fits {far : Mesh.RawFax i} (recycle : v.Recycled far)
    (ht : t ∈ spin l) (j)
    {w : Wind} (matches_velocity : ∀ z, ‖z‖ ≤ tripWidth i →
      w ((v.seat t j).place z) = v.velocity t (far t) ((v.seat t j).place z))
    {need : R3 → Prop} (safe : ∀ z, ‖z‖ ≤ radius
      (CascadeTransport.lands l) i → need ((v.seat t j).place z))
    (x : R3) :
    (v.piece j).Fits (dust i) (PhysicalCascade.viscosity i) (v.rate t) t w x (need x) := by
  let y := (v.seat t j).home x
  rcases ((h.ready.evolution j).2 t ht y).2 with ⟨hu, e⟩ | tail
  · have ny : need x := by simpa [y] using safe y hu
    exact .inr ⟨ny, _, e.trans (h.rhs ht j y), h.value_fee wet recycle ht j matches_velocity hu⟩
  · have le : chilly 0.01 i ≤ dust i := by bank
    exact .inl ⟨tail.1.weaken le, tail.2.trans le⟩

end Used
end Voyage

/-! ## Main wall fee -/

open PhysicalCascade (Almanac D Stamped)
open Mesh (Fed wallAt)
open Main (Downbeat)

variable [Calendar] [Downbeat] [Separated P] [Funded i]

omit [Width] [Roster] [PacketTravel.Direct] [Reservation] [Gimbal] in
private lemma held_fee {w z : AmbientField.Raw.Wall i}
    (fed : Fed i (wallAt w) (wallAt z)) (t y) :
    JetBoundAt 1 1 1 (AmbientField.atWall w t - AmbientField.atWall z t) y (dust i) := by
  have h := fed.close t
  rw [norm_sub_rev] at h
  have rule {r} {f g : SolG r (AmbientField.P i)} (hr : 0 < r)
      (h : ‖f - g‖ ≤ chilly 0.1 i)
      (c : SolX.fee 1 r * chilly 0.1 i ≤ dust i) :
      JetBoundAt 1 1 1 (⇑f - ⇑g) y (dust i) :=
    (((f - g).toSol 1).jetAt _).weaken (((f - g).norm_toSol_gev hr 1).trans
      ((mul_le_mul_of_nonneg_left h (SolX.fee_pos ..).le).trans c))
  unfold AmbientField.atWall
  split
  · refine rule (scalePower_pos ..) (Voyage.halves h).1 ?_
    simp [SolX.fee]
    bank
  · refine rule (scalePower_pos ..) (Voyage.halves h).2 ?_
    simp [SolX.fee]
    bank

variable [KernelTheory] [FrameRegistration.Score] [Wet]
variable [Almanac] [Charts i] [Airspace.Buoy i] [Stamped i]

lemma Voyage.Posed.wall_fee {v : Voyage .issue i} (p : v.Posed) (wet : Snap i)
    (early : Main.Downbeat.stop i ≤ 0.30)
    {w : AmbientField.Raw.Wall i} (fed : Fed i (wallAt w) (wallAt v.wall))
    {t} (ht : t ∈ spin .issue) {y} (hy : 0.18 ≤ D i t y) :
    JetBoundAt 1 1 1 (AmbientField.atWall w t -
      v.rate t • (FrameRegistration.Raw.P v.pose t).seat.turn (biotSavart 0 (v.q t))) y (dust i) := by
  refine (held_fee fed t y).congr (EventuallyEq.sub (EventuallyEq.refl ..) ?_)
  unfold AmbientField.atWall
  rw [← p.issue ht]
  symm
  split
  · exact (p.remote ht hy (.inr ⟨le_trans (le_of_lt ‹_›) early, rfl⟩)).mono
      fun _ hz => p.low_now wet ht hz
  · exact (p.remote ht hy (.inl rfl)).mono fun _ hz => p.high_now wet ht hz

end StableCascade.Helm

end

end OAI.MathematicalPhysics.NavierStokes
