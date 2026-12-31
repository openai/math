module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Torsion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpherePlaneCalc

/-!
# Radial slices

Polar estimates via Fubini for L² probes. Think of a generic `cell K`
probe as a generic radius (`spoke K`, weighted by `rho ^ (-3)` just
as `cell` is) followed by a generic point of the slice (`hoop r`,
L² in time-angle).

1. Smooth fields off axis (`Halo`), temporal support bounded on each ring
2. Reading and sending traces (shifted time, signed angles)
3. Spoke/hoop calculus for L² on these slices
4. Band cutoffs
5. Interfaces `Raw`, `Profile` for constructing profiles in L6.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section

open scoped Est

open ER
open scoped Accelerate FastAdditive Fly
open Corner (rad dir)
open Robust (principal)
open MeasureTheory Topology
open Filter hiding principal
open scoped Real
open Set

section
open scoped PD

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Fields regular on every ring, with bounded time support there -/

@[est_unfold] def Regular (u : Pt → E) :=
  ∀ x, 0 < rad x → CAt ⊤ u x

/-- Smooth off axis, supported there between a past and a future cone. -/
structure Halo (u : Pt → E) : Prop where
  reg : Regular u
  short : ∃ T, ∀ x, 0 < rad x → T + rad x < |x 0| → u x = 0

namespace Halo
variable {u : Pt → E} {v : Pt → F}

/-- Local operations preserving time support. -/
lemma via (hu : Halo u) (hv : Regular v)
    (h : ∀ x, u =ᶠ[𝓝 x] 0 → v x = 0) :
    Halo v := by
  obtain ⟨T, hT⟩ := hu.short
  refine ⟨hv, T, fun x hx he => h x ?_⟩
  have e : ∀ᶠ y in 𝓝 x, T + rad y < |y 0| :=
    (continuous_const.add rad_cont).continuousAt.eventually_lt
      (continuous_apply _).abs.continuousAt he
  filter_upwards [near_lt_rad hx, e] with y hy et
  exact hT y hy et

lemma pd_halo (hu : Halo u) (i) : Halo (pd i u) :=
  hu.via (by intro x hx; est [hu.reg]) fun x h => by rw [pd_congr i h]; exact pd_const ..

lemma turn_halo (hu : Halo u) (m) : Halo (turn m u) :=
  hu.via (by intro x hx; est [hu.reg]) fun x h => by
    rw [turn_congr m h]; exact turn_const ..

lemma of_cpt (hu : Cpt u) : Halo u := by
  refine ⟨fun x _ => smooth_cpt hu x, ?_⟩
  obtain ⟨T, hT⟩ :=
    (show IsCompact (tsupport u) from hu.supp).exists_bound_of_continuousOn
      (continuous_apply (0 : Fin 4)).continuousOn
  refine ⟨T, fun x hx he => ?_⟩
  by_contra h
  have h' := hT x (subset_tsupport u h)
  rw [Real.norm_eq_abs] at h'
  exact (not_lt_of_ge h') ((lt_add_of_pos_right _ hx).trans he)

lemma prodMk (hu : Halo u) (hv : Halo v) :
    Halo (fun x => (u x, v x)) := by
  obtain ⟨a, ha⟩ := hu.short
  obtain ⟨b, hb⟩ := hv.short
  refine ⟨fun x hx => (hu.reg x hx).prodMk (hv.reg x hx), max a b,
    fun x hx he => Prod.ext (ha x hx ?_) (hb x hx ?_)⟩
  · exact lt_of_le_of_lt (add_le_add_left (le_max_left _ _) _) he
  · exact lt_of_le_of_lt (add_le_add_left (le_max_right _ _) _) he

lemma sub {v : Pt → E} (hu : Halo u) (hv : Halo v) :
    Halo (fun x => u x - v x) :=
  (hu.prodMk hv).via (fun x hx => (hu.reg x hx).sub (hv.reg x hx))
    fun _ h => sub_eq_zero.mpr (by
      have h' := h.self_of_nhds
      exact (congrArg Prod.fst h').trans (congrArg Prod.snd h').symm)

lemma sum {ι : Type} [Fintype ι] {f : ι → Pt → E} (hf : ∀ i, Halo (f i)) :
    Halo (fun x => ∑ i, f i x) := by
  choose a ha using fun i => (hf i).short
  obtain ⟨T, hT⟩ := (finite_range a).bddAbove
  refine ⟨?_, T, fun x hx he => Finset.sum_eq_zero fun i _ => ?_⟩
  · intro x hx
    est [fun i => (hf i).reg x hx]
  · exact ha i x hx (lt_of_le_of_lt (add_le_add_left (hT (mem_range_self i)) _) he)

lemma mul {u c : ScalF} (hu : Halo u) (hc : Regular c) :
    Halo (fun x => c x * u x) :=
  hu.via (fun x hx => (hc x hx).mul (hu.reg x hx))
    fun _ h => by rw [h.self_of_nhds]; exact mul_zero _

lemma mul' {u v : ScalF} (hu : Halo u) (hv : Halo v) :
    Halo (fun x => u x * v x) := hv.mul hu.reg

end Halo

/-! ## Ring coordinates -/

/-- Shift and dilate (including reflection). -/
def seat (c r : ℝ) (z : Pt) : Pt := X.cons (z 0 + c) (r • X.tail z)

@[scoped est] lemma cAt_seat {n} {c r : E → ℝ} {z : E → Pt} {x : E}
    (hc : CAt n c x) (hr : CAt n r x) (hz : CAt n z x) :
    CAt n (fun y => seat (c y) (r y) (z y)) x := by
  unfold seat; est

@[scoped est] lemma cAt_seat_at (c r : ℝ) {n} {z} :
    CAt n (seat c r) z := by
  unfold seat; est

lemma seat_mp (c : ℝ) {r : ℝ} (hr : |r| = 1) :
    MeasurePreserving (seat c r) (areaT 3) (areaT 3) :=
  (areaT_cons 3).comp (((measurePreserving_add_right volume c).prod
    (area_preserving (r • ContinuousLinearMap.id ℝ (X 3)) (by simp [hr]))).comp
      (areaT_uncons 3))

lemma integral_seat (c : ℝ) {r : ℝ} (hr : |r| = 1) (f : Pt → E) :
    ∫ z, f (seat c r z) ∂areaT 3 = ∫ z, f z ∂areaT 3 := by
  apply (seat_mp c hr).integral_comp
  have hn : r ≠ 0 := abs_ne_zero.mp (hr.symm ▸ one_ne_zero)
  apply (seat_mp c hr).measurable.measurableEmbedding
  have h : Function.LeftInverse (seat (-c) r⁻¹) (seat c r) := by
    intro z; simp [seat, inv_smul_smul₀ hn]
  exact h.injective

lemma seat_scale (r : ℝ) : seat 0 r = scaleTail r := by
  funext z; simp [seat, scaleTail]

lemma seat_head (c r : ℝ) (z) : seat c r z 0 = z 0 + c := rfl

lemma seat_tail (c r : ℝ) (z) : X.tail (seat c r z) = r • X.tail z := X.tail_cons ..

lemma rad_seat (c r : ℝ) {z} (hz : z ∈ shellT 3) : rad (seat c r z) = |r| := by
  rw [rad, seat_tail, len_smul, len_of_mem_shell hz, mul_one]

lemma pd_seat (c r : ℝ) (z) (i) :
    pd i (seat c r) z = scaleTail r (axis Pt i) := by
  unfold seat scaleTail
  pdiff
  rw [add_zero]

lemma time_seat {f : Pt → E} {c r : ℝ} {z} (hf : CAt 1 f (seat c r z)) :
    pd 0 (f ∘ seat c r) z = pd 0 f (seat c r z) := by
  have h : scaleTail r (axis Pt 0) = axis Pt 0 := by
    rw [X.axis_zero]
    simp [scaleTail]
  rw [pd, fderiv_comp z hf.diff1 (cAt_seat_at c r).diff1,
    ContinuousLinearMap.comp_apply, ← pd, pd_seat, h]
  rfl

lemma turn_seat {f : Pt → E} {c r : ℝ} {z} (hf : CAt 1 f (seat c r z)) (m) :
    turn m (f ∘ seat c r) z = turn m f (seat c r z) := by
  have h (i : Fin 3) : pd i.succ (seat c r) z = r • axis Pt i.succ := by
    rw [pd_seat]
    rw [X.axis_succ, ← X.cons_smul]; simp [scaleTail]
  have ht : turn m (seat c r) z = omega m (seat c r z) := by
    unfold turn rotT rot omega rotVec
    rw [h, h]
    simp [seat, X.tail_apply, smul_smul, mul_comm]
  rw [turn_fderiv, turn_fderiv, fderiv_comp z hf.diff1 (cAt_seat_at c r).diff1,
    ContinuousLinearMap.comp_apply, ← turn_fderiv, ht]

lemma rad_scale {z : Pt} (hz : z ∈ shellT 3) {r : ℝ} (hr : 0 < r) :
    rad (scaleTail r z) = r := by
  simp [rad, len_of_mem_shell hz, abs_of_pos hr]

lemma dir_scale {z : Pt} (hz : z ∈ shellT 3) {r : ℝ} (hr : 0 < r) :
    dir (scaleTail r z) = X.tail z := by
  rw [dir, scaleTail_tail, ang_smul hr, ang_of_mem hz]

/-! ## Reading and sending the tip trace

Use signed angles, so that the same time-angle carries the incoming
and outgoing traces (and picks the same plane datum).
-/

section
open scoped Price
variable (s : Bool)

/-- Send a point of a slice to the cylinder. -/
def sonde (x : Pt) :=
  X.cons (signedTime s x) (poleSign s • dir x)

/-- Coordinate inverse of `sonde` on a fixed ring. -/
def flight (t : ℝ) := seat (-(poleSign s) * t) (poleSign s * t)

lemma rad_flight {t : ℝ} (ht : 0 < t) {z} (hz : z ∈ shellT 3) :
    rad (flight s t z) = t := by
  rw [flight, rad_seat _ _ hz, abs_mul, abs_poleSign, abs_of_pos ht, one_mul]

lemma sonde_mem {x} (hx : 0 < rad x) : sonde s x ∈ shellT 3 := by
  rw [sonde, cons_mem_shellT]
  change len _ = 1
  rw [len_smul, abs_poleSign, len_of_mem_shell (dir_shell hx), one_mul]

lemma sonde_scale {t : ℝ} (ht : 0 < t) {z} (hz : z ∈ shellT 3) :
    sonde s (scaleTail t z) = seat (poleSign s * t) (poleSign s) z := by
  rw [sonde, signedTime, scaleTail_head, rad_scale hz ht, dir_scale hz ht, seat]

lemma flight_scale (t : ℝ) (z) :
    flight s t z = scaleTail t (seat (-poleSign s * t) (poleSign s) z) := by
  simp [flight, scaleTail, seat, smul_smul, mul_comm]

lemma seat_mem {z} (hz : z ∈ shellT 3) (c : ℝ) :
    seat c (poleSign s) z ∈ shellT 3 := by
  change rad _ = 1
  rw [rad_seat _ _ hz, abs_poleSign]

lemma sonde_flight {t : ℝ} (ht : 0 < t) {z} (hz : z ∈ shellT 3) :
    sonde s (flight s t z) = z := by
  rw [flight_scale, sonde_scale s ht (seat_mem s hz _)]
  cases s <;> simp [seat, poleSign]

lemma flight_sonde (x) :
    flight s (rad x) (sonde s x) = x := by
  cases s <;> simp [flight, sonde, signedTime, seat, poleSign, rad_dir]

@[scoped est] lemma cAt_sonde {n} {x} (hx : 0 < rad x) : CAt n (sonde s) x := by
  unfold sonde; est

lemma axis_distance (t : ℝ) (x : Pt) :
    ‖x - X.cons t 0‖ ≤ max |x 0 - t| (rad x) := by
  conv_lhs => rw [← X.cons_tail x, ← X.cons_sub, X.norm_cons, sub_zero]
  exact max_le_max le_rfl (norm_le_len _)

lemma send_halo {f : Pt → E} (hf : PlaneData f) : Halo (f ∘ sonde s) := by
  obtain ⟨T, hT⟩ := hf.supp
  refine ⟨fun x hx => (hf.smooth _ (sonde_mem s hx)).chain (cAt_sonde s hx),
    T, fun x hx he => hT _ (sonde_mem s hx) ?_⟩
  change T < |x 0 + poleSign s * rad x|
  price only [hx, he, abs_poleSign s]

lemma Halo.seat_data {f : Pt → E} (hf : Halo f) (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    PlaneData (f ∘ seat c t) := by
  obtain ⟨T, hT⟩ := hf.short
  have hp (z) (hz : z ∈ shellT 3) : 0 < rad (seat c t z) := by
    rw [rad_seat _ _ hz]; exact abs_pos.mpr ht
  refine ⟨fun z hz => (hf.reg _ (hp z hz)).chain (cAt_seat_at _ _),
    T + |t| + |c|, fun z hz he => hT _ (hp z hz) ?_⟩
  rw [rad_seat _ _ hz, seat_head]
  price! only [he]

lemma Halo.flight_data {f : Pt → E} (hf : Halo f) {t : ℝ} (ht : 0 < t) :
    PlaneData (f ∘ flight s t) :=
  hf.seat_data _ (mul_ne_zero (by cases s <;> simp [poleSign]) ht.ne')

lemma Halo.scale_data {f : Pt → E} (hf : Halo f) {t : ℝ} (ht : 0 < t) :
    PlaneData (f ∘ scaleTail t) := by
  rw [← seat_scale]
  exact hf.seat_data _ ht.ne'

end

lemma dir_flight (s : Bool) {t : ℝ} (ht : 0 < t) {z} (hz : z ∈ shellT 3) :
    dir (flight s t z) = poleSign s • X.tail z := by
  rw [flight_scale, dir_scale (seat_mem s hz _) ht, seat_tail]

/-! ## Integration on radial slices -/

lemma ae_scale_pos {r : ℝ} (hr : 0 < r) :
    ∀ᵐ z ∂areaT 3, 0 < rad (scaleTail r z) :=
  (ae_areaT 3).mono fun _ h => by rw [rad_scale h hr]; exact hr

/-- Integral in time-angle at fixed radius. -/
def rim (f : ScalF) (r : ℝ) :=
  ∫ z, f (scaleTail r z) ∂areaT 3

/-- L² in time-angle. -/
def slice {E : Type} [Norm E] (f : Pt → E) (r : ℝ) :=
  norm2 (areaT 3) (fun z => f (scaleTail r z))

lemma slice_nonneg {E : Type} [Norm E] (f : Pt → E) (r) :
    0 ≤ slice f r := norm2_nonneg ..

lemma slice_sq (f : ScalF) (r) :
    slice f r ^ 2 = rim (fun x => f x * f x) r := by
  simp [slice, rim, norm2_sq, ← sq]

section
variable {f : Pt → E} {r : ℝ}

lemma Halo.rim_int (hf : Halo f) (hr : 0 < r) :
    Integrable (fun z => f (scaleTail r z)) (areaT 3) :=
  (hf.scale_data hr).int

lemma Halo.slice_int (hf : Halo f) (hr : 0 < r) :
    Integrable (fun z => ‖f (scaleTail r z)‖ ^ 2) (areaT 3) :=
  (hf.scale_data hr).int_sq

lemma Halo.mem (hf : Halo f) (hr : 0 < r) :
    MemLp (fun z => f (scaleTail r z)) 2 (areaT 3) := by
  apply (integrable_norm_rpow_iff (hf.rim_int hr).aestronglyMeasurable
    two_ne_zero ENNReal.ofNat_ne_top).mp
  simpa using hf.slice_int hr

end

section
variable {f g : ScalF} {r : ℝ} (hr : 0 < r)
include hr

lemma rim_congr (h : ∀ x, 0 < rad x → f x = g x) : rim f r = rim g r :=
  integral_congr_ae ((ae_scale_pos hr).mono fun _ hx => h _ hx)

lemma rim_add (hf : Halo f) (hg : Halo g) :
    rim (fun x => f x + g x) r = rim f r + rim g r :=
  integral_add (hf.rim_int hr) (hg.rim_int hr)

lemma rim_sum {ι : Type} [Fintype ι] {f : ι → ScalF} (hf : ∀ i, Halo (f i)) :
    rim (fun x => ∑ i, f i x) r = ∑ i, rim (f i) r :=
  integral_finsetSum _ (fun i _ => (hf i).rim_int hr)

lemma rim_le (hf : Halo f) (hg : Halo g) :
    |rim (fun x => f x * g x) r| ≤ slice f r * slice g r := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_norm2_mul (hf.mem hr) (hg.mem hr)
    (Eventually.of_forall fun _ => le_of_eq (norm_mul ..))

end

lemma integral_flight (s : Bool) (t : ℝ) (f : ScalF) :
    ∫ z, f (flight s t z) ∂areaT 3 = rim f t := by
  simp only [flight_scale]
  exact integral_seat _ (abs_poleSign s) (fun z => f (scaleTail t z))

/-! ## Tracking traces -/

lemma turn_agree {f g : Pt → E} (hf : PlaneData f) (hg : PlaneData g)
    (he : EqOn f g (shellT 3)) (m) : EqOn (turn m f) (turn m g) (shellT 3) :=
  fun _ hz => rotT_congr _ _ hz (hf.diff hz) (hg.diff hz) he.eventuallyEq_nhdsWithin

lemma time_agree {f g : Pt → E} (hf : PlaneData f) (hg : PlaneData g)
    (he : EqOn f g (shellT 3)) : EqOn (pd 0 f) (pd 0 g) (shellT 3) :=
  fun _ hz => shellT_pd_congr hz (hf.diff hz) (hg.diff hz) he.eventuallyEq_nhdsWithin

/-- At radius `r`, reading `f` in the flight coordinates gives `g`. -/
structure Track (s : Bool) (r : ℝ) (f g : Pt → E) : Prop where
  pos : 0 < r
  halo : Halo f
  data : PlaneData g
  trace : EqOn (f ∘ flight s r) g (shellT 3)

lemma send_track (s : Bool) {t : ℝ} (ht : 0 < t) {g : Pt → E} (hg : PlaneData g) :
    Track s t (g ∘ sonde s) g :=
  ⟨ht, send_halo s hg, hg, fun _ hz => congrArg g (sonde_flight s ht hz)⟩

namespace Track

variable {s : Bool} {t : ℝ} {f g : Pt → E}

lemma at_radius (h : Track s t f g) {x} (hx : rad x = t) :
    f x = g (sonde s x) := by
  subst t
  exact (congrArg f (flight_sonde s x)).symm.trans (h.trace (sonde_mem s h.pos))

lemma regAt (h : Track s t f g) {z} (hz : z ∈ shellT 3) :
    CAt 1 f (flight s t z) :=
  (h.halo.reg _ (by rw [rad_flight s h.pos hz]; exact h.pos)).lower le_top

lemma time (h : Track s t f g) : Track s t (pd 0 f) (pd 0 g) := by
  refine ⟨h.pos, h.halo.pd_halo _, h.data.time, fun z hz => ?_⟩
  exact (time_seat (h.regAt hz)).symm.trans
    (time_agree (h.halo.flight_data s h.pos) h.data h.trace hz)

lemma angular (h : Track s t f g) (m) : Track s t (turn m f) (turn m g) := by
  refine ⟨h.pos, h.halo.turn_halo m, h.data.rotT _ _, fun z hz => ?_⟩
  exact (turn_seat (h.regAt hz) m).symm.trans
    (turn_agree (h.halo.flight_data s h.pos) h.data h.trace m hz)

lemma norm (h : Track s t f g) : slice f t = norm2 (areaT 3) g := by
  unfold slice norm2
  congr 1
  change rim (fun x => ‖f x‖ ^ 2) t = _
  rw [← integral_flight s]
  apply integral_congr_ae
  filter_upwards [ae_areaT 3] with z hz
  rw [show f (flight s t z) = _ from h.trace hz]

end Track

end

open scoped Weigh

variable {K : Scale} {G : Gauge}
local notation "k" => (K.val)
local notation "ε" => (a K.val)

/-! ## Spoke and ring probes -/

variable {r : ℋ ℝ}

/-- The function of radius defining `rho`. -/
def wheel (k' r : ℝ) := min 1 r + k'⁻¹

lemma wheel_pos {k' r : ℝ} (hk : 0 < k') (hr : 0 ≤ r) :
    0 < wheel k' r :=
  add_pos_of_nonneg_of_pos (le_min zero_le_one hr) (inv_pos.mpr hk)

variable (K) in
lemma wheelP (hr : Ev (0 < r)) : Ev (0 < wheel k r) :=
  hr.mono (by intro _ h; exact wheel_pos K.pos h.le)

lemma probe_pos : ∀ᶠ z in lProbe (radVol 3), Ev (0 < z.x) :=
  LProbe.ae (p := fun r => 0 < r) (Ev.all (ae_radVol 3))

variable (K) in
/-- Probe filter for radial L², weight `r² / ρ³` against `dr`. -/
def spoke : Filter (LProbe ℝ) :=
  (lProbe (radVol 3)).map fun z => ⟨z.x, √(wheel k z.x) ^ 3 * z.b⟩

variable (K) in
lemma spoke_pos : ∀ᶠ z in spoke K, Ev (0 < z.x) := probe_pos

/-- Probe filter for slice L² at radius `r`. -/
def hoop (r : ℋ ℝ) : Filter (LProbe Pt) :=
  (lProbe (areaT 3)).map fun z => ⟨scaleTail r z.x, z.b⟩

lemma area_mem : ∀ᶠ z in lProbe (areaT 3), Ev (z.x ∈ shellT 3) :=
  LProbe.ae (p := fun x => x ∈ shellT 3) (Ev.all (ae_areaT 3))

lemma hoop_rad (hr : Ev (0 < r)) : ∀ᶠ z in hoop r, Ev (rad z.x = r) := by
  apply eventually_map.mpr
  refine area_mem.mono fun _ hz => ?_
  evt [hr, hz]
  exact rad_scale hz hr

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℋ (Pt → E)} {N : ℋ ℝ}

omit [NormedSpace ℝ E] in
lemma hoop_dom (h : ∀ᶠ z in hoop r, G.Dom (f z.x) (N * z.b)) :
    G.Dom (slice f r) N :=
  Gauge.LTwo.norm2 h

lemma hoop_of (hr : Ev (0 < r)) (hf : Ev (Halo f)) (h : G.Dom (slice f r) N) :
    ∀ᶠ z in hoop r, G.Dom (f z.x) (N * z.b) := by
  apply Gauge.LTwo.of_norm2 _ h
  evt [hr, hf]; exact hf.slice_int hr

lemma hoop_budget (hr : Ev (0 < r)) (hf : Ev (Halo f)) :
    ∀ᶠ z in hoop r, ordinary.Dom (f z.x) (slice f r * z.b) :=
  hoop_of hr hf .refl

lemma hoop_integral {f : ℋ ScalF} (h : ∀ᶠ z in hoop r, G.Dom (f z.x) (N * z.b ^ 2)) :
    G.Dom (rim f r) N :=
  Gauge.OneProbe.integral h

lemma spoke_integral {f : ℋ (ℝ → E)}
    (h : ∀ᶠ z in spoke K, K.g.Dom (f z.x) (N / wheel k z.x ^ 3 * z.b ^ 2)) :
    K.g.Dom (∫ r, f r ∂radVol 3) N := by
  apply Gauge.OneProbe.integral
  apply eventually_map.mp at h
  filter_upwards [probe_pos, h] with z hz h
  weigh [h, wheelP K hz]

end

section
variable {E : Type} [NormedAddCommGroup E]
  {f : ℋ (Pt → E)} {w : ℋ ScalF}

lemma mp_scale : MeasurePreserving (fun p => scaleTail p.1 p.2)
    ((radVol 3).prod (areaT 3)) volume := by
  have h : Measurable (fun p : ℝ × Pt => scaleTail p.1 p.2) :=
    (Smooth.contDiff (by intro; unfold scaleTail; est)).continuous.measurable
  refine ⟨h, ?_⟩
  have hp := measurePreserving_polarT (by decide : 0 < 3)
  rw [← hp.map_eq, Measure.map_map h hp.measurable]
  simp [Function.comp_def, scaleTail_polarT]

/-- Polar Fubini, taking account of radial weights. -/
lemma Size.rings (h : Size K f w) :
    ∀ᶠ z in spoke K, ∀ᶠ p in hoop z.x, K.g.Dom (f p.x) (w p.x * (z.b * p.b)) := by
  have h' := LProbe.split ((LProbe.tendsto_mp (Ev.all mp_scale)).eventually h.probe)
  apply eventually_map.mpr
  filter_upwards [probe_pos, h'] with z hz h
  apply eventually_map.mpr
  filter_upwards [area_mem, h] with p hp h
  refine h.congr_right ?_
  evt [hz, hp]
  simp [wheel, rho, rad_scale hp hz, mul_assoc]

lemma Size.of_rings
    (hf : Ev (AEStronglyMeasurable f volume))
    (hw : Ev (AEStronglyMeasurable w volume))
    (h : ∀ᶠ z in spoke K, ∀ᶠ p in hoop z.x, K.g.Dom (f p.x) (w p.x * (z.b * p.b))) :
    Size K f w := by
  let g : ℋ ScalF := fun x => w x * √(rho k x) ^ 3
  have hg : Ev (AEStronglyMeasurable g volume) := by
    evt [hw]
    exact hw.mul ((rho_cont _).sqrt.pow _).aestronglyMeasurable
  have h' := LProbe.join (G := K.g) (μ := radVol 3) (ν := areaT 3)
    (f := fun p => f (scaleTail p.1 p.2)) (g := fun p => g (scaleTail p.1 p.2))
    (by evt [hf]; exact hf.norm.comp_measurePreserving mp_scale)
    (by evt [hg]; exact hg.comp_measurePreserving mp_scale)
    (by
      apply eventually_map.mp at h
      filter_upwards [probe_pos, h] with z hz h
      apply eventually_map.mp at h
      filter_upwards [area_mem, h] with p hp h
      refine h.congr_right ?_
      evt [hz, hp]
      simp [g, wheel, rho, rad_scale hp hz, mul_assoc])
  apply eventually_map.mpr
  simpa only [scaleTail_polarT, g, mul_assoc] using
    (LProbe.tendsto_mp (Ev.all (measurePreserving_polarT (by decide)))).eventually h'

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma track_dom {s : Bool} {f g : ℋ (Pt → E)} {N : ℋ ℝ} (h : Ev (Track s r f g)) :
    G.Dom (slice f r) N ↔ G.LTwo (areaT 3) g N :=
  ⟨fun b => Gauge.LTwo.of_norm2 (by evt [h]; exact h.data.int_sq)
    (b.congr (by evt [h]; exact h.norm)),
    fun b => b.norm2.congr (by evt [h]; exact h.norm.symm)⟩

omit [NormedSpace ℝ E] in
lemma hoop_sonde {f : ℋ (Pt → E)} {N : ℋ ℝ} (h : G.LTwo (areaT 3) f N) (s : Bool)
    (hr : Ev (0 < r)) :
    ∀ᶠ z in hoop r, G.Dom (f (sonde s z.x)) (N * z.b) := by
  apply eventually_map.mpr
  filter_upwards [area_mem, (LProbe.tendsto_mp
    (Ev.all (seat_mp (poleSign s*r) (abs_poleSign s)))).eventually h] with z hz h
  apply h.congr
  evt [hr, hz]; exact congrArg f (sonde_scale s hr hz).symm

/-! ## The constant on a bounded radius interval

The radial budget even covers size one there (up to subpower), since
`r² * (r + k⁻¹)⁻³ ≤ (r + k⁻¹)⁻¹` with logarithmic integral.
-/

lemma integral_to_rad {a b : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    ∫ r, (Ioc a b).indicator (fun r => f r / r ^ 2) r ∂radVol 3 =
      ∫ r in Ioc a b, f r := by
  rw [integral_radVol]
  have h : Ioc a b ⊆ Ioi 0 := fun _ hx => lt_of_le_of_lt ha hx.1
  have eq (r : ℝ) :
      r ^ (3-1 : ℕ) • (Ioc a b).indicator (fun r => f r / r ^ 2) r =
        (Ioc a b).indicator f r := by
    by_cases hr : r ∈ Ioc a b
    · rw [indicator_of_mem hr, indicator_of_mem hr]
      have hp : 0 < r := h hr
      rw [smul_eq_mul, mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]
    · simp [hr]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left h]

def massLog (k' : ℝ) : ℝ → ℝ :=
  (Ioc 0 1).indicator fun r => (r + k'⁻¹)⁻¹ / r ^ 2

lemma massLog_integral {k' : ℝ} (hk : 0 < k') :
    ∫ r, massLog k' r ∂radVol 3 = Real.log (1 + k'⁻¹) + Real.log k' := by
  unfold massLog
  rw [integral_to_rad le_rfl, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right (fun r => r⁻¹), zero_add,
    integral_inv_of_pos (by positivity) (by positivity), Real.log_div (by positivity)
      (by positivity), Real.log_inv, sub_neg_eq_add]

variable (K) in
/-- The radial budget covers one on (0,1]. -/
lemma spoke_one : ∀ᶠ z in spoke K, Ev (z.x ≤ 1) → K.g.Dom (1 : ℋ ℝ) z.b := by
  have hp : Ev (0 < Real.log (1 + k⁻¹) ∧ Real.log (1 + k⁻¹) ≤ k⁻¹) := by
    evt []
    have h := inv_pos.mpr K.pos
    exact ⟨Real.log_pos (lt_add_of_pos_right _ h),
      by simpa using Real.log_le_sub_one_of_pos (add_pos one_pos h)⟩
  have h : K.g.OneProbe (radVol 3) (massLog k) 1 := by
    apply Gauge.OneProbe.of_nonneg
    · evt []
      intro r
      exact indicator_nonneg (fun _ hr => div_nonneg
        (inv_nonneg.mpr (add_pos hr.1 (inv_pos.mpr K.pos)).le) (sq_nonneg _)) r
    · evt [hp]
      by_contra hn
      exact (add_pos hp.1 (Real.log_pos K.one_lt)).ne'
        ((massLog_integral K.pos).symm.trans (integral_undef hn))
    · apply reshape (Ev.all (massLog_integral K.pos))
      weigh [hp, K.log_mag]
  apply eventually_map.mpr
  filter_upwards [probe_pos, h] with z hz h ht
  have he : Ev (massLog k z.x = (wheel k z.x)⁻¹ / z.x ^ 2 ∧ z.x ≤ wheel k z.x) := by
    evt [hz, ht]
    rw [wheel, min_eq_right ht]
    exact ⟨indicator_of_mem (show z.x ∈ Ioc 0 1 from ⟨hz, ht⟩) _,
      le_add_of_nonneg_right (inv_pos.mpr K.pos).le⟩
  weigh [h, he, hz]

lemma bulkP (h : Ev (k⁻¹ ≤ r ∧ r ≤ 1)) : Ev (0 < r) :=
  h.mono (by intro _ h; exact (inv_pos.mpr K.pos).trans_le h.1)

lemma bulk_of {x : ℋ Pt} (hr : Ev (k⁻¹ ≤ r ∧ r ≤ 1)) (hx : Ev (rad x = r)) :
    Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2) := by
  evt [hr, hx]
  rw [hx]
  exact ⟨hr.1, hr.2.trans (by norm_num)⟩

/-! ## Local ring estimates -/

section

variable {f : ℋ (Pt → E)} {w : ℋ ScalF}

lemma ae_rad : ∀ᵐ x : Pt, 0 < rad x :=
  (Measure.quasiMeasurePreserving_fst.comp (measurePreserving_polarT
    (by decide : 0 < 3)).quasiMeasurePreserving).ae (ae_radVol 3)

lemma Regular.measurable {f : Pt → E} (hf : Regular f) :
    AEStronglyMeasurable f volume := by
  let s := {x : Pt | 0 < rad x}
  have hc : ContinuousOn f s :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  rw [← Measure.restrict_eq_self_of_ae_mem (s := s) ae_rad]
  exact hc.aestronglyMeasurable (measurableSet_lt measurable_const rad_cont.measurable)

lemma size_rings (hf : Ev (Regular f)) (hw : Ev (Continuous w))
    (h : ∀ᶠ z in spoke K, ∀ᶠ p in hoop z.x, K.g.Dom (f p.x) (w p.x * (z.b * p.b))) :
    Size K f w :=
  Size.of_rings (by evt [hf]; exact hf.measurable)
    (by evt [hw]; exact hw.aestronglyMeasurable) h

/-- Uniform slice estimates on a subannulus of radii ≤ 1
give the corresponding weighted estimate there. -/
lemma cell_annulus {l h : ℋ ℝ} (hh : Ev (h ≤ 1))
    (hf : Ev (Regular f)) (hw : Ev (Continuous w))
    (hb : ∀ {r : ℋ ℝ}, Ev (l ≤ r ∧ r ≤ h) → ∀ᶠ p in hoop r, K.g.Dom (f p.x) (w p.x * p.b)) :
    ∀ᶠ z in cell K, Ev (l ≤ rad z.x ∧ rad z.x ≤ h) →
      K.g.Dom (f z.x) (w z.x * z.b) := by
  let s : ℋ (Set Pt) := rad ⁻¹' Icc l h
  have hd : Size K (s.indicator f) w := by
    apply Size.of_rings
    · evt [hf]
      exact hf.measurable.indicator (measurableSet_Icc.preimage rad_cont.measurable)
    · evt [hw]; exact hw.aestronglyMeasurable
    refine (spoke_one K).mp ((spoke_pos K).mono fun z hz ho => ?_)
    by_cases ht : Ev (z.x ∈ Icc l h)
    · have m := ho (by evt [ht, hh]; exact ht.2.trans hh)
      refine (hb ht).mp ((hoop_rad hz).mono fun p hp b => ?_)
      refine reshape ?_ (b.trans (by weigh [m]))
      evt [hp, ht]
      have hm : rad p.x ∈ Icc l h := hp.symm ▸ ht
      exact indicator_of_mem (show p.x ∈ s from hm) _
    · refine (hoop_rad hz).mono fun p hp => ?_
      apply reshape
      · evt [hp, Ev.not_iff.mpr ht] with hp ht
        have he : p.x ∉ s := show rad p.x ∉ Icc l h from hp.symm ▸ ht
        exact indicator_of_notMem he _
      exact .zero
  refine Eventually.mono hd fun z hz he => ?_
  apply hz.congr
  evt [he]
  exact indicator_of_mem (show z.x ∈ s from he) _

end

/-! ## Cutting off on an annulus -/

lemma cpt_short {f : Pt → E} (hf : Smooth f) {r : ℝ} (hr : RadSupp r f)
    (T : ℝ) (ht : ∀ x, T + rad x < |x 0| → f x = 0) : Cpt f := by
  refine ⟨hf.contDiff, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (max (T+r) r)) ?_⟩
  intro x hx
  have h : rad x ≤ r := not_lt.mp fun he => hx (hr x he)
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [← X.cons_tail x, X.norm_cons]
  apply max_le_max
  · exact le_trans (not_lt.mp fun he => hx (ht x he)) (add_le_add le_rfl h)
  · exact (norm_le_len _).trans h

def band (a b : ℝ) (x : Pt) :=
  iris a x * (1 - iris b x)

lemma band_smooth (a b : ℝ) : Smooth (band a b) :=
  fun _ => (iris_smooth a _).mul ((CAt.const _).sub (iris_smooth b _))

lemma sym_band {a b : ℋ ℝ} (ha : Ev (k⁻¹ ≤ a ∧ a ≤ 1)) (hb : Ev (k⁻¹ ≤ b ∧ b ≤ 1))
    (x : ℋ Pt) : G.Sym ⊤ (band a b) x (con k x) 1 := by
  have hz : G.Sym ⊤ (fun y => 1 - iris b y) x (con k x) 1 :=
    (Gauge.Sym.fixed _).sub (sym_iris hb x)
  exact ((sym_iris ha x).mul hz).mono (by weigh)

def belt (a b : ℝ) (f : Pt → E) (x : Pt) := band a b x • f x

lemma belt_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : Pt → E)
    {x} (hx : ¬ (a ≤ rad x ∧ rad x ≤ 101/100*b)) :
    belt a b f =ᶠ[𝓝 x] 0 := by
  rcases not_and_or.mp hx with h | h
  · filter_upwards [iris_shut ha (not_le.mp h)] with y hy
    simp [belt, band, hy]
  · filter_upwards [iris_open hb (not_le.mp h)] with y hy
    simp [belt, band, hy]

lemma belt_open {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : Pt → E)
    {x} (hx : 101/100*a < rad x) (hx' : rad x < b) :
    belt a b f =ᶠ[𝓝 x] f := by
  filter_upwards [iris_open ha hx, iris_shut hb hx'] with y hy hy'
  rw [belt, band, hy, hy', sub_zero, one_mul, one_smul]

lemma Halo.belt_cpt {f : Pt → E} (hf : Halo f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Cpt (belt a b f) := by
  obtain ⟨T, hT⟩ := hf.short
  have low (x : Pt) (hx : ¬ 0 < rad x) : belt a b f =ᶠ[𝓝 x] 0 :=
    belt_zero ha hb f (fun h => hx (ha.trans_le h.1))
  refine cpt_short (r := 101/100*b) ?_ ?_ T ?_
  · intro x
    by_cases hx : 0 < rad x
    · exact (band_smooth a b x).smul (hf.reg x hx)
    · exact (CAt.const 0).congr (low x hx)
  · intro x hx
    exact (belt_zero ha hb f (fun h => hx.not_ge h.2)).self_of_nhds
  · intro x hx
    by_cases h : 0 < rad x
    · rw [belt, hT x h hx, smul_zero]
    · exact (low x h).self_of_nhds

lemma cpt_data {f : Pt → E} (hf : Cpt f) : PlaneData f := by
  simpa [scaleTail, Function.comp_def] using (Halo.of_cpt hf).scale_data one_pos

lemma extend_data {f : Pt → E} (hf : PlaneData f) :
    ∃ g, Cpt g ∧ EqOn g f (shellT 3) := by
  obtain ⟨T, hT⟩ := hf.supp
  have hh : Halo (fun x => f (X.cons (x 0) (dir x))) := by
    refine ⟨?_, T, fun x hx he => hT _ (cons_mem_shellT.mpr (dir_shell hx))
      ((lt_add_of_pos_right T hx).trans he)⟩
    intro x hx
    est [hf.smooth (X.cons (x 0) _) (cons_mem_shellT.mpr (dir_shell hx))]
  refine ⟨_, hh.belt_cpt (a := 1/2) (b := 2) (by norm_num) (by norm_num), fun z hz => ?_⟩
  have hr : rad z = 1 := len_of_mem_shell hz
  rw [(belt_open (by norm_num) (by norm_num) _ (by rw [hr]; norm_num)
    (by rw [hr]; norm_num)).self_of_nhds, dir, ang_of_mem hz, X.cons_tail]

/-! ## Interfaces for matched profiles -/

/-- Margin of support to the future, on plane traces. -/
def Delay (τ : ScalF) (b : ℝ) (T : ScalF) :=
  ∀ z ∈ shellT 3, τ (X.cons (z 0) 0) < 20 * b → T z = 0

/-- Uncut profiles from solving in then out. -/
structure Raw (B : Plate) (b : ℝ) (F Y : Bool → ScalF) (T : ScalF) : Prop where
  equation (s) (x) : 0 < rad x → B.W.gen s (Y s) x = F s x
  incoming : Track true 1 (Y true) 0
  transfer (s) : Track s (b/4) (Y s) T
  past (s) (x) : b/4 ≤ rad x → B.tau x < 0 → Y s x = 0
  delay : Delay B.tau b T

variable (K)

/-- Angular estimates for plane data. -/
structure TipNorm (d L : ℋ ℝ) (T : ℋ (Pt → E)) : Prop where
  val : K.g.LTwo (areaT 3) T (d ^ 4)
  first (m : Rot) : K.g.LTwo (areaT 3) (turn m T) (d ^ 2)
  second (m n : Rot) : K.g.LTwo (areaT 3) (turn m (turn n T)) L

/-- Interface to the matched parametrix. Profiles Y (we cut them off to an annulus),
exact transport on a subannulus. T transferred data at the tip (before
cutoff), a good approximation to Y at the joining radius. -/
structure Profile (B : ℋ Plate) (d L b : ℋ ℝ) (F Y : ℋ (Bool → ScalF))
    (T : ℋ ScalF) : Prop where
  test (s : Bool) : Ev (Test B.tau (Y s))
  equation (s : Bool) : Ev (∀ x, 3/4*b ≤ rad x → rad x ≤ 2/5 →
    B.W.gen s (Y s) x = F s x)
  size (s : Bool) : Size K (Y s) (fun _ => d ^ 4)
  grad (s : Bool) : Size K (grad4 (Y s)) (fun x => (L + rho k x) / rho k x)
  wave (s : Bool) :
    Size K (principal B.W.G (Y s)) (fun x => (L + rho k x) / rho k x ^ 2)
  tip : Ev (PlaneData T)
  delay : Ev (Delay B.tau b T)
  angle : TipNorm K d L T
  time : K.g.LTwo (areaT 3) (pd 0 T) 1
  join (s : Bool) {r : ℋ ℝ} : Ev (b ≤ r ∧ r ≤ 2*b) → ∀ᶠ z in hoop r,
    K.g.Dom (Y s z.x - T (sonde s z.x)) (d * ε ^ 2 * z.b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
