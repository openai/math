module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Solid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.Angular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEShift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.AngularCritical

/-!
# Angular price of sink blocks

As in Ao2, estimate the area and radius of directions with depth above
`n`. For the label sphere:
* express the tail as a preimage, estimate the log Jacobian there
  with bounded distortion, use change of variables;
* bound the maximum distance to the star using the upper gauge on
  secants to the star;
* inner ball and line estimates by lower gauges (cone method).

Then pull back to the sky by a bi-Lipschitz map.

Also wrap up the contracts for arrival laws and angular inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

noncomputable section

section

open Solid Graph Readings Set Filter Real MeasureTheory
open scoped Topology

namespace Angular
open SmoothBranching.Extensions
open scoped RealArith

/-! ## Area -/

/-- Ancient family of regular angular maps `A` and forward blocks `B`
with north-south statistics and `C²` convergence to the model block `F`. -/
structure Blocks (src sink : V 3) (r : ℝ) (F : V 3 → V 3)
    (A B : ℕ → V 3 → V 3) (depth : V 3 → ℕ∞) (star : Angle) : Prop where
  model : NS.Model sphere src sink r F
  stats : NS.Stats sphere src sink r A depth star
  model_reg : Regular F
  reg (n) : Regular (A n)
  block_reg (n) : Regular (B n)
  step (n) : EqOn (B n ∘ A (n + 1)) (A n) sphere
  tends : TendsCOn 2 atTop B F sphere

namespace Blocks

variable {src sink : V 3} {r : ℝ} {F : V 3 → V 3}
  {A B : ℕ → V 3 → V 3} {depth : V 3 → ℕ∞} {star : Angle}
  (h : Blocks src sink r F A B depth star)

include h

lemma lift_tends {x} (hx : x ∈ sphere) :
    TendsCAt 2 atTop (fun i ↦ extrude (B i)) (extrude F) x :=
  (contDiffAt_rad (nonzero hx)).tendsCAt.smul
    ((contDiffAt_dir (nonzero hx)).tendsCAt.andThen (h.tends _ (rad_dir (nonzero hx))))

def disk (src : V 3) (r : ℝ) : Set Angle := {θ | r ≤ dist θ.val src}

omit h in
lemma disk_closed : IsClosed (disk src r) :=
  isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)

lemma tail_preimage : ∀ᶠ n : ℕ in atTop,
    deep (depth ∘ Subtype.val) n = lift (h.reg n).bij.mapsTo ⁻¹' disk src r :=
  h.stats.threshold.mono fun _ hn ↦ Set.ext fun θ ↦ hn _ θ.unit

lemma tail_closed : ∀ᶠ n : ℕ in atTop, IsClosed (deep (depth ∘ Subtype.val) n) :=
  h.tail_preimage.mono fun n he ↦ he.symm ▸ disk_closed.preimage (h.reg n).lift_cts

open scoped Matrix.Norms.Elementwise in
omit h in
lemma cd_det : ContDiff ℝ 1 (fun L : V 3 →L[ℝ] V 3 => L.det) := by
  let f : (V 3 →L[ℝ] V 3) →ₗ[ℝ] (V 3 →ₗ[ℝ] V 3) :=
    ⟨⟨fun L => L.toLinearMap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hc := (LinearMap.toMatrix'.toLinearMap.comp f).toContinuousLinearMap.contDiff
    (n := 1)
  convert hc.matrix_det using 1
  ext L
  exact (LinearMap.det_toMatrix' L.toLinearMap).symm

lemma jac_tends : TendsCOn 1 atTop (fun n => logJac (B n)) (logJac F) sphere := by
  intro x hx
  unfold logJac
  simp only [log_abs]
  exact ((h.lift_tends hx).fderiv_right (by decide)).post
    (cd_det.contDiffAt.log (h.model_reg.det_ne hx))

lemma chain (n : ℕ) {x} (hx : x ∈ sphere) :
    logJac (A (n+1)) x =
      logJac (A n) x - logJac (B n) (A (n+1) x) := by
  rw [(h.reg _).logJac_chain (h.block_reg _) (h.step n) hx, add_sub_cancel_left]

def bill (_h : Blocks src sink r F A B depth star) (n : ℕ) : ℝ :=
  logJac (A n) star.val

lemma increments :
    Tendsto (fun n => h.bill (n+1) - h.bill n) atTop (𝓝 (-logJac F sink)) := by
  refine ((h.jac_tends _ h.model.sink_mem).tendsto.comp (tendsto_id.prodMk
    (h.stats.tendsto_star.comp (tendsto_add_atTop_nat 1)))).neg.congr (fun n => ?_)
  unfold bill
  rw [h.chain n star.unit, sub_sub_cancel_left]
  rfl

lemma jac_lip : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ x ∈ sphere, ∀ y ∈ sphere,
    dist (logJac (B n) x) (logJac (B n) y) ≤ L * dist x y := by
  have hc : IsCompact sphere := isCompact_rad_eq _
  obtain ⟨K, lip⟩ := lip_of_cd hc _ fun x hx => (h.jac_tends x hx).contDiffAt
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [h.jac_tends.eventually_dist_le hc le_rfl zero_lt_one] with n hn x hx y hy
  rw [add_mul]
  exact (hn x hx y hy).trans (add_le_add_left (lip.dist_le_mul x hx y hy) _)

def chordVec (_h : Blocks src sink r F A B depth star) (n) (θ η : Angle) :=
  A n θ.val - A n η.val

lemma chord_uniform (n θ η) : ‖h.chordVec n θ η‖ ≤ 2 := by
  refine (norm_le_rad _).trans ((rad_sub_le ..).trans ?_)
  rw [show rad (A n θ.val) = 1 from (h.reg n).bij.mapsTo θ.unit,
    show rad (A n η.val) = 1 from (h.reg n).bij.mapsTo η.unit]
  norm_num

lemma contraction :
    ∀ᶠ n in atTop, ∀ θ ∈ deep (depth ∘ Subtype.val) (n+1),
      ‖h.chordVec n θ star‖ ≤ ‖h.chordVec (n+1) θ star‖ / 2 := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h.stats.threshold,
    h.tends.eventually_dist_le (isCompact_rad_eq _) (by decide) (show 0 < (1:ℝ)/4 by norm_num)]
    with n hn est θ hx
  have hs : depth star.val = ⊤ := (h.stats.depth_eq_top star.unit).mpr rfl
  have step (x : Angle) : B n (A (n+1) x.val) = A n x.val := h.step n x.unit
  specialize est _ ((h.reg (n+1)).bij.mapsTo θ.unit) _ ((h.reg (n+1)).bij.mapsTo star.unit)
  have lim := h.model.sink_contract ((h.reg (n+1)).bij.mapsTo θ.unit)
    ((h.reg (n+1)).bij.mapsTo star.unit) ((hn _ θ.unit).mp hx)
    ((hn _ star.unit).mp (by simp [hs]))
  rw [step, step] at est
  rw [chordVec, chordVec, ← dist_eq_norm_sub, ← dist_eq_norm_sub]
  rarith [est, lim]

lemma distortion : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ deep (depth ∘ Subtype.val) n,
    |logJac (A n) θ.val - h.bill n| ≤ C := by
  obtain ⟨L, hp, lip⟩ := h.jac_lip
  obtain ⟨m, hm⟩ := eventually_atTop.mp (lip.and h.contraction)
  have c : ContinuousOn (fun x => |logJac (A m) x - h.bill m|) sphere :=
    fun x hx => (((h.reg m).logJac_cont hx).sub continuousAt_const).abs.continuousWithinAt
  obtain ⟨C, base⟩ := (isCompact_rad_eq _).bddAbove_image c
  have nn : 0 ≤ 2*L := by positivity
  refine ⟨C + 2*L*2, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn θ hx
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (h.chord_uniform n θ star) nn) _)
  induction n, hn using Nat.le_induction with
  | base =>
    exact (base ⟨_, θ.unit, rfl⟩).trans (le_add_of_nonneg_right (by positivity))
  | succ n hn ih =>
    have old := ih ((ENat.natCast_le_natCast.mpr (Nat.le_succ n)).trans_lt hx)
    have err := (hm n hn).1 _ ((h.reg (n+1)).bij.mapsTo θ.unit) _
      ((h.reg (n+1)).bij.mapsTo star.unit)
    rw [Real.dist_eq, dist_eq_norm_sub] at err
    rw [bill, h.chain n θ.unit, h.chain n star.unit, sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add old err).trans ?_)
    change _ + L * ‖h.chordVec (n+1) θ star‖ ≤ _
    rarith [mul_le_mul_of_nonneg_left ((hm n hn).2 θ hx) nn]

lemma crease (w : Dials) (hβ : -logJac F sink = w.beta * w.T) :
    Crease w (depth ∘ Subtype.val) h.bill := by
  refine ⟨hβ ▸ h.increments, ?_⟩
  let η : Angle := ⟨sink, rad_eq_one.mp h.model.sink_mem⟩
  have hp := area_pos (θ := η) (disk_closed (src := src))
    ((continuous_subtype_val.dist continuous_const).continuousAt (le_mem_nhds h.model.apart))
  obtain ⟨C, good⟩ := h.distortion
  refine ⟨area.real (disk src r) / exp C, exp C, div_pos hp (exp_pos _), ?_⟩
  filter_upwards [good, h.tail_preimage, h.tail_closed] with n hn he hc
  have bound := (h.reg n).area_bounds hc (a := h.bill n - C) (b := h.bill n + C)
    (fun θ hx => by
      obtain ⟨l, u⟩ := abs_le.mp (hn θ hx)
      constructor
      · rarith [l]
      · rarith [u])
  constructor
  · rw [he, image_preimage_eq _ (h.reg n).lift_surj, exp_add] at bound
    rw [he, div_le_iff₀ (exp_pos _), mul_right_comm]
    exact bound.2
  · have lo := bound.1.trans measureReal_le_one
    rwa [exp_sub, div_mul_eq_mul_div, div_le_iff₀ (exp_pos _), one_mul] at lo

lemma area_shrink {a} (ha : logJac F sink < a) :
    ∀ᶠ n : ℕ in atTop, ∀ S, IsClosed S → S ⊆ deep (depth ∘ Subtype.val) n →
      area.real S ≤ exp (n * a) * area.real (lift (h.reg n).bij.mapsTo '' S) := by
  obtain ⟨C, good⟩ := h.distortion
  have t : Tendsto (fun n => (h.bill n - C) / n) atTop (𝓝 (-logJac F sink)) :=
    delta_rate (by simpa only [sub_sub_sub_cancel_right] using h.increments)
  filter_upwards [good, t.eventually (le_mem_nhds (neg_lt_neg ha)), eventually_gt_atTop 0]
    with n hn l pos S hc sub
  have lo := (le_div_iff₀ (show 0 < (n:ℝ) by positivity)).mp l
  have bound := (h.reg n).area_bounds hc (a := -(n * a)) (b := h.bill n + C)
    (fun θ hx => by
      obtain ⟨l, u⟩ := abs_le.mp (hn θ (sub hx))
      constructor
      · rarith [l, lo]
      · rarith [u])
  rw [exp_neg] at bound
  exact (inv_mul_le_iff₀ (exp_pos _)).mp bound.1

/-! ## Secants

Normalized secants near the fixed point approach the tangent plane;
their images under a deep block, with the same normalization, are to
first order given by the linear map. Any strict gauge estimate on tangent
vectors thus applies also to these secants.
-/

omit h in
lemma gauge_slack (g : Gauge) (u : ℝ)
    (hu : ∀ v ∈ plane sink, ‖v‖ = 1 → g.val (Solid.jac F sink v) < u * g.val v) :
    ∃ ε > 0, ∀ v w,
      ‖fderiv ℝ rad sink v‖ ≤ ε * ‖v‖ →
      ‖w - Solid.jac F sink v‖ ≤ ε * ‖v‖ →
      g.val w ≤ u * g.val v := by
  let p := fderiv ℝ rad sink
  let J := Solid.jac F sink
  have ev : ∀ᶠ e : ℝ × V 3 in 𝓝 0, ∀ z ∈ Metric.sphere (0 : V 3) 1,
      p z = e.1 → g.val (e.2 + J z) ≤ u * g.val z := by
    apply (isCompact_sphere ..).eventually_all
    intro z hz
    let l := 𝓝 (0 : ℝ × V 3) ×ˢ 𝓝 z
    have j : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
    have i : Tendsto Prod.fst l (𝓝 0) := tendsto_fst
    by_cases hx : p z = 0
    · have lt : g.val (0 + J z) < u * g.val z := by
        rw [zero_add]
        exact hu z hx (mem_sphere_zero_iff_norm.mp hz)
      have t := g.ct.continuousAt.tendsto.comp (i.snd_nhds.add
        (J.continuous.continuousAt.tendsto.comp j))
      exact (t.eventually_lt ((g.ct.continuousAt.tendsto.comp j).const_mul u) lt).mono
        fun _ h _ => h.le
    · have t := (p.continuous.continuousAt.tendsto.comp j).sub i.fst_nhds
      filter_upwards [t.eventually_ne (sub_ne_zero.mpr hx)] with _ ne eq
      exact (ne (sub_eq_zero.mpr eq)).elim
  obtain ⟨ε, he, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ev
  refine ⟨ε, he, fun v w hv hw => ?_⟩
  by_cases h0 : v = 0
  · subst v
    rw [map_zero, sub_zero, norm_zero, mul_zero, norm_le_zero_iff] at hw
    rw [hw, g.zero, mul_zero]
  have hp := norm_pos_iff.mpr h0
  let a := ‖v‖⁻¹
  have ha := inv_pos.mpr hp
  have mem : a • (p v, w - J v) ∈ Metric.closedBall 0 ε := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_of_nonneg ha.le,
      inv_mul_le_iff₀ hp, mul_comm _ ε, Prod.norm_def]
    exact max_le hv hw
  have normed : a • v ∈ Metric.sphere (0 : V 3) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_of_nonneg ha.le, inv_mul_cancel₀ hp.ne']
  have got := ball mem _ normed (map_smul p a v)
  rw [Prod.smul_mk, map_smul, ← smul_add, sub_add_cancel,
    g.scale ha.le, g.scale ha.le, mul_left_comm u] at got
  exact le_of_mul_le_mul_left got ha

lemma secant (g : Gauge) (u : ℝ)
    (hu : ∀ v ∈ plane sink, ‖v‖ = 1 → g.val (Solid.jac F sink v) < u * g.val v) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ sphere, dist x sink ≤ δ →
      ∀ y ∈ sphere, dist y sink ≤ δ →
      g.val (B n x - B n y) ≤ u * g.val (x - y) := by
  obtain ⟨ε, he, bound⟩ := gauge_slack g u hu
  have c : TendsCAt 1 (atTop : Filter ℕ) (fun _ => rad) rad sink :=
    (contDiffAt_rad (nonzero h.model.sink_mem)).tendsCAt
  obtain ⟨a, ha, approx⟩ := c.approximatesLinear he
  obtain ⟨b, hb, approx'⟩ := ((h.lift_tends h.model.sink_mem).of_le (by decide)).approximatesLinear he
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [approx, approx'] with n h1 h2 x hx dx y hy dy
  rw [le_min_iff] at dx dy
  apply bound
  · specialize h1 y dy.1 x dx.1
    rw [show rad x = rad y from hx.trans hy.symm, sub_self, zero_sub, norm_neg] at h1
    exact h1
  · specialize h2 y dy.2 x dx.2
    rw [extrude_unit _ hx, extrude_unit _ hy] at h2
    exact h2

/-! ## A small trapping disk -/

omit h in
lemma far {z : V 3} {δ} (hd : δ ≤ dist sink src - r) (hz : rad (z - sink) ≤ δ) :
    r ≤ dist z src :=
  by rarith [hd, (chord z sink).trans hz, dist_comm z sink, dist_triangle sink z src]

lemma radial_bound {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x ∈ sphere, ((n+1 : ℕ) : ℕ∞) < depth x →
      rad (A n x - sink) ≤ δ / 4 + rad (A (n+1) x - sink) / 2 := by
  have unif := Metric.tendstoUniformlyOn_iff.mp (h.tends.tendstoUniformlyOn (isCompact_rad_eq _))
  filter_upwards [unif (δ / 8) (by positivity),
    (tendsto_add_atTop_nat 1).eventually h.stats.threshold] with n hb hn x hx d
  let y := A (n+1) x
  have hy : y ∈ sphere := (h.reg _).bij.mapsTo hx
  have stretch := h.model.sink_contract hy h.model.sink_mem
    ((hn x hx).mp d) h.model.apart.le
  rw [h.model.sink_fixed] at stretch
  have close := hb y hy
  rw [dist_comm, show B n y = A n x from h.step n hx] at close
  change _ ≤ δ / 4 + rad (y - sink) / 2
  rarith [chord_upper (A n x) sink, dist_triangle (A n x) (F y) sink, close, stretch, chord y sink]

lemma disk_entry {δ} (hp : 0 < δ) (hd : δ ≤ dist sink src - r) :
    ∃ K : ℕ, ∀ᶠ n in atTop, ∀ x ∈ sphere,
      (((n+K : ℕ) : ℕ∞) < depth x → rad (A n x - sink) < δ) ∧
      (rad (A n x - sink) ≤ δ → (n : ℕ∞) < depth x) ∧
      (rad (A (n+1) x - sink) ≤ δ → rad (A n x - sink) < δ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.radial_bound hp)
  obtain ⟨K, hk⟩ := exists_nat_gt (2 / (δ / 2))
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop N, h.stats.threshold,
    (tendsto_add_atTop_nat 1).eventually h.stats.threshold] with n hn here next x hx
  refine ⟨fun deep => ?_, fun near => (here x hx).mpr (far hd near), fun near => ?_⟩
  · by_contra! high
    have run i (hi : i ≤ K) : δ + i * (δ / 2) ≤ rad (A (n+i) x - sink) := by
      induction i with
      | zero => simpa using high
      | succ i ih =>
        have l := ih ((Nat.le_succ _).trans hi)
        have u := hN (n+i) (hn.trans (Nat.le_add_right ..)) x hx
          ((ENat.natCast_le_natCast.mpr (Nat.add_le_add_left hi n)).trans_lt deep)
        rw [Nat.cast_succ]
        change _ ≤ rad (A (n+i+1) x - sink)
        rarith [l, u, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp.le]
    have cap := rad_sub_le (A (n+K) x) sink
    rw [show rad (A (n+K) x) = 1 from (h.reg _).bij.mapsTo hx,
      show rad sink = 1 from h.model.sink_mem] at cap
    rarith [run K le_rfl, cap, (div_lt_iff₀ (half_pos hp)).mp hk, hp]
  · have w := hN n hn x hx ((next x hx).mpr (far hd near))
    rarith [w, near, hp]

/-! ## Transporting gauge bounds -/

/-- Bi-Lipschitz cost for the last, fixed part. -/
lemma bridge (n) : ∃ K : ℝ, 0 < K ∧ ∀ θ η,
    ‖h.chordVec n θ η‖ ≤ K * dist θ η ∧ dist θ η ≤ K * ‖h.chordVec n θ η‖ := by
  obtain ⟨G, cd, inv⟩ := (h.reg n).inverse
  have c : IsCompact sphere := isCompact_rad_eq _
  obtain ⟨L, lo⟩ := lip_of_cd c G cd
  obtain ⟨H, hi⟩ := lip_of_cd c _ (h.reg n).cd
  obtain ⟨K, hk⟩ := exists_gt (max (L : ℝ) H)
  rw [max_lt_iff] at hk
  refine ⟨K, L.coe_nonneg.trans_lt hk.1, fun θ η => ?_⟩
  rw [chordVec, ← dist_eq_norm_sub, Subtype.dist_eq]
  constructor
  · exact (hi.dist_le_mul _ θ.unit _ η.unit).trans
      (mul_le_mul_of_nonneg_right hk.2.le dist_nonneg)
  · have i := lo.dist_le_mul _ ((h.reg n).bij.mapsTo θ.unit) _ ((h.reg n).bij.mapsTo η.unit)
    rw [inv θ.unit, inv η.unit] at i
    exact i.trans (mul_le_mul_of_nonneg_right hk.1.le dist_nonneg)

lemma transport (g : Gauge) (b : ℝ)
    (hi : ∀ v ∈ plane sink, ‖v‖ = 1 → g.val (Solid.jac F sink v) < exp b * g.val v) :
    ∃ δ ∈ Ioc 0 (dist sink src - r), ∃ m : ℕ,
    ∀ n ≥ m, ∀ θ η : Angle, rad (A n θ.val - sink) ≤ δ → rad (A n η.val - sink) ≤ δ →
      exp (m * b) * g.val (h.chordVec m θ η) ≤ exp (n * b) * g.val (h.chordVec n θ η) := by
  obtain ⟨R, hr, step⟩ := h.secant g _ hi
  let δ := min R (dist sink src - r)
  have pd := lt_min hr (sub_pos.mpr h.model.apart)
  have hd : δ ≤ _ := min_le_right _ _
  obtain ⟨_, entry⟩ := h.disk_entry pd hd
  obtain ⟨m, hm⟩ := eventually_atTop.mp (step.and entry)
  refine ⟨δ, ⟨pd, hd⟩, m, fun n hn θ η => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact fun _ _ => le_rfl
  | succ n hn ih =>
    intro near near'
    obtain ⟨one, trap⟩ := hm n hn
    refine (ih ((trap _ θ.unit).2.2 near).le ((trap _ η.unit).2.2 near').le).trans ?_
    have step' := one _ ((h.reg _).bij.mapsTo θ.unit)
      (((chord ..).trans near).trans (min_le_left ..))
      _ ((h.reg _).bij.mapsTo η.unit) (((chord ..).trans near').trans (min_le_left ..))
    have advance (x : Angle) : B n (A (n+1) x.val) = A n x.val := h.step n x.unit
    rw [advance, advance] at step'
    rw [Nat.cast_succ, add_mul, one_mul, exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left step' (exp_pos _).le

omit h in
lemma absorb_right {a b : ℝ} (h : a < b) (c : ℝ) {d} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, exp (n * a) * c ≤ exp (n * b) * d := by
  filter_upwards [absorb h (c/d)] with n hn
  rw [mul_comm _ c, ← div_le_iff₀ hd, mul_div_right_comm]
  exact hn

omit h in
lemma ev_shift {p : ℕ → Prop} (k : ℕ) (h : ∀ᶠ n in atTop, p (n + k)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (m+k)] with n hn
  rw [← Nat.sub_add_cancel ((Nat.le_add_left k m).trans hn)]
  exact hm _ (by omega)

lemma radius (p : Pair F sink) (order : ‖p.b‖ ≤ ‖p.a‖)
    {b} (hb : log ‖p.a‖ < b) :
    ∀ᶠ n : ℕ in atTop, ∀ θ ∈ deep (depth ∘ Subtype.val) n, dist θ star ≤ exp (n * b) := by
  obtain ⟨a, ha, hab⟩ := exists_between hb
  obtain ⟨g, ⟨c, hc, good⟩, upper⟩ := p.upper order ((log_lt_iff_lt_exp p.pos).mp ha)
  obtain ⟨δ, hd, m, trans⟩ := h.transport g a upper
  obtain ⟨k, entry⟩ := h.disk_entry hd.1 hd.2
  obtain ⟨K, hk, cost⟩ := h.bridge m
  obtain ⟨C, cp, bound⟩ := g.bound
  let e := exp (m*a)
  have pos : 0 < exp (k*b) * (e*c) := by unfold e; positivity
  apply ev_shift k
  filter_upwards [eventually_ge_atTop m, entry, absorb_right hab (K*(C*2)) pos]
    with n hn here gap θ depth
  have s := (h.stats.depth_eq_top star.unit).mpr rfl
  have h1 := trans n hn θ star ((here _ θ.unit).1 depth).le
    ((here _ star.unit).1 (by simp [s])).le
  have h2 : (e*c)*‖h.chordVec m θ star‖ ≤ exp (n*a) * (C*2) := by
    rw [mul_assoc]
    exact ((mul_le_mul_of_nonneg_left (good _) (exp_pos _).le).trans h1).trans
      (mul_le_mul_of_nonneg_left ((bound _).trans
        (mul_le_mul_of_nonneg_left (h.chord_uniform n θ star) cp.le)) (exp_pos _).le)
  refine (cost θ star).2.trans (le_of_mul_le_mul_left ?_ (mul_pos (exp_pos (m*a)) hc))
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h2 hk.le).trans ?_
  rw [Nat.cast_add, add_mul, exp_add, mul_comm (_ * c), mul_assoc _ _ (_ * c), mul_left_comm K]
  exact gap

lemma lower (g : Gauge) (b : ℝ)
    (lo : ∀ v ∈ plane sink, ‖v‖ = 1 → exp b * g.val v < g.val (Solid.jac F sink v)) :
    ∃ δ ∈ Ioc 0 (dist sink src - r), ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ θ η : Angle,
      rad (A n θ.val - sink) ≤ δ → rad (A n η.val - sink) ≤ δ →
      exp (n * b) * g.val (h.chordVec n θ η) ≤ L * dist θ η := by
  let ng : Gauge := ⟨fun v => -g.val v, g.ct.neg, fun hr v => by rw [g.scale hr, mul_neg]⟩
  obtain ⟨δ, hd, m, trans⟩ := h.transport ng b (fun v hv e => by
    change -g.val _ < _ * -g.val v
    rw [mul_neg]
    exact neg_lt_neg (lo v hv e))
  obtain ⟨K, kp, cost⟩ := h.bridge m
  obtain ⟨C, cp, bound⟩ := g.bound
  refine ⟨δ, hd, exp (m*b) * (C*K), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn θ η hx hy
  have w := trans n hn θ η hx hy
  change _ * -g.val _ ≤ _ * -g.val _ at w
  rw [mul_neg, mul_neg, neg_le_neg_iff] at w
  rw [mul_assoc, mul_assoc C]
  exact w.trans (mul_le_mul_of_nonneg_left ((bound _).trans
    (mul_le_mul_of_nonneg_left (cost θ η).1 cp.le)) (exp_pos _).le)

lemma inner (p : Pair F sink) (order : ‖p.b‖ ≤ ‖p.a‖)
    {a} (ha : a < log ‖p.b‖) (neg : a < 0) :
    ∀ᶠ n : ℕ in atTop, Metric.closedBall star (exp (n * a)) ⊆ deep (depth ∘ Subtype.val) n := by
  obtain ⟨b, ab, hi⟩ := exists_between ha
  have bp : 0 < ‖p.b‖ := p.swap.pos
  obtain ⟨g, ⟨c, cp, eqv⟩, fast⟩ := p.lower_fast order ((lt_log_iff_exp_lt bp).mp hi)
  obtain ⟨δ, hd, L, lp, lo⟩ := h.lower g b fast
  obtain ⟨_, entry⟩ := h.disk_entry hd.1 hd.2
  have hp := hd.1
  have small := h.stats.tendsto_star.eventually (Metric.closedBall_mem_nhds sink (show 0 < δ/8 by positivity))
  filter_upwards [entry, lo, small, absorb neg 3,
    absorb_right ab (3*L) (show 0 < c * (δ/4) by positivity)]
    with n here lower st size gap θ hx
  apply (here _ θ.unit).2.1
  by_contra! big
  have u : rad (A n star.val - sink) ≤ δ :=
    (chord_upper ..).trans (by rarith [Metric.mem_closedBall.mp st, hp])
  rw [mul_zero, exp_zero] at size
  have near : dist θ star < 1/2 := (Metric.mem_closedBall.mp hx).trans_lt (by rarith [size])
  have cont : Continuous (fun x : Angle => rad (A n x.val - sink)) :=
    continuous_rad.comp ((continuous_subtype_val.comp (h.reg n).lift_cts).sub continuous_const)
  obtain ⟨η, close, eq⟩ := cross near cont u big.le
  have apart : δ/4 < ‖h.chordVec n η star‖ := by
    rw [chordVec, ← dist_eq_norm_sub]
    rarith [eq, chord_upper (A n η.val) sink, Metric.mem_closedBall.mp st,
      dist_triangle (A n η.val) (A n star.val) sink, hp]
  have high := (mul_lt_mul_of_pos_left apart cp).trans_le (eqv _)
  have large := (mul_lt_mul_of_pos_left high (exp_pos _)).trans_le (lower η star eq.le u)
  apply (gap.trans_lt large).not_ge
  rw [mul_comm 3, mul_left_comm, mul_comm _ 3]
  exact mul_le_mul_of_nonneg_left (close.trans (mul_le_mul_of_nonneg_left hx (by norm_num))) lp.le

/-- Cap intersections: advance along a line in a slow tangent direction
at the earlier seam. Chord width is controlled there by a strict lower
gauge bound. -/
lemma slice (p : Pair F sink) (order : ‖p.b‖ ≤ ‖p.a‖)
    {z} (hz : logJac F sink - log ‖p.a‖ < z) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
      area.real (deep (depth ∘ Subtype.val) n ∩ Metric.closedBall star ρ) ≤ exp (n * z) * ρ := by
  obtain ⟨a, al, hi⟩ := exists_between (sub_lt_iff_lt_add.mp hz)
  obtain ⟨g, see, m, hm, low⟩ := p.lower order
    ((lt_log_iff_exp_lt p.pos).mp (show a-z < log ‖p.a‖ by rarith [hi]))
  let b := log m
  have mp := (exp_pos _).trans hm
  have lt : a-b < z := by rarith [(lt_log_iff_exp_lt mp).mpr hm]
  obtain ⟨δ, hd, L, lp, lo⟩ := h.lower g b (by rw [exp_log mp]; exact low)
  obtain ⟨ε, he, K, kp, bound⟩ := Gauge.slice h.model.sink_mem see
  obtain ⟨k, near⟩ := h.disk_entry (lt_min hd.1 he) ((min_le_left ..).trans hd.2)
  apply ev_shift k
  filter_upwards [lo, near, h.area_shrink al,
    (tendsto_add_atTop_nat k).eventually h.tail_closed,
    absorb_right lt (K * (L * 2)) (exp_pos (k*z))] with n price here shrink hc gap ρ hp
  let S := deep (depth ∘ Subtype.val) (n+k) ∩ Metric.closedBall star ρ
  have c : IsClosed S := hc.inter Metric.isClosed_closedBall
  refine (shrink _ c (fun θ hx =>
    (ENat.natCast_le_natCast.mpr (Nat.le_add_right ..)).trans_lt hx.1)).trans ?_
  have disk θ (hx : θ ∈ S) := le_min_iff.mp ((here _ θ.unit).1 hx.1).le
  let := Angle.compactSpace
  have area := bound _ (c.isCompact.image (h.reg n).lift_cts).isClosed (by
    rintro _ ⟨θ, hx, rfl⟩
    exact (chord ..).trans (disk θ hx).2)
    (L * (2*ρ) / exp (n * b)) (by positivity) (by
      rintro _ ⟨θ, hx, rfl⟩ _ ⟨η, hy, rfl⟩
      rw [le_div_iff₀ (exp_pos _), mul_comm]
      exact (price θ η (disk θ hx).1 (disk η hy).1).trans
        (mul_le_mul_of_nonneg_left ((dist_triangle_right θ η star).trans (by
          rarith [Metric.mem_closedBall.mp hx.2, Metric.mem_closedBall.mp hy.2])) lp.le))
  refine (mul_le_mul_of_nonneg_left area (exp_pos _).le).trans ?_
  rw [Nat.cast_add, add_mul, exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right gap hp.le)
  rw [mul_sub, exp_sub]
  exact le_of_eq (by ring)

theorem law (w : Dials) (hT : 0 < w.T)
    (betaEq : w.beta = beta w.T F sink)
    (slowEq : w.slow = slow w.T F sink)
    (pos : 0 < w.fast) :
    DepthLaw w star (depth ∘ Subtype.val) ∧ Crease w (depth ∘ Subtype.val) h.bill := by
  obtain ⟨p, order⟩ := pair_exists h.model_reg h.model.sink_mem h.model.sink_fixed
  have lb : -(w.beta * w.T) = logJac F sink := by
    rw [betaEq, h.model_reg.beta_log h.model.sink_mem h.model.sink_fixed hT]
  have ls : -(w.slow * w.T) = log ‖p.a‖ := by rw [slowEq, p.slow_log order hT]
  have lf : -(w.fast * w.T) = log ‖p.b‖ := by
    rw [Dials.fast, betaEq, slowEq, p.fast order, div_mul_cancel₀ _ hT.ne', neg_neg]
  have c := h.crease w (by rw [← lb, neg_neg])
  refine ⟨?_, c⟩
  exact ⟨fun θ => (h.stats.depth_eq_top θ.unit).trans Subtype.coe_inj,
    h.tail_closed, ⟨_, c⟩,
    fun _ ha => h.radius p order (ls.symm.trans_lt ha),
    fun _ ha => h.inner p order (ha.trans_eq lf) (ha.trans (neg_neg_of_pos (mul_pos pos hT))),
    fun _ ha => h.slice p order (by rw [← lb, ← ls]; unfold Dials.fast at ha; rarith [ha])⟩

end Blocks

/-! ## Sphere fields -/

open SphereField Graph.HJ

lemma regular_flow {v : ℝ × V 3 → V 3} {I} (h : Good v 1 I)
    {s t} (hs : s ∈ I) (ht : t ∈ I) : Regular (fun x ↦ (odeC v).flow s x t) := by
  have cd {s t} (hs : s ∈ I) (ht : t ∈ I) (x : V 3) (hx : x ∈ sphere) :
      ContDiffAt ℝ 1 (fun y ↦ (odeC v).flow s y t) x := by
    have c : ContDiffAt ℝ 1 (fun y ↦ (s, y, t)) x :=
      contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
    exact (h.cd_flow hs ht hx).comp x c
  exact ⟨h.bijOn_flow hs ht, cd hs ht, _, cd ht hs, fun _ ↦ h.flow_back hs ht⟩

variable {χ T : ℝ} {B : ℝ × V 3 → V 3} {src sink : V 3} {r : ℝ}

lemma Model.reg (m : Model χ T B src sink r) : Regular (fun x ↦ φ B (T, x)) :=
  regular_flow m.field trivial trivial

/-- At sink, extruded map derivative preserves the tangent plane;
the angle rates are the two log contraction rates there. -/
public lemma Model.roots (m : Model χ T B src sink r) :
    let F := fun x => φ B (T, x)
    (∀ v, (tangent F sink v).val = fderiv ℝ (extrude F) sink v.val) ∧
    ∃ a b : ℂ, (∀ z : ℂ, Polynomial.aeval z (tangent F sink).charpoly = (z - a)*(z - b)) ∧
      ‖a‖ = exp (-(slow T F sink * T)) ∧
      ‖b‖ = exp (-((beta T F sink - slow T F sink) * T)) := by
  obtain ⟨p, order⟩ := pair_exists m.reg m.model.sink_mem m.model.sink_fixed
  refine ⟨p.agrees, p.a, p.b, p.factor, ?_, ?_⟩
  · rw [p.slow_log order m.T_pos, exp_log p.pos]
  · rw [p.fast order, div_mul_cancel₀ _ m.T_pos.ne', neg_neg]
    exact (exp_log p.swap.pos).symm

public lemma Model.prices (m : Model χ T B src sink r) :
    let F := fun x => φ B (T, x)
    0 < slow T F sink ∧
    slow T F sink ≤ beta T F sink - slow T F sink ∧
    beta T F sink - slow T F sink < χ / 2 :=
  m.reg.rates m.model m.T_pos m.bunch

variable {o : ℝ} {v : ℝ × V 3 → V 3} {depth : V 3 → ℕ∞} {star : Angle}

lemma Input.block_tends {z} (h : Input χ T B src sink r o v depth z) {x} (hx : rad x = 1) :
    TendsCAt 2 atTop
      (fun n x ↦ (odeC v).flow (seam T (n + 1)) x (seam T n))
      (fun x => φ B (T, x)) x := by
  let W (n : ℕ) (q : ℝ × V 3) := v (seam T n + q.1, q.2)
  have along (u) : TendsCAt 2 atTop W B (u, (odeC B).flow 0 x u) :=
    h.tends u (h.model.field.rad_flow trivial trivial hx)
  have conv : TendsCAt 2 atTop (fun n => (odeC (W n)).flowMap) (odeC B).flowMap (0,x,T) :=
    ((odeC_good B).tendsCAt_flowMap (w := W) (s := 0)
      (D' := fun n => {p | ContDiffAt ℝ 1 (W n) p}) (h.model.field.lives trivial trivial hx)
      (.of_forall fun _ => odeC_good _) (by decide) (by decide)
      (fun u _ => (along u).eventually_contDiffAt (k := 1) (by decide) (by decide)) (fun u _ => along u)).1
  have c : ContDiffAt ℝ 2 (fun x => ((0:ℝ), x, T)) x :=
    contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
  have test := c.tendsCAt.andThen (conv.reindex (tendsto_add_atTop_nat 1))
  simp only [W, Evolution.flowMap, odeC_flow_shift, add_zero, seam_succ] at test
  exact test

lemma Input.blocks (h : Input χ T B src sink r o v depth star.val) :
    Blocks src sink r (fun x ↦ φ B (T, x))
      (fun n x ↦ φ v (seam T n, x))
      (fun n x ↦ (odeC v).flow (seam T (n + 1)) x (seam T n)) depth star := by
  have hT := h.model.T_pos
  have h0 := h.field.zero_mem
  have mem n : seam T n ∈ Iio o := lt_of_le_of_lt (seam_nonpos hT.le _) h0
  exact {
    model := h.model.model
    stats := h.stats
    model_reg := h.model.reg
    reg n := regular_flow h.field h0 (mem n)
    block_reg n := regular_flow h.field (mem _) (mem n)
    step n _ hx := h.field.flow_φ (mem _) (mem n) hx
    tends _ := h.block_tends
  }

/-- Small Euclidean disk at sink (closed radius δ). Forward trapping at
all sufficiently deep seams; depth at or beyond those seams equivalent
to disk membership up to a bounded number of strides. -/
public lemma Input.disk_entry {z : V 3} (h : Input χ T B src sink r o v depth z)
    {δ : ℝ} (hp : 0 < δ) (hd : δ ≤ dist sink src - r) :
    let radius := fun (n : ℕ) x => rad (φ v (-(n*T), x) - sink)
    ∃ K : ℕ, ∀ᶠ n in atTop, ∀ x, rad x = 1 →
      (((n+K : ℕ) : ℕ∞) < depth x → radius n x < δ) ∧
      (radius n x ≤ δ → (n : ℕ∞) < depth x) ∧
      (radius (n+1) x ≤ δ → radius n x < δ) :=
  (h.blocks (star := ⟨z, rad_eq_one.mp h.stats.star_mem⟩)).disk_entry hp hd

public theorem makeTheory : Theory where
  rates m := by
    obtain ⟨a, b, c⟩ := m.prices
    exact ⟨a, b, by rarith [b, c]⟩
  depth h e f := h.blocks.law _ h.model.T_pos e f (by
    rw [Dials.fast, e, f]
    exact h.model.prices.1.trans_le h.model.prices.2.1)

end Angular

/-! ## Pullback along a bi-Lipschitz change of angular labels -/

lemma area_compare {e : Equiv Angle Angle} {K J}
    (f : LipschitzWith K e) (g : LipschitzWith J e.symm) :
    ∃ C : ℝ, 0 < C ∧ ∀ D, IsClosed D →
      area.real (e ⁻¹' D) ≤ C * area.real D ∧ area.real D ≤ C * area.real (e ⁻¹' D) := by
  obtain ⟨C, hC, hh⟩ := area_lip f
  obtain ⟨B, -, hB⟩ := area_lip g
  refine ⟨max C B, lt_max_of_lt_left hC, fun D hd ↦ ⟨?_, ?_⟩⟩
  · rw [← Equiv.image_symm_eq_preimage]
    exact (hB _ hd).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) measureReal_nonneg)
  · specialize hh _ (hd.preimage f.continuous)
    rw [image_preimage_eq _ e.surjective] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left ..) measureReal_nonneg)

public lemma DepthLaw.pull {w star depth} {L : Angle → Angle} {scar}
    (h : DepthLaw w star depth) (bij : Function.Bijective L)
    (bi : ∃ K : ℝ, 0 < K ∧ ∀ θ η,
      dist (L θ) (L η) ≤ K * dist θ η ∧ dist θ η ≤ K * dist (L θ) (L η))
    (hs : L scar = star) :
    DepthLaw w scar (depth ∘ L) ∧ (∀ B, Crease w depth B → Crease w (depth ∘ L) B) := by
  subst star
  let e := Equiv.ofBijective L bij
  obtain ⟨K, hK, hh⟩ := bi
  have lip : LipschitzWith ⟨K, hK.le⟩ e :=
    LipschitzWith.of_dist_le_mul (fun x y ↦ (hh x y).1)
  have inv : LipschitzWith ⟨K, hK.le⟩ e.symm := by
    refine LipschitzWith.of_dist_le_mul (fun x y ↦ ?_)
    convert (hh (e.symm x) (e.symm y)).2 using 1
    change K * dist x y = K * dist (e (e.symm x)) (e (e.symm y))
    rw [e.apply_symm_apply, e.apply_symm_apply]
  obtain ⟨C, hC, hc⟩ := area_compare lip inv
  have pull B (c : Crease w depth B) : Crease w (depth ∘ L) B := by
    obtain ⟨a,b,hp,tail⟩ := c.tail
    refine ⟨c.step, a/C, C*b, div_pos hp hC, ?_⟩
    filter_upwards [tail, h.closed] with n hn closed
    constructor
    · rw [div_le_iff₀ hC, mul_assoc, mul_comm _ C]
      exact hn.1.trans (mul_le_mul_of_nonneg_left (hc _ closed).2 (exp_pos _).le)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hn.2 hC.le)
      rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hc _ closed).1 (exp_pos _).le
  refine ⟨?_, pull⟩
  constructor
  · exact fun θ => (h.top_iff _).trans bij.1.eq_iff
  · exact h.closed.mono fun _ hn => hn.preimage lip.continuous
  · exact h.creased.imp pull
  · intro a ha
    obtain ⟨b, hb, ba⟩ := exists_between ha
    filter_upwards [h.radius b hb, absorb ba K] with n hn gap θ ht
    exact ((hh θ scar).2.trans (mul_le_mul_of_nonneg_left (hn _ ht) hK.le)).trans gap
  · intro a ha
    obtain ⟨b, ab, hb⟩ := exists_between ha
    filter_upwards [h.inner b hb, absorb ab K] with n hn gap θ ht
    exact hn (((hh θ scar).1.trans (mul_le_mul_of_nonneg_left ht hK.le)).trans gap)
  · intro a ha
    obtain ⟨b, hb, ba⟩ := exists_between ha
    filter_upwards [h.slice b hb, h.closed, absorb ba (C*K)] with n hn closed gap r hr
    have pos := mul_pos hK hr
    let S := deep depth n ∩ Metric.closedBall (L scar) (K*r)
    refine le_trans (measureReal_mono (s₂ := e ⁻¹' S) ?_) ?_
    · exact fun θ ht => ⟨ht.1, ((hh θ scar).1.trans (mul_le_mul_of_nonneg_left ht.2 hK.le))⟩
    · refine (hc S (closed.inter Metric.isClosed_closedBall)).1.trans ?_
      refine (mul_le_mul_of_nonneg_left (hn _ pos) hC.le).trans ?_
      rw [mul_left_comm _ K, ← mul_assoc K, ← mul_assoc C, ← mul_assoc C]
      exact mul_le_mul_of_nonneg_right gap hr.le

public theorem makeArrivalAPI : ArrivalAPI where
  together := arrival
  relabel h b l e := (h.pull b l e).1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.Angular.makeTheory SmoothBranching.Obs.makeArrivalAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
