module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashSphereAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GreatCircle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Angular travel budget

Proves `FlashLensAPI`, both criteria for model signals.

* Simple release by radial travelling in I. Also some auxiliary travel
  arguments for clearance at the split anchors.
* Flash in E from the post-rear neck. Travel through the neck over the full
  range [.16,.18], controlling the rate of angular motion as a function of
  neck position. The available angular budget grows logarithmically, and
  in particular suffices for arbitrary angular endpoints even on either
  side of a central core. The shoulders up to the core have bounded duration,
  so we can apply `flash_of_core`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false
public section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Bichar World World.Signal Graph
open Lor (ofSlice PathTheory)
open scoped Topology Matrix.Norms.Elementwise

variable {g : Met} {a b : ℝ}

/-! ## Travelling in a steady chamber -/

-- At x the spatial velocity v admits time cost u.

private def Go (g : Met) (x v : V 3) (u : ℝ) :=
  (ofSlice g).time (tx 0 x) (tx u v)

lemma fixed_time (s : SteadyMetric g) (T : ℝ) (x : V 3) :
    g (tx T x) = g (tx 0 x) := by
  have h := congrFun (s T) (tx 0 x)
  simpa [shift, ← tx_add] using h

private lemma Go.time {x v : V 3} {u : ℝ} (h : Go g x v u) (s : SteadyMetric g) (T : ℝ) :
    (ofSlice g).time (tx T x) (tx u v) := by
  change (Cone.ofSlice (g _)).time _
  rw [fixed_time s]
  exact h

section
variable {X : Type} [TopologicalSpace X] {x v : X → V 3}

private lemma go_open {u : ℝ} (cx : Continuous x) (cv : Continuous v)
    {p : X} (reg : Regular g (tx 0 (x p))) (h : Go g (x p) (v p) u) :
    ∀ᶠ q in 𝓝 p, Go g (x q) (v q) u := by
  have cg := reg.cd.continuousAt.tendsto.comp ((continuous_const.tx cx).tendsto p)
  have vel := ((continuous_const (y := u)).tx cv).tendsto p
  filter_upwards [(cg.bil vel vel).eventually (gt_mem_nhds h.1)] with q hq
  exact ⟨hq, h.2⟩

private lemma go_bound {K : Set X} (k : IsCompact K)
    (cx : Continuous x) (cv : Continuous v)
    (reg : ∀ p ∈ K, Regular g (tx 0 (x p)))
    (h : ∀ p ∈ K, ∃ u, Go g (x p) (v p) u) :
    ∃ B > 0, ∀ p ∈ K, ∃ u < B, Go g (x p) (v p) u := by
  refine k.induction_on (p := fun K => ∃ B > 0, ∀ p ∈ K, ∃ u < B, Go g (x p) (v p) u)
    ⟨1, zero_lt_one, by simp⟩ ?_ ?_ ?_
  · rintro _ _ sub ⟨B, hB, ok⟩
    exact ⟨B, hB, fun _ hp => ok _ (sub hp)⟩
  · rintro _ _ ⟨B, hB, l⟩ ⟨A, _, r⟩
    refine ⟨max B A, hB.trans_le (le_max_left ..), ?_⟩
    rintro p (hp|hp)
    · obtain ⟨u, lt, hu⟩ := l p hp
      exact ⟨u, lt.trans_le (le_max_left ..), hu⟩
    · obtain ⟨u, lt, hu⟩ := r p hp
      exact ⟨u, lt.trans_le (le_max_right ..), hu⟩
  · intro p hp
    obtain ⟨u, hu⟩ := h p hp
    obtain ⟨B, hB⟩ := exists_gt u
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (go_open cx cv (reg p hp) hu),
      B, hu.2.trans hB, fun _ hq => ⟨u, hB, hq⟩⟩

end

section
variable [PathTheory] {x : ℝ → V 3} {l r : ℝ}

private lemma travel (s : SteadyMetric g) (t : Setup g a b)
    (lt : l < r) (cd : ContDiff ℝ 1 x)
    (mem : ∀ q ∈ Icc l r, rad (x q) ∈ Icc a b)
    {B : ℝ} (ok : ∀ q ∈ Icc l r, ∃ u < B, Go g (x q) (deriv x q) u) :
    ∃ d < (r-l)*B, ∀ T : ℝ,
      (ofSlice g).Chron (shell a b) (tx T (x l)) (tx (T+d) (x r)) := by
  let R (z w : ℝ) := ∃ d < (w-z)*B, ∀ T : ℝ,
    (ofSlice g).Chron (shell a b) (tx T (x z)) (tx (T+d) (x w))
  refine Lor.chain_Icc_of_local R lt ?_ ?_
  · rintro i j k ⟨d, hd, c⟩ ⟨e, he, f⟩
    exact ⟨d+e, by linarith only [hd, he], fun T => by rw [← add_assoc]; exact (c T).trans (f _)⟩
  · intro p hp
    obtain ⟨u, hu, go⟩ := ok p hp
    have ev := go_open cd.continuous (cd.continuous_deriv le_rfl)
      (t.regular _ (by simpa [shell] using mem p hp)) go
    refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ev), ?_⟩
    intro i j hij sub
    refine ⟨(j-i)*u, mul_lt_mul_of_pos_left hu (sub_pos.mpr hij), ?_⟩
    intro T
    let f (q : ℝ) := T + (q-i)*u
    let P (q : ℝ) := tx (f q) (x q)
    suffices (ofSlice g).Chron (shell a b) (P i) (P j) from by simpa [P, f]
    have cp : ContDiff ℝ 1 P := (show ContDiff ℝ 1 f from by unfold f; fun_prop).tx cd
    refine Lor.Chron.of_deriv hij (fun _ _ => cp.contDiffAt)
      (fun q hq => by simpa [P, shell] using mem q (sub hq).1) ?_
    intro q hq
    have df : HasDerivAt f u q := by
      simpa only [one_mul] using (((hasDerivAt_id' q).sub_const i).mul_const u).const_add T
    have dp : HasDerivAt P (tx u (deriv x q)) q :=
      df.tx ((cd.differentiable (by decide)) q).hasDerivAt
    rw [dp.deriv]
    exact Go.time (sub hq).2 s _

private lemma release (s : SteadyMetric g) (t : Setup g 0 rim)
    (h : ∀ θ : V 3, rad θ = 1 → ∀ r ∈ Icc 0 rim, ∃ u,
      (ofSlice g).time (tx 0 (r • θ)) (tx u θ)) :
    HasRelease g := by
  have mem {θ : V 3} (hθ : rad θ = 1) {r} (hr : r ∈ Icc 0 rim) :
      rad (r • θ) = r := by rw [rad_smul, hθ, mul_one, abs_of_nonneg hr.1]
  obtain ⟨B, hB, ok⟩ := go_bound (g := g)
    ((isCompact_rad_eq (n := 3) 1).prod (isCompact_Icc (a := 0) (b := rim)))
    (continuous_snd.smul continuous_fst) continuous_fst
    (fun p hp => t.regular _ (by simpa [shell, mem hp.1 hp.2] using hp.2))
    (fun p hp => h _ hp.1 _ hp.2)
  refine ⟨rim * B, mul_pos t.lt hB, ?_⟩
  intro p _ lt _
  let θ := angle (sp p)
  have hθ := rad_angle (sp p)
  have sub := Icc_subset_Icc_left (b := rim) (rad_nonneg (sp p))
  let x (q : ℝ) := q • θ
  have xm (q) (hq : q ∈ Icc (rad (sp p)) rim) : rad (x q) ∈ Icc 0 rim := by
    unfold x θ; rw [mem hθ (sub hq)]
    exact sub hq
  have xo (q) (hq : q ∈ Icc (rad (sp p)) rim) :
      ∃ u < B, Go g (x q) (deriv x q) u := by
    have dx : HasDerivAt x θ q := by simpa using (hasDerivAt_id' q).smul_const θ
    rw [dx.deriv]
    exact ok (θ, q) ⟨hθ, sub hq⟩
  obtain ⟨d, hd, c⟩ := travel s t lt (x := x) (by unfold x; fun_prop) xm xo
  refine ⟨tx (p 0 + d) (x rim), by rw [sp_tx]; exact mem hθ ⟨t.lt.le, le_rfl⟩, ?_, ?_⟩
  · rw [tx_zero]
    gcongr
    exact hd.trans_le (mul_le_mul_of_nonneg_right (sub_le_self _ (rad_nonneg _)) hB.le)
  · rw [← tube_i, tube_univ]
    simpa [x, θ, rad_smul_angle] using c (p 0)

omit [PathTheory] in
lemma go_vertical {y : V 3} (reg : Regular g (tx 0 y))
    (h : (ofSlice g).time (tx 0 y) (tx 1 0)) (v : V 3) :
    ∃ u, (ofSlice g).time (tx 0 y) (tx u v) := by
  have vel : Tendsto (fun ε : ℝ => tx 1 (ε • v)) (𝓝 0) (𝓝 (tx 1 0)) := by
    simpa using (continuous_const (y := (1 : ℝ)) |>.tx
      (continuous_id.smul (continuous_const (y := v)))).tendsto (0 : ℝ)
  have good := reg.sliced.good
  obtain ⟨ε, hε, he⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    (vel.eventually (good.isOpen_time.mem_nhds h))).exists
  have big := good.time_smul (inv_pos.mpr hε) he
  rw [← tx_smul, mul_one, inv_smul_smul₀ hε.ne'] at big
  exact ⟨_, big⟩

private lemma arrive (s : SteadyMetric g) (t : Setup g a b)
    (cd : ContDiff ℝ 1 x)
    (mem : ∀ q ∈ Icc (0 : ℝ) 1, rad (x q) ∈ Icc a b)
    (ok : ∀ q ∈ Icc (0 : ℝ) 1, ∃ u, Go g (x q) (deriv x q) u)
    (T : ℝ) :
    ∃ τ, (ofSlice g).Chron (shell a b) (tx τ (x 0)) (tx T (x 1)) := by
  obtain ⟨_, _, bounded⟩ := go_bound isCompact_Icc cd.continuous
    (cd.continuous_deriv le_rfl)
    (fun q hq => t.regular _ (by simpa [shell] using mem q hq)) ok
  obtain ⟨d, _, c⟩ := travel s t zero_lt_one cd mem bounded
  exact ⟨T-d, by simpa using c (T-d)⟩

/-- In a vertical-timelike radial band we can wait, turn, and reach
all events in the band or outward of it. -/
lemma band_arrival (s : SteadyMetric g) (t : Setup g a b)
    {c : ℝ} (ha : a ≤ c)
    {x₀ : V 3} (hx : rad x₀ ∈ Ioc c b)
    (vertical : ∀ z : V 3, rad z ∈ Ioc c (rad x₀) → (ofSlice g).time (tx 0 z) (tx 1 0))
    (outward : ∀ θ : V 3, rad θ = 1 → ∀ r ∈ Icc (rad x₀) b,
      ∃ u, (ofSlice g).time (tx 0 (r • θ)) (tx u θ))
    {p : V 4} (hp : rad (sp p) ∈ Ioc c b) :
    ∃ τ, (ofSlice g).Chron (shell a b) (tx τ x₀) p := by
  let R := rad x₀
  let Y := rad (sp p)
  let θ := angle (sp p)
  have hθ : rad θ = 1 := rad_angle _
  have hc := t.inner_nonneg.trans ha
  have move (z : V 3) (hz : rad z ∈ Ioc c R) (v : V 3) : ∃ u, Go g z v u :=
    go_vertical (t.regular _ (by
      simpa [shell] using (show rad z ∈ Icc a b from
        ⟨ha.trans hz.1.le, hz.2.trans hx.2⟩))) (vertical z hz) v
  -- Radial leg backwards from p.
  let u (q : ℝ) : ℝ := AffineMap.lineMap R Y q
  let f (q : ℝ) := u q • θ
  have mu : MapsTo u (Icc 0 1) (Ioc c b) := (convex_Ioc c b).mapsTo_lineMap hx hp
  have rf (q) (hq : q ∈ Icc (0 : ℝ) 1) : rad (f q) = u q := by
    rw [rad_smul, hθ, mul_one, abs_of_pos (hc.trans_lt (mu hq).1)]
  have mf (q) (hq : q ∈ Icc (0 : ℝ) 1) : rad (f q) ∈ Icc a b := by
    rw [rf q hq]
    exact ⟨ha.trans (mu hq).1.le, (mu hq).2⟩
  have gf (q) (hq : q ∈ Icc (0 : ℝ) 1) : ∃ v, Go g (f q) (deriv f q) v := by
    rcases le_or_gt Y R with le | gt
    · apply move
      rw [rf q hq]
      exact (convex_Ioc c R).mapsTo_lineMap ⟨hx.1, le_rfl⟩ ⟨hp.1, le⟩ hq
    have du : HasDerivAt u (Y-R) q := AffineMap.hasDerivAt_lineMap
    have df : HasDerivAt f ((Y-R) • θ) q := du.smul_const θ
    rw [df.deriv]
    have hi := (convex_Icc R b).mapsTo_lineMap ⟨le_rfl, hx.2⟩ ⟨gt.le, hp.2⟩ hq
    obtain ⟨v, hv⟩ := outward θ hθ (u q) hi
    have reg := t.regular (tx 0 (f q)) (by simpa [shell] using mf q hq)
    have ht := reg.sliced.good.time_smul (sub_pos.mpr gt) hv
    rw [← tx_smul] at ht
    exact ⟨_, ht⟩
  have cf : ContDiff ℝ 1 f := by simp only [f, u, AffineMap.lineMap_apply_module]; fun_prop
  obtain ⟨T, tf⟩ := arrive s t cf mf gf (p 0)
  have f₀ : f 0 = R • θ := by simp [f, u]
  have f₁ : f 1 = sp p := by simp [f, u, Y, θ, rad_smul_angle]
  rw [f₀, f₁, tx_sp] at tf
  -- Rotate in the band.
  obtain ⟨arc, start, finish⟩ := GreatCircle.through (by decide) (rad_angle x₀) hθ
  let d := Real.arccos (angle x₀ ⬝ᵥ θ)
  let z (q : ℝ) := R • arc.pos (q*d)
  have rz (q) : rad (z q) = R := by
    rw [rad_smul, arc.rad_pos, mul_one, abs_of_nonneg (rad_nonneg _)]
  have cd : ContDiff ℝ 1 z :=
    (contDiff_const (c := R)).smul (arc.contDiff_pos.comp
      (contDiff_id.mul (contDiff_const (c := d))))
  obtain ⟨τ, tz⟩ := arrive s t cd
    (fun q _ => by rw [rz]; exact ⟨ha.trans hx.1.le, hx.2⟩)
    (fun q _ => move _ (by rw [rz]; exact ⟨hx.1, le_rfl⟩) _) T
  have z₀ : z 0 = x₀ := by simp [z, start, R, rad_smul_angle]
  have z₁ : z 1 = R • θ := by simp [z, d, finish]
  rw [z₀, z₁] at tz
  exact ⟨τ, tz.trans tf⟩

end

/-! ## A timelike cone test and travel through the lens -/

namespace Lens
noncomputable section

open Real

-- x increases outward (x = -X).

private def stretch (C r : ℝ) := C * (r - 0.17)
private def radius (C x : ℝ) := x/C + 0.17

private def speed (A x : ℝ) := A * (1 + x^2)
private def root (x : ℝ) := √(1 + x^2)

private def vel (A C x : ℝ) (θ v : V 3) : V 3 :=
  (speed A x / C) • θ + radius C x • v

private def Test (g : Met) (A C μ : ℝ) : Prop :=
  ∀ x, radius C x ∈ Icc 0.16 0.18 →
    ∀ θ v, rad θ = 1 → θ ⬝ᵥ v = 0 → rad v ≤ root x →
      Go g (radius C x • θ) (vel A C x θ v) μ⁻¹

private def delay (A μ x : ℝ) := arctan x / A * μ⁻¹
private def stamp (A C μ : ℝ) (p : V 4) := p 0 - delay A μ (stretch C (rad (sp p)))

variable {C A μ : ℝ}

private lemma speed_pos (h : 0 < A) (x : ℝ) : 0 < speed A x := by
  unfold speed
  positivity

private lemma root_pos (x : ℝ) : 0 < root x := by
  unfold root
  positivity

private lemma root_sq (x : ℝ) : root x ^2 = 1 + x^2 := sq_sqrt (by positivity)
private lemma root_one (x : ℝ) : 1 ≤ root x := one_le_sqrt.mpr (by nlinarith)

private lemma stretch_mono (h : 0 < C) : Monotone (stretch C) := by
  intro a b le
  unfold stretch
  gcongr

private lemma radius_mono (h : 0 < C) : Monotone (radius C) := by
  intro a b le
  unfold radius
  gcongr

private lemma stretch_radius (h : 0 < C) (x : ℝ) : stretch C (radius C x) = x := by
  rw [stretch, radius, add_sub_cancel_right]
  field_simp

private lemma radius_stretch (h : 0 < C) (r : ℝ) : radius C (stretch C r) = r := by
  unfold radius stretch
  rw [mul_div_cancel_left₀ _ h.ne', sub_add_cancel]

private lemma arc_path {s t : ℝ} (hA : 0 < A)
    (budget : π*A ≤ arsinh t - arsinh s)
    {u v : V 3} (hu : rad u = 1) (hv : rad v = 1) :
    ∃ θ : ℝ → V 3, ContDiff ℝ 1 θ ∧ θ s = u ∧ θ t = v ∧
      ∀ x, rad (θ x) = 1 ∧ θ x ⬝ᵥ (speed A x • deriv θ x) = 0 ∧
        rad (speed A x • deriv θ x) ≤ root x := by
  obtain ⟨arc, start, finish⟩ := GreatCircle.through (by decide) hu hv
  let d := arccos (u ⬝ᵥ v)
  let f := d / (arsinh t - arsinh s)
  have pos := (mul_pos pi_pos hA).trans_le budget
  have nf : 0 ≤ f := div_nonneg (arccos_nonneg _) pos.le
  have small : f * A ≤ 1 := by
    unfold f
    rw [div_mul_eq_mul_div, div_le_one pos]
    exact (mul_le_mul_of_nonneg_right (arccos_le_pi _) hA.le).trans budget
  let r (x : ℝ) := (arsinh x - arsinh s) * f
  have rs : r s = 0 := by simp [r]
  have rt : r t = d := by unfold r f; field_simp
  have cd : ContDiff ℝ 1 r := (contDiff_arsinh.sub contDiff_const).mul contDiff_const
  refine ⟨arc.pos ∘ r, arc.contDiff_pos.comp cd, by simpa [rs], by simpa [rt, d], ?_⟩
  intro x
  have dr : HasDerivAt r ((root x)⁻¹ * f) x :=
    ((hasDerivAt_arsinh x).sub_const _).mul_const f
  have coef : speed A x * ((root x)⁻¹ * f) = (root x) * (f * A) := by
    rw [speed, ← root_sq]
    have := root_pos x
    field_simp
  rw [((arc.hasDerivAt_pos _).scomp x dr).deriv, smul_smul, coef]
  refine ⟨arc.rad_pos _,
    by rw [dotProduct_smul, Function.comp_apply, arc.dot_tangent, smul_zero], ?_⟩
  rw [rad_smul, arc.rad_tangent, mul_one, abs_of_nonneg
    (mul_nonneg (root_pos x).le (mul_nonneg nf hA.le))]
  exact mul_le_of_le_one_right (root_pos x).le small

private lemma delay_deriv (x : ℝ) :
    HasDerivAt (delay A μ) ((speed A x)⁻¹ * μ⁻¹) x := by
  rw [speed, mul_inv_rev]
  unfold delay
  simpa only [one_mul, div_eq_mul_inv] using ((hasDerivAt_arctan x).div_const A).mul_const μ⁻¹

private lemma spatial_deriv (hA : 0 < A) (θ : ℝ → V 3) (cd : Differentiable ℝ θ) (x : ℝ) :
    HasDerivAt (fun x => radius C x • θ x)
      ((speed A x)⁻¹ • vel A C x (θ x) (speed A x • deriv θ x)) x := by
  have dr : HasDerivAt (radius C) (1/C) x :=
    ((hasDerivAt_id' x).div_const C).add_const _
  rw [vel, smul_add, smul_smul, ← mul_div_assoc, inv_mul_cancel₀ (speed_pos hA x).ne',
    smul_comm (speed A x)⁻¹ (radius C x), inv_smul_smul₀ (speed_pos hA x).ne', add_comm]
  exact dr.smul (cd x).hasDerivAt

private lemma travel_lens [PathTheory] (steady : SteadyMetric g) (t : Setup g rim stop)
    (hA : 0 < A) (hC : 0 < C) (test : Test g A C μ)
    (p q : V 4) (sync : stamp A C μ p = stamp A C μ q)
    (lo : 0.16 ≤ rad (sp p)) (hi : rad (sp q) ≤ 0.18)
    (budget : π*A ≤ arsinh (stretch C (rad (sp q))) - arsinh (stretch C (rad (sp p)))) :
    (ofSlice g).Chron (chamber univ) p q := by
  let a := stretch C (rad (sp p))
  let b := stretch C (rad (sp q))
  have ab : a < b :=
    arsinh_lt_arsinh.mp (sub_pos.mp ((mul_pos pi_pos hA).trans_le budget))
  obtain ⟨θ, cd, θa, θb, info⟩ :=
    arc_path hA budget (rad_angle (sp p)) (rad_angle (sp q))
  let T (x : ℝ) := stamp A C μ p + delay A μ x
  let P (x : ℝ) := tx (T x) (radius C x • θ x)
  have Pa : P a = p := by
    unfold P T stamp a
    rw [θa, radius_stretch hC, rad_smul_angle, sub_add_cancel, tx_sp]
  have Pb : P b = q := by
    unfold P T b
    rw [sync, stamp, θb, radius_stretch hC, rad_smul_angle, sub_add_cancel, tx_sp]
  have cT : ContDiff ℝ 1 T :=
    contDiff_const.add ((contDiff_arctan.div_const A).mul contDiff_const)
  have cr : ContDiff ℝ 1 (radius C) := (contDiff_id.div_const C).add contDiff_const
  have cP : ContDiff ℝ 1 P := cT.tx (cr.smul cd)
  have mem (x) (hx : x ∈ Icc a b) : radius C x ∈ Icc 0.16 0.18 :=
    ⟨lo.trans ((radius_stretch hC _).ge.trans (radius_mono hC hx.1)),
      (radius_mono hC hx.2).trans ((radius_stretch hC _).le.trans hi)⟩
  have sub : Icc (0.16 : ℝ) 0.18 ⊆ Icc rim stop :=
    Icc_subset_Icc (by norm_num [rim]) (by norm_num [stop])
  have maps : MapsTo P (Icc a b) (chamber univ) := by
    intro x hx
    have pos : 0 < radius C x := lt_of_lt_of_le (by norm_num) (mem x hx).1
    refine ⟨trivial, ?_⟩
    change rad (sp (P x)) ∈ Icc rim stop
    rw [show P x = tx _ _ from rfl, sp_tx, rad_smul, (info x).1, mul_one, abs_of_pos pos]
    exact sub (mem x hx)
  rw [← Pa, ← Pb]
  refine Lor.Chron.of_deriv ab (fun _ _ => cP.contDiffAt) maps ?_
  intro x hx
  obtain ⟨unit, dot, bound⟩ := info x
  have dT : HasDerivAt T ((speed A x)⁻¹ * μ⁻¹) x := (delay_deriv x).const_add _
  have dP := dT.tx (spatial_deriv (C := C) hA θ (cd.differentiable (by decide)) x)
  unfold P
  rw [dP.deriv, tx_smul]
  exact (t.reg (P x) (maps hx)).sliced.good.time_smul (inv_pos.mpr (speed_pos hA x))
    ((test x (mem x hx) _ _ unit dot bound).time steady (T x))

private lemma stamped_flash [PathTheory] [TubeAPI] (steady : SteadyMetric g) (t : Setup g rim stop)
    (hA : 0 < A) (hC : 0 < C) (hμ : 0 < μ) (test : Test g A C μ)
    {k : ℝ} (hk : 0 ≤ k) (budget : arsinh k + π*A ≤ arsinh (C*0.01))
    (shoulder : ∀ z ∈ shell rim stop, k ≤ |Neck.X C (sp z)| → RadialAt g z) :
    HasFlash g 0.137 0.183 := by
  let a := radius C (-k)
  let b := radius C k
  have ab : a ≤ b := radius_mono hC (by linarith only [hk])
  have l : stretch C 0.16 = -(C*0.01) := by unfold stretch; ring
  have r : stretch C 0.18 = C*0.01 := by unfold stretch; ring
  have le : k ≤ C*0.01 := arsinh_le_arsinh.mp
    ((le_add_of_nonneg_right (mul_pos pi_pos hA).le).trans budget)
  have la : 0.16 ≤ a := by
    rw [← radius_stretch hC 0.16, l]
    exact radius_mono hC (neg_le_neg le)
  have br : b ≤ 0.18 := by
    rw [← radius_stretch hC 0.18, r]
    exact radius_mono hC le
  have ra : rim < a := lt_of_lt_of_le (by norm_num [rim]) la
  have bs : b < stop := br.trans_lt (by norm_num [stop])
  have rp : 0 < rim := by norm_num [rim]
  have eq (y : V 3) : Neck.X C y = -stretch C (rad y) := neg_mul ..
  have left : Sweep g rim a := by
    have sub : shell rim a ⊆ shell rim stop :=
      fun _ hx => ⟨hx.1, hx.2.trans (ab.trans bs.le)⟩
    refine ⟨steady, rp, ra, fun p hp => t.regular p (sub hp),
      fun p hp => shoulder p (sub hp) ?_⟩
    rw [eq]
    exact le_trans (le_neg.mpr ((stretch_mono hC hp.2).trans (stretch_radius hC _).le))
      (le_abs_self _)
  have right : Sweep g b stop := by
    have sub : shell b stop ⊆ shell rim stop :=
      fun _ hx => ⟨ra.le.trans (ab.trans hx.1), hx.2⟩
    refine ⟨steady, (rp.trans ra).trans_le ab, bs, fun p hp => t.regular p (sub hp),
      fun p hp => shoulder p (sub hp) ?_⟩
    rw [eq, abs_neg]
    exact le_trans ((stretch_radius hC _).ge.trans (stretch_mono hC hp.1)) (le_abs_self _)
  have cont : Continuous (stamp A C μ) := by
    have cs : Continuous (fun p : V 4 => stretch C (rad (sp p))) :=
      continuous_const.mul ((continuous_rad.comp continuous_sp).sub continuous_const)
    exact (continuous_apply 0).sub
      (((continuous_arctan.comp cs).div_const A).mul (continuous_const (y := μ⁻¹)))
  refine flash_of_core t left right ab ⟨by norm_num, la⟩ ⟨br, by norm_num⟩ cont
    (B := π/2 / A * μ⁻¹) (by positivity) ?_ ?_ ?_
  · intro p
    rw [stamp, sub_right_comm, sub_self, zero_sub, abs_neg, delay, abs_mul,
      abs_of_pos (inv_pos.mpr hμ), abs_div, abs_of_pos hA]
    gcongr
    exact abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩
  · intro p q hp hq e
    refine travel_lens steady t hA hC test p q e hp.ge (hq.2.trans br) ?_
    rw [hp, l, arsinh_neg]
    have h := arsinh_strictMono.monotone
      ((stretch_radius hC (-k)).ge.trans (stretch_mono hC hq.1))
    rw [arsinh_neg] at h
    linarith only [h, budget]
  · intro p q hp hq e
    refine travel_lens steady t hA hC test p q e (la.trans hp.1) hq.le ?_
    rw [hq, r]
    have h := arsinh_strictMono.monotone
      ((stretch_mono hC hp.2).trans (stretch_radius hC k).le)
    linarith only [h, budget]

/-! ## Obtaining the test from neck comparison -/

private def rate (H : ℝ) := 100*(H^2 + 1)

private lemma rate_pos (H : ℝ) : 0 < rate H := by unfold rate; positivity

variable {n : Neck} {H δ s w : ℝ} {creased : Bool}

private lemma potential_bound (hn : n.Valid H δ creased)
    (hs : s ∈ Icc (0 : ℝ) 1) (hw : |w| ≤ 1) (x : ℝ)
    {θ : V 3} (unit : rad θ = 1) :
    n.potential s w (-x) θ ≤ 40 * H * (root x)^2 := by
  let R := root x
  have hR := root_one x
  have hH := hn.size
  have H0 := zero_lt_one.trans_le hH
  have sp := hs.1
  have sq := sub_nonneg.mpr hs.2
  have one : 1-s ≤ 1 := sub_le_self _ sp
  have cpos : 0 < n.c := lt_of_lt_of_le (by norm_num) hn.c.1
  have third : 1/3 ≤ √n.c :=
    (le_sqrt (by norm_num) cpos.le).mpr (le_trans (by norm_num) hn.c.1)
  have hu : |n.u s| ≤ 3 := by
    rw [Neck.u, abs_of_nonneg (by positivity), div_le_iff₀ (sqrt_pos_of_pos cpos)]
    linarith only [one, third]
  have y : |-x - n.u s| ≤ 4*R := by
    have hx : |-x| ≤ R := le_of_sq_le_sq (by rw [sq_abs, neg_sq, root_sq]; linarith only)
      (root_pos x).le
    exact (abs_sub _ _).trans ((add_le_add hx hu).trans (by linarith only [hR]))
  have cr : n.c ≤ 1 := hn.c.2.trans (by norm_num)
  have kp := (hn.k θ unit).1
  have K0 : 0 ≤ n.K s θ := by unfold Neck.K; positivity
  have K : n.K s θ ≤ 3*H*R := calc
    _ ≤ 1*H + 2*1*H := add_le_add
      (mul_le_mul hs.2 (hn.k θ unit).2 kp zero_le_one)
      (mul_le_mul (by gcongr) ((sqrt_le_one.mpr cr).trans hH) (sqrt_nonneg _) (by norm_num))
    _ = 3*H := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hR
  have Hle := le_mul_of_one_le_right H0.le (one_le_pow₀ hR (n := 2))
  have last (z) (hz : z ≤ H) : s*z ≤ H*R^2 :=
    (mul_le_mul_of_nonneg_left hz sp).trans ((mul_le_of_le_one_left H0.le hs.2).trans Hle)
  have y2 := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs] at y2
  have ky := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans y) K0).trans
    (mul_le_mul_of_nonneg_right K (mul_nonneg (by norm_num) (root_pos x).le))
  have cy := mul_le_mul (cr.trans hH) y2 (sq_nonneg _) H0.le
  rw [Neck.potential]
  linarith only [cy, ky, last _ (hn.F θ unit).2, last w ((abs_le.mp hw).2.trans hH), Hle, H0]

private lemma model_negative (hn : n.Valid H δ creased) (hC : 0 < C)
    (hs : s ∈ Icc (0 : ℝ) 1) (hw : |w| ≤ 1) {x : ℝ} (hr : 0 < radius C x)
    {θ v : V 3} (unit : rad θ = 1) (dot : θ ⬝ᵥ v = 0) (hv : rad v ≤ root x) :
    let y := radius C x • θ
    let w' := tx (-1) (vel (rate H) C x θ v)
    bil (n.metric C s w (tx 0 y)) w' w' ≤ -1 := by
  intro y w'
  have ry : rad y = radius C x := by rw [rad_smul, unit, mul_one, abs_of_pos hr]
  have ang : angle y = θ := by rw [angle_smul hr, angle_eq unit]
  have yn := rad_pos_iff.mp (ry.symm ▸ hr)
  have X : Neck.X C y = -x := by rw [Neck.X, ry, neg_mul, ← stretch, stretch_radius hC]
  have proj : angle y ⬝ᵥ sp w' = speed (rate H) x / C := by
    rw [ang, sp_tx, vel, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dot, rad_eq_one.mp unit]
    simp
  have dx : Neck.dX C y (sp w') = - speed (rate H) x := by
    rw [Neck.dX, proj]
    field_simp
  have dv : Neck.dθ y (sp w') = v := by
    rw [Neck.dθ, fderiv_angle yn, proj, ang, ry, sp_tx, vel, add_sub_cancel_left,
      inv_smul_smul₀ hr.ne']
  have time : w' 0 = -1 := rfl
  rw [Neck.bil_metric, sp_tx, Neck.form, dx, dv, X, ang, time, ← rad_sq]
  have B : rad ((s * -1) • n.B θ) ≤ H := by
    rw [rad_smul, mul_neg_one, abs_neg, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (rad_nonneg _) hs.2).trans (hn.B θ unit)
  have bound : root x + H ≤ (1+H) * root x := by
    rw [add_mul, one_mul]
    gcongr
    exact le_mul_of_one_le_right (zero_le_one.trans hn.size) (root_one x)
  have vB := pow_le_pow_left₀ (rad_nonneg _)
    ((rad_add_le _ _).trans ((add_le_add hv B).trans bound)) 2
  have gap : 2 * 40 * H + (1+H)^2 + 1 ≤ 2 * rate H := by
    unfold rate
    nlinarith only [sq_nonneg (H-1), sq_nonneg H, hn.size]
  rw [speed, ← root_sq]
  linarith only [potential_bound hn hs hw x unit, vB,
    mul_le_mul_of_nonneg_right gap (sq_nonneg (root x)), one_le_pow₀ (root_one x) (n := 2)]

private lemma bil_tolerance {K : Set (V 4)} (k : IsCompact K) :
    ∃ ε > 0, ∀ v ∈ K, ∀ G H : Mat 4 4, dist G H < ε →
      bil H v v ≤ -1 → bil G v v < 0 := by
  have ev : ∀ᶠ z in 𝓝 (0 : Mat 4 4) ×ˢ 𝓝ˢ K, bil z.1 z.2 z.2 < 1 := by
    apply k.mem_prod_nhdsSet_of_forall
    intro v _
    have h : bil 0 v v < 1 := by simp [bil]
    exact (tendsto_fst.bil tendsto_snd tendsto_snd).eventually (gt_mem_nhds h)
  obtain ⟨U, hU, S, hS, ok⟩ := mem_prod_iff.mp ev
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε, hε, fun v hv G H d h => ?_⟩
  have lt : bil (G-H) v v < 1 :=
    @ok (G-H, v) ⟨sub (by simpa [Metric.mem_ball, dist_eq_norm] using d),
      subset_of_mem_nhdsSet hS hv⟩
  rw [sub_bil] at lt
  linarith only [lt, h]

private lemma compact_vel (A : ℝ) (hC : 0 < C) :
    ∃ K : Set (V 4), IsCompact K ∧ ∀ x, radius C x ∈ Icc 0.16 0.18 →
      ∀ θ v, rad θ = 1 → rad v ≤ root x → tx (-1) (vel A C x θ v) ∈ K := by
  have k := (isCompact_Icc (a := (0.16 : ℝ)) (b := 0.18)).image
    (show Continuous (stretch C) from continuous_const.mul (continuous_id.sub continuous_const))
  obtain ⟨B, hB⟩ := (k.image (show Continuous root from by unfold root; fun_prop)).bddAbove
  let F (z : ℝ × V 3 × V 3) := tx (-1) (vel A C z.1 z.2.1 z.2.2)
  have c : Continuous F := by
    refine continuous_const.tx ?_
    unfold vel radius speed
    fun_prop
  refine ⟨_, (k.prod ((isCompact_rad_eq 1).prod (isCompact_rad_le B))).image c, ?_⟩
  intro x hx θ v unit hv
  have mx : x ∈ stretch C '' Icc 0.16 0.18 := ⟨_, hx, stretch_radius hC x⟩
  exact ⟨(x, θ, v), ⟨mx, unit, hv.trans (hB ⟨_, mx, rfl⟩)⟩, rfl⟩

private lemma clock_neg {y v : V 3} (hμ : 0 < μ)
    (neg : bil (Clock.back (-1/μ) 0 g (tx 0 y)) (tx (-1) v) (tx (-1) v) < 0) :
    Go g y v μ⁻¹ := by
  rw [Clock.bil_back, Clock.fderiv_read _ (by fun_prop)] at neg
  have rd : Clock.read (-1/μ) 0 (tx 0 y) = tx 0 y := by simp [Clock.read]
  rw [rd] at neg
  exact ⟨by simpa [neg_div] using neg, inv_pos.mpr hμ⟩

end
end Lens

open Real Lens in
theorem makeFlashLensAPI [PathTheory] [TubeAPI] : FlashLensAPI where
  radial := release
  lens H K := by
    let k := max K 0
    have big : Tendsto (fun C : ℝ => arsinh (C * 0.01)) atTop atTop :=
      sinhOrderIso.symm.tendsto_atTop.comp
        (tendsto_id.atTop_mul_const (show (0 : ℝ) < 0.01 from by norm_num))
    filter_upwards [eventually_gt_atTop 0,
      big.eventually (eventually_ge_atTop (arsinh k + π * rate H))] with C hC budget
    obtain ⟨S, comp, mem⟩ := compact_vel (rate H) hC
    obtain ⟨ε, hε, tol⟩ := bil_tolerance comp
    refine ⟨ε, hε, ?_⟩
    intro n δ creased hn s hs w hw g steady t shoulder μ hμ close
    refine stamped_flash steady t (rate_pos H) hC hμ ?_ (le_max_right K 0) budget
      (fun z hz hr => shoulder z hz ((le_max_left K 0).trans hr))
    intro x hx θ v unit dot hv
    have pos : 0 < radius C x := lt_of_lt_of_le (by norm_num) hx.1
    obtain ⟨a, ha, d⟩ := close (radius C x • θ) (by simpa [rad_smul, unit, abs_of_pos pos])
    have neg := tol _ (mem x hx θ v unit hv) _ _ d
      (model_negative hn hC hs hw pos unit dot hv)
    rw [smul_bil] at neg
    apply clock_neg hμ
    by_contra! h
    exact neg.not_ge (mul_nonneg ha.le h)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.makeFlashLensAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
