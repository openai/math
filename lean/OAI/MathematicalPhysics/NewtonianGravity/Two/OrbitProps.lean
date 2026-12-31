module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Orbit
import OAI.MathematicalPhysics.NewtonianGravity.Triple.BasicProps
public import OAI.MathematicalPhysics.NewtonianGravity.Two.FromEscape
public import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full

/-!
# Strict end bounds at late apocenters

Properties of the limiting ellipse and radial escape translate into
`EndRange`, as far out as desired.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Triple Geographic Filter
open scoped FastNormed RealInnerProductSpace Topology

variable {d : ℕ}

private lemma gamma_iff {k e u : ℝ} (hk : 0 < k) (hu : 0 < u) (he : 2 * e = -u)
    (l : V d) :
    0 < Kepler.gamma k e l ↔ ‖l‖ < k / √u := by
  have hs := Real.sqrt_pos.mpr hu
  rw [Kepler.gamma, Real.sqrt_pos, he, neg_mul, neg_div, ← sub_eq_add_neg,
    sub_pos, div_lt_one (pow_pos hk 2), mul_comm u,
    lt_div_iff₀ hs, ← sq_lt_sq₀ (mul_nonneg (norm_nonneg l) hs.le) hk.le,
    mul_pow, Real.sq_sqrt hu.le]

lemma gamma_pos_iff_lt_binaryAction (s : Split) {m : M} (hm : m.Pos)
    {w h : ℝ} (he : h - w^2 / 2 < 0) (l : V d) :
    0 < Kepler.gamma (s.k m) (h - w^2 / 2) l ↔ ‖l‖ < binaryAction s m h w := by
  refine gamma_iff (s.k_pos hm) ?_ ?_ l
  · rw [sub_pos, mul_comm, ← lt_div_iff₀ zero_lt_two]
    exact sub_neg.mp he
  · rw [mul_sub, mul_div_cancel₀ _ two_ne_zero, neg_sub]

variable {s : Split} {m : M} {dir : Side}

namespace EndRange

variable {K R : ℝ} {z : Pt d}

private lemma wedge_map {d' : ℕ} {f : V d →L[ℝ] V d'} (hf : ∀ x, ‖f x‖ = ‖x‖)
    (x y : V d) : ‖wedge (f x) (f y)‖ = ‖wedge x y‖ := by
  rw [← norm_ray_snd, ← norm_ray_snd, ray_map hf]
  exact hf _

lemma map {d' : ℕ} (hz : EndRange s m dir K R z)
    {f : V d →L[ℝ] V d'} (hf : ∀ x, ‖f x‖ = ‖x‖) :
    EndRange s m dir K R (mapPt f z) where
  radial := by rw [outerRad_mapPt hf]; exact hz.radial
  radius := hz.radius.trans_eq (hf _).symm
  positive := hz.positive.trans_eq (hf _).symm
  binary_lo := hz.binary_lo.trans_eq (hf _).symm
  binary_hi := (hf _).trans_lt hz.binary_hi
  vx := (hf _).trans_lt hz.vx
  vy := (hf _).trans_lt hz.vy
  outer := (wedge_map hf _ _).trans_lt hz.outer
  inner := hz.inner.trans_eq (wedge_map hf _ _).symm
  rad := by
    change ‖f _‖ * ‖f _‖ ^ 2 < _
    rw [hf, hf]
    exact hz.rad

lemma eventually (hz : EndRange s m dir K R z) (hm : m.Pos) :
    ∀ᶠ p in 𝓝 (m, z), EndRange s p.1 dir K R p.2 := by
  have ct : Continuous dir.time := by cases dir; exact continuous_id'; exact continuous_id'.neg
  have k := (s.ncAt_k hm).analyticAt.continuousAt.tendsto.comp
    (continuousAt_fst (p := (m, z)))
  have pt := continuousAt_snd (p := (m, z))
  have x := pt.fst.fst
  have y := pt.fst.snd
  have v := pt.snd.fst
  have w := pt.snd.snd
  have r := ct.continuousAt.comp (((x.norm.inv₀ hz.positive.ne').smul x).inner (𝕜 := ℝ) v)
  have J := ((wedge.continuous.continuousAt.comp x).clm_apply v).norm
  have L := ((wedge.continuous.continuousAt.comp y).clm_apply w).norm
  filter_upwards [x.norm.eventually (lt_mem_nhds hz.radius),
      x.norm.eventually (lt_mem_nhds hz.positive),
      r.eventually (lt_mem_nhds hz.radial),
      y.norm.eventually (lt_mem_nhds hz.binary_lo),
      y.norm.eventually (gt_mem_nhds hz.binary_hi),
      v.norm.eventually (gt_mem_nhds hz.vx), w.norm.eventually (gt_mem_nhds hz.vy),
      J.eventually (gt_mem_nhds hz.outer), L.eventually (lt_mem_nhds hz.inner),
      (y.norm.mul (w.norm.pow 2)).tendsto.eventually_lt (k.sub_const _) hz.rad]
    with _ a b c d e f g i j l using ⟨a, b, c, d, e, f, g, i, j, l⟩

end EndRange

namespace Escape

variable {h w : ℝ} {x : RPt d} {r : Rays d} (E : Escape s m h x dir w r)
include E

lemma lt_binaryAction : ‖r.2.2‖ < binaryAction s m h w :=
  (gamma_pos_iff_lt_binaryAction s E.mass E.bound _).mp E.noncirc

lemma radial_limit :
    Tendsto (fun y => dir.time (outerRad y).2) (tailFilter s m h x dir) (𝓝 w) := by
  have he := E.outer_ray.fst_nhds.inner (𝕜 := ℝ) E.outer_vel
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, E.rays.1.1, one_pow, mul_one] at he
  cases dir
  · exact he
  · have hn := he.neg
    rw [Side.time_past, neg_neg] at hn
    exact hn

private lemma apo_positive : 0 < Kepler.apo (s.k m) (h - w^2 / 2) r.2.2 :=
  div_pos (mul_pos (s.k_pos E.mass) (add_pos one_pos E.noncirc))
    (mul_pos_of_neg_of_neg (neg_neg_of_pos zero_lt_two) E.bound)

lemma apo_velocity_norm :
    Tendsto (fun y => ‖y.2.2‖) (apoFilter s m h x dir)
      (𝓝 (‖r.2.2‖ / Kepler.apo (s.k m) (h - w^2 / 2) r.2.2)) := by
  refine (E.apo_ray.snd_nhds.norm.div E.apo_radius E.apo_positive.ne').congr' ?_
  have ev : ∀ᶠ y in apoFilter s m h x dir, s.IsApo m y :=
    eventually_apoFilter.mpr (.of_forall fun _ _ h _ => h)
  filter_upwards [ev, E.apo_radius.eventually_ne E.apo_positive.ne'] with y hy hn
  rw [Pi.div_apply, hy.momentum, norm_smul_of_nonneg (norm_nonneg _), mul_div_cancel_left₀ _ hn]

omit E in
private lemma radial_deficit (k : ℝ) (q p : V d) (hq : ‖q‖ ≠ 0) :
    -(2 * Kepler.energy k q p) * ‖q‖ - k = k - ‖q‖ * ‖p‖^2 := by
  rw [Kepler.energy]
  linear_combination 2 * (div_mul_cancel₀ k hq)

omit E in
private lemma limiting_deficit (k : ℝ) {e : ℝ} (he : e < 0) (l : V d) :
    -(2 * e) * Kepler.apo k e l - k = k * Kepler.gamma k e l := by
  rw [Kepler.apo, ← neg_mul, mul_div_cancel₀ _
      (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) he.ne),
    mul_add, mul_one, add_sub_cancel_left]

lemma apo_radial_deficit :
    Tendsto (fun y => s.k m - ‖y.1.2‖ * ‖y.2.2‖^2) (apoFilter s m h x dir)
      (𝓝 (s.k m * Kepler.gamma (s.k m) (h - w^2 / 2) r.2.2)) := by
  rw [← limiting_deficit _ E.bound]
  refine ((((E.energy.mono_left apoFilter_le_tail).const_mul 2).neg.mul
    E.apo_radius).sub_const _).congr' ?_
  exact (E.apo_radius.eventually_ne E.apo_positive.ne').mono fun y hy =>
    radial_deficit _ _ _ hy

omit E in
private lemma upper {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) :
    ∀ᶠ K in atTop, ∀ᶠ x in l, f x < K :=
  (eventually_gt_atTop a).mono fun _ hk => hf.eventually (gt_mem_nhds hk)

omit E in
private lemma lower {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) (ha : 0 < a) :
    ∀ᶠ K in atTop, ∀ᶠ x in l, 1 / K < f x :=
  ((tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds ha)).mono
    fun _ hk => hf.eventually (lt_mem_nhds hk)

/-- A single K chosen before the outer-distance cutoff. -/
lemma eventually_endRange (hw : 0 < w) (hr : 0 < ‖r.2.2‖) :
    ∀ᶠ K in atTop, ∀ R, ∀ᶠ y in apoFilter s m h x dir, EndRange s m dir K R y := by
  filter_upwards [
      lower (E.radial_limit.mono_left apoFilter_le_tail) hw,
      lower E.apo_radius E.apo_positive, upper E.apo_radius,
      upper (E.speed.mono_left apoFilter_le_tail), upper E.apo_velocity_norm,
      upper ((E.outer_ray.mono_left apoFilter_le_tail).snd_nhds.norm),
      lower E.apo_ray.snd_nhds.norm hr,
      lower E.apo_radial_deficit (mul_pos (s.k_pos E.mass) E.noncirc)]
    with K hw hlo hhi hx hy ho hi hd R
  have h := E.outer_radius.mono_left apoFilter_le_tail
  filter_upwards [h.eventually (eventually_gt_atTop R), h.eventually (eventually_gt_atTop 0),
      hw, hlo, hhi, hx, hy, ho, hi, hd]
    with y radius pos radial lo hi vx vy outer inner deficit
  refine ⟨radius, pos, radial, lo, hi, vx, vy, ?_, ?_, lt_sub_comm.mp deficit⟩
  · rw [← norm_ray_snd]
    exact outer
  · rw [← norm_ray_snd]
    exact inner

end Escape

end OAI.MathematicalPhysics.NewtonianGravity.Two

/-!
## Shape and longitude properties
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Triple Geographic Final
open scoped FastNormed

variable {d : ℕ}

lemma mapRays_reduced (hd : d = 2 ∨ d = 3) (θ φ j : ℝ) (z : Center d) :
    mapRays (azimuth d θ) (reduced φ j z) = reduced (θ + φ) j z :=
  (reduced_shift hd θ φ j z).symm

lemma reduced_norm (hd : d = 2 ∨ d = 3) (θ j : ℝ) (z : Center d) :
    ‖(reduced θ j z).2.2‖ = ‖(stereo z).2‖ := by
  rw [norm_reduced_snd_snd hd, norm_stereo_snd hd]

private lemma stereo_pos (hd : d = 2 ∨ d = 3) {z : Center d}
    (hp : Center.pp d z ≠ 0) : 0 < ‖(stereo z).2‖ :=
  norm_pos_iff.mpr ((stereo_snd_eq_zero_iff hd z).not.mpr hp)

private lemma stereo_scale (z : Center d) (a : ℝ) :
    (stereo (Center.scaleP d a z)).2 = a • (stereo z).2 := by
  rw [stereo_scaleP]; rfl

lemma momentum_pos (hd : d = 2 ∨ d = 3) {z : Center d}
    (hp : Center.pp d z ≠ 0) (θ j : ℝ) :
    0 < ‖(reduced θ j z).2.2‖ := by
  rw [reduced_norm hd]
  exact stereo_pos hd hp

lemma Harbor.IsWave.fit_orbitOfPort {H : Harbor} (wave : H.IsWave) {p : Param} {z : Port d}
    (hp : p.Valid) (safe : H.safe d p.mass (-1 / 2) (p.1, z)) (hn : Center.pp d z.1 ≠ 0) :
    (orbitOfPort H.split p.mass z).Fit H.split p := by
  have hd := (H.slice safe .future).hd
  have ha := Harbor.area_pos safe hp.1
  have hs : 0 < escapeSpeed H.split p.mass (-1 / 2) z.2.1 := wave.speed_pos safe
  have hL : 0 < z.2.1 := wave.action_pos safe
  have he := (wave.escape safe .future).lt_binaryAction
  rw [wave.action_escapeSpeed safe, reduced_norm hd] at he
  have hi := inv_pos.mpr hL
  unfold orbitOfPort
  refine ⟨hs, ?_, ?_, ?_⟩
  · simp only [OrbitLabel.ratio]
    rw [Center.area_scaleP, abs_mul, abs_of_pos hi,
      endAction_escapeSpeed _ hp.2 hL hs, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left ha hi
  · dsimp
    rw [stereo_scale, norm_smul_of_nonneg hi.le]
    exact mul_pos hi (stereo_pos hd hn)
  · dsimp
    rw [stereo_scale, norm_smul_of_nonneg hi.le, inv_mul_lt_iff₀ hL, mul_one]
    exact he

lemma OrbitLabel.rays_eq_scale (hd : d = 2 ∨ d = 3) (s : Split) {p : Param}
    (hm : p.mass.Pos) (θ : ℝ) (o : OrbitLabel d) :
    o.rays s p θ = scaleRays d (endAction s p.mass o.1) (reduced θ (o.ratio s p) o.2) := by
  have hn := (endAction_pos s hm o.1).ne'
  rw [← reduced_scaleP hd hn, ratio, mul_div_cancel₀ _ hn]
  rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two
