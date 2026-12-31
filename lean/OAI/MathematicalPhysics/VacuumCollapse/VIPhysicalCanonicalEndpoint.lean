module

public import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalArrivals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar.Blaze
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Terminal velocity of a causal geodesic arriving at Scri
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

open SmoothBranching SmoothBranching.Extensions

set_option autoImplicit false

/-!
## Tangential regularity in the collar charts

Bounded mixed second derivatives give the tangential condition of
SmoothBranching. Moreover if the inverse metric's 00 entry vanishes on
the boundary, its tangential derivatives are O(depth), as is the entry
itself.
-/

section
namespace BlackHoleFormation.Endpoint
open _root_.Set _root_.Filter Topology Asymptotics SmoothBranching.Cau.Plus
open scoped _root_.Matrix Matrix.Norms.Elementwise

variable {H : V 4 → Mat 4 4} {x : V 4}

private lemma both {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : V 4 → E}
    (h : ContDiffAt ℝ 1 H x)
    (hc : ∃ C : ℝ, ∀ᶠ y in 𝓝 x, 0 < y 0 →
      ContDiffAt ℝ 2 H y ∧ ∀ v w : V 4, v 0 = 0 →
        ‖fderiv ℝ (fderiv ℝ H) y v w‖ ≤ C * ‖v‖ * ‖w‖) :
    ∃ U ∈ 𝓝 x, ∃ C : ℝ,
      ∀ y ∈ U, ∀ z ∈ U, 0 < y 0 → 0 ≤ z 0 →
      ‖H y - H z‖ ≤ C * ‖y - z‖ ∧
      ∀ v : V 4, v 0 = 0 →
        ‖fderiv ℝ H y v‖ ≤ C * ‖v‖ ∧
        ‖fderiv ℝ H y v - fderiv ℝ H z v‖ ≤ C * ‖y - z‖ * ‖v‖ := by
  obtain ⟨K, hK⟩ := hc
  obtain ⟨C, c⟩ := exists_gt (max ‖fderiv ℝ H x‖ K)
  obtain ⟨cx, ck⟩ := max_lt_iff.mp c
  have cn := (norm_nonneg _).trans cx.le
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp
    ((h.eventually (by decide)).and
      (((h.continuousAt_fderiv one_ne_zero).norm.eventually (gt_mem_nhds cx)).and hK))
  let U := Metric.ball x r
  refine ⟨U, Metric.ball_mem_nhds _ hr, C, fun y hy z hz py pz => ⟨?_, fun v hv => ⟨?_, ?_⟩⟩⟩
  · exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
      (fun _ ha => (sub ha).1.differentiableAt one_ne_zero) (fun _ ha => (sub ha).2.1.le) hz hy
  · exact ContinuousLinearMap.le_of_opNorm_le _ (sub hy).2.1.le _
  let f := fun a => fderiv ℝ H a v
  let W := U ∩ {a | 0 < a 0}
  have cross {a} (ha : a ∈ W) := (sub ha.1).2.2 ha.2
  have diff {a} (ha : a ∈ W) : DifferentiableAt ℝ (fderiv ℝ H) a :=
    ((cross ha).1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have bound (a) (ha : a ∈ W) : ‖fderiv ℝ f a‖ ≤ C * ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg cn (norm_nonneg v)) fun w => ?_
    dsimp [f]
    rw [fderiv_clm_apply (diff ha) (differentiableAt_const _), fderiv_fun_const]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      Pi.zero_apply, zero_apply, ContinuousLinearMap.flip_apply, map_zero, zero_add]
    rw [(cross ha).1.isSymmSndFDerivAt (by simp) w v]
    exact ((cross ha).2 v w hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ck.le (norm_nonneg v)) (norm_nonneg w))
  have cw : Convex ℝ W :=
    (convex_ball x r).inter (convex_halfSpace_gt
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
  have est {a} (ha : a ∈ W) := cw.norm_image_sub_le_of_norm_fderiv_le
    (fun _ ha => (diff ha).clm_apply (differentiableAt_const _)) bound ha (show y ∈ W from ⟨hy, py⟩)
  have tend : Tendsto (fun t => z + t • Pi.single 0 (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    nth_rw 2 [← add_zero z]
    rw [← zero_smul ℝ (Pi.single 0 (1 : ℝ) : V 4)]
    exact tendsto_const_nhds.add
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.smul tendsto_const_nhds))
  rw [mul_right_comm]
  have cf : ContinuousAt f z :=
    ((sub hz).1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (cf.tendsto.comp tend)).norm
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub tend).norm) ?_
  filter_upwards [tend (Metric.isOpen_ball.mem_nhds hz), self_mem_nhdsWithin] with t hu ht
  exact est ⟨hu, show 0 < z 0 + t * _ from
    add_pos_of_nonneg_of_pos pz (mul_pos ht (by simp))⟩

lemma tangential (h : ContDiffAt ℝ 1 H x) (hc : Collar.Cross H x) :
    Tangential H x := by
  obtain ⟨U, hu, C, hC⟩ := both h hc
  exact ⟨U, hu, C, fun y hy z hz py he => hC y hy z hz py (he ▸ py.le)⟩

private def foot (y : V 4) : V 4 := y - Pi.single 0 (y 0)

private lemma foot_zero (y : V 4) : foot y 0 = 0 := by simp [foot]

private lemma tend_foot (hx : x 0 = 0) : Tendsto foot (𝓝 x) (𝓝 x) := by
  have hc : Continuous foot := continuous_id.sub
    ((continuous_single _).comp (continuous_apply _))
  have eq : foot x = x := by simp [foot, hx]
  simpa only [eq] using hc.tendsto x

private lemma decay {f : V 4 → ℝ} (hx : x 0 = 0) (hf : ContDiffAt ℝ 1 f x)
    (hz : ∀ᶠ y in 𝓝 x, y 0 = 0 → f y = 0) :
    f =O[𝓝 x] fun y => y 0 := by
  have t := tend_foot hx
  obtain ⟨C, hC⟩ := ((hf.hasStrictFDerivAt one_ne_zero).isBigO_sub.comp_tendsto
    (tendsto_id.prodMk_nhds t)).bound
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, t.eventually hz] with y h z
  change ‖f y - f (foot y)‖ ≤ C * ‖y - foot y‖ at h
  rwa [z (foot_zero y), sub_zero, foot, sub_sub_cancel, Pi.norm_single] at h

private lemma pd_zero {f : V 4 → ℝ} (hf : ContDiffAt ℝ 1 f x)
    (hz : ∀ᶠ y in 𝓝 x, y 0 = 0 → f y = 0) {i : Fin 4} (hi : i ≠ 0) :
    ∀ᶠ y in 𝓝 x, y 0 = 0 → pd i f y = 0 := by
  filter_upwards [hf.eventually (by decide), hz.eventually_nhds] with y h z h0
  let L := fun t : ℝ => y + t • Pi.single i (1 : ℝ)
  have e : L 0 = y := by simp [L]
  have d : HasDerivAt L (Pi.single i (1 : ℝ)) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add y)
  have g : HasFDerivAt f (fderiv ℝ f y) (L 0) := by
    rw [e]; exact (h.differentiableAt one_ne_zero).hasFDerivAt
  refine (g.comp_hasDerivAt 0 d).unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [d.continuousAt.eventually (e.symm ▸ z)] with _ h
  exact h (by simp [L, h0, Pi.single_eq_of_ne hi.symm])

private lemma pd_decay {F : Mat 4 4 → ℝ} (hx : x 0 = 0) (h : ContDiffAt ℝ 1 H x)
    (hc : Collar.Cross H x) (hf : ContDiffAt ℝ 2 F (H x))
    (hz : ∀ᶠ y in 𝓝 x, y 0 = 0 → (F ∘ H) y = 0) {i : Fin 4} (hi : i ≠ 0) :
    pd i (F ∘ H) =O[𝓝[{y | 0 < y 0}] x] fun y => y 0 := by
  let L (p : Mat 4 4 × Mat 4 4) := fderiv ℝ F p.1 p.2
  let P y := (H y, pd i H y)
  have hL : ContDiffAt ℝ 1 L (P x) :=
    ((hf.fderiv_right le_rfl).comp (P x) contDiffAt_fst).clm_apply contDiffAt_snd
  have hp : Tendsto P (𝓝 x) (𝓝 (P x)) :=
    h.continuousAt.tendsto.prodMk_nhds
      (h.pd i (m := 0) (by decide)).continuousAt
  obtain ⟨U, hu, C, hC⟩ := both h hc
  obtain ⟨K, kpos, hK⟩ := ((hL.hasStrictFDerivAt one_ne_zero).isBigO_sub.comp_tendsto
    (hp.prodMk_nhds (hp.comp (tend_foot hx)))).exists_pos
  have eq : ∀ᶠ y in 𝓝 x, pd i (F ∘ H) y = L (P y) := by
    filter_upwards [h.eventually (by decide),
      h.continuousAt.eventually (hf.eventually (by decide))] with y a b
    exact pd_comp (b.differentiableAt (by decide)) (a.differentiableAt one_ne_zero)
  have zero := pd_zero ((hf.of_le (by decide)).comp x h) hz hi
  refine isBigO_iff.mpr ⟨K * C, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [hu, eq, (tend_foot hx).eventually ((eq.and zero).and hu), hK.bound]
    with y hy ey he hK py
  change ‖L (P y) - L (P (foot y))‖ ≤ K * ‖P y - P (foot y)‖ at hK
  rw [← he.1.1, he.1.2 (foot_zero y), sub_zero, ← ey] at hK
  rw [mul_assoc]
  refine hK.trans (mul_le_mul_of_nonneg_left ?_ kpos.le)
  have b := hC y hy (foot y) he.2 py (foot_zero y).ge
  rw [show y - foot y = Pi.single 0 (y 0) from sub_sub_cancel _ _, Pi.norm_single] at b
  have d := (b.2 (Pi.single i (1 : ℝ)) (Pi.single_eq_of_ne hi.symm _)).2
  rw [Pi.norm_single, norm_one, mul_one] at d
  exact max_le b.1 d

lemma inverse_decay (hx : x 0 = 0) (h : ContDiffAt ℝ 1 H x) (hc : Collar.Cross H x)
    (hd : (H x).det ≠ 0)
    (hz : ∀ᶠ y in 𝓝 x, y 0 = 0 → (H y)⁻¹ 0 0 = 0) :
    let K y := (H y)⁻¹
    (fun y => K y 0 0) =O[𝓝 x] (fun y => y 0) ∧
    ∀ i ≠ 0, (fun y => pd i K y 0 0) =O[𝓝[{y | 0 < y 0}] x] fun y => y 0 := by
  intro K
  have hk : ContDiffAt ℝ 1 K x := h.matrix_inv hd
  refine ⟨decay hx (hk.matrix_elem 0 0) hz, fun i hi => ?_⟩
  have hf : ContDiffAt ℝ 2 (fun z : Mat 4 4 => z⁻¹ 0 0) (H x) :=
    (contDiffAt_id.matrix_inv hd).matrix_elem 0 0
  have eq : (fun y => pd i K y 0 0) =ᶠ[𝓝 x] pd i (fun y => K y 0 0) :=
    (hk.eventually (by decide)).mono fun _ h =>
      (pd_matrix_elem (h.differentiableAt one_ne_zero) 0 0).symm
  exact (eq.filter_mono nhdsWithin_le_nhds).isBigO.trans (pd_decay hx h hc hf hz hi)

end BlackHoleFormation.Endpoint
end

/-!
## Momentum estimates for geodesics tending to Scri

Here we work abstractly with quantities along the geodesic, in boundary
coordinates. Control a modified momentum (scaling just its zeroth component
by the boundary distance). Its logarithmic rate with respect to local time
is bounded. This yields nullity; applied to the full momentum (now that we
know nullity), we also get its limit. The modified momentum remains bounded
away from zero, hence the limit's tangential restriction is nonzero.
-/

section
namespace BlackHoleFormation.Endpoint
open _root_.Set _root_.Filter Topology Asymptotics
open scoped _root_.Matrix Matrix.Norms.Elementwise

variable {I : Set ℝ}

private lemma gronwall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {τ τ' : ℝ → ℝ} {u : ℝ} {f f' : ℝ → E}
    (hi : I.Nonempty) (hc : I.OrdConnected)
    (ht : Tendsto τ (upperEnd I) (𝓝 u))
    (hd : ∀ᶠ t in upperEnd I, HasDerivAt f (f' t) t ∧ f t ≠ 0 ∧
      HasDerivAt τ (τ' t) t ∧ 0 < τ' t)
    (hb : f' =O[upperEnd I] fun t => τ' t * ‖f t‖) :
    ∃ x ≠ 0, Tendsto f (upperEnd I) (𝓝 x) := by
  obtain ⟨C, Cpos, hC⟩ := hb.exists_pos
  obtain ⟨a, ha, h⟩ := (eventually_upperEnd hi).mp (hd.and (hC.bound.and
    ((ht.const_mul C).eventually (Ioo_mem_nhds
      (sub_lt_self _ (show (0 : ℝ) < 1 / 8 by norm_num))
      (lt_add_of_pos_right _ (show (0 : ℝ) < 1 / 8 by norm_num))))))
  let J := I ∩ Ici a
  have aj : a ∈ J := ⟨ha, le_refl a⟩
  have small {s t} (hs : s ∈ J) (ht : t ∈ J) : C * (τ t - τ s) < 1 / 4 := by
    rw [mul_sub]
    linarith only [(h s hs.1 hs.2).2.2.1, (h t ht.1 ht.2).2.2.2]
  have pos {s} (hs : s ∈ J) := norm_pos_iff.mpr (h s hs.1 hs.2).1.2.1
  have gap {s t} (hs : s ∈ J) (ht : t ∈ J) :
      2 * ‖f s‖ * (C * (τ t - τ s)) < ‖f s‖ / 2 := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (small hs ht)
      (mul_pos zero_lt_two (pos hs)))
    ring
  have est {s t} (hs : s ∈ J) (ht : t ∈ J) (le : s ≤ t) :
      ‖f t - f s‖ ≤ 2 * ‖f s‖ * (C * (τ t - τ s)) := by
    have sub := (hc.inter ordConnected_Ici).out hs ht
    have d {x} (hx : x ∈ Icc s t) := h x (sub hx).1 (sub hx).2
    have df {x} (hx : x ∈ Icc s t) := (d hx).1.1.sub_const (f s)
    have dt {x} (hx : x ∈ Icc s t) :=
      (((d hx).1.2.2.1.sub_const (τ s)).const_mul C).const_mul (2 * ‖f s‖)
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
      (fun _ hx => (df hx).continuousAt.continuousWithinAt)
      (fun _ hx => (df (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by simp) (fun _ hx => (dt hx).continuousAt.continuousWithinAt)
      (fun _ hx => (dt (Ico_subset_Icc_self hx)).hasDerivWithinAt) ?_
      (right_mem_Icc.mpr le)
    intro x hx he
    have hx' := Ico_subset_Icc_self hx
    have p := (d hx').1.2.2.2
    have lt := he.trans_lt (gap hs (sub hx'))
    have b : ‖f x‖ < 2 * ‖f s‖ := by
      linarith only [lt, pos hs, norm_sub_norm_le (f x) (f s)]
    apply (d hx').2.1.trans_lt
    rw [Real.norm_of_nonneg (mul_nonneg p.le (norm_nonneg _)), ← mul_assoc, mul_comm]
    exact mul_lt_mul_of_pos_right b (mul_pos Cpos p)
  have both {s} (hs : s ∈ J) : ‖f a‖ / 2 ≤ ‖f s‖ ∧ ‖f s‖ ≤ 2 * ‖f a‖ := by
    have lt := (est aj hs hs.2).trans_lt (gap aj hs)
    have z := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans lt.le))
    constructor <;> linarith only [z.1, z.2, pos aj]
  let := upperEnd_neBot hi
  have late := (upperEnd_mem I).and (upperEnd_ge ha)
  suffices Cauchy (map f (upperEnd I)) by
    obtain ⟨x, hx⟩ := cauchy_iff_exists_le_nhds.mp this
    refine ⟨x, norm_pos_iff.mp ((half_pos (pos aj)).trans_le ?_), hx⟩
    exact ge_of_tendsto (Tendsto.norm hx) (late.mono fun _ h => (both h).1)
  let K := 2 * (2 * ‖f a‖)
  have dist_le {s t} (hs : s ∈ J) (ht : t ∈ J) (le : s ≤ t) :
      dist (f t) (f s) ≤ K * (C * (τ t - τ s)) := by
    have p := (norm_nonneg _).trans (est hs ht le)
    rw [dist_eq_norm]
    exact (est hs ht le).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (both hs).2 zero_lt_two.le)
      (nonneg_of_mul_nonneg_right p (mul_pos zero_lt_two (pos hs)))
  refine cauchy_map_iff.mpr ⟨inferInstance, Metric.uniformity_basis_dist.tendsto_right_iff.mpr ?_⟩
  intro ε he
  have he' : K * (C * (u - u)) < ε := by simpa using he
  have l := ht.comp (tendsto_fst (g := upperEnd I))
  have r := ht.comp (tendsto_snd (f := upperEnd I))
  filter_upwards [tendsto_fst.eventually late, tendsto_snd.eventually late,
    (((l.sub r).const_mul C).const_mul K).eventually (gt_mem_nhds he'),
    (((r.sub l).const_mul C).const_mul K).eventually (gt_mem_nhds he')] with ⟨s, t⟩ hs ht u v
  change dist (f s) (f t) < ε
  rcases le_total s t with le | le
  · rw [dist_comm]; exact (dist_le hs ht le).trans_lt v
  · exact (dist_le ht hs le).trans_lt u

noncomputable section

def quad (k : Mat 4 4) (p : V 4) : ℝ := p ⬝ᵥ (k *ᵥ p)

/-- Weight for normal momentum alone. -/
def weight (y : ℝ) (i : Fin 4) : ℝ := if i = 0 then y else 1

/-- Quantities along an arriving geodesic, as functions of its parameter. -/
structure Orbit where
  τ : ℝ → ℝ
  speed : ℝ → ℝ
  p : ℝ → V 4
  y : ℝ → ℝ
  k : ℝ → Mat 4 4
  D : Fin 4 → ℝ → Mat 4 4
  σ : ℝ → ℝ
  b : ℝ → V 4

namespace Orbit

variable (o : Orbit)

/-- Right hand side of the evolution equation. -/
def dp (t : ℝ) : V 4 := fun i =>
  -(o.σ t * (quad (o.D i t) (o.p t) / 2 + o.b t i * quad (o.k t) (o.p t)))

structure Step (e t : ℝ) : Prop where
  ode : HasDerivAt o.p (o.dp t) t
  dy : HasDerivAt o.y (o.σ t * (o.k t *ᵥ o.p t) 0) t
  dt : HasDerivAt o.τ (o.speed t) t
  nonzero : o.p t ≠ 0
  fast : 0 < o.speed t
  interior : 0 < o.y t
  pos : 0 < o.σ t
  energy : o.σ t * quad (o.k t) (o.p t) = e

/-- Hamiltonian equations along a geodesic reaching the boundary.

* τ : local clock; speed : its derivative
* p : physical covariant momentum
* y : boundary coordinate
* k : inverse conformal metric; D : its derivatives
* σ : Ω²; b : derivatives of log Ω
* e : norm squared in physical metric (nonpositive)
-/
structure Ok (I : Set ℝ) (e : ℝ) : Prop where
  ne : I.Nonempty
  conn : I.OrdConnected
  clock : ∃ u, Tendsto o.τ (upperEnd I) (𝓝 u)
  depth : Tendsto o.y (upperEnd I) (𝓝 0)
  scale : o.σ =O[upperEnd I] fun t => o.y t * o.y t
  fast : (fun t => o.σ t * ‖o.p t‖) =O[upperEnd I] o.speed
  metric i j : (fun t => o.k t i j) =O[upperEnd I] fun _ => (1 : ℝ)
  normal : (fun t => o.k t 0 0) =O[upperEnd I] o.y
  deriv i j k : (fun t => o.D i t j k) =O[upperEnd I] fun _ => (1 : ℝ)
  tangential i : i ≠ 0 → (fun t => o.D i t 0 0) =O[upperEnd I] o.y
  defining i : (fun t => weight (o.y t) i * o.b t i) =O[upperEnd I] fun _ => (1 : ℝ)
  law : ∀ᶠ t in upperEnd I, o.Step e t

/-- Multiply with a bounded coefficient. -/
private lemma coeff {l : Filter ℝ} {a f g : ℝ → ℝ} (ha : a =O[l] fun _ => (1 : ℝ))
    (hf : f =O[l] g) : (fun t => a t * f t) =O[l] g :=
  (ha.mul hf).congr (fun _ => rfl) (fun _ => one_mul _)

private lemma comp_bound (l : Filter ℝ) (p : ℝ → V 4) (i : Fin 4) :
    (fun t => p t i) =O[l] fun t => ‖p t‖ :=
  isBigO_pi.mp (isBigO_refl _ _).norm_right i

local notation "l" => upperEnd I

private abbrev P (t : ℝ) := ‖o.p t‖
private abbrev weighted (t : ℝ) : V 4 := fun i => weight (o.y t) i * o.p t i
private abbrev Q (t : ℝ) := ‖o.weighted t‖

private lemma weighted_normal (I : Set ℝ) :
    (fun t => o.y t * o.p t 0) =O[upperEnd I] o.Q := by
  simpa only [weighted, weight, ↓reduceIte] using comp_bound (upperEnd I) o.weighted 0

private lemma weighted_tangent (I : Set ℝ) {i : Fin 4} (hi : i ≠ 0) :
    (fun t => o.p t i) =O[upperEnd I] o.Q := by
  simpa only [weighted, weight, ite_eq_right hi, one_mul] using comp_bound (upperEnd I) o.weighted i

variable {o} {e : ℝ}

private lemma row_all (o : Orbit) {k : ℝ → Mat 4 4}
    (hk : ∀ i j, (fun t => k t i j) =O[l] fun _ => (1 : ℝ)) (i) :
    (fun t => (k t *ᵥ o.p t) i) =O[l] o.P := by
  exact IsBigO.fun_sum (s := Finset.univ) fun j _ => coeff (hk i j) (comp_bound l o.p j)

private lemma quad_all (o : Orbit) {k : ℝ → Mat 4 4}
    (hk : ∀ i j, (fun t => k t i j) =O[l] fun _ => (1 : ℝ)) :
    (fun t => quad (k t) (o.p t)) =O[l] fun t => o.P t * o.P t := by
  exact IsBigO.fun_sum (s := Finset.univ) fun i _ => (comp_bound l o.p i).mul (o.row_all hk i)

private lemma row_small {k : ℝ → Mat 4 4}
    (hk : ∀ i j, (fun t => k t i j) =O[l] fun _ => (1 : ℝ))
    (h0 : (fun t => k t 0 0) =O[l] o.y) :
    (fun t => (k t *ᵥ o.p t) 0) =O[l] o.Q := by
  change (fun t => ∑ j, k t 0 j * o.p t j) =O[l] o.Q
  refine IsBigO.fun_sum (fun j _ => ?_)
  rcases eq_or_ne j 0 with rfl | ne
  · exact (h0.mul (isBigO_refl _ l)).trans (o.weighted_normal I)
  · exact coeff (hk _ _) (o.weighted_tangent I ne)

private lemma quad_small {k : ℝ → Mat 4 4}
    (hk : ∀ i j, (fun t => k t i j) =O[l] fun _ => (1 : ℝ))
    (h0 : (fun t => k t 0 0) =O[l] o.y) :
    (fun t => quad (k t) (o.p t)) =O[l] fun t => o.P t * o.Q t := by
  change (fun t => ∑ i, o.p t i * (k t *ᵥ o.p t) i) =O[l] _
  refine IsBigO.fun_sum (fun i _ => ?_)
  rcases eq_or_ne i 0 with rfl | ne
  · exact (comp_bound l _ _).mul (row_small hk h0)
  · exact ((o.weighted_tangent I ne).mul (o.row_all hk i)).congr
      (fun _ => rfl) (fun _ => mul_comm ..)

namespace Ok

variable (h : o.Ok I e)
include h

private lemma small_P : (fun t => o.y t * o.P t) =O[l] o.Q := by
  have v : (fun t => o.y t • o.p t) =O[l] o.Q := by
    refine isBigO_pi.mpr fun i => ?_
    rcases eq_or_ne i 0 with rfl | ne
    · exact o.weighted_normal I
    · exact coeff (h.depth.isBigO_one ℝ) (o.weighted_tangent I ne)
  refine (v.norm_left.congr (fun t => ?_) (fun _ => rfl)).of_norm_left
  rw [norm_smul, norm_mul, norm_norm]

private lemma quad_D (i) :
    (fun t => weight (o.y t) i * quad (o.D i t) (o.p t)) =O[l] fun t => o.P t * o.Q t := by
  rcases eq_or_ne i 0 with rfl | ne
  · refine ((isBigO_refl o.y l).mul (o.quad_all (h.deriv 0))).trans ?_
    exact ((isBigO_refl o.P l).mul h.small_P).congr (fun _ => mul_left_comm ..) (fun _ => rfl)
  · simpa only [weight, ite_eq_right ne, one_mul] using
      quad_small (h.deriv i) (h.tangential i ne)

private lemma weight_dp (i) :
    (fun t => weight (o.y t) i * o.dp t i) =O[l] fun t => o.speed t * o.Q t := by
  have a := h.quad_D i
  have b := coeff (h.defining i) (quad_small h.metric h.normal)
  have c := (isBigO_refl o.σ l).mul ((a.const_mul_left (1 / 2 : ℝ)).add b)
  refine IsBigO.trans ?_ (h.fast.mul (isBigO_refl _ _))
  exact c.neg_left.congr (fun t => by rw [dp]; ring) (fun _ => (mul_assoc ..).symm)

private lemma weighted_limit : ∃ x ≠ 0, Tendsto o.weighted l (𝓝 x) := by
  obtain ⟨_, ht⟩ := h.clock
  let err (t) := o.σ t * (o.k t *ᵥ o.p t) 0 * o.p t 0
  let f' (t) (i) := weight (o.y t) i * o.dp t i + if i = 0 then err t else 0
  refine gronwall (f' := f') (τ' := o.speed) h.ne h.conn ht ?_ ?_
  · filter_upwards [h.law] with t s
    refine ⟨hasDerivAt_pi.mpr ?_, ?_, s.dt, s.fast⟩
    · intro i
      rcases eq_or_ne i 0 with rfl | ne
      · unfold f'; rw [ite_eq_left rfl, add_comm]
        exact s.dy.mul (hasDerivAt_pi.mp s.ode _)
      · simpa only [weighted, f', weight, ite_eq_right ne, one_mul, add_zero] using
          hasDerivAt_pi.mp s.ode i
    · intro hz
      apply s.nonzero
      ext i
      have w : weight (o.y t) i ≠ 0 := by
        unfold weight; split
        · exact s.interior.ne'
        · exact one_ne_zero
      exact (mul_eq_zero.mp (congrFun hz i)).resolve_left w
  · refine isBigO_pi.mpr fun i => (h.weight_dp i).add ?_
    rcases eq_or_ne i 0 with rfl | ne
    · refine IsBigO.trans ?_ (h.fast.mul (isBigO_refl _ _))
      exact (((isBigO_refl o.σ l).mul (row_small h.metric h.normal)).mul
        (comp_bound l _ _)).congr (fun _ => rfl) (fun _ => mul_right_comm ..)
    · simp only [ite_eq_right ne]
      exact isBigO_zero _ _

lemma null_energy : e = 0 := by
  obtain ⟨x, _, hx⟩ := h.weighted_limit
  have est := h.scale.mul (quad_small h.metric h.normal)
  have est' : (fun t => o.σ t * quad (o.k t) (o.p t)) =O[l]
      fun t => o.y t * (o.Q t * o.Q t) := by
    refine est.trans ?_
    exact ((isBigO_refl o.y l).mul (h.small_P.mul (isBigO_refl o.Q l))).congr
      (fun _ => by simp only [mul_assoc]) (fun _ => rfl)
  have lim : Tendsto (fun t => o.y t * (o.Q t * o.Q t)) l (𝓝 0) :=
    zero_mul (‖x‖ * ‖x‖) ▸ h.depth.mul (hx.norm.mul hx.norm)
  let := upperEnd_neBot h.ne
  exact tendsto_nhds_unique tendsto_const_nhds
    ((est'.trans_tendsto lim).congr' (h.law.mono fun _ => Step.energy))

private lemma p_limit : ∃ x ≠ 0, Tendsto o.p l (𝓝 x) := by
  obtain ⟨_, ht⟩ := h.clock
  refine gronwall (f' := o.dp) (τ' := o.speed) h.ne h.conn ht
    (h.law.mono fun _ s => ⟨s.ode, s.nonzero, s.dt, s.fast⟩)
    (isBigO_pi.mpr fun i => ?_)
  have eq : (fun t => o.dp t i) =ᶠ[l]
      fun t => -(o.σ t * (1 / 2 * quad (o.D i t) (o.p t))) :=
    h.law.mono fun t s => by
      have hz := (mul_eq_zero.mp (s.energy.trans h.null_energy)).resolve_left s.pos.ne'
      change o.dp t i = _
      rw [dp, hz]; ring
  refine eq.isBigO.trans (IsBigO.trans ?_ (h.fast.mul (isBigO_refl _ _)))
  exact ((isBigO_refl o.σ l).mul
    ((o.quad_all (h.deriv i)).const_mul_left (1 / 2))).neg_left.congr
    (fun _ => rfl) (fun _ => (mul_assoc ..).symm)

/-- Nonzero tangential momentum limit. -/
lemma momentum : ∃ x, Tendsto o.p l (𝓝 x) ∧ ∃ i ≠ 0, x i ≠ 0 := by
  let := upperEnd_neBot h.ne
  obtain ⟨x, _, hx⟩ := h.p_limit
  obtain ⟨_, ne, hw⟩ := h.weighted_limit
  refine ⟨x, hx, ?_⟩
  by_contra! hh
  refine ne (tendsto_nhds_unique hw (tendsto_pi_nhds.mpr fun i => ?_))
  change Tendsto _ _ (𝓝 (0 : ℝ))
  rcases eq_or_ne i 0 with rfl | i0
  · rw [← zero_mul (x 0)]
    exact h.depth.mul (tendsto_pi_nhds.mp hx 0)
  · simpa only [weighted, weight, ite_eq_right i0, one_mul, hh i i0] using tendsto_pi_nhds.mp hx i

end Ok
end Orbit
end
end BlackHoleFormation.Endpoint
end

/-!
## Terminal velocity lemma

A causal geodesic with a boundary endpoint is a blaze (complete, lightlike,
lifted velocity reaching a transverse limit). Plug the collar into the momentum
bounds.
-/

noncomputable section

namespace SmoothBranching.Cau.Plus.Collar
open Collar.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter Topology Asymptotics BlackHoleFormation.Endpoint
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {N : Mfd 4} {c : Collar N}

private lemma Chart.flat {x : N} {e} (he : c.Chart x e) :
    ∃ f : V 4 → ℝ, 0 < f (e x) ∧ ContDiffAt ℝ 1 f (e x) ∧
      ∀ᶠ y in 𝓝 (e x), c.height e y = y 0 * f y := by
  obtain ⟨f, hf, cd, eq⟩ := he.ratio
  refine ⟨f ∘ e.symm, by rwa [Function.comp_apply, e.left_inv he.source],
    (cdAt_iff_contDiffAt (SmoothBranching.flat 4) line).mp
      ((cdAt_iff_source he.one he.source).mp cd), ?_⟩
  rw [← e.map_nhds_eq he.source, eventually_map]
  filter_upwards [eq, e.open_source.eventually_mem he.source] with z hz hs
  simpa only [height, Function.comp_apply, e.left_inv hs] using hz

private lemma Chart.height_bounds {x : N} {e} (he : c.Chart x e) :
    c.height e =O[𝓝 (e x)] (fun y => y 0) ∧
    ∀ i, (fun y => weight (y 0) i * (pd i (c.height e) y / c.height e y))
      =O[𝓝[{y | 0 < y 0}] (e x)] fun _ => (1 : ℝ) := by
  obtain ⟨f, fx, hf, eq⟩ := he.flat
  refine ⟨?_, fun i => ?_⟩
  · refine EventuallyEq.isBigO eq |>.trans ?_
    exact ((isBigO_refl _ _).mul (hf.continuousAt.tendsto.isBigO_one ℝ)).congr
      (fun _ => rfl) (fun _ => mul_one _)
  let δ : ℝ := (Pi.single i 1 : V 4) 0
  have w : Continuous (fun y : V 4 => weight (y 0) i) := by
    unfold weight
    split
    · exact continuous_apply _
    · exact continuous_const
  have co := continuousAt_const (y := δ) |>.add (w.continuousAt.mul
    (((hf.pd i (m := 0) (by decide)).continuousAt).div hf.continuousAt fx.ne'))
  refine EventuallyEq.isBigO ?_ |>.trans
    (co.continuousWithinAt.tendsto.isBigO_one ℝ)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [eq.eventually_nhds, hf.eventually (by decide),
    hf.continuousAt.eventually_ne fx.ne'] with y hy h fy (py : 0 < y 0)
  change _ = δ + weight (y 0) i * (pd i f y / f y)
  rw [pd, EventuallyEq.fderiv_eq hy, fderiv_fun_mul (differentiableAt_apply _ _)
    (h.differentiableAt one_ne_zero), (hasFDerivAt_apply _ _).fderiv, hy.self_of_nhds]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, pd]
  unfold δ weight
  split
  · field_simp
    ring
  · rename_i ne
    rw [Pi.single_eq_of_ne (Ne.symm ne)]
    field_simp
    ring

private lemma Good.face_eq {x : N} {e} (h : c.Good) (he : c.Chart x e) :
    ∀ᶠ y in 𝓝 x, e y 0 = 0 →
      (∃ r : ℝ, c.H e (e y) *ᵥ vel e ⟨y, c.normal y⟩ = Pi.single 0 r) ∧
      (c.H e (e y))⁻¹ 0 0 = 0 := by
  obtain ⟨f, fx, hf, eq⟩ := he.flat
  have tend := e.continuousAt he.source
  filter_upwards [he.side, e.open_source.eventually_mem he.source,
    tend.eventually (hf.eventually (by decide)), tend.eventually eq.eventually_nhds,
    tend.eventually (hf.continuousAt.eventually_ne fx.ne')] with y side src reg eq fy e0
  have hy : y ∈ c.face := ⟨side.1.mpr e0.ge, side.2.not.mpr (not_lt.mpr e0.le)⟩
  let H := c.H e (e y)
  let n := vel e ⟨y, c.normal y⟩
  have g : Lorentz H := h.H_Lorentz he.one hy.1 src
  have b (v) : bil H v n = f (e y) * v 0 := by
    let p := attach e y v
    have ev : vel e p = v := vel_attach he.one src v
    have bv : bil H n (vel e p) = c.dy p :=
      (Mfd.bil_inChart he.one src c.h.mat (c.normal y) p.vec).trans
        (h.bil_normal (p := p) hy.1)
    rw [bil_comm g.isSymm, ← ev, bv, h.dy_eq (p := p) he.one hy.1 src]
    change fderiv ℝ (c.height e) (e y) _ = _
    rw [EventuallyEq.fderiv_eq eq,
      fderiv_fun_mul (differentiableAt_apply _ _) (reg.differentiableAt one_ne_zero),
      (hasFDerivAt_apply _ _).fderiv, e0, zero_smul, zero_add]
    rfl
  refine ⟨⟨f (e y), ?_⟩, ?_⟩
  · ext i
    have := b (Pi.single i 1)
    rw [bil, single_dotProduct, one_mul] at this
    rcases eq_or_ne i 0 with rfl | ne
    · simpa only [Pi.single_eq_same, mul_one] using this
    · simpa only [Pi.single_eq_of_ne ne.symm, mul_zero, Pi.single_eq_of_ne ne] using this
  · have null : bil H n n = 0 := ((h.future y hy).inChart he.one src).null
    have n0 := (mul_eq_zero.mp ((b n).symm.trans null)).resolve_left fy
    have := (b (H⁻¹ *ᵥ Pi.single 0 1)).symm
    rw [bil_raise_left g.isSymm g.det_ne, single_dotProduct, one_mul, n0,
      Matrix.mulVec_single_one] at this
    exact (mul_eq_zero.mp this).resolve_left fy

/-! ## Orbit and Hamilton equation -/

private abbrev track (c : Collar N) (p : Tangent N) (e : CoordChart N)
    (a : V 4) : Orbit :=
  let z t := loc e (c.go p t)
  let k y := (c.H e y)⁻¹
  { τ := fun t => a ⬝ᵥ z t
    speed := fun t => a ⬝ᵥ vel e (c.go p t)
    y := fun t => z t 0
    p := fun t => c.mom e (c.lift p t)
    k := fun t => k (z t)
    D := fun i t => pd i k (z t)
    σ := fun t => c.y (c.go p t) ^ 2
    b := fun t i => pd i (c.height e) (z t) / c.height e (z t) }

private lemma quad_inv {H : Mat 4 4} (hd : Matrix.det H ≠ 0) (v : V 4) :
    quad H⁻¹ (H *ᵥ v) = bil H v v := by
  rw [quad, inv_mulVec_mulVec₀ hd, dotProduct_comm]; rfl

private lemma quad_pd {H : V 4 → Mat 4 4} {x : V 4}
    (h : Coord.IsMetricAt 1 H x) (v : V 4) (i) :
    quad (pd i (fun y => (H y)⁻¹) x) (H x *ᵥ v) = -bil (pd i H x) v v := by
  change bil _ _ _ = _
  rw [pd_matrix_inv (h.contDiffAt.differentiableAt one_ne_zero) h.det_ne, neg_bil]
  have he : (H x)⁻¹ * pd i H x * (H x)⁻¹ = pull (pd i H x) (H x)⁻¹ := by
    rw [pull, h.isSymm.inv.eq]
  rw [he, bil_pull, inv_mulVec_mulVec₀ h.det_ne]

variable {p : Tangent N} {e : CoordChart N} {t : ℝ}

private lemma Good.update (h : c.Good) (he : IsChart N 2 e) (a : V 4)
    (ht : c.live p t) (hb : (c.go p t).base ∈ e.source) (i) :
    (track c p e a).dp t i =
      bil (pd i (c.G e) (loc e (c.go p t))) (vel e (c.go p t)) (vel e (c.go p t)) / 2 := by
  let x := (c.go p t).base
  let v := vel e (c.lift p t)
  have m := h.H_metric he ht.pos_mem hb
  have eq : vel e (c.go p t) = c.Ω x ^ 2 • v := h.vel_go e ht
  change -(c.Ω x ^ 2 * (quad (pd i (fun y => (c.H e y)⁻¹) (e x))
      (c.H e (e x) *ᵥ v) / 2 +
      (pd i (c.height e) (e x) / c.height e (e x)) *
        quad (c.H e (e x))⁻¹ (c.H e (e x) *ᵥ v))) = _
  rw [quad_pd m, quad_inv m.det_ne, height_eq hb, eq, bil_smul_left, bil_smul_right,
    pd, h.dH_eq he ht.pos_mem hb, h.H_eq ht.pos_mem hb, add_bil,
    smul_bil, smul_bil, smul_bil]
  have pos : 0 < c.Ω x := h.Ω_pos ht.pos_mem
  simp only [pd, loc]
  field_simp
  ring

variable [ConnectAPI] [Lor.GeoAPI] [CurvatureAPI]

private lemma Good.track_step (h : c.Good) (he : IsChart N 2 e) (a : V 4)
    (ht : c.live p t) (hb : (c.go p t).base ∈ e.source)
    (hy : 0 < loc e (c.go p t) 0) (fast : 0 < a ⬝ᵥ vel e (c.go p t)) :
    (track c p e a).Step (c.g.normSq p) t := by
  let o := track c p e a
  let x := (c.go p t).base
  let v := vel e (c.lift p t)
  have m := h.H_metric he ht.pos_mem hb
  have e1 : IsChart N 1 e := he.of_le (by decide)
  have dv := h.deriv_loc e1 ht hb
  have vv : o.k t *ᵥ o.p t = v := inv_mulVec_mulVec₀ m.det_ne v
  have eq : vel e (c.go p t) = c.Ω x ^ 2 • v := h.vel_go e ht
  refine ⟨?_, ?_, ?_, ?_, fast, hy, pow_pos (h.Ω_pos ht.pos_mem) 2, ?_⟩
  · refine hasDerivAt_pi.mpr fun i => ?_
    rw [h.update he a ht hb i]
    refine (h.deriv_momentum he ht hb (Pi.single i 1)).congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually_time h.regular,
      ht.continuousAt_path h.regular (e.open_source.mem_nhds hb)] with s hs hb
    change (c.H e (e (c.go p s).base) *ᵥ vel e (c.lift p s)) i = _
    rw [bil_comm (h.G_metric he hs.pos_mem hb).isSymm, bil, single_dotProduct, one_mul,
      h.H_eq hs.pos_mem hb, h.vel_go e hs, Matrix.smul_mulVec, Matrix.mulVec_smul]
    rfl
  · rw [vv]
    rw [eq] at dv
    exact hasDerivAt_pi.mp dv 0
  · exact HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hasDerivAt_pi.mp dv i).const_mul (a i))
  · intro hz
    rw [eq, ← vv, hz, Matrix.mulVec_zero, smul_zero, dotProduct_zero] at fast
    exact lt_irrefl _ fast
  · have en : bil (c.G e (e x)) (vel e (c.go p t)) (vel e (c.go p t)) = c.g.normSq p :=
      (Mfd.bil_inChart e1 hb c.g.mat _ _).trans (ht.normSq_flow h.regular)
    change c.Ω x ^ 2 * quad (c.H e (e x))⁻¹ (c.H e (e x) *ᵥ v) = _
    rw [quad_inv m.det_ne, h.H_eq ht.pos_mem hb, smul_bil, ← en, eq, bil_smul_left, bil_smul_right]

/-! ## Applying the momentum estimate -/

private lemma Good.track_ok (h : c.Good) {x : N} (hx : x ∈ c.face) (he : c.Chart x e)
    (m : Coord.IsMetricAt 1 (c.H e) (e x)) (cross : Cross (c.H e) (e x))
    (hp : p.base ∈ c.P) (hca : c.g.IsCausal p) (ne : p.vec ≠ 0)
    (tend : Tendsto (c.g.pos c.P p) (upperEnd (c.g.life c.P p)) (𝓝 x)) :
    ∃ a : V 4, (track c p e a).Ok (c.g.life c.P p) (c.g.normSq p) := by
  obtain ⟨a, ha⟩ := (h.chart_good he.one hx.1 he.source).exists_temporal
  let o := track c p e a
  let l := upperEnd (c.g.life c.P p)
  let z t := loc e (c.go p t)
  let v t := vel e (c.go p t)
  have life : ∀ᶠ t in l, c.live p t := upperEnd_mem _
  have src := tend.eventually (e.open_source.eventually_mem he.source)
  have tz : Tendsto z l (𝓝 (e x)) := (e.continuousAt he.source).tendsto.comp tend
  have py : ∀ᶠ t in l, 0 < z t 0 :=
    (life.and (tend.eventually he.side)).mono fun _ ht => ht.2.2.mp ht.1.pos_mem
  have tw := tendsto_nhdsWithin_iff.mpr ⟨tz, show ∀ᶠ t in l, z t ∈ {y | 0 < y 0} from py⟩
  have hz : ∀ᶠ y in 𝓝 (e x), y 0 = 0 → (c.H e y)⁻¹ 0 0 = 0 := by
    rw [← e.map_nhds_eq he.source, eventually_map]
    exact (h.face_eq he).mono fun _ h e0 => (h e0).2
  have cd := m.contDiffAt.matrix_inv m.det_ne
  obtain ⟨normal, tan⟩ := inverse_decay (he.zero hx) m.contDiffAt cross m.det_ne hz
  obtain ⟨height, defs⟩ := he.height_bounds
  obtain ⟨C, pos, speed⟩ := ha.eventually_speed
  have tc := h.tendsto_cone he.one hx.1 he.source tend
    (life.mono fun _ ht => h.subset ht.pos_mem)
  have fast : ∀ᶠ t in l, 0 < ‖v t‖ ∧ ‖v t‖ ≤ C * o.speed t := by
    filter_upwards [life, src, (tc.prodMk_nhds tendsto_const_nhds).eventually speed] with t ht hb hs
    refine ⟨norm_pos_iff.mpr (ne_vel he.one hb (ht.flow_vec_ne_zero h.regular ne)),
      hs _ (((c.h.isoEmb_chart₁ he.one).causal_iff hb).mpr ?_)⟩
    rw [← h.same.causal]
    exact ht.isCausal h.regular hca
  refine ⟨a, {
    ne := ⟨0, h.regular.lives_zero hp⟩
    conn := c.g.life_ordConnected _ _
    clock := ⟨_, tendsto_const_nhds.dotProduct tz⟩
    depth := he.zero hx ▸ tendsto_pi_nhds.mp tz 0
    scale := ?_
    fast := ?_
    metric i j := ((cd.continuousAt.tendsto.comp tz).matrix_elem i j).isBigO_one ℝ
    normal := normal.comp_tendsto tz
    deriv i j k := (((cd.pd i (m := 0) (by decide)).continuousAt.tendsto.comp tz).matrix_elem
      j k).isBigO_one ℝ
    tangential i hi := (tan i hi).comp_tendsto tw
    defining i := (defs i).comp_tendsto tw
    law := ?_
  }⟩
  · refine Est.congr ((height.mul height).comp_tendsto tz) ?_
    filter_upwards [src] with t hb
    change c.Ω (c.g.pos c.P p t) ^ 2 = c.height e (z t) * _
    rw [height_eq hb, sq]
  · have sv : v =O[l] o.speed := isBigO_iff.mpr ⟨C, fast.mono fun t ht => ht.2.trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) pos.le)⟩
    have mv := Est.one_l (Est.mv ((m.contDiffAt.continuousAt.tendsto.comp tz).isBigO_one ℝ) sv)
    refine Est.congr mv.norm_left ?_
    filter_upwards [life] with t ht
    change c.y (c.lift p t) ^ 2 * _ = ‖c.H e (z t) *ᵥ vel e (c.go p t)‖
    rw [h.vel_go e ht, Matrix.mulVec_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    rfl
  · filter_upwards [life, src, py, fast] with t ht hb hy s
    exact h.track_step he.chart a ht hb hy (pos_of_mul_pos_right (s.1.trans_le s.2) pos.le)

omit [ConnectAPI] [CurvatureAPI] [Lor.GeoAPI] in
private lemma Good.target_of_limit (h : c.Good) {q : Tangent N} (hx : q.base ∈ c.face)
    (he : c.Chart q.base e) {i : Fin 4} (hi : i ≠ 0) (ne : c.mom e q i ≠ 0)
    {l : Filter ℝ} [l.NeBot] {r : ℝ → Tangent N}
    (tend : Tendsto r l (𝓝 q)) (mem : ∀ᶠ t in l, r t ∈ c.sky) : c.Target q := by
  have hl := h.continuous.coneLimit hx.1 tend.skyBase (mem.mono fun _ h => h.1)
  have ca := hl.causal_of_frequently tend (mem.frequently.mono fun _ h => h.2.causal)
  refine ⟨hx, ⟨ca, ?_, ?_⟩, ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hl.tendsto_bil tend tend) tendsto_const_nhds
      (mem.mono fun _ h => h.2.null)
  · intro hz
    apply ne
    rw [mom, vel, Tangent.coord, hz, Matrix.mulVec_zero, Matrix.mulVec_zero]
    rfl
  · rw [← h.bil_normal hx.1]
    have g := h.continuous.good _ hx.1
    have normal := h.future _ hx
    refine lt_of_le_of_ne (g.bil_causal normal.causal ca) (fun eq => ne ?_)
    obtain ⟨a, _, ea⟩ := g.eq_smul normal.causal normal.ne ca eq
    have vel_eq : vel e q = a • vel e ⟨q.base, c.normal q.base⟩ := by
      rw [vel, Tangent.coord, ea, Matrix.mulVec_smul]; rfl
    obtain ⟨_, eb⟩ := ((h.face_eq he).self_of_nhds (he.zero hx)).1
    rw [mom, vel_eq, Matrix.mulVec_smul, loc, eb, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]

section
omit [ConnectAPI] [CurvatureAPI] [Lor.GeoAPI]

private lemma Sound.metric_chart (h : c.Sound) {x : N} (hx : x ∈ c.face)
    (he : c.Chart x e) : Coord.IsMetricAt 1 (c.H e) (e x) := by
  obtain ⟨_, sub, reg⟩ := h.reg
  exact (reg.isMetricAt (sub hx.1)).inChart he.chart he.source

public lemma Sound.strong (h : c.Sound) : c.Strong := by
  refine ⟨h.toGood, fun x hx => ?_⟩
  obtain ⟨e, he, cross⟩ := h.mixed x hx
  exact ⟨e, he, tangential (h.metric_chart hx he).contDiffAt cross⟩

public lemma sky_upper {I : Set ℝ} (h : Ici 0 ⊆ I) : upperEnd I = atTop := by
  rw [← upperEnd_inter_Ici (h (self_mem_Ici (a := 0))), inter_eq_self_of_subset_right h,
    upperEnd_Ici]

end

public lemma Sound.blaze (sound : c.Sound) (hp : p.base ∈ c.P) (ca : c.g.IsCausal p)
    {x : N} (hx : x ∈ c.face)
    (tend : Tendsto (c.g.pos c.P p) (upperEnd (c.g.life c.P p)) (𝓝 x)) :
    ∃ q, q.base = x ∧ c.Blaze p q := by
  have h := sound.toGood
  let l := upperEnd (c.g.life c.P p)
  have : l.NeBot := upperEnd_neBot ⟨0, h.regular.lives_zero hp⟩
  have ne : p.vec ≠ 0 := by
    intro hz
    have eq (t) : c.g.pos c.P p t = p.base :=
      calc _ = (c.g.flow c.P ⟨p.base, 0⟩ t).base := by rw [← hz]
           _ = _ := congrArg Tangent.base (h.regular.flow_zero_vec hp t)
    exact hx.2 ((tendsto_nhds_unique (tend.congr eq) tendsto_const_nhds).symm ▸ hp)
  obtain ⟨e, he, cross⟩ := sound.mixed x hx
  have m := sound.metric_chart hx he
  obtain ⟨a, ok⟩ := h.track_ok hx he m cross hp ca ne tend
  have ray : p ∈ c.rays := ⟨hp, ca, ok.null_energy, ne⟩
  have life : ∀ᶠ t in l, c.live p t := upperEnd_mem _
  have mem := life.mono fun _ ht => h.rays_sky (h.lift_mem ray ht)
  obtain ⟨P, tP, i, hi, nz⟩ := ok.momentum
  let q := attach e x ((c.H e (e x))⁻¹ *ᵥ P)
  have vq := vel_attach he.one he.source ((c.H e (e x))⁻¹ *ᵥ P)
  have eq : c.mom e q = P := by rw [mom, vq]; exact mulVec_inv_mulVec₀ m.det_ne P
  have limit : Tendsto (c.lift p) l (𝓝 q) := by
    refine (Tangent.tendsto_iff_chart he.one (show q.base ∈ _ from he.source)).mpr ⟨tend, ?_⟩
    change Tendsto _ _ (𝓝 (vel e q))
    rw [vq]
    refine ((((m.contDiffAt.matrix_inv m.det_ne).continuousAt.comp
      (e.continuousAt he.source)).tendsto.comp tend).matrix_mulVec tP).congr' ?_
    filter_upwards [mem, tend.eventually (e.open_source.eventually_mem he.source)] with t ht hb
    exact inv_mulVec_mulVec₀ (h.H_Lorentz he.one ht.1 hb).det_ne _
  have tar := h.target_of_limit (q := q) hx he hi (by rwa [eq]) limit mem
  obtain ⟨_, _, _, hu, _, _, trap⟩ := h.trap tar univ_mem
  obtain ⟨t, ht, ent⟩ := (life.and ((tendsto_nhdsWithin_iff.mpr ⟨limit, mem⟩).eventually hu)).exists
  obtain ⟨_, _, b⟩ := trap.blaze h ray ht ent
  refine ⟨q, rfl, ray, b.live, tar, ?_⟩
  rw [← sky_upper (I := c.g.life c.P p) b.live]
  exact limit

end SmoothBranching.Cau.Plus.Collar

end

end OAI.MathematicalPhysics.VacuumCollapse
