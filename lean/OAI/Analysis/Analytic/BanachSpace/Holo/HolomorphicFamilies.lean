module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Banach-space holomorphy

Holomorphic = complex Fréchet differentiable on an open set.

* Locally bounded and holomorphic on lines suffices.
* Three-point test. A convenient way to prove holomorphy preserved
  under various operations, including bounded pointwise limits and
  dominated Bochner integrals (without any operator-norm measurability
  requirement on derivatives).
* In particular the Fréchet derivative itself is holomorphic.
* Smoothness, with dimension-free factorial jet bounds by Cauchy estimates.

We use these e.g. for Volterra equations.
-/

open OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Analytic

@[expose] public noncomputable section

open Set _root_.MeasureTheory Filter Metric
open scoped Topology ContDiff

namespace BanachSpace.Holo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {f : E → F} {x y : E} {R M : ℝ} {S : Set E}

/-! ## Schwarz estimates -/

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
private theorem maps_double (hR : 0 < R) (hM : ∀ z ∈ ball x R, ‖f z‖ ≤ M) :
    MapsTo f (ball x R) (closedBall (f x) (2 * M)) := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hM _ hz) (hM _ (mem_ball_self hR)))

theorem dist_le (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball x R))
    (hM : ∀ z ∈ ball x R, ‖f z‖ ≤ M) (hy : y ∈ ball x R) :
    dist (f y) (f x) ≤ (2 * M / R) * dist y x :=
  Complex.dist_le_div_mul_dist_of_mapsTo_ball hd (maps_double hR hM) hy

theorem norm_fderiv_le (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball x R))
    (hM : ∀ y ∈ ball x R, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ 2 * M / R :=
  Complex.norm_fderiv_le_div_of_mapsTo_ball hf (maps_double hR hM) hR

theorem norm_dslope_le {f : ℂ → F} {x y} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball x R))
    (hM : ∀ z ∈ ball x R, ‖f z‖ ≤ M) (hy : y ∈ ball x R) :
    ‖dslope f x y‖ ≤ 2 * M / R :=
  Complex.norm_dslope_le_div_of_mapsTo_ball hd (maps_double hR hM) hy

theorem dist_dslope_le [CompleteSpace F] {f : ℂ → F} {x y} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball x R))
    (hM : ∀ z ∈ ball x R, ‖f z‖ ≤ M) (hy : y ∈ ball x R) :
    dist (dslope f x y) (dslope f x x) ≤ (2 * (2 * M / R) / R) * dist y x :=
  dist_le hR ((Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).mpr hd)
    (fun _ => norm_dslope_le hR hd hM) hy

/-! ## Testing on complex lines -/

variable [CompleteSpace F]

/-- First-order Taylor estimate on a line by applying Schwarz twice. -/
private theorem line_estimate (hR : 0 < R)
    (hd : ∀ v (t : ℂ), x + t • v ∈ ball x R →
      DifferentiableAt ℂ (fun z : ℂ => f (x + z • v)) t)
    (hM : ∀ z ∈ ball x R, ‖f z‖ ≤ M) (v : E) :
    ‖lineDeriv ℂ f x v‖ ≤ 2 * M / R * ‖v‖ ∧
      (‖v‖ < R → ‖f (x + v) - f x - lineDeriv ℂ f x v‖ ≤ 4 * M / R ^ 2 * ‖v‖ ^ 2) := by
  by_cases hv : v = 0
  · simp [hv, lineDeriv_zero]
  let r := R / ‖v‖
  let g (z : ℂ) := f (x + z • v)
  have hv' := norm_pos_iff.mpr hv
  have hr := div_pos hR hv'
  have hball (z : ℂ) (hz : z ∈ ball 0 r) : x + z • v ∈ ball x R := by
    rw [mem_ball, dist_zero_right] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (lt_div_iff₀ hv').mp hz
  have hg : DifferentiableOn ℂ g (ball 0 r) :=
    fun z hz => (hd v z (hball z hz)).differentiableWithinAt
  have hm z (hz : z ∈ ball 0 r) : ‖g z‖ ≤ M := hM _ (hball z hz)
  have he : dslope g 0 0 = lineDeriv ℂ f x v := dslope_same g 0
  constructor
  · rw [← he]
    exact (norm_dslope_le hr hg hm (mem_ball_self hr)).trans_eq (by field_simp)
  intro hv
  have h1 : (1 : ℂ) ∈ ball 0 r := by simpa [r] using (one_lt_div hv').mpr hv
  have h := dist_dslope_le hr hg hm h1
  have he' : dslope g 0 1 = f (x + v) - f x := by
    simp [dslope_of_ne, slope, g]
  rw [he, he', dist_eq_norm, dist_zero_right, norm_one, mul_one] at h
  exact h.trans_eq (by field_simp; ring)

omit [NormedSpace ℂ F] [CompleteSpace F] in
private theorem isLittleO_sq {G : Type*} [NormedAddCommGroup G] {g : G → F}
    (h : ∀ᶠ t in 𝓝 0, ‖g t‖ ≤ M * ‖t‖ ^ 2) :
    g =o[𝓝 0] (fun t => t) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hsmall : ∀ᶠ t : G in 𝓝 0, M * ‖t‖ < ε :=
    (continuous_const.mul continuous_norm).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [h, hsmall] with t ht hs
  rw [sq, ← mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))

/-- The directional derivative satisfies the midpoint identity, as follows by
applying a uniform Taylor estimate at `x + t • u` in the two directions `±t • v`. -/
private theorem line_midpoint (hR : 0 < R)
    (hd : ∀ y v (t : ℂ), y + t • v ∈ ball x R →
      DifferentiableAt ℂ (fun z : ℂ => f (y + z • v)) t)
    (hM : ∀ z ∈ ball x R, ‖f z‖ ≤ M) (u v : E) :
    lineDeriv ℂ f x (u + v) - lineDeriv ℂ f x u +
      (lineDeriv ℂ f x (u - v) - lineDeriv ℂ f x u) = 0 := by
  let g (w : E) (t : ℂ) := f (x + t • w)
  have hg (w) : HasDerivAt (g w) (lineDeriv ℂ f x w) 0 :=
    (hd x w 0 (by simpa using hR)).hasDerivAt
  refine (((hg _).sub (hg u)).add ((hg _).sub (hg u))).unique ?_
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  let C := 4 * M / (R / 2) ^ 2
  apply isLittleO_sq (M := 2 * C * ‖v‖ ^ 2)
  have small (w : E) : ∀ᶠ t : ℂ in 𝓝 0, ‖t • w‖ < R / 2 :=
    (tendsto_id.smul_const w).norm.eventually (gt_mem_nhds (by simpa using half_pos hR))
  filter_upwards [small u, small v] with t htu htv
  simp only [Pi.add_apply, Pi.sub_apply, g, zero_smul, add_zero, sub_self, zero_add, smul_zero,
    sub_zero, smul_add, smul_sub]
  rw [sub_eq_add_neg (t • u), ← add_assoc x, ← add_assoc x]
  let y := x + t • u
  rw [show ‖t • u‖ = dist y x by rw [dist_eq_norm, add_sub_cancel_left]] at htu
  have hb : ball y (R / 2) ⊆ ball x R := by
    intro z hz
    exact (dist_triangle z y x).trans_lt ((add_lt_add hz htu).trans_eq (add_halves _))
  have ht := line_estimate (x := y) (half_pos hR)
    (fun w s hs => hd y w s (hb hs)) (fun _ hz => hM _ (hb hz))
  have hneg := (ht (-(t • v))).2 (by simpa using htv)
  rw [lineDeriv_neg, norm_neg] at hneg
  have h := (norm_add_le ..).trans (add_le_add ((ht _).2 htv) hneg)
  rw [sub_add_sub_comm, add_neg_cancel, sub_zero, norm_smul] at h
  exact h.trans_eq (by dsimp [C]; ring)

/-- Locally bounded plus holomorphic on complex lines implies holomorphic. -/
theorem differentiableOn_of_lines (hS : IsOpen S)
    (hd : ∀ y v (t : ℂ), y + t • v ∈ S →
      DifferentiableAt ℂ (fun z : ℂ => f (y + z • v)) t)
    (hb : ∀ x ∈ S, ∃ M, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M) :
    DifferentiableOn ℂ f S := by
  intro x hx
  obtain ⟨M, hM⟩ := hb x hx
  obtain ⟨R, hR, hr⟩ := Metric.mem_nhds_iff.mp (hM.and (hS.mem_nhds hx))
  have hm := line_midpoint (x := x) hR (fun y v t ht => hd y v t (hr ht).2)
    (fun _ hz => (hr hz).1)
  have hadd (u v : E) : lineDeriv ℂ f x (u + v) = lineDeriv ℂ f x u + lineDeriv ℂ f x v := by
    have h := hm (u + v) (u - v)
    rw [show u + v + (u - v) = (2 : ℂ) • u by rw [two_smul]; abel,
        show u + v - (u - v) = (2 : ℂ) • v by rw [two_smul]; abel,
        lineDeriv_smul, lineDeriv_smul, sub_add_sub_comm, sub_eq_zero, ← smul_add,
        ← two_smul ℂ] at h
    exact (smul_right_inj (by norm_num : (2 : ℂ) ≠ 0)).mp h.symm
  have he := line_estimate (x := x) hR (fun v t ht => hd x v t (hr ht).2)
    (fun _ hz => (hr hz).1)
  let L : E →ₗ[ℂ] F := { toFun := _, map_add' := hadd, map_smul' := fun _ _ => lineDeriv_smul }
  refine DifferentiableAt.differentiableWithinAt
    ⟨L.mkContinuous _ (fun v => (he v).1), hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
  apply isLittleO_sq (M := 4 * M / R ^ 2)
  filter_upwards [ball_mem_nhds (0 : E) hR] with v hv using (he v).2 (by simpa using hv)

/-! ## A three-point test

To show that a function `f` is holomorphic, it suffices to provide a bound `M`
and check it against **three-point tests** as follows.

Take any linear combination at three sites. Suppose that for every
holomorphic `g` of size ≤ `B`, this combination has norm ≤ `K * B`. We want
the same bound `K * M` on our function. It's OK to pick a different target
Banach space for `g`.

Why does this suffice? By Schwarz estimates applied twice, the test
controls differences of slopes on a complex line, so gives a Cauchy condition.
And of course we also get boundedness.

This is convenient for showing holomorphy of limits, integrals or functions
into function spaces, because these are simple inequalities to pass through.
-/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

variable (G) in
/-- Three-point combinations satisfy the same norm bounds as
for bounded holomorphic functions (valued in `G`). -/
def Tested (f : E → F) (S : Set E) (M : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ a b c : ℂ, ∀ K : ℝ, 0 ≤ K →
    (∀ (g : E → G) (B : ℝ), DifferentiableOn ℂ g S → (∀ u ∈ S, ‖g u‖ ≤ B) →
      ‖a • g x + b • g y + c • g z‖ ≤ K * B) →
    ‖a • f x + b • f y + c • f z‖ ≤ K * M

variable [CompleteSpace G]

omit [CompleteSpace F] in
private theorem dist_slope (g : ℂ → F) (t u v : ℂ) :
    dist (slope g t u) (slope g t v) =
    ‖(u - t)⁻¹ • g u + (-(v - t)⁻¹) • g v + ((v - t)⁻¹ - (u - t)⁻¹) • g t‖ := by
  rw [dist_eq_norm, slope_def_module, slope_def_module, smul_sub, smul_sub, neg_smul, sub_smul]
  congr 1
  abel

omit [CompleteSpace F] in
private theorem Tested.compare (h : Tested G f S M)
    {L : ℂ → E} (hL : Differentiable ℂ L)
    {t} (hr : 0 < R) (hb : MapsTo L (ball t R) S)
    {u v} (hu : u ∈ ball t R) (hv : v ∈ ball t R) (hu' : u ≠ t) (hv' : v ≠ t) :
    dist (slope (f ∘ L) t u) (slope (f ∘ L) t v) ≤
      4 / R ^ 2 * (dist u t + dist v t) * M := by
  rw [dist_slope]
  refine h _ (hb hu) _ (hb hv) _ (hb (mem_ball_self hr)) _ _ _ _ (by positivity) ?_
  intro g B hg hm
  have hd := hg.comp hL.differentiableOn hb
  have b : ∀ s ∈ ball t R, ‖(g ∘ L) s‖ ≤ B := fun _ hs => hm _ (hb hs)
  refine (dist_slope (g ∘ L) t u v).symm.trans_le ?_
  rw [← dslope_of_ne _ hu', ← dslope_of_ne _ hv']
  exact (dist_triangle_right _ _ _).trans
    ((add_le_add (dist_dslope_le hr hd b hu) (dist_dslope_le hr hd b hv)).trans_eq (by ring))

theorem Tested.differentiableOn (h : Tested G f S M) (hS : IsOpen S) :
    DifferentiableOn ℂ f S := by
  apply differentiableOn_of_lines hS
  · intro y v t ht
    let L (z : ℂ) := y + z • v
    have hL : Differentiable ℂ L := (differentiable_const _).add
      (differentiable_id.smul (differentiable_const _))
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (hS.preimage hL.continuous) t ht
    suffices Cauchy (map (slope (f ∘ L) t) (𝓝[≠] t)) by
      obtain ⟨_, hd⟩ := cauchy_iff_exists_le_nhds.mp this
      exact (hasDerivAt_iff_tendsto_slope.mpr hd).differentiableAt
    rw [cauchy_map_iff, tendsto_uniformity_iff_dist_tendsto_zero]
    have lim : Tendsto (dist · t) (𝓝[≠] t) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (tendsto_id.mono_left nhdsWithin_le_nhds)
    have d := (((lim.comp tendsto_fst).add (lim.comp tendsto_snd)).const_mul
      (4 / r ^ 2)).mul_const M
    rw [add_zero, mul_zero, zero_mul] at d
    refine ⟨inferInstance, squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ d⟩
    have ev : ∀ᶠ z in 𝓝[≠] t, z ∈ ball t r ∧ z ≠ t :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
    filter_upwards [tendsto_fst.eventually ev, tendsto_snd.eventually ev]
      with z hu hv using h.compare hL hr hb hu.1 hv.1 hu.2 hv.2
  · intro x hx
    refine ⟨M, ?_⟩
    filter_upwards [hS.mem_nhds hx] with z hz
    have e := h z hz z hz z hz 1 0 0 1 zero_le_one
    simp only [one_smul, zero_smul, add_zero, one_mul] at e
    exact e fun _ _ _ hb => hb z hz

/-! ## Pointwise limits and dominated integration -/

/-- Convergence need not be uniform, given uniform bounds. -/
theorem differentiableOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → E → F} {g : E → F} (hS : IsOpen S)
    (hf : ∀ᶠ i in l, DifferentiableOn ℂ (f i) S)
    (hb : ∀ᶠ i in l, ∀ z ∈ S, ‖f i z‖ ≤ M)
    (hc : ∀ z ∈ S, Tendsto (f · z) l (𝓝 (g z))) :
    DifferentiableOn ℂ g S := by
  refine Tested.differentiableOn (G := F) (M := M) ?_ hS
  intro x hx y hy z hz a b c K _ H
  apply le_of_tendsto ((((hc x hx).const_smul a).add ((hc y hy).const_smul b)).add
    ((hc z hz).const_smul c)).norm
  filter_upwards [hf, hb] with i hi hM using H _ _ hi hM

/-- Holomorphic dependence under a dominated integral. -/
theorem differentiableOn_integral {α : Type*} [MeasurableSpace α]
    [NormedSpace ℝ F] {μ : Measure α} {g : E → α → F} {B : α → ℝ}
    (hS : IsOpen S)
    (hd : ∀ᵐ s ∂μ, DifferentiableOn ℂ (fun x => g x s) S)
    (hi : ∀ x ∈ S, Integrable (g x) μ)
    (hb : ∀ᵐ s ∂μ, ∀ x ∈ S, ‖g x s‖ ≤ B s) (hB : Integrable B μ) :
    DifferentiableOn ℂ (fun x => ∫ s, g x s ∂μ) S := by
  refine Tested.differentiableOn (G := F) (M := ∫ s, B s ∂μ) ?_ hS
  intro x hx y hy z hz a b c K _ H
  have ha : Integrable (fun s => a • g x s) μ := (hi x hx).smul a
  have ha' : Integrable (fun s => b • g y s) μ := (hi y hy).smul b
  have hc : Integrable (fun s => c • g z s) μ := (hi z hz).smul c
  rw [← integral_smul, ← integral_smul, ← integral_smul,
    ← integral_add' ha ha', ← integral_add (ha.add ha') hc, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hB.const_mul K)
  filter_upwards [hd, hb] with s hs bm using H _ _ hs bm

/-! ## Higher derivatives

To test the derivative, spend half the radius. The combination of
derivatives is the derivative of the combination on translated
points. Use the test on the translate and differentiate by Schwarz.
-/

omit [CompleteSpace F] in
private theorem tested_fderiv (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball x R))
    (hM : ∀ y ∈ ball x R, ‖f y‖ ≤ M) :
    Tested F (fderiv ℂ f) (ball x (R / 2)) (2 * M / (R / 2)) := by
  intro u hu v hv w hw a b c K _ H
  let S := ball (0 : E) (R / 2)
  let g (y z : E) := f (y + z)
  let h (z : E) := a • g u z + b • g v z + c • g w z
  have add {y z} (hy : y ∈ ball x (R / 2)) (hz : z ∈ S) : y + z ∈ ball x R := by
    rw [← add_halves R, ← add_zero x]
    exact (dist_add_add_le ..).trans_lt (add_lt_add hy hz)
  have dg {y z} (hy : y ∈ ball x (R / 2)) (hz : z ∈ S) :
      HasFDerivAt (g y) (fderiv ℂ f (y + z)) z :=
    (hf.differentiableAt (isOpen_ball.mem_nhds (add hy hz))).hasFDerivAt.comp z
      ((hasFDerivAt_id _).const_add _)
  have dh {z} (hz : z ∈ S) :
      HasFDerivAt h
        (a • fderiv ℂ f (u + z) + b • fderiv ℂ f (v + z) + c • fderiv ℂ f (w + z)) z :=
    (((dg hu hz).const_smul a).add ((dg hv hz).const_smul b)).add ((dg hw hz).const_smul c)
  have hm z (hz : z ∈ S) : ‖h z‖ ≤ K * M :=
    H (fun y => g y z) M
      (hf.comp (differentiableOn_id.add_const _) (fun _ hy => add hy hz))
      (fun _ hy => hM _ (add hy hz))
  have hr := half_pos hR
  have d := norm_fderiv_le hr (fun _ hz => (dh hz).differentiableAt.differentiableWithinAt) hm
  rw [(dh (mem_ball_self hr)).fderiv, add_zero, add_zero, add_zero] at d
  exact d.trans_eq (by ring)

theorem differentiableOn_fderiv (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) :
    DifferentiableOn ℂ (fderiv ℂ f) S := by
  intro x hx
  have hn := hS.mem_nhds hx
  have hc := (hf.continuousOn.continuousAt hn).norm.eventually
    (ge_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hc.and hn)
  have hd := (tested_fderiv hr (hf.mono (fun _ hy => (h hy).2))
    (fun _ hy => (h hy).1)).differentiableOn isOpen_ball
  exact (hd.differentiableAt (ball_mem_nhds _ (half_pos hr))).differentiableWithinAt

private theorem after_fderiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S)
    (L : (E →L[ℂ] F) ≃ₗᵢ[ℂ] Y) :
    DifferentiableOn ℂ (L ∘ fderiv ℂ f) S :=
  L.differentiable.comp_differentiableOn (differentiableOn_fderiv hS hf)

theorem differentiableOn_iteratedFDeriv (hS : IsOpen S) (hf : DifferentiableOn ℂ f S)
    (k : ℕ) :
    DifferentiableOn ℂ (iteratedFDeriv ℂ k f) S := by
  induction k with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact (LinearIsometryEquiv.differentiable _).comp_differentiableOn hf
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact after_fderiv hS ih _

theorem contDiffOn (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) :
    ContDiffOn ℂ ∞ f S :=
  contDiffOn_of_differentiableOn (fun m _ =>
    (differentiableOn_iteratedFDeriv hS hf m).congr (iteratedFDerivWithin_of_isOpen _ hS))

private theorem shrunk {r} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball x R))
    (hM : ∀ y ∈ ball x R, ‖f y‖ ≤ M)
    (k : ℕ) {y} (hy : dist y x + k * r < R) :
    ‖iteratedFDeriv ℂ k f y‖ ≤ (2 / r) ^ k * M := by
  induction k generalizing y with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
    apply hM _; simpa [mem_ball] using hy
  | succ k ih =>
    push_cast at hy
    rw [add_mul, one_mul] at hy
    have hstep z (hz : z ∈ ball y r) : dist z x + k * r < R := by
      rw [mem_ball] at hz
      linarith [dist_triangle z y x]
    have hs : ball y r ⊆ ball x R := fun z hz =>
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (hstep z hz)
    have hd := differentiableOn_iteratedFDeriv isOpen_ball (hf.mono hs) k
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      LinearIsometryEquiv.norm_map, pow_succ]
    exact (norm_fderiv_le hr hd (fun z hz => ih (hstep z hz))).trans_eq (by ring)

/-- A dimension-free Cauchy bound. -/
theorem norm_iteratedFDeriv_le (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball x R))
    (hM : ∀ y ∈ ball x R, ‖f y‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℂ k f x‖ ≤ (2 * (k + 1 : ℝ) / R) ^ k * M := by
  have h : (0 : ℝ) < k + 1 := by positivity
  rw [mul_div_assoc, ← inv_div R, ← div_eq_mul_inv]
  refine shrunk (div_pos hR h) hf hM k ?_
  rw [dist_self, zero_add, ← mul_div_assoc, div_lt_iff₀ h]
  linarith

/-- Cauchy estimate after real restriction and postcomposition by contractions. -/
theorem real_cauchy [NormedSpace ℝ E] [NormedSpace ℝ F]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {L : A →L[ℝ] E} {P : F →L[ℝ] B} (hL : ‖L‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    {a : A} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball (L a) R))
    (hM : ∀ y ∈ ball (L a) R, ‖f y‖ ≤ M)
    (k : ℕ) :
    ‖iteratedFDeriv ℝ k (P ∘ f ∘ L) a‖ ≤ (2 * (k + 1 : ℝ) / R) ^ k * M := by
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)
  have hat := ((contDiffOn isOpen_ball hf).contDiffAt (ball_mem_nhds _ hR)).of_le hk
  have h := hat.restrict_scalars ℝ
  rw [P.iteratedFDeriv_comp_left (h.comp a L.contDiff.contDiffAt) le_rfl]
  refine (P.norm_compContinuousMultilinearMap_le _).trans ?_
  apply (mul_le_of_le_one_left (norm_nonneg _) hP).trans
  change ‖iteratedFDeriv ℝ k (fun x => f (L x)) a‖ ≤ _
  rw [iter_precomp L h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  apply (mul_le_of_le_one_right (norm_nonneg _)
    (by simpa using pow_le_one₀ (norm_nonneg L) hL (n := k))).trans
  rw [← hat.restrictScalars_iteratedFDeriv, Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars]
  exact norm_iteratedFDeriv_le hR hf hM k

end BanachSpace.Holo

end

end OAI.Analysis.Analytic
