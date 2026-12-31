module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Frame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Normal charts under boosts

`Boost.stable` gives precompactness of the normalized normal-coordinate
metrics under bounded frames, even allowing unbounded boosts (cf. (T3b)).
Assume local smooth convergence of the metrics in the original normal
coordinates. For a frame `A` of scale `s`, let `L` be the unit covector in
the direction of its time row. The radial identity allows replacing
`L(x) A v`, inside the metric deviation (from central value) at `A x`, by

    L(x) A v - L(v) A x.

This difference (see `D`, `action`) is `O(s)` since it's spatial. Thus,
multiplying the normalized deviation by `L(x)^2`, we get smooth
precompactness. The existing smooth division calculus now gets us the desired
result, losing two derivatives. No explicit boost decomposition needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

public lemma spread {ι Y : Type*} [TopologicalSpace Y] {l : Filter ι}
    {x : Y} {p : ι × Y → Prop} (h : ∀ᶠ a in l ×ˢ 𝓝 x, p a) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ a in l ×ˢ 𝓝 y, p a := by
  obtain ⟨q, q', r, r', s⟩ := eventually_prod_iff.mp h
  exact r'.eventually_nhds.mono fun _ t => eventually_prod_iff.mpr ⟨q, q', r, t, s⟩

namespace Boost
open SmoothBranching SmoothBranching.Extensions

/-! ## Dividing out a varying linear form -/

section
open SmoothBranching.Division

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E →L[ℝ] ℝ}

lemma drop (hne : f ≠ 0) {g : E → F} {x : E} (dg : DifferentiableAt ℝ g x) :
    quot f (fun y => f y • g y) x = g x := by
  by_cases hz : f x = 0
  · apply quot_eq hz (by rwa [f.hasFDerivAt.fderiv])
    intro v
    rw [(f.hasFDerivAt.fun_smul dg.hasFDerivAt).fderiv, f.hasFDerivAt.fderiv]
    simp [hz]
  · exact smul_right_injective F hz (smul_quot (by simp [hz]))

lemma zero (hne : f ≠ 0) : quot f (fun _ => (0 : F)) = fun _ => 0 := by
  funext x
  simpa using drop hne (differentiableAt_const (x := x) (0 : F))

variable [CompleteSpace E] [CompleteSpace F] {ι : Type} {l : Filter ι} [l.NeBot]
  {u : ι → E →L[ℝ] ℝ}

lemma divide {n : ℕ∞ω} (hn : n ≤ ∞) (hu : Tendsto u l (𝓝 f)) (hne : f ≠ 0)
    {g : ι → E → F} {k : E → F} {x : E}
    (dg : ∀ᶠ p in l ×ˢ 𝓝 x, DifferentiableAt ℝ (g p.1) p.2)
    (h : ∀ᶠ y in 𝓝 x, TendsCAt (n+1) l (fun i z => u i z • g i z) k y) :
    ∀ᶠ y in 𝓝 x, TendsCAt n l g (quot f k) y := by
  filter_upwards [spread dg, h.eventually_nhds] with y dg h
  refine (((tendsCAt_const hu).clm_apply tendsCAt_id).quot h.self_of_nhds hn
    (fun _ => by rwa [f.hasFDerivAt.fderiv])
    (.of_forall fun p e => by rw [e, zero_smul]) ?_).congr ?_ .rfl
  · filter_upwards [h] with y hy hz
    obtain ⟨q, q', t, -, e, d, -⟩ :=
      ((tendsCAt_const hu (x := y) (n := 1)).clm_apply tendsCAt_id).section_exists le_rfl
        (by rwa [f.hasFDerivAt.fderiv])
    have t := t.tendsto
    rw [e.self_of_nhds] at t
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hy.tendsto.comp (tendsto_fst.prodMk t)).comp (tendsto_id.prodMk tendsto_const_nhds))
      tendsto_const_nhds (d.curry.mono fun i hi => by
        change u i (q i _) • _ = _
        rw [hi.self_of_nhds, hz, zero_smul])
  · filter_upwards [dg, tendsto_fst.eventually (hu.eventually_ne hne)] with p hp ne
    exact drop ne hp

end

/-! ## Precompactness by normalization -/

section

variable {ι Y : Type*} {u : Ultrafilter ι} [NormedAddCommGroup Y] [ProperSpace Y] {a : ι → Y}

public lemma limit {b : ℝ} (h : ∀ᶠ i in u, ‖a i‖ ≤ b) : ∃ y, Tendsto a u (𝓝 y) := by
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : Y) b).ultrafilter_le_nhds' (u.map a)
    (h.mono fun _ hi => mem_closedBall_zero_iff.mpr hi)
  exact ⟨y, hy⟩

public lemma compactness [NormedSpace ℝ Y]
    (h : ∀ (r : ι → ℝ), Tendsto r u (𝓝 0) → ∀ y, Tendsto (fun i => r i • a i) u (𝓝 y) → y = 0) :
    ∃ y, Tendsto a u (𝓝 y) := by
  by_contra fail
  have t : Tendsto (fun i => ‖a i‖) u atTop :=
    tendsto_atTop.mpr fun _ => Ultrafilter.frequently_iff_eventually.mp fun e =>
      fail (limit (e.mono fun _ hi => le_of_not_ge hi))
  have n : ∀ᶠ i in u, ‖‖a i‖⁻¹ • a i‖ = 1 := by
    filter_upwards [t.eventually (eventually_gt_atTop 0)] with i hi
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hi.ne']
  obtain ⟨y, ty⟩ := limit (n.mono fun _ hi => hi.le)
  have : ‖y‖ = 1 := tendsto_nhds_unique_of_eventuallyEq ty.norm tendsto_const_nhds n
  simp [h _ t.inv_tendsto_atTop _ ty] at this

end

/-! ## The transverse matrix -/

abbrev Form := X →L[ℝ] ℝ

def row (A : Matrix4) : Form :=
  (ContinuousLinearMap.proj 0).comp (LinearMap.toContinuousLinearMap (mulVecLin A))

def L (A : Matrix4) : Form := ‖row A‖⁻¹ • row A

def D (A : Matrix4) (s : ℝ) : X →L[ℝ] Matrix4 :=
  let R := LinearMap.toMatrix'.toLinearMap.comp
    ((LinearMap.smulRightₗ (L A).toLinearMap).comp (mulVecLin A))
  s⁻¹ • ((L A).smulRight A - LinearMap.toContinuousLinearMap R)

section

variable {A : Matrix4} {s : ℝ}

lemma action (x v : X) : D A s x *ᵥ v =
    s⁻¹ • (A *ᵥ (L A x • v - L A v • x)) := by
  change (s⁻¹ • (L A x • A - LinearMap.toMatrix'
    ((L A).toLinearMap.smulRight (A *ᵥ x)))) *ᵥ _ = _
  rw [smul_mulVec, sub_mulVec, smul_mulVec, LinearMap.toMatrix'_mulVec, mulVec_sub,
    mulVec_smul, mulVec_smul]
  rfl

lemma transverse (x v : X) : (D A s x *ᵥ v) 0 = 0 := by
  rw [action, mulVec_sub, mulVec_smul, mulVec_smul]
  change s⁻¹ * (‖row A‖⁻¹ * row A x * row A v - ‖row A‖⁻¹ * row A v * row A x) = 0
  ring

lemma norm_L (h : A.det ≠ 0) : ‖L A‖ = 1 := by
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)) (fun _ => 1)
  have hn : row A ≠ 0 := by
    intro h
    have : row A x = 1 := congrFun hx 0
    simp [h] at this
  rw [L, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

end

variable {ι : Type} {u : Ultrafilter ι}
  {A : ι → Matrix4} {s : ι → ℝ}

lemma limit_L (h : ∀ᶠ i in u, (A i).det ≠ 0) :
    ∃ f : Form, Tendsto (fun i => L (A i)) u (𝓝 f) ∧ f ≠ 0 := by
  obtain ⟨f, t⟩ := limit (h.mono fun _ hi => (norm_L hi).le)
  have : ‖f‖ = 1 := tendsto_nhds_unique_of_eventuallyEq t.norm tendsto_const_nhds
    (h.mono fun _ hi => norm_L hi)
  exact ⟨f, t, norm_ne_zero_iff.mp (this ▸ one_ne_zero)⟩

lemma limit_D {g : ι → Matrix4} {g₀ : Matrix4} (tg : Tendsto g u (𝓝 g₀))
    (hg : Sliced g₀) {f : Form} (tf : Tendsto (fun i => L (A i)) u (𝓝 f))
    (h : ∀ᶠ i in u, s i ≠ 0 ∧ pull (g i) (A i) = s i ^ 2 • eta 4) :
    ∃ B, Tendsto (fun i => D (A i) (s i)) u (𝓝 B) := by
  refine compactness fun r tr B t => ContinuousLinearMap.ext fun x =>
    mulVec_injective (funext fun v => ?_)
  rw [_root_.zero_apply, zero_mulVec]
  have z := (t.eval_const x).matrix_mulVec (tendsto_const_nhds (x := v))
  apply hg.spacelikeTime
  · have k := ((tf.eval_const x).smul
      (tendsto_const_nhds (x := v))).sub
        ((tf.eval_const v).smul (tendsto_const_nhds (x := x)))
    have q := (tr.pow 2).mul ((tendsto_const_nhds (x := eta 4)).bil k k)
    rw [sq (0:ℝ), mul_zero, zero_mul] at q
    refine (tendsto_nhds_unique_of_eventuallyEq (tg.bil z z) q ?_).le
    filter_upwards [h] with i hi
    rw [_root_.smul_apply, smul_mulVec, bil_smul_smul, action, bil_smul_smul,
      ← bil_pull, hi.2, smul_bil, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hi.1)]
  · refine tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp z 0) tendsto_const_nhds
      (.of_forall ?_)
    intro i
    simp [smul_mulVec, transverse]

/-! ## Stability by Gauss's lemma -/

lemma gain {g : Matrix4} (hg : g.IsSymm) {A : Matrix4} {x : X}
    (radial : ∀ w, bil g (A *ᵥ x) w = 0) (s : ℝ) :
    pull g (D A s x) = L A x • L A x • (s ^ 2)⁻¹ • pull g A := by
  refine bil_ext fun v w => ?_
  rw [bil_pull, action, action, bil_smul_smul, inv_pow]
  simp only [mulVec_sub, mulVec_smul]
  rw [bil_sub_left, bil_smul_left, bil_smul_left, radial, mul_zero, sub_zero, bil_sub_right,
    bil_smul_right, bil_smul_right, hg.bil_comm _ (A *ᵥ x), radial, mul_zero, sub_zero,
    smul_bil, smul_bil, smul_bil, bil_pull]
  ring

public lemma linear {A₀ : Matrix4} (tA : Tendsto A u (𝓝 A₀)) {n : ℕ∞ω} {x : X} :
    TendsCAt n u (fun i y => A i *ᵥ y) (fun y => A₀ *ᵥ y) x :=
  ((tendsCAt_const tA).prodMk tendsCAt_id).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

open SmoothBranching.Division

/-- Boost compactness. A normal-coordinate metric converging smoothly at a
point and nearby. Pulling back and normalizing by any converging sequence
of scaled frames, we still have smooth precompactness. If frames shrink,
we get a flat limit. -/
public theorem stable {n : ℕ∞ω} (hn : n ≤ ∞)
    {g : ι → Field} {g₀ : Field} (hg : ∀ᶠ x in 𝓝 0, TendsCAt (n+1+1) u g g₀ x)
    (slice : Sliced (g₀ 0))
    (radial : ∀ᶠ p in u ×ˢ 𝓝 (0 : X), (g p.1 p.2).IsSymm ∧
      ∀ w, bil (g p.1 p.2) p.2 w = bil (g p.1 0) p.2 w)
    {A₀ : Matrix4} (tA : Tendsto A u (𝓝 A₀))
    (h : ∀ᶠ i in u, (A i).det ≠ 0 ∧ s i ≠ 0 ∧ pull (g i 0) (A i) = s i ^ 2 • eta 4) :
    ∃ m : Field, m 0 = eta 4 ∧ (A₀ = 0 → ∀ x, m x = eta 4) ∧
      ∀ᶠ x in 𝓝 0, TendsCAt n u (fun i y =>
        (s i ^ 2)⁻¹ • pull (g i (A i *ᵥ y)) (A i)) m x := by
  -- The metric deviation and the result of the promotion trick.
  let K i (x : X) := g i (A i *ᵥ x) - g i 0
  let k x := g₀ (A₀ *ᵥ x) - g₀ 0
  have t0 := hg.self_of_nhds.tendsto_apply tendsto_const_nhds
  have ta := linear tA (n := n+1+1) (x := 0)
  have tK : ∀ᶠ x in 𝓝 0, TendsCAt (n+1+1) u K k x := by
    have l := ta.contDiffAt.continuousAt.tendsto
    rw [mulVec_zero] at l
    exact (l.eventually hg).mono fun _ hx => ((linear tA).andThen hx).sub (tendsCAt_const t0)
  obtain ⟨f, tf, ne⟩ := limit_L (h.mono fun _ => And.left)
  obtain ⟨B, tB⟩ := limit_D t0 slice tf (h.mono fun _ => And.right)
  let N i x := (s i ^ 2)⁻¹ • pull (K i x) (A i)
  have G : ∀ᶠ p in u ×ˢ 𝓝 (0 : X),
      pull (K p.1 p.2) (D (A p.1) (s p.1) p.2) =
        L (A p.1) p.2 • L (A p.1) p.2 • N p.1 p.2 := by
    have l := ta.tendsto
    rw [mulVec_zero] at l
    filter_upwards [(tendsto_fst.prodMk l).eventually radial,
      (tendsto_fst.prodMk tendsto_const_nhds).eventually radial] with p hp hz
    exact gain (hp.1.sub hz.1) (fun w => by rw [sub_bil, hp.2, sub_self]) _
  -- Divide by the linear form twice.
  let P x := pull (k x) (B x)
  have dN : ∀ᶠ p in u ×ˢ 𝓝 (0 : X), DifferentiableAt ℝ (N p.1) p.2 :=
    (tK.self_of_nhds.eventually_differentiableAt le_add_self).mono fun _ h =>
      (differentiableAt_const _).fun_smul (h.pull (differentiableAt_const _))
  have hn' : n + 1 ≤ ∞ := le_trans (add_le_add_left hn 1) (by simp)
  have tN : ∀ᶠ x in 𝓝 0, TendsCAt n u N (quot f (quot f P)) x := by
    refine divide hn tf ne dN (divide hn' tf ne
      (dN.mono fun _ h => (L _).differentiableAt.fun_smul h) ?_)
    filter_upwards [tK, spread G] with x hx h
    exact ((hx.prodMk ((tendsCAt_const tB).clm_apply tendsCAt_id)).post
      (contDiffAt_fst.pull contDiffAt_snd)).congr h .rfl
  refine ⟨fun x => quot f (quot f P) x + eta 4, ?_, ?_, ?_⟩
  · have z : quot f (quot f P) 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
      (tN.self_of_nhds.tendsto_apply tendsto_const_nhds) tendsto_const_nhds
      (.of_forall fun i => by simp [N, K, zero_pull])
    simp only [z, zero_add]
  · intro e x
    have z : P = fun _ => 0 := by ext; simp [P, k, e, zero_pull]
    simp only [z, zero ne, zero_add]
  · refine tN.mono fun x hx => (hx.add tendsCAt_fixed).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually h] with p hp
    dsimp only [N, K]
    rw [sub_pull, hp.2.2, smul_sub, inv_smul_smul₀ (pow_ne_zero _ hp.2.1), sub_add_cancel]

end Boost

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
