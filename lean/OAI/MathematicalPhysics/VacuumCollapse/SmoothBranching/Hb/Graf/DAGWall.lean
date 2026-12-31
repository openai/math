module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf.DAGNeighbor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Wall and boxes (Hb5.2)

We give the uniform chart estimates. These imply

* the wall inequality, also at nonzero detuning;
* cone propagation at zero detuning, which we will use to
  detect longitudinal ends of narrow boxes;
* strict stays between visits to one box, provided the segment
  doesn't leave a fixed larger neighborhood;
* the local criterion `LocalBridge` under cell convergence.

Then the red block, and finally the box rules. Our order:
* First the local estimates and a cone argument, before using global
  information on connectors. This proves the local criterion under
  cell convergence.
* With the local criterion we have the halo transition lemma even
  for perturbed orbits (in `Neighbor`). Apply it to the fixed system.
* For infinitesimal boxes a transition shadows a connector. The cone
  argument forces departure and arrival at the longitudinal ends of
  these boxes; this replaces estimating the number of steps to expand
  transversely.

Implements `BlockAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open Bichar hiding Phase
open Ultra
open Code Geometry _root_.Filter _root_.Set Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

local notation "Dir" => Bichar.Phase

section

/-! ## Uniform chart estimates -/

/-- Choice of small radius for given constants. -/
structure Scale (K v δ : ℝ) : Prop where
  K_pos : 0 < K
  v_lt : v < 1
  pos : 0 < δ
  tiny : 100 * δ ≤ v
  unit : K * δ ≤ 1

/-- Estimates for one step. -/
structure Bounds (u w : BP) (d K v δ : ℝ) : Prop extends Scale K v δ where
  small : ‖u‖ ≤ δ
  fwd : ‖w.1.2‖ ≤ (1-v) * ‖u.1.2‖
  bwd : ‖u.2‖ ≤ (1-v) * ‖w.2‖
  lower : d + u.1.1 - (5/4) * u.1.1^2 - K * ‖u.1.2‖ * ‖u.2‖ ≤ w.1.1
  upper : w.1.1 ≤ d + u.1.1 - (3/4) * u.1.1^2 + K * ‖u.1.2‖ * ‖u.2‖

def HasBounds (c : Chart) (K v δ : ℝ) : Prop :=
  ∀ u : BP, ‖u‖ ≤ δ → Bounds u (c.step u) c.d K v δ

variable {K v δ : ℝ}

lemma split {u : BP} (h : ‖u‖ ≤ δ) :
    |u.1.1| ≤ δ ∧ ‖u.1.2‖ ≤ δ ∧ ‖u.2‖ ≤ δ :=
  and_assoc.mp (And.imp_left max_le_iff.mp (max_le_iff.mp h))

section

private lemma scalar {a : ℝ} {f : ℝ → ℝ}
    (cd : ∀ x, |x| ≤ |a| → ContDiffAt ℝ 2 f x)
    (df : deriv f 0 = 1)
    (dd : ∀ x, |x| ≤ |a| → |deriv (deriv f) x + 2| ≤ 1/4) :
    |f a - a + a^2 - f 0| ≤ 1/4 * a^2 := by
  let S := Icc (-|a|) |a|
  have cv : Convex ℝ S := convex_Icc _ _
  have z : (0:ℝ) ∈ S := abs_le.mp (by simp)
  let g := fun x => f x - x + x^2
  let g' := fun x => deriv f x - 1 + 2*x
  have D (x) (hx : x ∈ S) : HasDerivWithinAt g (g' x) S x := by
    have D₁ := (cd x (abs_le.mpr hx)).differentiableAt (by decide)
    have D₂ : HasDerivAt (fun x => x^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
    exact ((D₁.hasDerivAt.sub (hasDerivAt_id' x)).add D₂).hasDerivWithinAt
  have D' (x) (hx : x ∈ S) : HasDerivWithinAt g' (deriv (deriv f) x + 2) S x := by
    have D₂ : ContDiffAt ℝ 1 (deriv f) x :=
      ((cd x (abs_le.mpr hx)).fderiv_right (by decide)).clm_apply contDiffAt_const
    have dl : HasDerivAt (fun x => 2*x) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
    exact (((D₂.differentiableAt one_ne_zero).hasDerivAt.sub_const 1).add dl).hasDerivWithinAt
  have M (x) (hx : x ∈ S) : ‖g' x‖ ≤ 1/4 * |a| := by
    have h := cv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun y => deriv (deriv f) y + 2) D' (fun y hy => dd y (abs_le.mpr hy)) z hx
    rw [show g' 0 = 0 by simp [g', df], sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by norm_num))
  have h := cv.norm_image_sub_le_of_norm_hasDerivWithin_le D M z
    (show a ∈ S from abs_le.mp le_rfl)
  rw [show g 0 = f 0 by simp [g], sub_zero, Real.norm_eq_abs a, mul_assoc, ← sq,
      sq_abs] at h
  exact h

private lemma mixed_mvt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (cv : Convex ℝ S) (f : E → F)
    (cd : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (bdd : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K)
    {x y p : E} (hx : x ∈ S) (hy : y ∈ S) (hxp : x+p ∈ S) (hyp : y+p ∈ S) :
    ‖(f (y+p) - f y) - (f (x+p) - f x)‖ ≤ K * ‖p‖ * ‖y-x‖ := by
  have d (z) (hz : z ∈ S) := ((cd z hz).differentiableAt (by decide)).hasFDerivAt
  have cs := cv.inter (cv.translate_preimage_left p)
  refine cs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => f (z+p) - f z)
    (f' := fun z => fderiv ℝ f (z+p) - fderiv ℝ f z) ?_ ?_ ⟨hx, hxp⟩ ⟨hy, hyp⟩
  · intro z hz
    exact (((d _ hz.2).comp z ((hasFDerivAt_id z).add_const p)).sub (d z hz.1)).hasFDerivWithinAt
  · have dd (z) (hz : z ∈ S) :=
      ((cd z hz).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    intro z hz
    simpa only [add_sub_cancel_left] using
      cv.norm_image_sub_le_of_norm_fderiv_le dd bdd hz.1 (show z+p ∈ S from hz.2)

variable {c d : Chart} {w : Window} {G F : Datum}

private lemma stable_wing (hc : Valid w G c) {a p}
    (hp : ‖bp a p 0‖ ≤ w.r) :
    (c.step (bp a p 0)).1.1 = c.f a ∧ (c.step (bp a p 0)).2 = 0 := by
  have h := hc.wings.next (s := .stable) (a := a) (p := p) hp
  exact ⟨congrArg (·.1.1) h, congrArg (·.2) h⟩

private lemma unstable_wing (hc : Valid w G c) {a q}
    (hq : ‖bp a 0 q‖ ≤ w.r) :
    (c.step (bp a 0 q)).1.1 = c.f a ∧ (c.step (bp a 0 q)).1.2 = 0 := by
  have h := hc.wings.next (s := .unstable) (a := a) (p := q) hq
  exact ⟨congrArg (·.1.1) h, congrArg (·.1.2) h⟩

private lemma pvec (p) : ‖bp 0 p 0‖ = ‖p‖ := by
  rw [norm_bp]
  simp

private lemma qvec (q) : ‖bp 0 0 q‖ = ‖q‖ := by
  rw [norm_bp]
  simp

private lemma estimates (hc : Valid w G c) (hd : Valid w F d)
    (transv : ∀ u : BP, ‖u‖ ≤ w.r →
      ‖(c.step u).1.2‖ ≤ (1-2*v) * ‖u.1.2‖ ∧ ‖u.2‖ ≤ (1-2*v) * ‖(c.step u).2‖)
    (s : Scale K v δ) (r : δ ≤ w.r)
    (para : ∀ a, |a| ≤ δ → |deriv (deriv d.f) a + 2| ≤ 1/4)
    (bdd : ∀ u, ‖u‖ ≤ δ → ‖fderiv ℝ (fderiv ℝ d.step) u‖ ≤ K)
    (diff : ∀ u, ‖u‖ ≤ δ → ‖fderiv ℝ (d.step - c.step) u‖ ≤ v) :
    HasBounds d K v δ := by
  rintro ⟨⟨a, p⟩, q⟩ hu
  change ‖bp a p q‖ ≤ δ at hu
  let S : Set BP := {u | ‖u‖ ≤ δ}
  have cv : Convex ℝ S := by
    rw [show S = Metric.closedBall 0 δ by ext; simp [S]]
    exact convex_closedBall ..
  obtain ⟨ha : |a| ≤ δ, hp : ‖p‖ ≤ δ, hq : ‖q‖ ≤ δ⟩ := split hu
  have z : ‖(0:Side)‖ ≤ δ := by rw [norm_zero]; exact s.pos.le
  have hv : ‖bp a p 0‖ ≤ δ := max_le (max_le ha hp) z
  have hw : ‖bp a 0 q‖ ≤ δ := max_le (max_le ha z) hq
  have ho : ‖bp a 0 0‖ ≤ δ := max_le (max_le ha z) z
  obtain ⟨Dv, Pv⟩ := stable_wing hd (hv.trans r)
  obtain ⟨Dw, Pw⟩ := unstable_wing hd (hw.trans r)
  have cd (u) (h : ‖u‖ ≤ δ) : ContDiffAt ℝ 2 d.step u :=
    (hd.reg.cd_step _ (h.trans r)).of_le (by decide)
  have add (z) : bp a 0 z + bp 0 p 0 = bp a p z := by simp [bp]
  have sub (z) : bp a z q - bp a z 0 = bp 0 0 q := by simp [bp]; rfl
  -- Step longitudinal increment: mixed difference plus scalar axis step.
  have mix := mixed_mvt cv d.step cd bdd (x := bp a 0 0) (y := bp a 0 q)
    (p := bp 0 p 0) ho hw (by rw [add]; exact hv) (by rw [add]; exact hu)
  rw [add, add, pvec, sub, qvec] at mix
  have m := (split mix).1
  simp only [Prod.fst_sub, Dv, Dw, (stable_wing hd (ho.trans r)).1, sub_self, sub_zero] at m
  have sc := scalar (a := a) (f := d.f)
    (fun x hx => (hd.cd_f ((hx.trans ha).trans r)).of_le (by decide)) hd.dynamics.linear
    (fun x hx => para x (hx.trans ha))
  -- Uniform contraction by comparing to c: d.step - c.step
  -- has small Lipschitz constant. Subtract at a wing point.
  -- Thus, e.g., Q: change in output q is ≤ v * ‖q‖.
  have lip {x} (hx : x ∈ S) := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun u (h : ‖u‖ ≤ δ) => ((cd u h).differentiableAt (by decide)).sub
      ((hc.reg.cd_step _ (h.trans r)).differentiableAt (by decide))) diff hx
      (show bp a p q ∈ S from hu)
  have P := (split (lip (x := bp a 0 q) hw)).2.1
  have Q := (split (lip (x := bp a p 0) hv)).2.2
  simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, Pw, (unstable_wing hc (hw.trans r)).2,
    sub_self, sub_zero, sub_eq_iff_eq_add'.mpr (add q).symm, pvec] at P
  simp only [Pi.sub_apply, Prod.snd_sub, Pv, (stable_wing hc (hv.trans r)).2, sub_self,
    sub_zero, sub, qvec] at Q
  obtain ⟨Tp, Tq⟩ := transv (bp a p q) (hu.trans r)
  have weak := hc.unstable_bound (hu.trans r)
  dsimp only [bp] at P Q m Tp Tq weak
  rw [abs_le] at m sc
  refine ⟨s, hu, ?_, ?_, ?_, ?_⟩ <;> dsimp only [Chart.d]
  · rarith [Tp, (norm_sub_norm_le _ _).trans P]
  · rw [norm_sub_rev] at Q
    have hv0 : 0 < v := by rarith [s.pos, s.tiny]
    have A := ((norm_sub_norm_le _ _).trans Q).trans
      (mul_le_mul_of_nonneg_left weak hv0.le)
    rarith [A * s.v_lt, Tq, sq_nonneg v * norm_nonneg (c.step ((a, p), q)).2]
  · rarith [m.1, sc.1]
  · rarith [m.2, sc.2]

lemma shrinks : Tendsto (fun δ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma onBall {ι E : Type*} [PseudoMetricSpace E] {l : Filter ι} {x : E}
    {p : ι × E → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝 x, p z) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in l, ∀ y, dist y x ≤ δ → p (i, y) := by
  obtain ⟨_, hi, _, hx, hh⟩ := eventually_prod_iff.mp h
  obtain ⟨r, hr, b⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hx
  filter_upwards [shrinks.eventually (ge_mem_nhds hr)] with δ hδ
  exact hi.mono fun _ m y hy => hh m (b (hy.trans hδ))

private lemma boundBall {ι E : Type*} [SeminormedAddCommGroup E] {l : Filter ι}
    {f : ι × E → ℝ} {b M} (h : Tendsto f (l ×ˢ 𝓝 0) (𝓝 b)) (hb : b < M) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in l, ∀ x, ‖x‖ ≤ δ → f (i, x) ≤ M := by
  simpa only [dist_zero_right] using onBall (h.eventually (ge_mem_nhds hb))

/-- Constants for estimates holding near a chart. -/
structure UniformBounds (w : Window) (c : Chart) (K v : ℝ) : Prop where
  K_pos : 0 < K
  v_pos : 0 < v
  estimates {ι : Type} {l : Filter ι} {D : ι → Chart}
    (hd : ∀ᶠ i in l, ∃ F, Valid w F (D i))
    (t : TendsCAt 2 l (fun i => (D i).step) c.step 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in l, HasBounds (D i) K v δ

lemma uniform (hc : Valid w G c) : ∃ K v, UniformBounds w c K v := by
  obtain ⟨μ, ⟨μ0, μ1⟩, transv⟩ := hc.dynamics.transverse
  obtain ⟨K, hK⟩ := exists_gt ‖fderiv ℝ (fderiv ℝ c.step) 0‖
  have K0 := lt_of_le_of_lt (norm_nonneg (fderiv ℝ (fderiv ℝ c.step) 0)) hK
  obtain ⟨v, v0, v1, rfl⟩ : ∃ v : ℝ, 0 < v ∧ v < 1 ∧ μ = 1-2*v :=
    ⟨(1-μ)/2, by rarith [μ1], by rarith [μ0], by rarith⟩
  refine ⟨K, v, K0, v0, ?_⟩
  intro ι l D hd t
  have bdd := boundBall ((t.fderiv_right (m := 1) (by decide)).fderiv_right
    (m := 0) (by decide)).tendsto.norm hK
  have diff := boundBall ((t.sub t.contDiffAt.tendsCAt).fderiv_right
    (m := 0) (by decide)).tendsto.norm (M := v) (by simpa using v0)
  have t0 : TendsCAt 2 l (fun i => (D i).f) c.f 0 :=
    (axisL.contDiff.contDiffAt.tendsCAt.andThen t).fst.fst
  have t1 : TendsCAt 1 l (fun i => deriv (D i).f) (deriv c.f) 0 :=
    (t0.fderiv_right (by decide)).clm_apply contDiffAt_const.tendsCAt
  have t2 : TendsCAt 0 l (fun i => deriv (deriv (D i).f)) (deriv (deriv c.f)) 0 :=
    (t1.fderiv_right (by decide)).clm_apply contDiffAt_const.tendsCAt
  have para := boundBall (t2.tendsto.add_const 2).abs (M := 1/4)
    (by rw [hc.dynamics.quadratic]; norm_num)
  filter_upwards [bdd, diff, para, self_mem_nhdsWithin, shrinks.eventually (ge_mem_nhds hc.pos),
    (shrinks.const_mul 100).eventually (ge_mem_nhds (a := v) (by simpa)),
    (shrinks.const_mul K).eventually (ge_mem_nhds (a := 1) (by simp))]
    with δ bd dif pa δ0 δr tiny unit
  filter_upwards [bd, dif, pa, hd] with i b d p hi
  obtain ⟨_, hv⟩ := hi
  exact estimates hc hv transv ⟨K0, v1, δ0, tiny, unit⟩ δr p b d

lemma UniformBounds.here (u : UniformBounds w c K v) (hc : Valid w G c) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), HasBounds c K v δ := by
  simpa using u.estimates (l := pure ()) (D := fun _ => c)
    (.of_forall fun _ => ⟨_, hc⟩)
    ((hc.reg.cd_step 0 (by simpa using hc.pos.le)).of_le (by decide)).tendsCAt

end

lemma Scale.v_pos (s : Scale K v δ) : 0 < v := by rarith [s.pos, s.tiny]
lemma Scale.lt (s : Scale K v δ) : δ < 1/100 := by rarith [s.v_lt, s.tiny]
lemma Scale.unit_of (s : Scale K v δ) {x : ℝ} (hx : x ≤ δ) : K * x ≤ 1 :=
  (mul_le_mul_of_nonneg_left hx s.K_pos.le).trans s.unit

lemma Scale.contract (s : Scale K v δ) {x y} (hx : x ≤ (1-v)*y) (hy : 0 ≤ y) : x ≤ y := by
  rarith [hx, s.v_pos * hy]

lemma Bounds.p {u w d} (b : Bounds u w d K v δ) : ‖w.1.2‖ ≤ ‖u.1.2‖ :=
  b.contract b.fwd (norm_nonneg _)
lemma Bounds.q {u w d} (b : Bounds u w d K v δ) : ‖u.2‖ ≤ ‖w.2‖ :=
  b.contract b.bwd (norm_nonneg _)

/-! ## Wall bound

After taking A large, one can even keep a fixed radius from `Bounds`:
use the nonnegative square of order A² in expanding the wall square.
-/

private lemma gap (s : Scale K v δ) {x y} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h : x ≤ (1-v)*y) :
    v*y^2 ≤ y^2 - x^2 ∧ v*x^2 ≤ y^2 - x^2 := by
  have le := s.contract h y0
  have g : v*y^2 ≤ y^2 - x^2 := by rarith [y0 * h, x0 * le]
  exact ⟨g, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 le 2) s.v_pos.le).trans g⟩

private lemma sq_wall (a p q : ℝ) {A : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ δ) :
    a^2 - 2*A*δ*(p^2+q^2) ≤ (a + A*(q^2-p^2))^2 := by
  obtain ⟨lo, hi⟩ := abs_le.mp ha
  rarith [sq_nonneg (A*(q^2-p^2)), hA * lo * sq_nonneg q, hA * hi * sq_nonneg p]

lemma HasBounds.wall {c A} (h : HasBounds c K v δ) (hA : 0 ≤ A)
    (large : 1 + K/2 ≤ A*v / 2) :
    c.Wall A δ := by
  intro u hu
  have b := h u hu
  have f := (gap b.toScale (norm_nonneg _) (norm_nonneg _) b.fwd).1
  have g := (gap b.toScale (norm_nonneg _) (norm_nonneg _) b.bwd).2
  have cst : 1 + K/2 + 4*A*δ ≤ A*v := by
    rarith [large, hA * b.tiny, hA * b.pos]
  have cost := sq_wall u.1.1 ‖u.1.2‖ ‖u.2‖ hA (split hu).1
  unfold wallCoord
  rarith [b.lower, sq_nonneg u.1.1, cost, b.K_pos * sq_nonneg (‖u.1.2‖-‖u.2‖), hA * f,
    hA * g, cst * add_nonneg (sq_nonneg ‖u.1.2‖) (sq_nonneg ‖u.2‖)]

lemma wall {w G c} (h : Valid w G c) :
    ∀ᶠ A in (atTop : Filter ℝ),
      (∃ δ > 0, c.Wall A δ) ∧
      ∀ {ι : Type} {l : Filter ι} {d : ι → Chart},
        (∀ᶠ i in l, ∃ F, Valid w F (d i)) →
        TendsCAt 2 l (fun i => (d i).step) c.step 0 →
        ∃ δ > 0, ∀ᶠ i in l, (d i).Wall A δ := by
  obtain ⟨K, v, H⟩ := uniform h
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((2+K)/v)] with A hA ha
  have large : 1 + K/2 ≤ A*v / 2 := by rarith [(div_le_iff₀ H.v_pos).mp ha]
  have pos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  constructor
  · obtain ⟨δ, p, b⟩ := (pos.and (H.here h)).exists
    exact ⟨δ, p, b.wall hA large⟩
  · intro ι l d hd t
    obtain ⟨δ, p, b⟩ := (pos.and (H.estimates hd t)).exists
    exact ⟨δ, p, b.mono fun _ m => m.wall hA large⟩

lemma wall_error (A : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ C : Cell, ∀ e, C.Box r e →
      |wallCoord A (C.coords e) - (C.coords e).1.1| ≤ r/6 := by
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), |A| * r^3 ≤ 1/6 :=
    ((shrinks.pow 3).const_mul |A|).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, small] with r (hr : 0 < r) hs
  intro C e h
  have p := pow_le_pow_left₀ (norm_nonneg _) h.p 2
  have q := pow_le_pow_left₀ (norm_nonneg _) h.q 2
  rw [wallCoord, add_sub_cancel_left, abs_mul]
  refine le_trans (b := |A| * (r^2)^2)
    (mul_le_mul_of_nonneg_left (abs_sub_le_of_nonneg_of_le (sq_nonneg _) q (sq_nonneg _) p)
      (abs_nonneg _)) ?_
  rarith [hr * hs]

/-! ## Cone propagation -/

/-- Narrow cusp in one pair of coordinates; no condition on the side
coordinate for the opposite end. Invariant in the indicated direction. -/
structure Cusp (s : End) (u : BP) : Prop where
  sign : 0 < signed s u.1.1
  narrow : ‖side s u‖ < u.1.1^2

lemma Cusp.nhds {s u} (h : Cusp s u) :
    ∀ᶠ z in 𝓝 u, Cusp s z := by
  have cont : Continuous (side s) := by
    cases s
    · exact continuous_fst.snd
    · exact continuous_snd
  filter_upwards [(((continuous_signed s).comp continuous_fst.fst).tendsto u).eventually
    (lt_mem_nhds h.sign), (cont.norm.tendsto u).eventually_lt
      ((continuous_fst.fst.pow 2).tendsto u) h.narrow] with _ h₁ h₂
  exact ⟨h₁, h₂⟩

namespace Bounds

variable {u w : BP}

/-! To preserve the stable cusp use p ≤ a² in the longitudinal
lower bound. Then a' ≥ (1-4δ)a, a ratio sufficient for the cusp
because contraction in p is faster. In reverse one uses the same
lower bound; writing x = -a', y = -a one now has
x ≤ y + (5/4)y² + x², which gives the same ratio. -/

private lemma cusp_sq (s : Scale K v δ) {a b p q : ℝ} (ha : 0 < a)
    (hp : p < a^2) (hq : q ≤ (1-v)*p)
    (ratio : (1-4*δ)*a ≤ b) :
    a/2 < b ∧ 0 < b ∧ q < b^2 := by
  have f : a/2 < (1-4*δ)*a := by rarith [ha * s.lt, ha]
  have y := lt_trans (half_pos ha) f
  refine ⟨f.trans_le ratio, y.trans_le ratio, ?_⟩
  have k : 1-v ≤ (1-4*δ)^2 := by rarith [s.tiny, s.pos, sq_nonneg δ]
  have r := pow_le_pow_left₀ y.le ratio 2
  rarith [r, hq, hp * s.v_lt, k * sq_nonneg a]

lemma stable (h : Bounds u w 0 K v δ) (hu : Cusp .stable u) :
    u.1.1/2 < w.1.1 ∧ Cusp .stable w := by
  obtain ⟨ha, -, hq⟩ := split h.small
  have a : 0 < u.1.1 := hu.sign
  have p : ‖u.1.2‖ < u.1.1^2 := hu.narrow
  have r : (1-4*δ)*u.1.1 ≤ w.1.1 := by
    rarith [h.lower, h.unit_of hq * norm_nonneg u.1.2, p, a * (abs_le.mp ha).2,
      sq_nonneg u.1.1]
  obtain ⟨half, sign, narrow⟩ := cusp_sq h.toScale a p h.fwd r
  exact ⟨half, sign, narrow⟩

private lemma reverse_ratio (s : Scale K v δ) {x y : ℝ} (x0 : 0 < x)
    (hx : x ≤ δ) (hy : |y| ≤ δ) (r : x ≤ y + (5/4)*y^2 + x^2) :
    (1-4*δ)*x ≤ y := by
  have y0 : 0 < y := by
    by_contra! hn
    rarith [hn * (abs_le.mp hy).1, hn * s.lt, hn, r, x0 * hx, x0 * s.lt, x0]
  rcases le_total x y with h|h
  · rarith [h, s.pos * x0]
  · rarith [r, pow_le_pow_left₀ y0.le h 2, x0 * hx, sq_nonneg x]

lemma unstable (h : Bounds u w 0 K v δ) (hw : ‖w‖ ≤ δ) (cw : Cusp .unstable w) :
    -w.1.1/2 < -u.1.1 ∧ Cusp .unstable u := by
  obtain ⟨ha, hp, -⟩ := split h.small
  have x0 : 0 < -w.1.1 := cw.sign
  have q : ‖w.2‖ < (-w.1.1)^2 := by rw [neg_sq]; exact cw.narrow
  have r := reverse_ratio h.toScale x0
    ((neg_le_abs _).trans (split hw).1)
    (show |-u.1.1| ≤ δ by rwa [abs_neg])
    (by rarith [h.lower, h.unit_of hp * norm_nonneg u.2, h.q, q])
  obtain ⟨half, sign, narrow⟩ := cusp_sq h.toScale x0 q h.bwd r
  rw [neg_sq] at narrow
  exact ⟨half, sign, narrow⟩

end Bounds

/-! ## Boxes -/

variable {C : Cell} {P R r : ℝ} {g : Met}

section
variable [CellAPI] (hc : C.Valid P g)
include hc

lemma open_strictBox (r : ℝ) : IsOpen {e | C.StrictBox r e} := by
  refine isOpen_iff_eventually.mpr fun e (h : C.StrictBox r e) => ?_
  have f := (hc.facts.cd_coords h.inside).continuousAt
  filter_upwards [hc.facts.isOpen_inside.eventually_mem h.inside,
    f.fst.fst.abs.eventually (gt_mem_nhds h.a), f.fst.snd.norm.eventually (gt_mem_nhds h.p),
    f.snd.norm.eventually (gt_mem_nhds h.q)] with _ h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

omit [CellAPI] in
lemma outer_zero : ‖(0:BP)‖ ≤ C.win.outer :=
  (norm_zero.trans_le (hc.chart.pos.trans hc.chart.larger).le)

lemma center_strictBox (hr : 0 < r) : C.StrictBox r (C.dir 0) := by
  have pos : ‖(0:BP)‖ < C.win.r := by rw [norm_zero]; exact hc.chart.pos
  have eq := hc.facts.coords_dir (outer_zero hc)
  refine ⟨hc.facts.inside_dir pos, by simpa [eq], ?_, ?_⟩ <;> simpa [eq] using sq_pos_of_pos hr

omit hc [CellAPI] in
private lemma box_norm {u : BP} (hr : r < 1)
    (a : |u.1.1| ≤ r) (p : ‖u.1.2‖ ≤ r^2) (q : ‖u.2‖ ≤ r^2) :
    ‖u‖ ≤ r :=
  have sq : r^2 ≤ r := by rarith [((abs_nonneg _).trans a) * hr]
  max_le (max_le a (p.trans sq)) (q.trans sq)

lemma compact_box (hr : r < 1) (hr' : r < C.win.r) :
    IsCompact {e | rad e.2 = 1 ∧ C.Box r e} := by
  let S := {u : BP | (|u.1.1| ≤ r ∧ ‖u.1.2‖ ≤ r^2) ∧ ‖u.2‖ ≤ r^2}
  have compact : IsCompact S := by
    simpa only [Metric.closedBall, dist_zero_right, Real.norm_eq_abs] using!
      (((isCompact_closedBall (0 : ℝ) r).prod (isCompact_closedBall (0:Side) (r^2))).prod
        (isCompact_closedBall (0:Side) (r^2)))
  have norm {u} (h : u ∈ S) := lt_of_le_of_lt (box_norm hr h.1.1 h.1.2 h.2) hr'
  have out {u} (h : u ∈ S) := ((norm h).trans hc.chart.larger).le
  suffices {e | rad e.2 = 1 ∧ C.Box r e} = C.dir '' S by
    rw [this]
    exact compact.image_of_continuousOn fun _ h =>
      (hc.facts.cd_dir (out h)).continuousAt.continuousWithinAt
  ext e
  constructor
  · rintro ⟨unit, box⟩
    exact ⟨C.coords e, ⟨⟨box.a, box.p⟩, box.q⟩, (hc.facts.dir_coords box.inside).trans
      (normed_eq unit)⟩
  · rintro ⟨u, hu, rfl⟩
    have m := hc.facts.coords_dir (out hu)
    exact ⟨hc.facts.unit _, hc.facts.inside_dir (norm hu),
      by rw [m]; exact hu.1.1, by rw [m]; exact hu.1.2, by rw [m]; exact hu.2⟩

lemma box_shrinks {U : Set Dir} (hu : U ∈ 𝓝 (C.dir 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e : Dir, rad e.2 = 1 → C.Box r e → e ∈ U := by
  obtain ⟨δ, hδ, f⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hc.facts.cd_dir (outer_zero hc)).continuousAt.preimage_mem_nhds hu)
  filter_upwards [shrinks.eventually (gt_mem_nhds zero_lt_one),
    shrinks.eventually (ge_mem_nhds hδ)] with r hr hrδ
  intro e unit box
  have b := (box_norm hr box.a box.p box.q).trans hrδ
  rw [← (hc.facts.dir_coords box.inside).trans (normed_eq unit)]
  exact f (by simpa using b)

end

/-! ## Local stays -/

structure Trail (C : Cell) (K v δ : ℝ) (e : ℤ → Dir) (i j : ℤ) : Prop where
  inside {k} : k ∈ Icc i j → C.inside (e k)
  small {k} : k ∈ Icc i j → ‖C.coords (e k)‖ ≤ δ
  bounds {k} : i ≤ k → k < j →
    Bounds (C.coords (e k)) (C.coords (e (k+1))) 0 K v δ

namespace Trail

variable {i j k : ℤ} {e : ℤ → Dir}

lemma of_chain [CellAPI] (hc : C.Pinned P g) (b : HasBounds C.chart K v δ)
    (c : SeamChain P R g (Icc i j) e)
    (h : ∀ k ∈ Icc i j, C.inside (e k) ∧ ‖C.coords (e k)‖ ≤ δ) :
    Trail C K v δ e i j := by
  refine ⟨fun hk => (h _ hk).1, fun hk => (h _ hk).2, fun {k} ik kj => ?_⟩
  have hk : k ∈ Icc i j := ⟨ik, kj.le⟩
  have hk' : k+1 ∈ Icc i j := ⟨by omega, by omega⟩
  have m := b _ (h _ hk).2
  rw [← hc.valid.facts.step_coords (h _ hk).1, c.step hk hk', hc.zero] at m
  exact m

private lemma sweep (p : ℤ → Prop) (hi : p i)
    (step : ∀ k, i ≤ k → k < j → p k → p (k+1)) :
    ∀ k ∈ Icc i j, p k := by
  by_contra h
  obtain ⟨k, hk, good, bad⟩ := first_failure hi h
  exact bad (step k hk.1 hk.2 (good k ⟨hk.1, le_rfl⟩))

private lemma sweep_back (p : ℤ → Prop) (hj : p j)
    (step : ∀ k, i ≤ k → k < j → p (k+1) → p k) :
    ∀ k ∈ Icc i j, p k := by
  intro k hk
  by_contra h
  exact sweep (fun n => ¬p n) h (fun n kn nj => mt (step n (hk.1.trans kn) nj))
    j ⟨hk.2, le_rfl⟩ hj

variable (t : Trail C K v δ e i j)
include t

lemma stable (hi : Cusp .stable (C.coords (e i))) :
    ∀ k ∈ Icc i j, Cusp .stable (C.coords (e k)) :=
  sweep _ hi fun _ ik kj hk => ((t.bounds ik kj).stable hk).2

lemma unstable (hj : Cusp .unstable (C.coords (e j))) :
    ∀ k ∈ Icc i j, Cusp .unstable (C.coords (e k)) :=
  sweep_back _ hj fun _ ik kj hk =>
    ((t.bounds ik kj).unstable (t.small ⟨by omega, by omega⟩) hk).2

lemma opposed (ij : i ≤ j) (hi : Cusp .stable (C.coords (e i)))
    (hj : Cusp .unstable (C.coords (e j))) : False :=
  (show 0 < (C.coords (e j)).1.1 from (t.stable hi j ⟨ij, le_rfl⟩).sign).not_gt
    (neg_pos.mp hj.sign)

end Trail

lemma Scale.tight (s : Scale K v δ) {x y}
    (hr : 0 < r) (hx : x ≤ (1-v)*y) (hy : y ≤ r^2) : x < r^2 := by
  rarith [hx, s.v_lt * hy, s.v_pos * hr * hr]

/-- No upward crossing of ±r when p,q stay small enough. -/
lemma Bounds.barrier {u w} (h : Bounds u w 0 K v δ)
    (hr : 0 < r) (hr' : r ≤ δ)
    (hp : ‖u.1.2‖ ≤ r^2) (hq : ‖u.2‖ ≤ r^2)
    {t} (ht : |t| = r) (ha : u.1.1 ≤ t) :
    w.1.1 < t := by
  have p : K * ‖u.1.2‖ < 1/2 := by
    rarith [h.K_pos * hp, h.unit_of hr' * hr, hr', h.lt]
  have e := mul_le_mul_of_nonneg_left hq (mul_nonneg h.K_pos.le (norm_nonneg u.1.2))
  have small := (le_abs_self t).trans (ht.le.trans hr')
  have g : (3/4) * (u.1.1+t) ≤ 1 := by rarith [ha, small, h.lt]
  have sq : t^2 = r^2 := by rw [← ht, sq_abs]
  rarith [h.upper, e, p * hr * hr, ha * g, sq, sq_nonneg t]

namespace Trail

variable {e : ℤ → Dir} {i j : ℤ} (t : Trail C K v δ e i j)
include t

lemma stays (hr : 0 < r) (hr' : r ≤ δ)
    (hi : C.Box r (e i)) (hj : C.Box r (e j)) :
    ∀ k ∈ Ioo i j, C.StrictBox r (e k) := by
  let u := fun k => C.coords (e k)
  have p : ∀ k ∈ Icc i j, ‖(u k).1.2‖ ≤ r^2 :=
    sweep _ hi.p fun _ ik kj hk => (t.bounds ik kj).p.trans hk
  have q : ∀ k ∈ Icc i j, ‖(u k).2‖ ≤ r^2 :=
    sweep_back _ hj.q fun _ ik kj hk => (t.bounds ik kj).q.trans hk
  have fwd (k) (ik : i ≤ k) (kj : k < j) (h : (u k).1.1 ≤ r) : (u (k+1)).1.1 < r :=
    (t.bounds ik kj).barrier hr hr' (p k ⟨ik, kj.le⟩) (q k ⟨ik, kj.le⟩) (abs_of_pos hr) h
  have bwd (k) (ik : i ≤ k) (kj : k < j) (h : -r ≤ (u (k+1)).1.1) : -r < (u k).1.1 := by
    by_contra! hn
    exact h.not_gt ((t.bounds ik kj).barrier hr hr' (p k ⟨ik, kj.le⟩) (q k ⟨ik, kj.le⟩)
      (by rw [abs_neg, abs_of_pos hr]) hn)
  have a : ∀ k ∈ Icc i j, (u k).1.1 ≤ r :=
    sweep _ (abs_le.mp hi.a).2 fun k ik kj h => (fwd k ik kj h).le
  have b : ∀ k ∈ Icc i j, -r ≤ (u k).1.1 :=
    sweep_back _ (abs_le.mp hj.a).1 fun k ik kj h => (bwd k ik kj h).le
  rintro k ⟨ik, kj⟩
  have prev : k-1 ∈ Ico i j := ⟨by omega, by omega⟩
  have pre := Ico_subset_Icc_self prev
  have post : k+1 ∈ Icc i j := ⟨by omega, by omega⟩
  have hb := t.bounds prev.1 prev.2
  have hz := fwd _ prev.1 prev.2 (a _ pre)
  rw [sub_add_cancel] at hb hz
  have hb' := t.bounds ik.le kj
  exact ⟨t.inside ⟨ik.le, kj.le⟩, abs_lt.mpr ⟨bwd k ik.le kj (b _ post), hz⟩,
    hb.tight hr hb.fwd (p _ pre), hb'.tight hr hb'.bwd (q _ post)⟩

/-- A departure under the cusp constraint must have negative sign.
Indeed if a ≥ -r/2, the ratio bound and cusp sign give |a'| < r;
then q' is controlled by the cusp, and p' is contracting.
Similarly in reverse for arrival. -/
lemma leaves (hr : 0 < r) (ij : i < j)
    (hi : C.Box r (e i)) (hj : Cusp .unstable (C.coords (e j)))
    (out : ¬ C.StrictBox r (e (i+1))) :
    (C.coords (e i)).1.1 < -(r/2) := by
  have post : i+1 ∈ Icc i j := ⟨by omega, by omega⟩
  have cusp := t.unstable hj _ post
  have b := t.bounds le_rfl ij
  by_contra! h
  have a : |(C.coords (e (i+1))).1.1| < r := by
    rw [abs_of_neg (neg_pos.mp cusp.sign)]
    rarith [(b.unstable (t.small post) cusp).1, h]
  exact out ⟨t.inside post, a, b.tight hr b.fwd hi.p,
    cusp.narrow.trans_le (sq_le_sq' (abs_lt.mp a).1.le (abs_lt.mp a).2.le)⟩

lemma enters (hr : 0 < r) (ij : i < j)
    (hi : Cusp .stable (C.coords (e i))) (hj : C.Box r (e j))
    (out : ¬ C.StrictBox r (e (j-1))) :
    r/2 < (C.coords (e j)).1.1 := by
  have pre : j-1 ∈ Icc i j := ⟨by omega, by omega⟩
  have cusp := t.stable hi _ pre
  have b := t.bounds pre.1 (by omega)
  rw [sub_add_cancel] at b
  by_contra! h
  have a : |(C.coords (e (j-1))).1.1| < r := by
    rw [abs_of_pos (show 0 < (C.coords (e (j-1))).1.1 from cusp.sign)]
    rarith [(b.stable cusp).1, h]
  exact out ⟨t.inside pre, a,
    cusp.narrow.trans_le (sq_le_sq' (abs_lt.mp a).1.le (abs_lt.mp a).2.le),
    b.tight hr b.bwd hj.q⟩

end Trail

/-! ## Peeled ends enter the cusp -/

variable {s : End} {b : Dir}

private lemma tails_cusp [TailAPI] {a : Address}
    (hc : C.Pinned P g) (ha : a.Valid C P g s) :
    ∀ᶠ (j : ℤ) in s.towards,
      Cusp s (C.coords (pRay g a.x.1 (a.direction C P g s) (j * P))) := by
  let u := fun j => (a.shift C P g s j).x.2
  have t := hc.tail.stays ha.stays
  have z : Tendsto u _ _ := t.zero
  have m := (hc.tail.peeled ha).scalar
  have sc : Tendsto (fun j : ℤ => ((j : ℝ)-a.i) * (u j).1) s.towards (𝓝 1) := by
    simpa only [sub_mul, Prod.fst_zero, mul_zero, sub_zero] using
      m.sub (z.fst_nhds.const_mul (a.i:ℝ))
  obtain ⟨μ, hμ, dec⟩ := t.decay
  have q : Tendsto (fun (n : ℕ) => (n:ℝ)^2 * (μ^n * ‖a.x.2.2‖)) atTop (𝓝 0) := by
    simpa only [mul_assoc, zero_mul] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 2 hμ.1.le hμ.2).mul_const ‖a.x.2.2‖
  rw [← s.map_reach a.i] at sc ⊢
  rw [tendsto_map'_iff] at sc
  rw [eventually_map]
  filter_upwards [q.eventually_lt (sc.pow 2) (by norm_num)] with n hn
  have sq : ((s.reach a.i n : ℝ)-a.i)^2 = (n:ℝ)^2 := by
    cases s <;> simp [End.reach]
  rw [Function.comp_apply, mul_pow, sq] at hn
  have narrow : ‖(u (s.reach a.i n)).2‖ < (u (s.reach a.i n)).1^2 :=
    (dec n).trans_lt (lt_of_mul_lt_mul_left hn (sq_nonneg _))
  exact ⟨((t.valid (s.later_reach a.i n)).mpr ha).sign, narrow⟩

lemma peeled_cusp [EndAPI] [TailAPI] (hc : C.About P g b)
    {t e} (he : Peeled g s b t e) :
    ∀ᶠ (j : ℤ) in s.towards, Cusp s (C.coords (pRay g t e (j * P))) := by
  obtain ⟨_, ha, h⟩ := (he.late_valid hc).exists
  simpa only [h, pRay_normed] using! tails_cusp hc.toPinned ha

/-! ## Local persistence test -/

lemma chain_add {e : ℤ → Dir} {I}
    (c : SeamChain P R g I e) {i k : ℤ} (hi : i ∈ I) (hk : i+k ∈ I) :
    Through g (shell 0 R) 0 (e i) (k * P) ∧ pRay g 0 (e i) (k * P) = e (i+k) := by
  simpa only [Int.cast_add, add_sub_cancel_left] using And.intro (c.go hi hk) (c.arrive hi hk)

lemma add_later {i k : ℤ} (hk : s.later 0 k) : i+k ∈ s.tail i := by
  cases s <;> simp only [End.tail, mem_ofPred, End.stable_later, End.unstable_later] at * <;> omega

private lemma stuck [EndAPI] (hc : C.About P g b)
    {i : ℤ} {v : ℤ → Dir}
    (c : SeamChain P R g (s.tail i) v) (h : ∀ l ∈ s.tail i, C.inside (v l))
    {k} (hk : s.later 0 k) :
    EndsAt g s b 0 (v i) ∧
      (Peeled g s b 0 (v i) ↔ 0 < signed s (C.coords (v (i+k))).1.1) := by
  have hi : i ∈ s.tail i := s.later_self i
  rw [← (chain_add c hi (add_later hk)).2]
  refine hc.of_stuck (fun j hj => ?_)
  have m := add_later (i := i) (hk.trans hj)
  obtain ⟨f, r⟩ := chain_add c hi m
  exact ⟨f.lives, r.symm ▸ h _ m⟩

variable [DiskPastAPI] [EndAPI] [CellAPI] [TailAPI]
  {h : Sheet} {g' : Hy Met} {h' : Hy Sheet} {b' : Hy Dir} {C' : Hy Cell}

lemma shift_cusp (n : Neighbor P R g h g' h')
    (hc : C.About P g b) (t : TendsBox 2 uf @C' C)
    {e : Dir} {I : Hy (Set ℤ)} {v : Hy (ℤ → Dir)} {i : Hy ℤ}
    (c : Ev (SeamChain P R g' I v)) (hi : Ev (i ∈ I))
    (he : Near (𝓝 e) (v i)) (p : Peeled g s b 0 e) :
    ∀ᶠ k in s.towards, Ev (i+k ∈ I) → Ev (Cusp s (C'.coords (v (i+k)))) := by
  have conv := p.toEndsAt.seam hc.closedRay
  have insider := hc.valid.facts.isOpen_inside.eventually_mem (center_inside hc)
  filter_upwards [conv.eventually insider, peeled_cusp hc p] with k hk cusp
  intro mem
  have st : Ev (v i ∈ seamSet R) := (c.and hi).mono fun h => h.1.state h.2
  have ch : Ev (Through g' (shell 0 R) 0 (v i) (k * P) ∧
      pRay g' 0 (v i) (k * P) = v (i+k)) :=
    (c.and (hi.and mem)).mono fun z => chain_add z.1 z.2.1 z.2.2
  have near := (n.limit (.const 0) (.const (k * P)) he st ch.left).2.congr ch.right
  exact (((t.convergence hc.valid).coords hk).uf_near near).mem
    (s := {u | Cusp s u}) cusp.nhds

lemma Neighbor.cells (n : Neighbor P R g h g' h')
    (hc : C.About P g b) (hc' : Ev (C'.About P g' b')) (t : TendsBox 2 uf @C' C) :
    LocalBridge P R g b g' b' := by
  obtain ⟨K, v, u⟩ := uniform hc.valid.chart
  have charts : Ev (∃ F, Valid C.win F C'.chart) := by
    filter_upwards [hc', t.fixed] with _ m f
    rw [← f.1]
    exact ⟨_, m.valid.chart⟩
  have est := u.estimates charts
    (t.step 0 (by rw [norm_zero]; exact hc.valid.chart.pos.le))
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨δ, hδ, bounds⟩ := (pos.and est).exists
  have conv := t.convergence hc.valid
  have ctr : C.coords b = 0 :=
    hc.center ▸ hc.valid.facts.coords_dir (outer_zero hc.valid)
  have inb := center_inside hc
  have zone := (conv.inside inb).and
    ((conv.coords inb).tendsto.norm.eventually
      (ge_mem_nhds (a := δ) (by simpa only [ctr, norm_zero])))
  obtain ⟨r, hr, home⟩ := (pos.and (onBall zone)).exists
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro chain hchain
    filter_upwards [hchain, hc', home] with _ c m z
    intro i
    have hi := mem_univ i
    refine (normed_eq (c.state hi).2).symm.trans
      ((m.eq_of_stuck ?_).trans m.closedRay.zero)
    intro j
    obtain ⟨th, arrive⟩ := chain_add c.toSeamChain hi (mem_univ (i+j))
    refine ⟨th.lives, ?_⟩
    rw [arrive]
    exact (z _ (c.stays (mem_univ _)).le).1
  · intro s i e confined
    have chain : Ev (SeamChain P R g' (s.tail i) e) := confined.mono fun c => c.toSeamChain
    constructor
    · filter_upwards [confined, hc', home] with _ c m z
      exact (stuck m c.toSeamChain (fun _ hl => (z _ (c.stays hl).le).1) (s.later_self _)).1
    intro x hx p
    have hi : Ev (i ∈ s.tail i) := .of_forall (s.later_self _)
    obtain ⟨k, f, hk⟩ := ((shift_cusp n hc t chain hi hx p).and (s.eventually_later 0)).exists
    filter_upwards [f (.of_forall (add_later hk)), confined, hc', home] with _ cusp c m z
    exact (stuck m c.toSeamChain (fun _ hl => (z _ (c.stays hl).le).1) hk).2.mpr cusp.sign
  · intro i j e x y far confined hx hy px py
    change Far i j at far
    have sp : Span P R g' e i j := ⟨far.le, confined.mono fun c => c.toSeamChain⟩
    obtain ⟨k, f, hk⟩ := ((shift_cusp n hc t sp.chain sp.first hx px).and
      (eventually_ge_atTop 0)).exists
    obtain ⟨l, g₁, hl⟩ := ((shift_cusp n hc t sp.chain sp.last hy py).and
      (eventually_le_atBot 0)).exists
    have start : Ev (i ≤ i+k) := .of_forall (by omega)
    have stop : Ev (j+l ≤ j) := .of_forall (by omega)
    have a := f (ev_icc start (far.after k))
    have z := g₁ (ev_icc (far.before l) stop)
    apply ev_const.mp
    filter_upwards [confined, hc', home, bounds, a, z, far.after (k-l), start, stop]
      with _ c m inside bnd a z d start stop
    have sub := Icc_subset_Icc start stop
    have trail := Trail.of_chain m.toPinned bnd (c.toSeamChain.restrict sub)
      (fun _ hl => inside _ (c.stays (sub hl)).le)
    exact trail.opposed (by omega) a z

end

/-! ## Unperturbed graphs -/

variable {P R : ℝ} {g : Met} {h : Sheet} {c : Circuit} {B : Node → Dir}

lemma self_neighbor (s : GraphSetup P R g h) : Neighbor P R g h g h := by
  refine ⟨s, ev_const.mpr s, .inr ⟨fun z hz => ((s.setting.cd z hz).of_le
    (by decide)).tendsCAt, ?_⟩⟩
  unfold Sheet.Tracks
  simp only [Sheet.shift_zero]
  rintro ⟨t, x⟩ hx
  exact ((s.setting.valid.reg t hx).of_le (by decide)).tendsCAt

lemma trial [DiskPastAPI] [EndAPI] [CellAPI] [TailAPI] (d : DAG c P R g h B)
    (b : Boxed c P g B) :
    Trial c P R g h B g h B := by
  have n := self_neighbor d.setup
  refine ⟨d, b, n, ⟨ev_const.mpr d.bridge, fun _ _ => tendsto_const_nhds⟩, fun x hx => ?_⟩
  obtain ⟨C, hc⟩ := b x hx
  exact n.cells hc (ev_const.mpr hc) (hc.valid.tendsBox.of_le (by decide))

/-! ## Long forward runs avoiding bridges -/

section

variable [DiskPastAPI] [EndAPI] (d : DAG c P R g h B)
include d

lemma after_long {U V : Set Dir}
    (hu : ∀ x, U ∈ 𝓝 (h.phase 0 x)) (hb : ∀ x ∈ c.nodes, V ∈ 𝓝 (B x)) :
    ∃ N : ℤ, 0 < N ∧ ∀ i j v, SeamChain P R g (Icc i j) v →
      (∀ k ∈ Ioc i j, v k ∉ V) → N ≤ j-i → v i ∈ U := by
  apply Eventually.exists (f := atTop)
  apply (eventually_gt_atTop 0).and
  refine eventually_iff_near.mpr fun N hn => ev_forall.mpr fun i =>
    ev_forall.mpr fun j => ev_forall.mpr fun v =>
    ev_imp.mpr fun chain => ev_imp.mpr fun avoid => ev_imp.mpr fun len => ?_
  have far : Far i j := tendsto_atTop_mono' _ len hn
  have sp : Span P R g v i j := ⟨far.le, chain⟩
  obtain ⟨e, state, he⟩ := sp.shadow sp.first
  have n := self_neighbor d.setup
  rcases d.future 0 e state.2
    (fun _ ht => sp.long_future n sp.first far he ht) with red|⟨x, hx, ending⟩
  · exact he.mem (by rw [phase_eq red]; exact hu _)
  · have l := ending.seam (d.closedRay hx)
    obtain ⟨k, hk, near⟩ := ((eventually_gt_atTop 0).and
      (l.eventually (interior_mem_nhds.mpr (hb x hx)))).exists
    have sh := (sp.long n sp.first far he hk.le).2
    have mem := sh.mem (mem_interior_iff_mem_nhds.mp near)
    filter_upwards [avoid, mem, far.after k] with _ no m kj
    exact (no _ ⟨by omega, kj⟩ m).elim

lemma outside {U : Set Dir}
    (hu : ∀ x, U ∈ 𝓝 (h.phase 0 x)) (hb : ∀ x ∈ c.nodes, U ∈ 𝓝 (B x)) :
    ∃ N : ℤ, ∀ i j v, SeamChain P R g (Icc i j) v →
      (∀ k ∈ Icc i j, v k ∉ U) → j - i ≤ N := by
  obtain ⟨N, pos, f⟩ := after_long d hu hb
  refine ⟨N, fun i j v chain avoid => ?_⟩
  by_contra! len
  exact avoid i ⟨le_rfl, by omega⟩ (f _ _ _ chain
    (fun _ hk => avoid _ (Ioc_subset_Icc_self hk)) len.le)

private lemma isolates {V : Set Dir} (hb : ∀ x ∈ c.nodes, V ∈ 𝓝 (B x))
    {v} (chain : SeamChain P R g (Ici 0) v) (avoid : ∀ i ≥ 0, v i ∉ V) :
    h.defect 0 (v 0) = 0 := by
  by_contra hn
  have u (x) : {v 0}ᶜ ∈ 𝓝 (h.phase 0 x) := by
    refine isClosed_singleton.isOpen_compl.mem_nhds fun (he : _ = v 0) => hn ?_
    rw [← he]
    exact d.setting.valid.defect_phase ..
  obtain ⟨N, -, f⟩ := after_long d u hb
  exact f 0 N v (chain.restrict Icc_subset_Ici_self)
    (fun _ hk => avoid _ hk.1.le) (by omega) rfl

end

/-! ## The red block

Take a compact neighborhood T of sheet phases, avoiding bridges.
Impose also finitely many neighborhood tests on past iterates up
to depth N, in strictly nested neighborhoods decreasing with depth,
all inside T and containing T₀. Take N large enough that the deepest
test is automatic, even with room: all N of its forward iterates
avoid bridge neighborhoods, hence the point must already be near
the sheet (`after_long`).
-/

section
open Metric

private lemma nest {K W : Set Dir} (kc : IsCompact K) (wo : IsOpen W) (kw : K ⊆ W) :
    ∃ T ⊆ W, ∃ (T₀ : Set Dir) (H : ℤ → Set Dir),
      IsCompact T ∧ K ⊆ interior T₀ ∧
        ∀ k ≤ 0, IsClosed (H k) ∧ T₀ ⊆ interior (H k) ∧
          H k ⊆ interior T ∧ H (k-1) ⊆ interior (H k) := by
  obtain ⟨d, d0, sub⟩ := kc.exists_cthickening_subset_open wo kw
  let r := fun k : ℤ => d/2 + (d/4) * Real.exp k
  have inc : StrictMono r := fun _ _ h =>
    add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (Int.cast_lt.mpr h)) (by rarith [d0]))
  have step {x y} (py : 0 < y) (h : x < y) : cthickening x K ⊆ interior (cthickening y K) :=
    (cthickening_subset_thickening' py h K).trans (thickening_subset_interior_cthickening ..)
  refine ⟨_, sub, cthickening (d/2) K, fun k => cthickening (r k) K, kc.cthickening,
    (self_subset_thickening (half_pos d0) K).trans (thickening_subset_interior_cthickening ..),
    fun k hk => ?_⟩
  have lo : d/2 < r k := by unfold r; rarith [d0 * Real.exp_pos (k:ℝ)]
  have p := (half_pos d0).trans lo
  have hi : r 0 < d := by unfold r; rw [Int.cast_zero, Real.exp_zero]; rarith [d0]
  exact ⟨isClosed_cthickening, step p lo, step d0 ((inc.monotone hk).trans_lt hi),
    step p (inc (by omega))⟩

lemma red_block [DiskPastAPI] [EndAPI] [SeamAPI] (d : DAG c P R g h B) {U : Set Dir}
    (hu : ∀ x, U ∈ 𝓝 (h.phase 0 x)) :
    ∃ Z ⊆ U, RedBlock c P R g h B Z ∧ IsCompact Z ∧ ∀ e ∈ Z, rad e.1 < R := by
  let K := {e | h.defect 0 e = 0}
  let W := (interior U ∩ (B '' c.nodes)ᶜ) ∩ ({e : Dir | rad e.1 < R} ∩ {e | e.2 ≠ 0})
  have kc : IsCompact K := compact_sheet d.setting.valid _
  have wo : IsOpen W :=
    (isOpen_interior.inter (c.nodes.finite_toSet.image B).isClosed.isOpen_compl).inter
      ((isOpen_lt (continuous_rad.comp continuous_fst) continuous_const).inter
        (isOpen_ne_fun continuous_snd continuous_const))
  have kw : K ⊆ W := by
    intro e he
    have hnb : e ∉ B '' c.nodes := by
      rintro ⟨x, hx, rfl⟩
      exact ((road d).gap hx).ne (gap_of_defect he)
    refine ⟨⟨?_, hnb⟩, ?_⟩ <;> rw [phase_eq he]
    · exact mem_interior_iff_mem_nhds.mpr (hu _)
    · exact ⟨phase_inside d.setup .., unit_ne (d.setting.valid.unit ..)⟩
  obtain ⟨T, tw, T₀, H, tc, base, prop⟩ := nest kc wo kw
  have avoids {x} (hx : x ∈ c.nodes) : B x ∉ T :=
    fun hb => (tw hb).1.2 ⟨x, hx, rfl⟩
  have hb (x) (hx : x ∈ c.nodes) : Tᶜ ∈ 𝓝 (B x) :=
    tc.isClosed.isOpen_compl.mem_nhds (avoids hx)
  have ph (x) : h.phase 0 x ∈ K := d.setting.valid.defect_phase ..
  obtain ⟨N, hN, long⟩ := after_long d
    (fun x => mem_interior_iff_mem_nhds.mp (base (ph x))) hb
  let f := fun (e : Dir) (k : ℤ) => pRay g 0 e (k * P)
  let Z := {e ∈ T | ∀ k ∈ Icc (-N) 0, f e k ∈ H k}
  have nonpos {k : ℤ} (hk : k ≤ 0) : (k:ℝ) * P ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk) d.pos.le
  have cont {e k} (he : e ∈ T) (hk : k ≤ 0) : ContinuousAt (fun e => f e k) e :=
    (DiskPastAPI.disk_past d.setting.setup (show rad e.1 < R from (tw he).2.1).le (tw he).2.2
      (s := 0) (nonpos hk)).lives.p_cd1.continuousAt.comp
      (f := fun y : Dir => ((0:ℝ), y, k*P)) (x := e)
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const))
  have closed : IsClosed Z := by
    refine isClosed_iff_frequently.mpr fun e he => ?_
    have t : e ∈ T := isClosed_iff_frequently.mp tc.isClosed e (he.mono fun _ m => m.1)
    refine ⟨t, fun k hk => isClosed_iff_frequently.mp (prop k hk.2).1 _ ?_⟩
    exact (cont t hk.2).tendsto.frequently (he.mono fun _ m => m.2 k hk)
  have strict {e : Dir} (unit : rad e.2 = 1)
      (good : ∀ k ∈ Icc (-N) 0, f e k ∈ interior (H k)) :
      e ∈ interior Z := by
    have t := (prop _ le_rfl).2.2.1 (interior_subset (good 0 ⟨by omega, le_rfl⟩))
    simp only [f, Int.cast_zero, zero_mul, pRay_self, normed_eq unit] at t
    refine mem_interior_iff_mem_nhds.mpr ?_
    change ∀ᶠ y in 𝓝 e, y ∈ T ∧ ∀ k ∈ Icc (-N) 0, f y k ∈ H k
    refine (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp t)).and
      ((finite_Icc ..).eventually_all.mpr fun k hk => ?_)
    exact (cont (interior_subset t) hk.2).eventually
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp (good k hk)))
  have sub : Z ⊆ T := fun _ m => m.1
  refine ⟨Z, fun _ m => interior_subset (tw (sub m)).1.1, ?_, tc.of_isClosed_subset closed sub,
    fun _ m => (tw (sub m)).2.1⟩
  refine ⟨closed, ?_, fun hx hz => avoids hx (sub hz), ?_, fun chain stay =>
    isolates d hb chain (fun k hk bad => bad (sub (stay k hk)))⟩
  · intro x
    refine strict (d.setting.valid.unit ..) (fun k hk => (prop k hk.2).2.1
      (interior_subset (base ?_)))
    change h.defect 0 _ = 0
    unfold f
    rw [d.setting.valid.invariant, ← echo_defect d.setting.periodic k, zero_add]
    exact d.setting.valid.defect_phase ..
  · intro e he th hz
    have past {k : ℤ} (hk : k ≤ 0) := disk_past d.setup he (nonpos hk)
    have chain : SeamChain P R g (Icc (-N) 0) (f e) :=
      SeamChain.of_ray d.per fun _ hk => past hk.2
    have shift : ∀ k ∈ Ioc (-N) 0, f e k ∈ interior (H k) := by
      rintro k ⟨lo, hi⟩
      have m := hz.2 (k-1) ⟨by omega, by omega⟩
      have eq : ((k-1:ℤ):ℝ)*P + P = k*P := by push_cast; rarith
      unfold f at m
      rw [← per_pRay d.per, zero_add, eq, th.lives.p_comp (past hi).lives] at m
      exact (prop k hi).2.2.2 m
    have last : f e (-N) ∈ T₀ :=
      long _ _ _ chain
        (fun k hk bad => bad (interior_subset ((prop k hk.2).2.2.1
          (interior_subset (shift k hk))))) (by omega)
    refine strict he.2 fun k hk => ?_
    rcases hk.1.eq_or_lt with rfl|lo
    · exact (prop _ hk.2).2.1 last
    · exact shift k ⟨lo, hk.2⟩

end

/-! ## Small box transitions -/

variable {r : Hy ℝ} {v : Hy (ℤ → Dir)} {i j k : Hy ℤ} {e b : Dir} {C : Cell}

private lemma diag_shift {α : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated]
    (p : Hy (α → Prop)) (h : ∀ᶠ x in l, Ev (p x)) :
    ∃ x : Hy α, Near l x ∧ Ev (p x) := by
  by_contra! hn
  obtain ⟨_, hu, _, hv, f⟩ := eventually_prod_iff.mp
    ((eventually_prod_near (fun x => ¬p x)).mpr fun x hx => ev_not.mpr (hn x hx))
  obtain ⟨x, px, vx⟩ := (h.and hv).exists
  obtain ⟨_, m, u⟩ := (px.and hu).exists_point
  exact f u vx m

lemma halo_trail [CellAPI] (hc : C.About P g b)
    (sp : Span P R g v i j)
    (halo : ∀ l : Hy ℤ, Ev (l ∈ Icc i j) → Near (𝓝 b) (v l)) :
    ∃ K v₀ δ, 0 < δ ∧ Ev (Trail C K v₀ δ v i j) := by
  obtain ⟨K, v₀, u⟩ := uniform hc.valid.chart
  obtain ⟨δ, bounds, pos⟩ := ((u.here hc.valid.chart).and
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin)).exists
  have ctr : C.coords b = 0 :=
    hc.center ▸ hc.valid.facts.coords_dir (outer_zero hc.valid)
  have nearby := (hc.valid.facts.isOpen_inside.eventually_mem (center_inside hc)).and
    ((hc.valid.facts.cd_coords (center_inside hc)).continuousAt.norm.eventually
      (ge_mem_nhds (a := δ) (by simpa only [ctr, norm_zero])))
  have stay : Ev (∀ l ∈ Icc i j, C.inside (v l) ∧ ‖C.coords (v l)‖ ≤ δ) :=
    ev_forall.mpr fun l => ev_imp.mpr fun hl =>
      (halo l hl).mem (s := {x | C.inside x ∧ ‖C.coords x‖ ≤ δ}) nearby
  exact ⟨_, _, _, pos, (sp.chain.and stay).mono fun m =>
    Trail.of_chain hc.toPinned bounds m.1 m.2⟩

private lemma halo_box [CellAPI] (hc : C.About P g b)
    (hr : Near (𝓝[>] 0) r) {x : Hy Dir}
    (unit : Ev (rad x.2 = 1)) (box : Ev (C.Box r x)) :
    Near (𝓝 b) x := by
  intro U hu
  have h : Ev (∀ e, rad e.2 = 1 → C.Box r e → e ∈ U) :=
    hr.mem (box_shrinks hc.valid (hc.center.symm ▸ hu))
  exact (h.and (unit.and box)).mono fun m => m.1 _ m.2.1 m.2.2

variable [DiskPastAPI] [EndAPI] [CellAPI] [TailAPI]

/-- Pick an infinite offset on the indicated side of the transition,
still in the segment and still in the cusp. -/
private lemma cusp_offset (hc : C.About P g b) (u : GraphSetup P R g h)
    (sp : Span P R g v i j) (ik : Far i k) (kj : Far k j)
    (he : Near (𝓝 e) (v k)) {s} (p : Peeled g s b 0 e) :
    ∃ l : Hy ℤ, Near s.towards (l-k) ∧ Ev (l ∈ Ioo i j) ∧
      Ev (Cusp s (C.coords (v l))) := by
  have sc := shift_cusp (self_neighbor u) hc (hc.valid.tendsBox.of_le (by decide))
    sp.chain (ev_icc ik.le kj.le) he p
  have : ∀ᶠ m in s.towards, Ev (k+m ∈ Ioo i j ∧ Cusp s (C.coords (v (k+m)))) := by
    filter_upwards [sc] with m hm
    have mem : Ev (k+m ∈ Ioo i j) := by
      filter_upwards [ik.before (m-1), kj.after (m+1)] with _ a b
      exact ⟨by omega, by omega⟩
    exact mem.and (hm (mem.mono fun h => Ioo_subset_Icc_self h))
  have inst : s.towards.IsCountablyGenerated := by
    cases s <;> unfold End.towards <;> infer_instance
  obtain ⟨m, hm, inward⟩ := diag_shift
    (fun m => k+m ∈ Ioo i j ∧ Cusp s (C.coords (v (k+m)))) this
  exact ⟨k+m, by simpa only [add_sub_cancel_left], inward.left, inward.right⟩

private lemma span_law (d : DAG c P R g h B) {C : Node → Cell}
    (hc : ∀ x ∈ c.nodes, (C x).About P g (B x))
    (hr : Near (𝓝[>] 0) r) {x y} (hx : x ∈ c.nodes) (hy : y ∈ c.nodes)
    (sp : Span P R g v i j)
    (bx : Ev ((C x).Box r (v i))) (by' : Ev ((C y).Box r (v j))) :
    Ev (SpanLaw c C r x y i j v) := by
  have T := trial d (fun z hz => ⟨_, hc z hz⟩)
  have hi := halo_box (hc x hx) hr ((sp.state sp.first).mono fun m => m.2) bx
  have hj := halo_box (hc y hy) hr ((sp.state sp.last).mono fun m => m.2) by'
  have tr := T.trace hx hy sp hi hj
  have just : Ev (∀ z ∈ c.nodes, ∀ l ∈ Icc i j, (C z).Box r (v l) → x=z ∨ y=z) := by
    refine ev_fin.mpr fun z hz => ev_forall.mpr fun l => ev_imp.mpr fun hl =>
      ev_imp.mpr fun box => ev_const.mpr ?_
    have h := halo_box (hc z hz) hr ((sp.state hl).mono fun m => m.2) box
    rcases T.on_trace hx hy sp hi hj hl h with h|h|con
    · exact .inl (d.distinct hx hz h.symm)
    · exact .inr (d.distinct hy hz h.symm)
    · have bz := d.closedRay hz
      have ez := bz.end_self .unstable 0
      rw [bz.zero] at ez
      exact .inl (d.distinct hx hz (con.past.toEndsAt.unique ez (d.closedRay hx) bz))
  have pos : Ev (0 < r) := hr.mem (s := Ioi 0) self_mem_nhdsWithin
  rcases eq_or_ne x y with rfl|ne
  · obtain ⟨_, _, δ, hδ, t⟩ := halo_trail (hc x hx) sp (tr.same rfl)
    have sm : Ev (r ≤ δ) :=
      hr.mem (s := Iic δ) (nhdsWithin_le_nhds (ge_mem_nhds hδ))
    filter_upwards [pos, sm, t, bx, by', just] with _ r0 rδ trail bi bj J
    have stay := trail.stays r0 rδ bi bj
    refine ⟨fun _ => rfl, fun _ => stay, fun h => (h rfl).elim, fun hz => J _ hz _, ?_, ?_⟩
    · intro h hn
      exact (hn (stay _ ⟨by omega, h⟩)).elim
    · intro h hn
      exact (hn (stay _ ⟨by omega, by omega⟩)).elim
  · obtain ⟨k, e, f⟩ := tr.move ne
    obtain ⟨l, off, inl, cl⟩ :=
      cusp_offset (hc x hx) d.setup sp f.left f.right f.center f.connector.past
    obtain ⟨m, aft, inm, cm⟩ :=
      cusp_offset (hc y hy) d.setup sp f.left f.right f.center f.connector.future
    have bef : Far l k := by
      have flip := tendsto_neg_atBot_atTop.comp off
      simpa only [Function.comp_def, neg_sub] using! flip
    have sl : Span P R g v i l := sp.sub (.of_forall le_rfl)
      (inl.mono fun h => h.2.le) (inl.mono fun h => h.1.le)
    have sm : Span P R g v m j := sp.sub (inm.mono fun h => h.1.le)
      (.of_forall le_rfl) (inm.mono fun h => h.2.le)
    obtain ⟨_, _, _, _, L⟩ := halo_trail (hc x hx) sl fun n hn =>
      f.before hn.left (tendsto_atTop_mono' _ (hn.mono fun h => sub_le_sub_left h.2 _) bef)
    obtain ⟨_, _, _, _, M⟩ := halo_trail (hc y hy) sm fun n hn =>
      f.after (tendsto_atTop_mono' _ (hn.mono fun h => sub_le_sub_right h.1 _) aft) hn.right
    filter_upwards [pos, just, L, M, inl, inm, bx, by', cl, cm] with _ r0 J X Y hl hm bi bj c₁ c₂
    obtain ⟨il, lj⟩ := hl
    exact ⟨fun h => by omega, fun h => (ne h).elim, fun _ => f.connector.edge,
      fun hz => J _ hz _, fun _ => X.leaves r0 il bi c₁, fun _ => Y.enters r0 hm.2 c₂ bj⟩

lemma box_rule (d : DAG c P R g h B) {C : Node → Cell}
    (hc : ∀ x ∈ c.nodes, (C x).About P g (B x)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), BoxRule c P R g C r := by
  refine eventually_iff_near.mpr fun r hr => ?_
  suffices a : Ev (∀ x ∈ c.nodes, ∀ y ∈ c.nodes, ∀ i j v, i ≤ j →
      SeamChain P R g (Icc i j) v →
      (C x).Box r (v i) → (C y).Box r (v j) → SpanLaw c C r x y i j v) from
    a.mono fun m _ _ _ _ _ hx hy => m _ hx _ hy _ _ _
  exact ev_fin.mpr fun _ hx => ev_fin.mpr fun _ hy =>
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
    ev_imp.mpr fun le => ev_imp.mpr fun chain => ev_imp.mpr fun bx => ev_imp.mpr
      (span_law d hc hr hx hy ⟨le, chain⟩ bx)

theorem makeBlockAPI [SeamAPI] : BlockAPI where
  open_strictBox := open_strictBox
  center_strictBox h _ := center_strictBox h
  compact_box h _ := compact_box h
  box_shrinks h _ := box_shrinks h
  wall := wall
  wall_error := wall_error
  red_block h _ := red_block h
  outside h _ := outside h
  box_rule h _ := box_rule h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Graf.makeBlockAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf
