module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.TrialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintBaseLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Directed correction of controls

In our periodic cylinder experiment the initial data are only allowed to vary
in a strip on the post side of the sheet. This file records elementary geometry
(in particular for applying the directed constraint solver), and the linear
space of allowed controls. It packages our simultaneous directed solver
for the entire family of strips at small positive depths (or depth zero).
It also sets up notation for tracking errors and uses this to derive our
comparison estimate on the constraint pairs (`sharp`). See An2–An3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Experiment

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section

noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter PDE
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

section

def levels : Set ℝ := Icc 0 (1/8)

theorem zero_level : (0 : ℝ) ∈ levels := ⟨le_rfl, by norm_num⟩

variable {b : ℝ}

private theorem strip_chart (hb : b ∈ levels) {x : V 3} (hx : x ∈ strip b) {n : ℤ}
    (hn : |x 0 - 1/4 - n| < 3/4) : |x 0 - 1/4 - n| ≤ 1/4 - b := by
  obtain ⟨k, hk⟩ := hx
  have hr : |(k : ℝ) - n| < 1 :=
    (abs_sub_le _ (x 0 - 1/4) _).trans_lt (by
      rw [abs_sub_comm (k : ℝ)]
      exact (add_lt_add_of_le_of_lt (hk.trans (sub_le_self _ hb.1)) hn).trans_eq (by norm_num))
  have : |k - n| < 1 := by exact_mod_cast hr
  have : k = n := by rw [abs_lt] at this; omega
  exact this ▸ hk

theorem strip_closed (hb : b ∈ levels) : IsClosed (strip b) := by
  refine isClosed_iff_frequently.mpr fun x hx => ?_
  let n := round (x 0 - 1/4)
  have hc : Continuous (fun y : V 3 => |y 0 - 1/4 - (n : ℝ)|) :=
    ((continuous_apply _).sub continuous_const |>.sub continuous_const).abs
  have he : ∀ᶠ y in 𝓝 x, |y 0 - 1/4 - (n : ℝ)| < 3/4 :=
    hc.continuousAt.eventually (gt_mem_nhds ((abs_sub_round _).trans_lt (by norm_num)))
  exact ⟨n, isClosed_Iic.mem_of_frequently_of_tendsto
    ((hx.and_eventually he).mono fun _ h => strip_chart hb h.1 h.2) hc.continuousAt⟩

theorem strip_periodic : IsPeriodic (fun x => x ∈ strip b) := by
  intro x n
  apply propext
  change (∃ k : ℤ, |x 0 + ↑(n 0) - 1/4 - ↑k| ≤ 1/4 - b) ↔ _
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - n 0, ?_⟩
    rw [Int.cast_sub, sub_sub_eq_add_sub, sub_add_eq_add_sub]
    exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k + n 0, ?_⟩
    rw [Int.cast_add, add_sub_right_comm, add_sub_add_right_eq_sub]
    exact hk

theorem mem_strip_iff (hb : b ∈ levels) {x : V 3} (hx : |x 0| < 1/4) :
    x ∈ strip b ↔ b ≤ x 0 := by
  have h : |x 0 - 1/4 - ((0 : ℤ) : ℝ)| < 3/4 := by
    rw [Int.cast_zero, sub_zero]
    apply (abs_sub _ _).trans_lt
    exact (add_lt_add_of_lt_of_le hx le_rfl).trans (by norm_num)
  have hc : x ∈ strip b ↔ |x 0 - 1/4 - ((0 : ℤ) : ℝ)| ≤ 1/4 - b :=
    ⟨fun hm => strip_chart hb hm h, fun hm => ⟨_, hm⟩⟩
  rw [hc, Int.cast_zero, sub_zero, abs_le, le_sub_iff_add_le, neg_sub, sub_add_cancel]
  exact and_iff_left (by linarith only [hb.2, (abs_lt.mp hx).2])

theorem pre_strip (hb : b ∈ levels) {x : V 3} (hx : |x 0| < 1/4) (h : x 0 ≤ b) :
    x ∈ closure (strip b)ᶜ := by
  have hs : (fun y : V 3 => y 0) ⁻¹' Ioo (-(1/4)) b ⊆ (strip b)ᶜ := by
    intro y hy
    have hy' : |y 0| < 1/4 :=
      abs_lt.mpr ⟨hy.1, hy.2.trans (hb.2.trans_lt (by norm_num))⟩
    exact fun h => hy.2.not_ge ((mem_strip_iff hb hy').mp h)
  have ho : IsOpenMap (fun y : V 3 => y 0) := isOpenMap_eval _
  refine closure_mono hs (ho.preimage_closure_subset_closure_preimage ?_)
  rw [closure_Ioo (by linarith only [hb.1])]
  exact ⟨(abs_lt.mp hx).1.le, h⟩

theorem strip_front {x : V 3} {a : ℝ} (hx : ‖x‖ < a) :
    ¬ Metric.ball x a ⊆ strip 0 := by
  have h0 : 0 ∈ closure (strip 0)ᶜ :=
    pre_strip zero_level (by change |(0 : ℝ)| < _; norm_num) le_rfl
  have hb : Metric.ball x a ∈ 𝓝 (0 : V 3) :=
    Metric.isOpen_ball.mem_nhds ((dist_zero_left x).trans_lt hx)
  intro hs
  exact mem_closure_iff_frequently.mp h0 (mem_of_superset hb fun _ hy hn => hn (hs hy))

private theorem strip_cone_bound {x y z n t : ℝ} (hb : b ∈ levels) (hy : |y - 1/4 - n| ≤ 1/4 - b)
    (hxy : |y - x| < 1/16) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hz : |z - (y + t * (-(x - 1/4 - n)))| < t * (1/16)) :
    |z - 1/4 - n| ≤ 1/4 - b :=
  calc
    _ = |z - (y + t * (-(x - 1/4 - n))) + ((1-t) * (y - 1/4 - n) + t * (y-x))| := by
      congr 1
      ring
    _ ≤ |z - (y + t * (-(x - 1/4 - n)))| +
        (|(1-t) * (y - 1/4 - n)| + |t * (y-x)|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ t * (1/16) + ((1-t) * (1/4 - b) + t * (1/16)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_pos ht.1]
      exact add_le_add hz.le (add_le_add
        (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hxy.le ht.1.le))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hb.2 ht.1.le]

theorem strip_cone (x : V 3) : ∃ r > (0 : ℝ), ∃ v : V 3, ∀ b ∈ levels, ∀ y ∈ strip b,
    dist x y < r → ∀ t ∈ Ioc (0 : ℝ) 1, Metric.ball (y + t • v) (t*r) ⊆ strip b := by
  let n := round (x 0 - 1/4)
  let v : V 3 := fun _ => -(x 0 - 1/4 - (n : ℝ))
  refine ⟨1/16, by norm_num, v, ?_⟩
  intro b hb y hy hxy t ht z hz
  have h₁ : |y 0 - x 0| < 1/16 :=
    (dist_le_pi_dist y x 0).trans_lt ((dist_comm y x).trans_lt hxy)
  have h₂ : |y 0 - 1/4 - (n : ℝ)| < 3/4 :=
    (abs_sub_le _ (x 0 - 1/4) _).trans_lt (by
      rw [sub_sub_sub_cancel_right]
      exact (add_lt_add_of_lt_of_le h₁ (abs_sub_round _)).trans (by norm_num))
  exact ⟨n, strip_cone_bound hb (strip_chart hb hy h₂) h₁ ht
    ((dist_le_pi_dist z (y + t • v) 0).trans_lt hz)⟩

end

/-! ## Smooth periodic slice fields -/

section Regular

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth and periodic. -/
structure Regular (f : V 3 → E) : Prop where
  cd : ContDiff ℝ ∞ f
  per : IsPeriodic f

namespace Regular

variable {f g : V 3 → E}

theorem zero : Regular (0 : V 3 → E) := ⟨contDiff_const, isPeriodic_const _⟩

theorem add (hf : Regular f) (hg : Regular g) : Regular (f + g) :=
  ⟨hf.cd.add hg.cd, hf.per.add hg.per⟩

theorem sub (hf : Regular f) (hg : Regular g) : Regular (f - g) :=
  ⟨hf.cd.sub hg.cd, hf.per.sub hg.per⟩

theorem smul (hf : Regular f) (t : ℝ) : Regular (t • f) :=
  ⟨contDiff_const.smul hf.cd, hf.per.comp (t • ·)⟩

theorem prodMk {g : V 3 → F} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => (f x, g x)) := ⟨hf.cd.prodMk hg.cd, hf.per.prodMk hg.per⟩

theorem fst {f : V 3 → E × F} (hf : Regular f) : Regular (fun x => (f x).1) :=
  ⟨hf.cd.fst, hf.per.comp _⟩

theorem snd {f : V 3 → E × F} (hf : Regular f) : Regular (fun x => (f x).2) :=
  ⟨hf.cd.snd, hf.per.comp _⟩

theorem post (hf : Regular f) (p : E → F) (hp : ∀ x, ContDiffAt ℝ ∞ p (f x)) :
    Regular (fun x => p (f x)) :=
  ⟨contDiff_iff_contDiffAt.mpr fun x => (hp x).comp x hf.cd.contDiffAt, hf.per.comp p⟩

theorem tends {ι : Type} {l : Filter ι} (hf : Regular f) :
    TendsCOn ∞ l (fun _ => f) f univ := fun _ _ => hf.cd.contDiffAt.tendsCAt

theorem of_tends {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → V 3 → E}
    (ht : TendsCOn ∞ l u f univ) (hu : ∀ᶠ i in l, IsPeriodic (u i)) :
    Regular f := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => (ht x trivial).contDiffAt, ?_⟩
  intro x n
  exact tendsto_nhds_unique_of_eventuallyEq
    ((ht _ trivial).tendsto_apply tendsto_const_nhds)
    ((ht _ trivial).tendsto_apply tendsto_const_nhds)
    (hu.mono fun _ hi => hi x n)

end Regular

end Regular

/-! ## Control space -/

/-- A raw input; also our data coordinates. -/
abbrev Dial := V 3 → Control

def pair (f : Dial) : Constraint.Pair := fun x => (f x).1

/-- Allowed perturbations. -/
structure Allowed (f : Dial) : Prop where
  regular : Regular f
  symm : Constraint.IsSymm (pair f)
  outside : ∀ x ∉ strip 0, f x = 0

namespace Allowed

variable {f g : Dial}

theorem zero : Allowed 0 := ⟨.zero, Constraint.IsSymm.zero, fun _ _ => rfl⟩

theorem add (hf : Allowed f) (hg : Allowed g) : Allowed (f + g) := by
  refine ⟨hf.regular.add hg.regular, hf.symm.add hg.symm, fun x hx => ?_⟩
  rw [Pi.add_apply, hf.outside x hx, hg.outside x hx, add_zero]

theorem smul (hf : Allowed f) (t : ℝ) : Allowed (t • f) := by
  refine ⟨hf.regular.smul t, hf.symm.smul t, fun x hx => ?_⟩
  rw [Pi.smul_apply, hf.outside x hx, smul_zero]

theorem closed {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → Dial}
    (hu : ∀ᶠ i in l, Allowed (u i)) (ht : TendsCOn ∞ l u f univ) :
    Allowed f := by
  have hcl : IsClosed {x : Mat 3 3 | x.IsSymm} :=
    isClosed_eq continuous_id.matrix_transpose continuous_id
  refine ⟨Regular.of_tends ht (hu.mono fun _ hi => hi.regular.per), ?_, ?_⟩
  · intro x
    have h := ((ht x trivial).tendsto_apply tendsto_const_nhds).fst_nhds
    exact ⟨hcl.mem_of_tendsto h.fst_nhds (hu.mono fun _ hi => (hi.symm x).1),
      hcl.mem_of_tendsto h.snd_nhds (hu.mono fun _ hi => (hi.symm x).2)⟩
  · intro x hx
    exact tendsto_nhds_unique_of_eventuallyEq ((ht x trivial).tendsto_apply tendsto_const_nhds)
      tendsto_const_nhds (hu.mono fun _ hi => hi.outside x hx)

end Allowed

/-! ## Infrastructure for first variation comparisons -/

section

variable {X Y E F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type} {l : Filter ι} {t : ι → ℝ} {Ω : Set X}

/-- Scale in comparisons. We allow both the case tending to zero
(for tracking) and constant one (for existence and continuity). -/
structure Scale (l : Filter ι) (t : ι → ℝ) : Prop where
  ne : ∀ᶠ i in l, t i ≠ 0
  converges : ∃ c, Tendsto t l (𝓝 c)

theorem Scale.one : Scale l (fun _ => 1) :=
  ⟨.of_forall fun _ => one_ne_zero, _, tendsto_const_nhds⟩

/-- Smooth little-o at scale `t`. -/
structure Tiny (l : Filter ι) (t : ι → ℝ) (f : ι → X → E) (Ω : Set X) : Prop where
  out : TendsCOn ∞ l (fun i => (t i)⁻¹ • f i) 0 Ω

namespace Tiny

variable {f g : ι → X → E}

theorem zero : Tiny l t (0 : ι → X → E) Ω := by
  refine ⟨?_⟩
  simp only [Pi.zero_apply, smul_zero]
  exact fun _ _ => tendsCAt_fixed

theorem one (h : TendsCOn ∞ l f 0 Ω) : Tiny l (fun _ => 1) f Ω := by
  refine ⟨?_⟩
  simpa only [inv_one, one_smul]

theorem tend (hf : Tiny l t f Ω) (ht : Scale l t) : TendsCOn ∞ l f 0 Ω := by
  obtain ⟨c, hc⟩ := ht.converges
  intro x hx
  refine ((tendsCAt_const hc).smul (hf.out x hx)).congr ?_ ?_
  · exact (tendsto_fst.eventually ht.ne).mono fun _ hn => smul_inv_smul₀ hn _
  · exact .of_forall fun _ => smul_zero c

theorem congr (hf : Tiny l t f Ω) (h : f =ᶠ[l] g) : Tiny l t g Ω := by
  refine ⟨hf.out.congr (fun _ _ => ?_) (fun _ _ => .rfl)⟩
  exact (tendsto_fst.eventually h).mono fun _ he => by rw [he]

theorem add (hf : Tiny l t f Ω) (hg : Tiny l t g Ω) :
    Tiny l t (fun i => f i + g i) Ω := by
  refine ⟨?_⟩
  simp only [smul_add]
  have h : TendsCOn ∞ l (fun i => (t i)⁻¹ • f i + (t i)⁻¹ • g i) (0 + 0) Ω :=
    hf.out.add hg.out
  rwa [add_zero] at h

theorem flip (hf : Tiny l t (fun i => f i - g i) Ω) :
    Tiny l t (fun i => g i - f i) Ω := by
  refine ⟨fun x hx => ?_⟩
  have h : TendsCAt ∞ l (fun i => -((t i)⁻¹ • (f i - g i))) (-0) x :=
    (hf.out x hx).neg
  simpa only [← smul_neg, neg_sub, neg_zero] using h

theorem prodMk {g : ι → X → F} (hf : Tiny l t f Ω) (hg : Tiny l t g Ω) :
    Tiny l t (fun i x => (f i x, g i x)) Ω :=
  ⟨fun x hx => (hf.out x hx).prodMk (hg.out x hx)⟩

theorem fst {f : ι → X → E × F} (hf : Tiny l t f Ω) :
    Tiny l t (fun i x => (f i x).1) Ω :=
  ⟨fun x hx => (hf.out x hx).fst⟩

theorem snd {f : ι → X → E × F} (hf : Tiny l t f Ω) :
    Tiny l t (fun i x => (f i x).2) Ω :=
  ⟨fun x hx => (hf.out x hx).snd⟩

end Tiny

/-- Two families with smooth common limit and tiny difference. -/
structure Match (l : Filter ι) (t : ι → ℝ) (f g : ι → X → E) (a : X → E) (Ω : Set X) :
    Prop where
  left : TendsCOn ∞ l f a Ω
  right : TendsCOn ∞ l g a Ω
  diff : Tiny l t (fun i => g i - f i) Ω

namespace Match

variable {f g : ι → X → E} {a : X → E}

theorem refl (hf : TendsCOn ∞ l f a Ω) : Match l t f f a Ω := by
  refine ⟨hf, hf, ?_⟩
  simp only [sub_self]
  exact Tiny.zero

theorem of_right (hg : TendsCOn ∞ l g a Ω) (hd : Tiny l t (fun i => g i - f i) Ω)
    (ht : Scale l t) : Match l t f g a Ω := by
  refine ⟨?_, hg, hd⟩
  simpa only [Pi.sub_apply, sub_sub_cancel, Pi.zero_apply, sub_zero]
    using hg.sub (hd.tend ht)

@[elab_without_expected_type]
theorem prodMk {f' g' : ι → X → F} {a' : X → F}
    (h : Match l t f g a Ω) (h' : Match l t f' g' a' Ω) :
    Match l t (fun i x => (f i x, f' i x)) (fun i x => (g i x, g' i x))
      (fun x => (a x, a' x)) Ω :=
  ⟨fun x hx => (h.left x hx).prodMk (h'.left x hx),
    fun x hx => (h.right x hx).prodMk (h'.right x hx), h.diff.prodMk h'.diff⟩

theorem pre {Ω' : Set Y} (h : Match l t f g a Ω)
    (p : Y → X) (hp : ContDiff ℝ ∞ p) (hp' : MapsTo p Ω' Ω) :
    Match l t (fun i x => f i (p x)) (fun i x => g i (p x)) (fun x => a (p x)) Ω' :=
  ⟨fun _ hx => hp.contDiffAt.tendsCAt.andThen (h.left _ (hp' hx)),
    fun _ hx => hp.contDiffAt.tendsCAt.andThen (h.right _ (hp' hx)),
    ⟨fun _ hx => hp.contDiffAt.tendsCAt.andThen (h.diff.out _ (hp' hx))⟩⟩

@[elab_without_expected_type]
theorem post [CompleteSpace F] (h : Match l t f g a Ω)
    (p : E → F) (hp : ∀ x ∈ Ω, ContDiffAt ℝ ∞ p (a x)) :
    Match l t (fun i x => p (f i x)) (fun i x => p (g i x)) (fun x => p (a x)) Ω := by
  refine ⟨fun x hx => (h.left x hx).post (hp x hx),
    fun x hx => (h.right x hx).post (hp x hx), ⟨fun x hx => ?_⟩⟩
  exact ((h.left x hx).smul_sub_post (c := fun i => (t i)⁻¹)
    (h.right x hx) (h.diff.out x hx) (hp x hx).tendsCAt (by simp) (by simp)).congr
    (.of_forall fun _ => rfl) (.of_forall fun _ => map_zero _)

end Match

end

section Grad

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} {l : Filter ι} {t : ι → ℝ}
    {f g : ι → V n → E} {a : V n → E} {x : V n}

@[elab_without_expected_type]
theorem tends_pd (h : TendsCAt ∞ l f a x) (j : Fin n) :
    TendsCAt ∞ l (fun i => pd j (f i)) (pd j a) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply (tendsCAt_fixed (c := Pi.single j 1))

@[elab_without_expected_type]
theorem tends_grad (h : TendsCAt ∞ l f a x) :
    TendsCAt ∞ l (fun i => grad (f i)) (grad a) x :=
  TendsCAt.pi fun j => tends_pd h j

@[elab_without_expected_type]
theorem slope_grad {d : V n → E} (hf : TendsCAt ∞ l f a x) (hg : TendsCAt ∞ l g a x)
    (hd : TendsCAt ∞ l (fun i => (t i)⁻¹ • (g i - f i)) d x) :
    TendsCAt ∞ l (fun i => (t i)⁻¹ • (grad (g i) - grad (f i))) (grad d) x := by
  refine (tends_grad hd).congr ?_ .rfl
  filter_upwards [hg.eventually_differentiableAt (by simp),
    hf.eventually_differentiableAt (by simp)] with z hg hf
  funext j
  unfold grad
  rw [pd_const_smul, pd_sub hg hf]
  rfl

@[elab_without_expected_type]
theorem Match.grad {Ω : Set (V n)} (h : Match l t f g a Ω) :
    Match l t (fun i => grad (f i)) (fun i => grad (g i)) (grad a) Ω := by
  refine ⟨fun x hx => tends_grad (h.left x hx), fun x hx => tends_grad (h.right x hx),
    ⟨fun x hx => ?_⟩⟩
  have hd := slope_grad (h.left x hx) (h.right x hx) (h.diff.out x hx)
  have : SmoothBranching.grad (0 : V n → E) = 0 := funext fun _ => funext fun _ => pd_zero
  rwa [this] at hd

theorem Regular.grad {a : V 3 → E} (h : Regular a) : Regular (grad a) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun x k => ?_⟩
  · exact (tends_grad (h.tends (l := pure ()) x trivial)).contDiffAt
  · rw [← grad_translate, show (fun y => a (y + _)) = a from funext fun _ => h.per _ k]

end Grad

/-! ## Directed correction -/

open Constraint

variable {ι : Type} {l : Filter ι}

theorem le_inf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top)

theorem Regular.pair_ball {v : Pair} (hv : Regular v) (k : ℕ) : ∃ a, PairBall k v a := by
  obtain ⟨_, h⟩ := hv.per.exists_hBall (hv.cd.of_le (m := (k+1 : ℕ)) (le_inf _))
  exact ⟨_, PairBall.of_both h⟩

theorem eventually_valid [Change.API] {w : ι → Pair} {v : Pair}
    (hv : Constraint.Valid v)
    (ht : TendsCOn ∞ l w v univ) (hw : ∀ᶠ i in l, IsPeriodic (w i) ∧ IsSymm (w i)) :
    ∀ᶠ i in l, Constraint.Valid (w i) := by
  rcases l.eq_or_neBot with rfl|h
  · exact eventually_bot
  have hp := hw.mono fun _ hi => hi.1
  obtain ⟨_, ha⟩ := (Regular.of_tends ht hp).pair_ball 6
  obtain ⟨_, hd, h⟩ := Change.API.stable hv ha
  exact (hw.and (ht.shrinks_hBall_sub (le_inf 7) hp _ hd)).mono
    fun _ hi => h hi.1.2 (.of_both hi.2)

/-- Modified constraint map in cofactor and momentum variables. -/
def Φ (Λ : ℝ) (v : Pair) : Source := Contract.phi (N Λ) v

section

-- Write Φ as a smooth function of partial derivatives, to shorten
-- regularity, convergence, and locality arguments.

local notation "M" => Mat 3 3
local notation "I" => Fin 3

private def lead (h : (I → I → M) × (I → M)) : ℝ × V 3 :=
  (∑ i, ∑ j, h.1 i j i j, fun i => ∑ j, h.2 j i j)

private theorem lead_cd : ContDiff ℝ ∞ lead := by
  unfold lead
  refine ContDiff.prodMk (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
    (contDiff_pi.mpr fun i => ContDiff.sum fun j _ => ?_)
  · fun_prop
  · fun_prop

variable {v w : Pair}

theorem tends_Φ [Change.API] (Λ : ℝ) {u : ι → Pair} (hu : TendsCOn ∞ l u v univ)
    (hv : Constraint.Valid v) : TendsCOn ∞ l (fun i => Φ Λ (u i)) (Φ Λ v) univ := by
  intro x hx
  have h := hu x hx
  have hg := h.prodMk (tends_grad h.fst)
  have hs : TendsCAt ∞ l
      (fun k y i j => pd i (pd j (fst (u k))) y)
      (fun y i j => pd i (pd j (fst v)) y) x :=
    .pi fun i => .pi fun j => tends_pd (tends_pd h.fst j) i
  have hlow := Change.API.lower Λ (z := Change.jet v x) (hv.2 x).det_pos
  exact ((hs.prodMk (tends_grad h.snd)).post lead_cd.contDiffAt).add (hg.post hlow)

private theorem grad_trans {f g : V 3 → M} {x c : V 3}
    (h : f =ᶠ[𝓝 x] fun y => g (y + c)) : grad f x = grad g (x+c) :=
  (grad_congr h).trans (grad_translate g c x)

private theorem Φ_trans (Λ : ℝ) {x c : V 3} (h : v =ᶠ[𝓝 x] fun y => w (y+c)) :
    Φ Λ v x = Φ Λ w (x+c) := by
  have hf : fst v =ᶠ[𝓝 x] fun y => fst w (y+c) := h.fun_comp Prod.fst
  have hs : snd v =ᶠ[𝓝 x] fun y => snd w (y+c) := h.fun_comp Prod.snd
  have hj (j) : pd j (fst v) =ᶠ[𝓝 x] fun y => pd j (fst w) (y+c) :=
    hf.eventuallyEq_nhds.mono fun _ he => congrFun (grad_trans he) j
  have hij : (fun i j => pd i (pd j (fst v)) x) = (fun i j => pd i (pd j (fst w)) (x+c)) :=
    funext fun i => funext fun j => congrFun (grad_trans (hj j)) i
  exact congrArg₂ (· + ·)
    (congrArg lead (congrArg₂ Prod.mk hij (grad_trans hs)))
    (congrArg (Change.lower Λ) (congrArg₂ Prod.mk h.eq_of_nhds (grad_trans hf)))

theorem Φ_congr (Λ : ℝ) {x : V 3} (h : v =ᶠ[𝓝 x] w) : Φ Λ v x = Φ Λ w x := by
  exact (Φ_trans (c := 0) Λ (by simpa only [add_zero] using h)).trans
    (congrArg (Φ Λ w) (add_zero x))

theorem Φ_per (Λ : ℝ) (hv : IsPeriodic v) : IsPeriodic (Φ Λ v) :=
  fun _ n => (Φ_trans Λ (.of_forall fun y => (hv y n).symm)).symm

theorem Regular.phi [Change.API] (hv : Regular v) (h : Constraint.Valid v) (Λ : ℝ) :
    Regular (Φ Λ v) :=
  ⟨contDiff_iff_contDiffAt.mpr fun x =>
    (tends_Φ (l := pure ()) Λ hv.tends h x trivial).contDiffAt, Φ_per Λ hv.per⟩

end

def strips := strip '' levels

theorem strips_zero : strip 0 ∈ strips := mem_image_of_mem _ zero_level

theorem cone : ConeFamily strips where
  closed := by rintro _ ⟨_, hb, rfl⟩; exact strip_closed hb
  periodic := by rintro _ ⟨_, _, rfl⟩ x n; exact (strip_periodic x n).to_iff
  cone x := by
    obtain ⟨r, hr, v, hv⟩ := strip_cone x
    refine ⟨r, hr, v, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hv b hb

/-- A directed solver calibrated at some flat datum. Its collar thickness
and solver radius are fixed **before** considering a near-flat mother metric. -/
structure Kit where
  flat : Pair
  a : ℝ
  δ : ℝ
  corr : ℝ → Pair → Source → Pair
  a_pos : 0 < a
  δ_pos : 0 < δ
  sol : Contract.Solution N 0 flat strips (fun D => front D a) δ corr

theorem Kit.exists [Encoded.API] {v : Pair} (hv : Constraint.Valid v) (hr : Regular v) :
    ∃ k : Kit, k.flat = v := by
  obtain ⟨a, ha, δ, hδ, c, hs⟩ := Encoded.API.directed 0 _ _ hv (hr.pair_ball _) cone
  exact ⟨⟨v, a, δ, c, ha, hδ, hs⟩, rfl⟩

/-- Fixed slice for an experiment, admitting initial-data perturbations.
Everything in the comparison theorem is at fixed `Λ`. -/
structure Seed extends Kit where
  Λ : ℝ
  μ : Dial
  near : PairBall 7 (pair μ - flat) (δ/2)
  close : |Λ - 0| ≤ δ
  regular : Regular μ
  valid : Constraint.Valid (pair μ)

namespace Seed

variable (s : Seed)

def raw (u : Dial) : Pair := pair s.μ + pair u

def f (u : Dial) : Source := Φ s.Λ (pair s.μ) - Φ s.Λ (s.raw u)

def correction (u : Dial) : Pair := s.corr s.Λ (s.raw u) (s.f u)

/-- Corrected data coordinates. -/
def target (u : Dial) : Dial := fun x => ((s.raw u + s.correction u) x, ((s.μ + u) x).2)

theorem raw_zero : s.raw 0 = pair s.μ := add_zero _
theorem f_zero : s.f 0 = 0 := by rw [f, raw_zero, sub_self]

theorem raw_regular {u} (h : Allowed u) : Regular (s.raw u) :=
  s.regular.fst.add h.regular.fst

theorem raw_tends {u : ι → Dial} {w} (ht : TendsCOn ∞ l u w univ) :
    TendsCOn ∞ l (fun i => s.raw (u i)) (s.raw w) univ :=
  fun x hx => (s.regular.fst.tends x hx).add (ht x hx).fst

theorem f_tends [Change.API] {u : ι → Dial} {w} (ht : TendsCOn ∞ l u w univ)
    (hv : Constraint.Valid (s.raw w)) :
    TendsCOn ∞ l (fun i => s.f (u i)) (s.f w) univ :=
  (s.regular.fst.phi s.valid s.Λ).tends.sub (tends_Φ s.Λ (s.raw_tends ht) hv)

theorem raw_eq {U} {u v} (h : EqOn u v U) : EqOn (s.raw u) (s.raw v) U := by
  intro x hx
  change (s.μ x).1 + (u x).1 = (s.μ x).1 + (v x).1
  rw [h hx]

theorem f_eq {U} (ho : IsOpen U) {u v} (h : EqOn u v U) : EqOn (s.f u) (s.f v) U := by
  intro x hx
  simp only [f, Pi.sub_apply]
  rw [Φ_congr _ ((s.raw_eq h).eventuallyEq_of_mem (ho.mem_nhds hx))]

/-- Small enough to feed to the directed solver. -/
structure Ready (u : Dial) : Prop where
  allowed : Allowed u
  valid : Constraint.Valid (s.raw u)
  near : PairBall 7 (s.raw u - s.flat) s.δ
  small : HBall 6 (s.f u) s.δ

theorem ready_zero : s.Ready 0 := by
  refine ⟨.zero, ?_, ?_, ?_⟩
  · rw [raw_zero]; exact s.valid
  · rw [raw_zero]; exact s.near.mono (half_le_self s.δ_pos.le)
  · rw [f_zero]; exact HBall.zero_of_nonneg s.δ_pos.le

theorem eventually_ready [Change.API] {u : ι → Dial} (hu : ∀ᶠ i in l, Allowed (u i))
    (ht : TendsCOn ∞ l u 0 univ) : ∀ᶠ i in l, s.Ready (u i) := by
  have hr := s.raw_tends ht
  have hf := s.f_tends ht s.ready_zero.valid
  rw [raw_zero] at hr
  rw [f_zero] at hf
  have hp := hu.mono fun _ hi => (s.raw_regular hi).per
  have hs : ∀ᶠ i in l, Constraint.IsSymm (s.raw (u i)) :=
    hu.mono fun _ hi => s.valid.1.add hi.symm
  have hfp : ∀ᶠ i in l, IsPeriodic (s.f (u i)) := hp.mono fun _ hi =>
    (Φ_per s.Λ s.regular.fst.per).sub (Φ_per s.Λ hi)
  filter_upwards [hu, eventually_valid s.valid hr (hp.and hs),
    hf.shrinks_hBall (le_inf 6) hfp _ s.δ_pos,
    hr.shrinks_hBall_sub (le_inf 8) hp _ (half_pos s.δ_pos)] with i hi hv hf hn
  exact ⟨hi, hv, ((PairBall.of_both hn).sub_trans s.near).mono (add_halves _).le, hf⟩

private lemma supp {X E : Type} [AddGroup E] {u v : X → E} {U : Set X} :
    Function.support (u - v) ⊆ U ↔ EqOn u v Uᶜ := by
  rw [Function.support_subset_iff']
  exact ⟨fun h x hx => sub_eq_zero.mp (h x hx), fun h _ hx => sub_eq_zero.mpr (h hx)⟩

namespace Ready

variable {s} {u : Dial}

theorem input (h : s.Ready u) :
    Contract.Input s.flat (strip 0) s.δ (s.raw u) (s.f u) := by
  have he : EqOn u 0 (strip 0)ᶜ := fun x hx => h.allowed.outside x hx
  have hf := s.f_eq (strip_closed zero_level).isOpen_compl he
  rw [f_zero] at hf
  exact ⟨h.valid.1, h.near, h.small, Function.support_subset_iff'.mpr (fun _ hx => hf hx)⟩

theorem target_Φ (h : s.Ready u) {x : V 3} (hx : ‖x‖ < s.a) :
    Φ s.Λ (pair (s.target u)) x = Φ s.Λ (pair s.μ) x := by
  have he : Φ s.Λ (pair (s.target u)) x = (Φ s.Λ (s.raw u) + s.f u) x :=
    s.sol.eqn strips_zero s.close h.input (strip_front hx)
  rwa [f, add_sub_cancel] at he

theorem target_symm (h : s.Ready u) : Constraint.IsSymm (pair (s.target u)) :=
  h.valid.1.add (s.sol.symm strips_zero s.close h.input)

theorem agree (h : s.Ready u) {v : Dial} (hv : s.Ready v) {b : ℝ} (hb : b ∈ levels)
    (hd : u - v ∈ raised b) : EqOn (s.target u) (s.target v) (strip b)ᶜ := by
  change EqOn (u - v) 0 _ at hd
  have he : EqOn u v (strip b)ᶜ := fun _ hx => sub_eq_zero.mp (hd hx)
  have hc : EqOn (s.correction u) (s.correction v) (strip b)ᶜ :=
    supp.mp (s.sol.triangular strips_zero (mem_image_of_mem _ hb) s.close h.input hv.input
      (supp.mpr (s.raw_eq he)) (supp.mpr (s.f_eq (strip_closed hb).isOpen_compl he)))
  intro x hx
  simp only [target, Pi.add_apply]
  rw [s.raw_eq he hx, hc hx, he hx]

theorem target_regular [Change.API] (h : s.Ready u) : Regular (s.target u) := by
  have hr := s.raw_regular h.allowed
  have hf : Regular (s.f u) :=
    (s.regular.fst.phi s.valid _).sub (hr.phi h.valid _)
  have high (m : ℕ) (hm : 6 ≤ m) : ∃ p, PairBall (m+1) (s.correction u) p := by
    obtain ⟨_, h₁⟩ := hr.pair_ball (m+1)
    obtain ⟨_, h₂⟩ := hf.per.exists_hBall (hf.cd.of_le (le_inf m))
    obtain ⟨_, hc⟩ := s.sol.estimate m hm
    exact ⟨_, hc.bound strips_zero s.close h.input
      (h₁.mono (le_max_left ..)) (h₂.mono (le_max_right ..)) h₂⟩
  have hc : Regular (s.correction u) := by
    obtain ⟨_, ha⟩ := high 6 le_rfl
    refine ⟨contDiff_infty.mpr fun n => ?_, ha.periodic⟩
    obtain ⟨_, ha⟩ := high (n+6) (by omega)
    exact ha.both.contDiff (by omega)
  exact (hr.add hc).prodMk (s.regular.add h.allowed.regular).snd

end Ready

theorem target_zero : s.target 0 = s.μ := by
  have hc : s.correction 0 = 0 := by
    obtain ⟨p, hp⟩ := (s.raw_regular .zero).pair_ball 7
    obtain ⟨C, he⟩ := s.sol.estimate 6 le_rfl
    have hf : HBall 6 (s.f 0) 0 := s.f_zero.symm ▸ HBall.zero'
    have h := he.bound strips_zero s.close s.ready_zero.input hp (hf.mono hp.nonneg) hf
    rw [mul_zero] at h
    exact h.eq_zero
  funext x
  rw [target, hc, add_zero, add_zero, raw_zero]
  rfl

/-! ### Sharp comparison for corrected data -/

private theorem sharp_bound {u v z : Dial} (hu : s.Ready u) (hv : s.Ready v)
    (hz : Constraint.IsSymm (pair z))
    {m : ℕ} {C : Rate}
    (hc : Contract.Estimates N 0 s.flat strips s.δ s.corr m C)
    {p a : ℝ}
    (hu₁ : PairBall (m+1) (s.raw u) p) (hu₂ : HBall m (s.f u) p)
    (hv₁ : PairBall (m+1) (s.raw v) p) (hv₂ : HBall m (s.f v) p)
    (h₁ : PairBall (m+1) (pair (z - s.target u - (v - u))) a)
    (h₂ : HBall m (Φ s.Λ (pair z) - Φ s.Λ (pair (s.target u))) a) :
    PairBall (m+1) (pair (z - s.target v)) (C p * a) := by
  refine hc.sharp strips_zero s.close s.close hu.input hv.input hu₁ hu₂ hv₁ hv₂ hz ?_ ?_
  · change PairBall _ (pair z - (s.raw u + s.correction u) - (pair v - pair u)) _ at h₁
    have he : pair z - (s.raw u + s.correction u) - (pair v - pair u) =
        pair z - s.raw v - s.correction u := by unfold raw; abel
    rwa [he] at h₁
  · have hf (u : Dial) : Contract.phi (N s.Λ) (s.raw u) + s.f u = Φ s.Λ (pair s.μ) :=
      add_sub_cancel _ _
    rw [Contract.defect, Contract.defect, hf, hf, sub_sub_sub_cancel_left]
    exact h₂.sub_swap

private theorem bounds [Change.API] {w : Dial} {u : ι → Dial} (hw : s.Ready w)
    (hu : ∀ᶠ i in l, s.Ready (u i)) (ht : TendsCOn ∞ l u w univ) (m : ℕ) :
    ∃ p, ∀ᶠ i in l, PairBall (m+1) (s.raw (u i)) p ∧ HBall m (s.f (u i)) p := by
  obtain ⟨p, _, hp⟩ := ((s.raw_tends ht).good_hBall (le_inf (m+1+1))
    (hu.mono fun _ hi => (s.raw_regular hi.allowed).per)).bound
  obtain ⟨q, _, hq⟩ := ((s.f_tends ht hw.valid).good_hBall (le_inf m)
    (hu.mono fun _ hi => (Φ_per _ s.regular.fst.per).sub
      (Φ_per _ (s.raw_regular hi.allowed).per))).bound
  exact ⟨max p q, (hp.and hq).mono fun _ hi =>
    ⟨.of_both (hi.1.mono (le_max_left ..)), hi.2.mono (le_max_right ..)⟩⟩

variable {t : ι → ℝ}

private theorem tiny_hBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → V 3 → E}
    (ht : Scale l t) (hf : Tiny l t f univ) (hp : ∀ᶠ i in l, IsPeriodic (f i))
    (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in l, HBall m (f i) (|t i| * a) := by
  filter_upwards [ht.ne, hf.out.shrinks_hBall (le_inf m)
    (hp.mono fun _ hi => hi.comp _) a ha] with i hi hb
  have h := hb.smul' (t i)
  rwa [smul_inv_smul₀ hi] at h

/-- Sharp comparison. Given a change `u → v` of controls, suppose a candidate `z`
induces the correct data change and its constraints have hardly changed
(errors both smooth little-o, globally). Then at first order (in this same scale)
`z` indeed predicts the corrected data for `v`. -/
theorem sharp [Change.API] {w : Dial} {u v z : ι → Dial} (ht : Scale l t) (hw : s.Ready w)
    (hu : ∀ᶠ i in l, s.Ready (u i)) (hu' : TendsCOn ∞ l u w univ)
    (hv : ∀ᶠ i in l, s.Ready (v i)) (hv' : TendsCOn ∞ l v w univ)
    (hz : ∀ᶠ i in l, IsPeriodic (z i) ∧ Constraint.IsSymm (pair (z i)))
    (hd : Tiny l t (fun i => z i - s.target (u i) - (v i - u i)) univ)
    (he : Tiny l t (fun i => Φ s.Λ (pair (z i)) - Φ s.Λ (pair (s.target (u i)))) univ) :
    Tiny l t (fun i => z i - s.target (v i)) univ := by
  -- The second component involves no correction.
  have hs : Tiny l t (fun i x => ((z i - s.target (v i)) x).2) univ := by
    refine hd.snd.congr (.of_forall fun i => funext fun x => ?_)
    change (z i x).2 - ((s.μ x).2 + (u i x).2) - ((v i x).2 - (u i x).2) =
      (z i x).2 - ((s.μ x).2 + (v i x).2)
    abel
  suffices hf : Tiny l t (fun i => pair (z i - s.target (v i))) univ from hf.prodMk hs
  refine ⟨fun x hx => TendsCAt.infty fun k => ?_⟩
  let m := k + 6
  suffices hf : Shrinks (HBall (m+1)) l (fun i => (t i)⁻¹ • pair (z i - s.target (v i))) from
    hf.hBall_tendsCOn (by unfold m; omega) x hx
  intro ε hε
  obtain ⟨C, hc⟩ := s.sol.estimate m (by unfold m; omega)
  obtain ⟨p, hp⟩ := s.bounds hw hu hu' m
  obtain ⟨q, hq⟩ := s.bounds hw hv hv' m
  obtain ⟨a, ha, hε'⟩ : ∃ a > (0 : ℝ), C (max p q) * a < ε := by
    have h : Tendsto (fun a => C (max p q) * a) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_const_nhds.mul tendsto_id) :
        Tendsto (fun a => C (max p q) * a) (𝓝[>] 0) (𝓝 (C (max p q) * 0)))
    exact ((eventually_mem_nhdsWithin).and (h.eventually (gt_mem_nhds hε))).exists
  have hdper : ∀ᶠ i in l, IsPeriodic (pair (z i - s.target (u i) - (v i - u i))) := by
    filter_upwards [hz, hu, hv] with i hz hu hv
    exact ((hz.1.sub hu.target_regular.per).sub
      (hv.allowed.regular.per.sub hu.allowed.regular.per)).comp Prod.fst
  have heper := (hz.and hu).mono fun i hi =>
    (Φ_per s.Λ (hi.1.1.comp Prod.fst)).sub (Φ_per s.Λ hi.2.target_regular.fst.per)
  filter_upwards [ht.ne, hu, hv, hz, hp, hq,
    tiny_hBall ht hd.fst hdper (m+2) ha, tiny_hBall ht he heper m ha] with
    i hti hu hv hz hp hq hd he
  have hb := s.sharp_bound hu hv hz.2 hc
    (hp.1.mono (le_max_left ..)) (hp.2.mono (le_max_left ..))
    (hq.1.mono (le_max_right ..)) (hq.2.mono (le_max_right ..))
    (.of_both hd) he
  refine (hb.both.smul' (t i)⁻¹).mono ?_
  rw [abs_inv, mul_left_comm _ (C (max p q)), inv_mul_cancel_left₀ (abs_ne_zero.mpr hti)]
  exact hε'.le

end Seed

/-! ## Cylinder preliminaries -/

abbrev Grid := V 4 → Mat 4 4

def seam {E : Type} (g : V 4 → E) (x : V 3) := g (tx 0 x)

def dot (g : Grid) := seam (pd 0 g)

/-- Smooth periodic symmetric tensor. -/
structure Field (I : Set ℝ) (g : Grid) : Prop where
  cd : ∀ x ∈ slab I, ContDiffAt ℝ ∞ g x
  per : PerOn I g
  symm : ∀ x ∈ slab I, (g x).IsSymm

/-- Smooth periodic metric with spacelike slices. -/
structure Sound (I : Set ℝ) (g : Grid) : Prop extends Field I g where
  sliced : ∀ x ∈ slab I, Sliced (g x)

variable {g h : Grid} {I J : Set ℝ}

theorem seam_mem (h : 0 ∈ I) (x : V 3) : tx 0 x ∈ slab I :=
  (tx_mem_slab ..).mpr h

theorem cd_tx : ContDiff ℝ ∞ (tx 0 : V 3 → V 4) :=
  contDiff_const.tx contDiff_id

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem regular_seam {f : V 4 → E} (h : 0 ∈ I)
    (hc : ∀ x ∈ slab I, ContDiffAt ℝ ∞ f x)
    (hp : PerOn I f) : Regular (seam f) :=
  ⟨contDiff_iff_contDiffAt.mpr fun x => (hc _ (seam_mem h x)).comp x cd_tx.contDiffAt, hp 0 h⟩

@[elab_without_expected_type]
theorem tends_seam {f : ι → V 4 → E} {a} (h : 0 ∈ I)
    (hf : TendsCOn ∞ l f a (slab I)) :
    TendsCOn ∞ l (fun i => seam (f i)) (seam a) univ :=
  fun x _ => cd_tx.contDiffAt.tendsCAt.andThen (hf _ (seam_mem h x))

theorem Field.add_smul (hg : Field I g) (hh : Field I h) (t : ℝ) :
    Field I (g + t • h) :=
  ⟨fun x hx => (hg.cd x hx).add (contDiffAt_const.smul (hh.cd x hx)),
    hg.per.add (hh.per.comp (t • ·)),
    fun x hx => (hg.symm x hx).add ((hh.symm x hx).smul t)⟩

theorem Field.tends (hg : Field I g) : TendsCOn ∞ l (fun _ => g) g (slab I) :=
  fun x hx => (hg.cd x hx).tendsCAt

theorem Sound.metric (hg : Sound I g) (ho : IsOpen I) (x : V 4) (hx : x ∈ slab I) :
    Coord.IsMetricAt ∞ g x :=
  ⟨hg.cd x hx, ((isOpen_slab ho).eventually_mem hx).mono hg.symm, (hg.sliced x hx).det_ne⟩

theorem Sound.mono (hg : Sound I g) (h : J ⊆ I) : Sound J g :=
  ⟨⟨fun x hx => hg.cd x (h hx), hg.per.mono h, fun x hx => hg.symm x (h hx)⟩,
    fun x hx => hg.sliced x (h hx)⟩

theorem sound_mink : Sound I mink :=
  ⟨⟨fun _ _ => contDiffAt_const, .const _, fun _ _ => isSymm_eta _⟩,
    fun _ _ => sliced_eta _⟩

/-- Regular near the initial slice, with periodic data traces. -/
structure OnSeam (g : Grid) : Prop where
  reg : Regular (seam g)
  reg_dot : Regular (dot g)
  sliced : ∀ x, Sliced (seam g x)
  metric : ∀ x : V 3, Coord.IsMetricAt ∞ g (tx 0 x)

theorem Field.onSeam (hg : Field I g) (ho : IsOpen I) (h : 0 ∈ I)
    (hs : ∀ x, Sliced (seam g x)) : OnSeam g :=
  ⟨regular_seam h hg.cd hg.per,
    regular_seam h (fun x hx => (hg.cd x hx).pd 0 (by simp)) (hg.per.pd ho 0), hs,
    fun x => ⟨hg.cd _ (seam_mem h x),
      ((isOpen_slab ho).eventually_mem (seam_mem h x)).mono hg.symm, (hs x).det_ne⟩⟩

theorem Sound.onSeam (hg : Sound I g) (ho : IsOpen I) (h : 0 ∈ I) : OnSeam g :=
  hg.toField.onSeam ho h (fun x => hg.sliced _ (seam_mem h x))

theorem OnSeam.dot_symm (hg : OnSeam g) (x : V 3) : (dot g x).IsSymm :=
  pd_symm (hg.metric x).eventually_isSymm 0

private theorem eventually_sliced_compact {K : Set E} (hc : IsCompact K)
    {u : ι → E → Mat 4 4} {g}
    (ht : TendsCOn ∞ l u g K) (hg : ∀ x ∈ K, Sliced (g x)) :
    ∀ᶠ i in l, ∀ x ∈ K, (u i x).IsSymm → Sliced (u i x) :=
  hc.eventually_all fun x hx =>
    (ht x hx).tendsto.eventually (isOpen_sliced.mem_nhds (fun _ => hg x hx))

theorem eventually_sliced_pair {u : ι → V 3 → Mat 4 4} {g}
    (ht : TendsCOn ∞ l u g univ) (hg : ∀ x, Sliced (g x))
    (hu : ∀ᶠ i in l, IsPeriodic (u i) ∧ ∀ x, (u i x).IsSymm) :
    ∀ᶠ i in l, ∀ x, Sliced (u i x) := by
  filter_upwards [hu, eventually_sliced_compact isCompact_cube
    (ht.mono (subset_univ _)) (fun x _ => hg x)] with i hi h
  intro x
  obtain ⟨a, ha⟩ := exists_mem_cube_add x
  rw [← hi.1 x a]
  exact h _ ha (hi.2 _)

theorem eventually_onSeam {u : ι → Grid} (ho : IsOpen I) (h : 0 ∈ I)
    (ht : TendsCOn ∞ l u g (slab I)) (hg : OnSeam g)
    (hu : ∀ᶠ i in l, Field I (u i)) : ∀ᶠ i in l, OnSeam (u i) := by
  filter_upwards [hu, eventually_sliced_pair (tends_seam h ht) hg.sliced
    (hu.mono fun _ hi => ⟨hi.per 0 h, fun x => hi.symm _ (seam_mem h x)⟩)]
    with i hi hs
  exact hi.onSeam ho h hs

theorem eventually_sound {u : ι → Grid} (hc : IsCompact I)
    (ht : TendsCOn ∞ l u g (slab I)) (hg : Sound I g)
    (hu : ∀ᶠ i in l, Field I (u i)) : ∀ᶠ i in l, Sound I (u i) := by
  filter_upwards [hu, eventually_sliced_compact (isCompact_slabReps hc)
    (ht.mono inter_subset_left) (fun x hx => hg.sliced x hx.1)] with i hi hs
  refine ⟨hi, fun x hx => ?_⟩
  rw [← hi.per.reduce4 hx]
  exact hs _ (reduce4_mem_slabReps hx) (hi.symm _ (reduce4_mem_slabReps hx).1)

theorem OnSeam.d (hg : OnSeam g) (x : V 3) : DifferentiableAt ℝ g (tx 0 x) :=
  (hg.metric x).contDiffAt.differentiableAt (by simp)

theorem OnSeam.same (hg : OnSeam g) (hh : OnSeam h) {U : Set (V 3)} (ho : IsOpen U)
    (hs : EqOn (seam g) (seam h) U) (hd : EqOn (dot g) (dot h) U)
    {x} (hx : x ∈ closure U) :
    g (tx 0 x) = h (tx 0 x) ∧ grad g (tx 0 x) = grad h (tx 0 x) := by
  have hj : EqOn (grad (seam g)) (grad (seam h)) U :=
    fun _ hy => grad_congr (hs.eventuallyEq_of_mem (ho.mem_nhds hy))
  refine ⟨hs.closure hg.reg.cd.continuous hh.reg.cd.continuous hx, ?_⟩
  funext i
  cases i using Fin.cases with
  | zero => exact hd.closure hg.reg_dot.cd.continuous hh.reg_dot.cd.continuous hx
  | succ i =>
    unfold grad
    rw [← pd_tx_right (hg.d x), ← pd_tx_right (hh.d x)]
    exact congrFun (hj.closure hg.reg.grad.cd.continuous hh.reg.grad.cd.continuous hx) i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Experiment
