module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GaugeMajor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

/-!
# Preliminaries and a weighted estimate interface

* Elementary infrastructure for the phase construction; spilling
  pointwise hypotheses by writing certificates as increasing unions.
* Smooth tests and bootstrapping an a priori estimate by correction,
  in particular with a weight (`weighted_bootstrap`).
* Interface to the weighted retarded estimate on a chamber with echoes
  (`Residual.Theory`).
-/

set_option autoImplicit false

noncomputable section

namespace Branching.Stab.Laser.Phase
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open Filter Set MeasureTheory SmoothBranching.WJ SmoothBranching.Ultra SmoothBranching.Gauge

sb_fix_matrix

variable {α : Type}

/-- Expressible as an increasing union of internal conditions. -/
def WeakTest (P : Hy α → Prop) : Prop :=
  ∃ q : Hy (ℕ → α → Prop), Ev (∀ x, Monotone fun n => q n x) ∧
    ∀ x : Hy α, P x ↔ ∃ n : ℕ, Ev (q n x)

namespace WeakTest

variable {P Q : Hy α → Prop}

lemma congr (h : WeakTest P) (e : ∀ x, Q x ↔ P x) : WeakTest Q := by
  obtain ⟨p, hp, ep⟩ := h
  exact ⟨p, hp, fun x => (e x).trans (ep x)⟩

lemma internal (p : Hy (α → Prop)) : WeakTest (fun x : Hy α => Ev (p x)) :=
  ⟨fun _ => p, .of_forall fun _ => monotone_const,
    fun _ => ⟨fun h => ⟨0,h⟩, fun ⟨_,h⟩ => h⟩⟩

lemma and (hp : WeakTest P) (hq : WeakTest Q) :
    WeakTest (fun x => P (@x) ∧ Q (@x)) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  refine ⟨fun n x => p n x ∧ q n x, ?_, fun x => ?_⟩
  · filter_upwards [hp, hq] with _ hp hq
    exact fun _ _ _ h => And.imp (hp _ h) (hq _ h)
  · refine (and_congr (ep x) (eq x)).trans ?_
    constructor
    · rintro ⟨⟨m,h₁⟩,⟨n,h₂⟩⟩
      refine ⟨max m n, ?_⟩
      filter_upwards [hp, hq, h₁, h₂] with _ hp hq a b
      exact ⟨hp _ (le_max_left _ _) a, hq _ (le_max_right _ _) b⟩
    · rintro ⟨n,h⟩
      exact ⟨⟨n, h.mono And.left⟩, ⟨n, h.mono And.right⟩⟩

lemma imp (hp : WeakTest P) (p₀ : Hy (α → Prop)) :
    WeakTest (fun x => Ev (p₀ x) → P (@x)) := by
  obtain ⟨p, hp, ep⟩ := hp
  refine ⟨fun n x => p₀ x → p n x, ?_, fun x => ?_⟩
  · filter_upwards [hp] with _ hp
    exact fun _ _ _ h g a => hp _ h (g a)
  · constructor
    · intro h
      by_cases hx : Ev (p₀ x)
      · obtain ⟨n,hn⟩ := (ep x).1 (h hx)
        exact ⟨n, hn.mono fun hp _ => hp⟩
      · exact ⟨0, (ev_not.mpr hx).mono fun hn h => (hn h).elim⟩
    · rintro ⟨n,hn⟩ hx
      exact (ep x).2 ⟨n, (hn.and hx).mono fun h => h.1 h.2⟩

lemma all {β : Type} {P : Hy α → Hy β → Prop}
    (h : WeakTest (fun v : Hy (α × β) => P v.1 v.2)) :
    WeakTest (fun x => ∀ y, P (@x) (@y)) := by
  obtain ⟨p, hp, ep⟩ := h
  refine ⟨fun n x => ∀ y, p n (x,y), ?_, fun x => ?_⟩
  · filter_upwards [hp] with _ hp
    exact fun _ _ _ h a y => hp _ h (a y)
  · constructor
    · intro h
      exact uniformize (fun n y => p n (x,y)) (hp.mono fun h _ => h _)
        (fun y => (ep (x,y)).1 (h y))
    · rintro ⟨n,hn⟩ y
      exact (ep (x,y)).2 ⟨n, hn.mono fun h => h y⟩

lemma bound (f g : Hy (α → ℝ)) :
    WeakTest (fun x : Hy α => f x ≲ g x) := by
  refine ⟨fun n x => |f x| ≤ (n+1 : ℝ) * |g x|, ?_, fun x => ?_⟩
  · refine .of_forall ?_
    intro _ x m n h a
    exact a.trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr h) 1) (abs_nonneg _))
  · constructor
    · rintro ⟨C,_,h⟩
      obtain ⟨n,hC⟩ := exists_nat_gt C
      exact ⟨n, h.mono fun h => h.trans (mul_le_mul_of_nonneg_right
        (hC.le.trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _))⟩
    · rintro ⟨n,hn⟩
      exact ⟨n+1, by positivity, hn⟩

lemma sound_iff (A : Hy (Mat 4 4)) :
    Sound A ↔ Ev (GoodA A) ∧ (‖A‖ ≲ 1) ∧
      ∀ B : Hy (Mat 4 4), Ev (B.IsSymm ∧ ¬Lorentz B) → 1 ≲ dist A B := by
  constructor
  · rintro ⟨hg,A₀,ga,h⟩
    obtain ⟨C,_,hC⟩ := h.bounded
    refine ⟨hg, bound_one_iff.mpr ⟨C,?_⟩, fun B hB => ?_⟩
    · exact hC.mono fun h => by simpa only [abs_norm] using h.le
    by_contra hd
    have e := h.trans_dist (y := B) (near_zero_iff.mpr hd)
    exact (ev_not.mp (hB.mono And.right)) (filter_all _ =>
      (¡(e.mem ga.1.eventually_symm)) ¡(hB.mono And.left))
  · rintro ⟨g,b,f⟩
    obtain ⟨C,hC⟩ := bound_one_iff.mp b
    obtain ⟨M,h⟩ := exists_near_of_norm_le (x := A) (C := C)
      (hC.mono fun h => (le_abs_self _).trans h)
    refine ⟨g,M,⟨?_,?_⟩,h⟩
    · have s := h.closed isClosed_isSymm (g.mono fun h => h.1.isSymm)
      by_contra hb
      exact (near_nhds_iff.mp h) (f M (.of_forall ⟨s,hb⟩))
    · exact (h.map_nhds (continuous_id.matrix_elem 0 0).continuousAt).eq_of_const
        (g.mono And.right)

/-- A trick to recognize an internal expression under a binder `x : Hy α`:
freeze x to a constant family, then ask defeq after unfreezing. -/
def Frozen {β : Type*} (f : Hy α → Hy β) : Prop :=
  ∀ x : Hy α, @f (@x) = (fun [i : UIdx] => @f (fun [_j : UIdx] => @x i) i)

lemma internal' {p : Hy α → Hy Prop} (h : Frozen p) :
    WeakTest (fun x => Ev (@p (@x))) := by
  exact (internal (fun x => p x)).congr (fun x => iff_of_eq (congrArg Ev (h x)))

lemma bound' {f g : Hy α → Hy ℝ} (hf : Frozen f) (hg : Frozen g) :
    WeakTest (fun x => (@f (@x)) ≲ (@g (@x))) := by
  exact (bound (fun x => f x) (fun x => g x)).congr
    (fun x => iff_of_eq (congrArg₂ _ (hf x) (hg x)))

lemma imp' (hp : WeakTest P) {p₀ : Hy α → Hy Prop} (h : Frozen p₀) :
    WeakTest (fun x => Ev (@p₀ (@x)) → P (@x)) :=
  (hp.imp (fun x => p₀ x)).congr fun x => imp_congr
    (iff_of_eq (congrArg Ev (h x))) Iff.rfl

attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.substrate_iff] Substrate
attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.beam_iff] Beam
attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.geometry_iff] Geometry
attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.power_iff] Power
attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.lit_iff] Lit

lemma lit {ι : Type} [Fintype ι] (s : Scale) (P : Hy (Coeff ι)) (z : Hy (Glass ι)) :
    WeakTest (fun x => Lit s P z x) := by
  simp only [lit_iff, substrate_iff, sound_iff, geometry_iff, beam_iff, power_iff, true_implies]
  repeat' first
    | apply WeakTest.and
    | apply WeakTest.all
    | apply WeakTest.imp'
    | apply WeakTest.internal'
    | apply WeakTest.bound'
    | exact fun _ => rfl

lemma spill (hp : WeakTest P) (d : Hy (α → ℝ))
    (h : ∀ x : Hy α, d x ≺ 1 → P x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Hy α, Ev (|d x| < δ) → P x := by
  obtain ⟨p,mp,ep⟩ := hp
  obtain ⟨n,s,hs,hs'⟩ := uniformize_near (l := 𝓝 (0 : ℝ))
    (fun n r => ∀ x : α, d x = r → p n x)
    (mp.mono fun g _ _ _ h f x e => g _ h (f x e))
    (fun r hr => uniformize (fun n x => d x = r → p n x)
      (mp.mono fun g _ _ _ h f e => g _ h (f e)) (fun x => by
        by_cases e : Ev (d x = r)
        · have ne : Near (𝓝 (0 : ℝ)) (d x) := hr.congr (e.mono Eq.symm)
          obtain ⟨n,hn⟩ := (ep x).1 (h _ (near_zero_iff.mp ne))
          exact ⟨n, hn.mono fun h _ => h⟩
        · exact ⟨0, (ev_not.mpr e).mono fun h he => (h he).elim⟩))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ,hδ,fun x hx => (ep x).2 ⟨n, ?_⟩⟩
  filter_upwards [hs',hx] with _ g hx
  exact g _ (hd (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero])) _ rfl

end WeakTest

public theorem lit_thicken {ι : Type} [Fintype ι] (s : Scale) (P : Hy (Coeff ι)) (z : Hy (Glass ι))
    (d : Hy (V 4 → ℝ))
    (h : ∀ x : Hy (V 4), d x ≺ 1 → Lit s P z x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Hy (V 4), Ev (|d x| < δ) → Lit s P z x :=
  (WeakTest.lit s P z).spill d h

/-- Smooth tests in an open set approximate fields vanishing outside.
Stated for the outer L² gauge. `μ` can incorporate restriction. -/
public theorem test_dense {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {f : E → F}
    {s : Set E} (hs : IsOpen s) (hf : MemLp f 2 μ)
    (hz : ∀ᵐ x ∂μ, x ∉ s → f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ s ∧
        L2 μ (f - g) ε := by
  have hp := half_pos hε
  obtain ⟨g, hc, hg, ha⟩ :=
    hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hp
  have approx : L2 μ (f - g) (ε / 2) := by
    have hm := hf.sub (hg.continuous.memLp_of_hasCompactSupport hc)
    rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.ofReal_le_ofReal_iff hp.le] at ha
    have hi : Integrable (fun x => ‖(f-g) x‖^2) μ :=
      MemLp.integrable_norm_pow (by simpa using hm) (by decide)
    apply (Gauge.ball.lof_integrable_sq hi).lmono
    simpa [Real.sqrt_eq_rpow] using ha
  obtain ⟨r, rs, rd, rb⟩ := hs.exists_contDiff_support_eq (n := ⊤)
  let χ (n : ℕ) (x : E) := Real.smoothTransition ((n : ℝ) * r x - 1)
  have χn n x : 0 ≤ χ n x := Real.smoothTransition.nonneg _
  have χu n x : χ n x ≤ 1 := Real.smoothTransition.le_one _
  have cd n : ContDiff ℝ ∞ (χ n) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul rd).sub contDiff_const)
  let e n x := (1 - χ n x) • f x
  have em n : AEStronglyMeasurable (fun x => ‖e n x‖ ^ 2) μ :=
    (((continuous_const.sub (cd n).continuous).aestronglyMeasurable.smul hf.aestronglyMeasurable).norm.pow _)
  have bound n : ∀ᵐ x ∂μ, ‖‖e n x‖ ^ 2‖ ≤ ‖f x‖ ^ 2 :=
    .of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (χu n x))]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (χn n x))
  have fi : Integrable (fun x => ‖f x‖^2) μ :=
    MemLp.integrable_norm_pow (by simpa using hf) (by decide)
  have t : Tendsto (fun n => ∫ x, ‖e n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence _ em fi bound
    filter_upwards [hz] with x hx
    suffices (fun n => ‖e n x‖ ^ 2) =ᶠ[atTop] fun _ => 0 from
      tendsto_const_nhds.congr' this.symm
    by_cases h : r x = 0
    · have fx := hx (rs ▸ Function.notMem_support.mpr h)
      exact .of_forall fun n => by simp [e, fx]
    · have hpos := (rb (mem_range_self x)).1.lt_of_ne (Ne.symm h)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / r x))]
        with n hn
      simp [e, χ, Real.smoothTransition.one_of_one_le
        (show 1 ≤ (n : ℝ) * r x - 1 by linarith only [(div_le_iff₀ hpos).mp hn])]
  obtain ⟨n, hn⟩ := (t.eventually (gt_mem_nhds (sq_pos_of_pos hp))).exists
  refine ⟨χ n • g, hc.smul_left, (cd n).smul hg, fun x hx => ?_, ?_⟩
  · rw [← rs]
    intro hr
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
    have cont : Continuous (fun x => (n : ℝ) * r x) := continuous_const.mul rd.continuous
    filter_upwards [cont.continuousAt (x := x) (gt_mem_nhds
      (show (n : ℝ) * r x < 1 by simp [hr]))] with y hy
    simp [χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le)]
  · have ev : L2 μ (e n) (ε / 2) :=
      ⟨hp.le, _, fi.mono' (em n) (bound n), .of_forall fun _ => le_rfl, hn.le⟩
    have app : L2 μ (χ n • (f - g)) (ε / 2) :=
      approx.ldom fun x => by
        change ‖χ n x • (f-g) x‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χn n x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (χu n x)
    exact ((ev.ladd app).lmono (add_halves ε).le).lcongr
      (.of_forall fun x => by simp [e, smul_sub, sub_smul])

/-! ## Maximizing a quotient -/

/-- An internal, nonempty family whose values are bounded on a common scale
attains its order. -/
public theorem max_order (p : Hy (α → Prop)) (q : Hy (α → ℝ)) (M : Hy ℝ)
    (w : Hy α) (pw : Ev (p w))
    (rough : ∀ x : Hy α, Ev (p x) → q x ≲ M) :
    ∃ x : Hy α, Ev (p x) ∧ ∀ y : Hy α, Ev (p y) → q y ≲ q x := by
  have : Nonempty α := by
    obtain ⟨_,_⟩ := pw.exists_point; exact ⟨w⟩
  obtain ⟨C,_,_,h⟩ := Budget.uniform .base p q (fun _ => M)
    (fun x h => Budget.of_bound .base (rough x h))
  have a : Ev (∃ x, p x ∧ ∀ y, p y → |q y| ≤ 2 * |q x|) := by
    filter_upwards [pw,h] with i pw h
    let S := (fun z => |q z|) '' {x | p x}
    have b : BddAbove S := ⟨_,fun _ ⟨x,hx,e⟩ => le_trans e.symm.le (h x hx)⟩
    have l y (hy : p y) : |q y| ≤ sSup S := le_csSup b ⟨y,hy,rfl⟩
    rcases le_or_gt (sSup S) 0 with d|d
    · exact ⟨w,pw,fun y hy => ((l y hy).trans d).trans (by positivity)⟩
    · obtain ⟨z,⟨x,hx,rfl⟩,e⟩ :=
        exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,w,pw,rfl⟩) (half_lt_self d)
      exact ⟨x,hx,fun y hy => (l y hy).trans ((div_lt_iff₀' zero_lt_two).mp e).le⟩
  obtain ⟨x,hx⟩ := ev_exists.mp a
  exact ⟨x, hx.mono And.left, fun y hy => ⟨2,by norm_num, filter_all _ => (¡hx).2 y ¡hy⟩⟩

/-- Residual-ratio bootstrap. Think of `r` as residual cost and `q`
as size of a solution. Given even a very expensive rough bound and an
approximate solution of the target size at unit scale (here `y`
is the corrected test in a would-be counterexample), we obtain the
target bound. Only uses classical tests to which the correction applies. -/
public theorem bootstrap (p : Hy (α → Prop)) (q r : Hy (α → ℝ)) (b : Budget) (M K : Hy ℝ)
    (rough : ∀ x : Hy α, Ev (p x) → q x ≲ M * r x)
    (scale : ∀ x : Hy α, Ev (p x) → ∀ c : Hy ℝ, Ev (0 < c) →
      ∃ y : Hy α, Ev (p y) ∧ q y ≐ c * q x ∧ r y ≲ c * r x)
    (step : ∀ x : Hy α, Ev (p x) → r x ≲ 1 → K ≺[b] q x →
      ∃ y : Hy α, Ev (p y) ∧ r y ≺ 1 ∧ q x ≲ q y) :
    ∀ x : Hy α, Ev (p x) → q x ≲[b] K * r x := by
  intro x px
  obtain ⟨z,pz,hi⟩ := max_order p (fun y => q y / r y) M x px
    (fun y py => by ugrow [rough y py])
  suffices h : q z ≲[b] K * r z by ugrow [h,rough x px,hi x px]
  by_contra h
  obtain ⟨u,pu,qu,ru⟩ := scale z pz |r z|⁻¹ (by ugrow [h,rough z pz])
  have bad : K ≺[b] q u := by ugrow [h,rough z pz,qu]
  obtain ⟨y,py,ry,qy⟩ := step u pu (by ugrow [ru]) bad
  exact bad (by ugrow [ry,qy,qu,rough y py,hi y py])

/-!
## Weighted residual estimate with causal feedback on matching slabs

Here and in the proof we only use the feedback through certain
boundedness, linearity, and support properties. It can even be
given just on the two slabs with common initial time. Think of the
initial time as arranged at a gap in the reading schedule.
-/

@[expose] public section

namespace Residual

variable {ι : Type} [Fintype ι]

def ball (R : ℝ) : Set (V 3) := {x | rad x ≤ R}

/-- Smooth inside test force. -/
structure Force {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (V 4)) (f : V 4 → E) : Prop where
  compact : HasCompactSupport f
  cd : ContDiff ℝ ∞ f
  support : tsupport f ⊆ interior D

/-- A supported test wave with zero data, not required to obey an equation. -/
structure Test (R a b : ℝ) (σ : V 4 → ℝ) (u : Field ι) : Prop where
  cd : ∀ x ∈ cylinder R a b, ContDiffAt ℝ 2 u x
  vanishes : ∀ x ∈ cylinder R a b, σ x < 0 → u x = 0
  init : ∀ x ∈ cylinder R a b, x 0 = a → j1 u x = 0

abbrev Echo (ι : Type) := Field ι → Field ι

def op (P : Coeff ι) (e : Echo ι) (v : Field ι) (x : V 4) : ι → ℝ :=
  wc P v x + e v x

def replace (P : Coeff ι) (c : V 4 → Matrix ι ι ℝ) : Coeff ι :=
  fun x => ((P x).a, (P x).b, c x)

/-- Reading map on the slab. No assumptions on values outside the slab. -/
structure Suitable (R a b : ℝ) (σ : V 4 → ℝ) (e : Echo ι) : Prop where
  acts : ∀ u : Field ι, Test R a b σ u →
    ContinuousOn (e u) (cylinder R a b) ∧
    ∀ x ∈ cylinder R a b, σ x < 0 → e u x = 0
  add : ∀ u v : Field ι, Test R a b σ u → Test R a b σ v →
    EqOn (e (u + v)) (e u + e v) (cylinder R a b)
  smul : ∀ (t : ℝ) (u : Field ι), Test R a b σ u →
    EqOn (e (t • u)) (t • e u) (cylinder R a b)

def Bounded (R : ℝ) (a b : Hy ℝ) (σ : Hy (V 4 → ℝ)) (ε : Hy ℝ) (e : Hy (Echo ι)) : Prop :=
  ∀ (u : Hy (Field ι)), Ev (Test R a b σ u) → ∀ r : Hy ℝ,
    (weight ε u ≲g[L2 (volume.restrict (cylinder R a b))] r) →
      weight ε (e u) ≲g[L2 (volume.restrict (cylinder R a b))] r

/-- Hypotheses in addition to `Chamber`, with
* replacement potential `c` (bounded),
* echo `e` on both slabs,
* a mild weighted estimate for the equation with the replacement. -/
structure Mild (s : Scale) (P : Hy (Coeff ι)) (z : Hy (Glass ι))
    (R : ℝ) (a b : Hy ℝ) (σ : Hy (V 4 → ℝ)) (ε : Hy ℝ)
    (c : Hy (V 4 → Matrix ι ι ℝ)) (e : Hy (Echo ι)) : Prop where
  substrate : ∀ x : Hy (V 4), Ev (x ∈ cylinder R a (b + 1)) →
    Substrate P x ∧ ‖c x‖ ≲ 1
  close : ∀ x : Hy (V 4), Ev (x ∈ active R a b σ) →
    ‖(P x).c - z.spike s.K x - c x‖ ≺ 1
  suitable : Ev (Suitable R a b σ e)
  rate : ε ≲ 1
  bounded : Bounded R a b σ ε e
  extra : Bounded R a (b + 1) σ ε e
  fast : Bounded R a b σ (-(s.K ^ 10)) e
  solve : ∀ f : Hy (Field ι),
    Ev (Force ({x | x ∈ cylinder R a b ∧ 0 ≤ σ x}) f) →
    (weight ε f ≲g[L2 volume] 1) →
    ∃ u : Hy (Field ι),
      Ev (Test R a (b + 1) σ u ∧ ∀ x ∈ cylinder R a (b + 1),
        ContDiffAt ℝ 6 u x ∧ op (replace P c) e u x = f x) ∧
      weight ε (j1 u) ≲g[L2 (volume.restrict (cylinder R a (b + 1)))] 1

class Theory : Prop where
  estimate {ι : Type} [Fintype ι] {s : Scale} {P : Hy (Coeff ι)} {z : Hy (Glass ι)}
    {R : ℝ} {a b : Hy ℝ} {σ : Hy (V 4 → ℝ)} {ε : Hy ℝ}
    {c : Hy (V 4 → Matrix ι ι ℝ)} {e : Hy (Echo ι)}
    (h : Chamber s P z R a b σ ε)
    (mild : Mild s P z R a b σ ε c e)
    (v : Hy (Field ι)) (hv : Ev (Test R a b σ v))
    (r : Hy ℝ)
    (hr : weight ε (op P e v) ≲g[L2 (volume.restrict (cylinder R a b))] r) :
    (weight ε (j1 v) ≲g[L2 (volume.restrict (cylinder R a b))] s.K * r) ∧
    (fun x => weight ε (j1 v) (tx b x)) ≲g[L2 (volume.restrict (ball R))] s.K^3 * r

end Residual

/-! ## Weighted gauges on compact sets -/

section
variable {X E : Type} [NormedAddCommGroup E]

lemma compact_mem [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {D : Set X} {f : X → E} (kd : IsCompact D) (c : ContinuousOn f D) :
    (L2 (μ.restrict D)).mem f :=
  ⟨_, Gauge.ball.lof_integrable_sq ((c.norm.pow 2).integrableOn_compact kd)⟩

lemma compact_lp [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {D : Set X} {f : X → E} (kd : IsCompact D) (c : ContinuousOn f D) :
    MemLp f 2 (μ.restrict D) :=
  (Gauge.L2_mem (c.integrableOn_compact kd).1).mp (compact_mem kd c)

variable [NormedSpace ℝ E]

lemma weight_continuousOn {D : Set (V 4)} {f : V 4 → E}
    (c : ContinuousOn f D) (ε : ℝ) : ContinuousOn (weight ε f) D :=
  (continuous_const.mul (continuous_apply 0)).rexp.continuousOn.smul c

lemma weight_norm (ε : ℝ) (f : V 4 → E) (x : V 4) :
    ‖weight ε f x‖ = Real.exp (ε * x 0) * ‖f x‖ :=
  by rw [weight, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

def cost (ε : ℝ) (D : Set (V 4)) (f : V 4 → E) : ℝ :=
  (L2 (volume.restrict D)).norm (weight ε f)

def Pay (ε : Hy ℝ) (D : Hy (Set (V 4))) (f : Hy (V 4 → E)) (r : Hy ℝ) : Prop :=
  weight ε f ≲g[L2 (volume.restrict D)] r

def Tiny (ε : Hy ℝ) (D : Hy (Set (V 4))) (f : Hy (V 4 → E)) (r : Hy ℝ) : Prop :=
  weight ε f ≺₀g[L2 (volume.restrict D)] r

lemma cost_sq {D : Set (V 4)} (kd : IsCompact D) {f : V 4 → E}
    (c : ContinuousOn f D) (ε : ℝ) :
    cost ε D f ^ 2 = ∫ x in D, ‖weight ε f x‖ ^ 2 :=
  L2_norm_sq (((weight_continuousOn c ε).norm.pow 2).integrableOn_compact kd)

lemma evL₂ [MeasurableSpace X] {μ : Hy (Measure X)} :
    EvValid (L2 (E := E) μ) :=
  show Ev _ from .of_forall Gauge.L_valid

variable {D D' : Hy (Set (V 4))} {ε : Hy ℝ} {f : Hy (V 4 → E)} {r t : Hy ℝ}

lemma cost_nn (ε : Hy ℝ) (D : Hy (Set (V 4))) (f : Hy (V 4 → E)) :
    Ev (0 ≤ cost ε D f) :=
  .of_forall (Gauge.L_valid.norm_nonneg _)

lemma Pay.self (ε : Hy ℝ) (kd : Ev (IsCompact D))
    (c : Ev (ContinuousOn f D)) :
    Pay ε D f (cost ε D f) :=
  ⟨cost ε D f, (filter_all _ =>
    Gauge.L_valid.self (compact_mem ¡kd (weight_continuousOn ¡c ε))), .refl _⟩

lemma Pay.cost (h : Pay ε D f r) : cost ε D f ≲ r :=
  Budget.bound_base.mp (evL₂.norm h)

lemma Tiny.cost (h : Tiny ε D f r) : cost ε D f ≺₀ r :=
  Budget.little_base.mp (evL₂.norm h)

lemma Pay.trans (h : Pay ε D f r) (b : r ≲ t) : Pay ε D f t :=
  GBound.trans h (Budget.bound_base.mpr b)

lemma Pay.tiny (h : Pay ε D f r) (b : r ≺₀ t) : Tiny ε D f t :=
  evL₂.iff.mpr ⟨(evL₂.iff.mp h).1,
    Budget.little_base.mpr (show Phase.cost ε D f ≺₀ t by ugrow [h.cost,b])⟩

lemma Tiny.pay (h : Tiny ε D f r) : Pay ε D f r :=
  let ⟨_,b,c⟩ := h; ⟨_,b,GRel.bound c⟩

lemma Pay.subset (h : Pay ε D f r) (s : Ev (D' ⊆ D)) : Pay ε D' f r :=
  GBound.lsubset h s

lemma Tiny.subset (h : Tiny ε D f r) (s : Ev (D' ⊆ D)) : Tiny ε D' f r :=
  GBound.lsubset h s

/-- Pointwise bookkeeping variable adjusted for the exponential weight. -/
def amplitude (ε : ℝ) (x : V 4) (A : ℝ) : ℝ :=
  A / Real.exp (ε * x 0)

lemma pay_iff :
    Pay ε D f r ↔ Major (volume.restrict D)
      (fun x A => ‖f x‖ ≲ r * amplitude ε x A) := by
  rw [Pay, gbound_major_two]
  simp only [weight_norm, amplitude]
  constructor <;> intro h <;> majorize [h] with x A h <;>
    ugrow [h, show Ev (0 < Real.exp (ε * x 0)) from .of_forall (Real.exp_pos _)]

lemma tiny_iff :
    Tiny ε D f r ↔ Major (volume.restrict D)
      (fun x A => ‖f x‖ ≺₀ r * amplitude ε x A) := by
  rw [Tiny, gbound_major_two]
  simp only [weight_norm, amplitude]
  constructor <;> intro h <;> majorize [h] with x A h <;>
    ugrow [h, show Ev (0 < Real.exp (ε * x 0)) from .of_forall (Real.exp_pos _)]

alias ⟨Pay.point, Pay.of_point⟩ := pay_iff
alias ⟨Tiny.point, Tiny.of_point⟩ := tiny_iff

lemma major_on (h : Ev (IsCompact D)) : Major (volume.restrict D)
    (fun x _ => Ev (x ∈ D)) :=
  Major.restrict_mem (h.mono fun k => k.measurableSet)

/-- Smooth test with arbitrarily small weighted error. -/
lemma weighted_test {D : Set (V 4)} (kd : IsCompact D)
    {S : Set (V 4)} {f : V 4 → E}
    (c : ContinuousOn f D) (hz : ∀ᵐ x ∂(volume.restrict D), x ∉ interior S → f x = 0)
    (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g, Residual.Force S g ∧ L2 (volume.restrict D) (weight ε (f - g)) δ := by
  obtain ⟨g, gc, gd, gs, ga⟩ := test_dense (s := interior S)
    isOpen_interior (compact_lp kd (weight_continuousOn c ε))
    (hz.mono fun x h hx => by simp only [weight, h hx, smul_zero]) hδ
  have ss : Function.support (weight (-ε) g) ⊆ Function.support g :=
    fun x hx he => hx (by rw [weight, he, smul_zero])
  refine ⟨weight (-ε) g, ⟨gc.mono ss, ?_, (closure_mono ss).trans gs⟩, ?_⟩
  · exact ((contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 4))).exp).smul gd
  · exact ga.lcongr (.of_forall fun x => by
      simp only [Pi.sub_apply, weight, smul_sub, smul_smul, ← Real.exp_add, neg_mul,
        add_neg_cancel, Real.exp_zero, one_smul])

/-- Support condition means the gauge on the full space agrees with the
one restricted to the slab. -/
lemma test_whole (kd : Ev (IsCompact D)) (supp : Ev (tsupport f ⊆ D))
    (h : Pay ε D f r) : weight ε f ≲g[L2 volume] r := by
  apply gbound_major_two.mpr
  majorize [(Major.restrict_iff (kd.mono fun k => k.measurableSet)).mp
    (gbound_major_two.mp h)] with x A a
  by_cases hx : Ev (x ∈ D)
  · exact a hx
  · have z : Ev (‖weight ε f x‖ = 0) := by
      filter_upwards [ev_not.mpr hx,supp] with i hx s
      rw [weight, image_eq_zero_of_notMem_tsupport (mt (@s x) hx), smul_zero, norm_zero]
    ugrow [z]

lemma cost_eq {D : Set (V 4)} (kd : IsCompact D) {f g : V 4 → E}
    (e : EqOn f g D) (ε : ℝ) :
    cost ε D f = cost ε D g := by
  have ae : weight ε f =ᵐ[volume.restrict D] weight ε g := by
    filter_upwards [ae_restrict_mem kd.measurableSet] with x hx
    rw [weight,weight,e hx]
  exact congrArg sInf (Set.ext fun r => ⟨fun h => Gauge.ball.lcongr h ae,
    fun h => Gauge.ball.lcongr h ae.symm⟩)

lemma cost_add {D : Set (V 4)} (kd : IsCompact D) {f g h : V 4 → E}
    (cf : ContinuousOn f D) (cg : ContinuousOn g D)
    (e : EqOn h (f + g) D) (ε : ℝ) :
    cost ε D h ≤ cost ε D f + cost ε D g := by
  rw [cost_eq kd e ε]
  have a : weight ε (f + g) = weight ε f + weight ε g :=
    funext fun _ => smul_add ..
  rw [cost,a]
  exact Gauge.L_valid.norm_add_le (compact_mem kd (weight_continuousOn cf ε))
    (compact_mem kd (weight_continuousOn cg ε))

lemma cost_smul {D : Set (V 4)} (kd : IsCompact D) {f g : V 4 → E}
    (cf : ContinuousOn f D) {t : ℝ} (e : EqOn g (t • f) D) (ε : ℝ) :
    cost ε D g = |t| * cost ε D f := by
  have a : weight ε (t • f) = t • weight ε f :=
    funext fun _ => smul_comm ..
  rw [cost_eq kd e ε,cost,a]
  exact Gauge.L_valid.norm_smul t (compact_mem kd (weight_continuousOn cf ε))

lemma cost_rates (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (V 4)} (kd : IsCompact D) (ε η : ℝ) :
    ∃ c : ℝ, ∀ f : V 4 → E, ContinuousOn f D →
      cost ε D f ≤ c * cost η D f := by
  have cont : Continuous (fun x : V 4 => Real.exp ((ε - η) * x 0)) :=
    (continuous_const.mul (continuous_apply 0)).rexp
  obtain ⟨c,hc⟩ := (kd.image cont).bddAbove
  refine ⟨|c|, fun f cf => Gauge.L_valid.norm_le ?_⟩
  apply ((Gauge.L_valid (μ := volume.restrict D)).self
    (compact_mem kd (weight_continuousOn cf η))).lscale_ae (abs_nonneg c)
  filter_upwards [ae_restrict_mem kd.measurableSet] with x hx
  rw [weight_norm,weight_norm, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := (hc (mem_image_of_mem _ hx)).trans (le_abs_self c)
  rwa [sub_mul, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at h

end

/-! ## Bootstrap with weights -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma transfer_rate_cost {D : Hy (Set (V 4))} (kd : Ev (IsCompact D))
    (p : Hy (α → Prop)) (J : Hy (α → V 4 → E)) (L : Hy (α → V 4 → F))
    (cJ : ∀ u : Hy α, Ev (p u) → Ev (ContinuousOn (J u) D))
    (cL : ∀ u : Hy α, Ev (p u) → Ev (ContinuousOn (L u) D))
    (ε η : Hy ℝ)
    (b : ∀ u : Hy α, Ev (p u) → cost η D (J u) ≲ cost η D (L u)) :
    ∃ M : Hy ℝ, ∀ u : Hy α, Ev (p u) →
      cost ε D (J u) ≲ M * cost ε D (L u) := by
  obtain ⟨a,ha⟩ := ev_exists.mp (kd.mono fun k => cost_rates E k ε η)
  obtain ⟨d,hd⟩ := ev_exists.mp (kd.mono fun k => cost_rates F k η ε)
  refine ⟨a*d,fun u pu => ?_⟩
  have j : Ev (cost ε D (J u) ≤ a * cost η D (J u)) :=
    filter_all _ => (¡ha) _ ¡(cJ u pu)
  have l : Ev (cost η D (L u) ≤ d * cost ε D (L u)) :=
    filter_all _ => (¡hd) _ ¡(cL u pu)
  ugrow [cost_nn ε D (J u), cost_nn η D (L u), j, l, b u pu]

lemma approximate (s : Scale)
    {D S : Hy (Set (V 4))} (kd : Ev (IsCompact D)) {ε : Hy ℝ}
    {f : Hy (V 4 → E)} (c : Ev (ContinuousOn f D))
    (z : Ev (∀ᵐ x ∂(volume.restrict D), x ∉ interior S → f x = 0))
    (b : Pay ε D f 1) :
    ∃ g : Hy (V 4 → E), Ev (Residual.Force S g) ∧ Pay ε D g 1 ∧ Tiny ε D (f - g) 1 := by
  have a : Ev (∃ g, Residual.Force S g ∧
      L2 (volume.restrict D) (weight ε (f - g)) s.K⁻¹) :=
    filter_all _ => weighted_test ¡kd ¡c ¡z ε (inv_pos.mpr ¡s.K_pos)
  obtain ⟨g,h⟩ := ev_exists.mp a
  have small : Tiny ε D (f - g) 1 :=
    Pay.tiny (GBound.of_ball (h.mono And.right)) (by ugrow [s.K_sub])
  refine ⟨g,h.mono And.left,?_,small⟩
  exact (GBound.lsub b small.pay).congr (.of_forall (funext fun x => by
    simp only [weight, Pi.sub_apply, smul_sub, sub_sub_cancel]))

variable [Sub α] [SMul ℝ α]

/-- Closure properties used by the weighted bootstrap. -/
structure Stable (p : α → Prop) (D S : Set (V 4)) (J : α → V 4 → E)
    (L : α → V 4 → F) : Prop where
  compact : IsCompact D
  cJ : ∀ u, p u → ContinuousOn (J u) D
  cL : ∀ u, p u → ContinuousOn (L u) D
  smul : ∀ u, p u → ∀ t : ℝ, p (t • u) ∧
    EqOn (J (t • u)) (t • J u) D ∧ EqOn (L (t • u)) (t • L u) D
  sub : ∀ u v, p u → p v → p (u - v) ∧
    EqOn (J (u - v)) (J u - J v) D ∧ EqOn (L (u - v)) (L u - L v) D
  support : ∀ u, p u →
    ∀ᵐ x ∂(volume.restrict D), x ∉ interior S → L u x = 0

/-- From smooth-forcing approximate solutions to weighted a priori estimate.
The `rough` estimate may use a completely different weight. -/
theorem weighted_bootstrap (s : Scale) {p : Hy (α → Prop)} {D S : Hy (Set (V 4))}
    {J : Hy (α → V 4 → E)} {L : Hy (α → V 4 → F)}
    (h : Ev (Stable p D S J L)) (ε η K : Hy ℝ)
    (rough : ∀ u : Hy α, Ev (p u) → cost η D (J u) ≲ cost η D (L u))
    (solve : ∀ g : Hy (V 4 → F), Ev (Residual.Force S g) → Pay ε D g 1 →
      ∃ v : Hy α, Ev (p v) ∧ Pay ε D (J v) K ∧ Tiny ε D (L v - g) 1) :
    ∀ u : Hy α, Ev (p u) → cost ε D (J u) ≲ K * cost ε D (L u) := by
  have kd := h.mono Stable.compact
  have cl (u : Hy α) (pu : Ev (p u)) : Ev (ContinuousOn (L u) D) :=
    filter_all _ => (¡h).cL u ¡pu
  obtain ⟨M,hr⟩ := transfer_rate_cost kd p J L
    (fun u pu => filter_all _ => (¡h).cJ u ¡pu) cl ε η rough
  simp only [← Budget.bound_base]
  apply bootstrap p (fun u => cost ε D (J u)) (fun u => cost ε D (L u)) .base M K hr
  · intro u pu c _
    have a : Ev (p (c • u) ∧ cost ε D (J (c • u)) = |c| * cost ε D (J u) ∧
        cost ε D (L (c • u)) = |c| * cost ε D (L u)) := by
      filter_upwards [h,pu] with i h pu
      obtain ⟨pz,j,l⟩ := h.smul u pu c
      exact ⟨pz, cost_smul h.compact (h.cJ _ pu) j _, cost_smul h.compact (h.cL _ pu) l _⟩
    exact ⟨c • u, a.mono And.left, by ugrow [a.mono And.right]⟩
  · intro u pu l bad
    obtain ⟨g,hg,b,t⟩ := approximate s kd (cl u pu)
      (filter_all _ => (¡h).support _ ¡pu) ((Pay.self ε kd (cl u pu)).trans l)
    obtain ⟨v,pv,k,r⟩ := solve g hg b
    refine ⟨u - v, (filter_all _ => ((¡h).sub u v ¡pu ¡pv).1), ?_, ?_⟩
    · have small : Tiny ε D (L (u - v)) 1 := by
        apply (GBound.lsub t r).lcongr
        filter_upwards [h,pu,pv] with i h pu pv
        filter_upwards [ae_restrict_mem h.compact.measurableSet] with x hx
        simp only [weight, (h.sub u v pu pv).2.2 hx, Pi.sub_apply, smul_sub,
          sub_sub_sub_cancel_right]
      ugrow [small.cost]
    · have a : Ev (cost ε D (J u) ≤ cost ε D (J (u - v)) + cost ε D (J v)) := by
        filter_upwards [h,pu,pv] with i h pu pv
        obtain ⟨pw,j,_⟩ := h.sub u v pu pv
        exact cost_add h.compact (h.cJ _ pw) (h.cJ _ pv)
          (fun x hx => by simp only [Pi.add_apply, j hx, Pi.sub_apply, sub_add_cancel]) _
      ugrow [bad,cost_nn ε D (J u),a,k.cost]

end
end Branching.Stab.Laser.Phase

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
