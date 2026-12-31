module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine

/-!
# Spatial mollification

The field will be averaged over points of the form `x + y / K`
(spatial displacement, see `last`). By varying the kernel smoothly
in `x`, we can always sample from inside the region of study. We set
up such a kernel in `Sprays`, and also prepare methods for the weighted
L² estimates with averages. We only use joint smoothness in spacetime
and spatial convolution parameter where needed, so there are no
extension issues even at slab corners.

`Ready.soften` produces an auxiliary function for the phase-shift
construction, preserving first-derivative bounds and also controlling
its second derivatives at the expected cost K. Moreover the wave
operator applied to it is still under control **without loss**:
the coefficient difference O(1/K) is enough to move a spatial
derivative out by parts, and there's no coefficient commutator for
the 00 derivative. We prove this using a small calculus of integrands
with weighted L² estimate for the integral (`Fee`); in particular a
rule `fee` for this by pointwise estimate and a rule `fee_div`
for divergences.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open _root_.Filter _root_.Set MeasureTheory SmoothBranching.WJ SmoothBranching.Ultra SmoothBranching.Gauge

sb_fix_matrix

variable {ι : Type} [Fintype ι]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {s : Scale} {z : Zone} {δ : ℝ} {d : Hy (Engine ι)}

/-! ## Geometry and kernel -/

section

namespace Spray

def D : Set (V 3) := Metric.closedBall 0 (1/2)

lemma compact : IsCompact D := isCompact_closedBall ..

def jump (K : ℝ) (y : V 3) := K⁻¹ • tx 0 y

def ride (K : ℝ) (x : V 4) (y : V 3) (t : ℝ) := x + t • jump K y

def last (K : ℝ) (x : V 4) (y : V 3) := x + jump K y

@[simp] lemma ride_time (K : ℝ) (x : V 4) (y : V 3) (t : ℝ) :
    ride K x y t 0 = x 0 := by simp [ride,jump]

@[simp] lemma last_time (K : ℝ) (x : V 4) (y : V 3) :
    last K x y 0 = x 0 := by simp [last,jump]

@[simp] lemma ride_one (K : ℝ) (x : V 4) (y : V 3) :
    ride K x y 1 = last K x y := by simp [ride,last]

lemma prob : IsProbabilityMeasure (volume.restrict D) := by
  rw [isProbabilityMeasure_iff, Measure.restrict_apply_univ, D,
    Real.volume_pi_closedBall _ (by norm_num)]
  norm_num

abbrev Kernel := V 4 → V 3 → ℝ

abbrev Joint := @Function.uncurry (V 4) (V 3)

/-- In support; use joint variables to get smoothness. -/
def Hot (k : Kernel) (x : V 4) (y : V 3) : Prop :=
  ¬ Joint k =ᶠ[𝓝 (x,y)] 0

structure Works (K : ℝ) (z : Zone) (d : Engine ι) (k : Kernel) : Prop where
  cd : ∀ x ∈ d.here z, ∀ y, ContDiffAt ℝ 3 (Joint k) (x,y)
  sub : ∀ x ∈ d.here z, ∀ y, Hot k x y → y ∈ D
  normed : ∀ x ∈ d.here z, (∫ y in D, k x y) = 1
  per : z.repeats k
  stays : ∀ x ∈ d.here z, ∀ y, Hot k x y → MapsTo (ride K x y) (Icc 0 1) (d.here z)
  off : ∀ x ∈ d.here z, ∀ y, Hot k x y → d.σ x < 0 → d.σ (last K x y) < 0

structure Sprays (s : Scale) (z : Zone) (d : Hy (Engine ι)) (k : Hy Kernel) : Prop where
  ok : Ev (Works s.K z d k)
  xjet : ∀ (x : Hy (V 4)) (y : Hy (V 3)), Ev (x ∈ d.here z) → Ev (y ∈ D) →
    JetAt .base 2 1 (fun w => k w y) x
  yjet : ∀ (x : Hy (V 4)) (y : Hy (V 3)), Ev (x ∈ d.here z) → Ev (y ∈ D) →
    JetAt .base 1 1 (k x) y

variable {y : Hy (V 3)}

lemma smallY (hy : Ev (y ∈ D)) : ‖y‖ ≲ 1 := by
  have : Ev (‖y‖ ≤ 1/2) := by simpa [D] using hy
  ugrow [this]

lemma smallU {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) : t ≲ 1 := by
  change Ev (0 ≤ t ∧ t ≤ 1) at ht
  ugrow [ht]

lemma large (s : Scale) : 1 ≺ s.K := by ugrow [s.K_sub]

lemma tx_bdd (hy : Ev (y ∈ D)) : ‖tx 0 y‖ ≲ 1 := by
  change ‖(txCLE 3).toContinuousLinearMap (0,y)‖ ≲ 1
  vgrow [smallY hy]

lemma jump_bound (s : Scale) (hy : Ev (y ∈ D)) : ‖jump s.K y‖ ≲ s.K⁻¹ := by
  unfold jump
  vgrow [tx_bdd hy]

end Spray

omit [Fintype ι]

public lemma convex_here (d : Engine ι) (z : Zone) : Convex ℝ (d.here z) := by
  cases z with
  | chamber R h => exact (Zone.chamber R h).convex
  | torus =>
    exact fun _ hx _ hy _ _ ha hb e => ⟨convex_Icc _ _ hx.1 hy.1 ha hb e,trivial⟩

public lemma lip_here [CompleteSpace E] {x y : Hy (V 4)} {f : Hy (V 4 → E)}
    (hx : Ev (x ∈ d.here z)) (hy : Ev (y ∈ d.here z))
    (hf : ∀ p : Hy (V 4), Ev (p ∈ d.here z) → JetAt .base 1 1 f p) :
    ‖f x - f y‖ ≲ ‖x - y‖ := by
  have h (p : Hy (V 4)) (hp : Ev (p ∈ segment ℝ x y)) : JetAt .base 1 1 f p :=
    hf p (filter_all _ => (convex_here d z).segment_subset ¡hx ¡hy ¡hp)
  have c : Ev (∀ p ∈ segment ℝ x y, ContDiffAt ℝ 1 f p) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp => (h p hp).cd
  have e : Ev (chord f (x,y) (x-y) = f x - f y) := c.mono chord_apply_sub
  have b := Budget.bound_base.mp (JetAt.chord (k := 0) h).val
  vgrow [e,b]

end

namespace Spray

lemma ride_derivative (K : ℝ) (x : V 4) (y : V 3) (t : ℝ) :
    HasDerivAt (ride K x y) (jump K y) t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (jump K y)).const_add x

/-- Do not cross a barrier if moving strictly inwards at equality. -/
lemma fence {K : ℝ} {x : V 4} {y : V 3} {f : V 4 → ℝ} {R : ℝ}
    (l : f x ≤ R)
    (c : ∀ t ∈ Icc 0 1, ContinuousAt f (ride K x y t))
    (h : ∀ t ∈ Icc 0 1, f (ride K x y t) = R →
      DifferentiableAt ℝ f (ride K x y t) ∧ grad f (ride K x y t) ⬝ᵥ jump K y < 0) :
    ∀ t ∈ Icc 0 1, f (ride K x y t) ≤ R := by
  let g := f ∘ ride K x y
  have a (t) (ht : t ∈ Icc 0 1) : ContinuousAt g t :=
    (c t ht).comp (ride_derivative ..).continuousAt
  have k : IsClosed (g ⁻¹' Iic R ∩ Icc 0 1) := by
    rw [inter_comm]
    exact (continuousOn_of_forall_continuousAt a).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  change Icc 0 1 ⊆ g ⁻¹' Iic R
  apply k.Icc_subset_of_forall_mem_nhdsWithin (by simpa [g,ride] using l)
  rintro t ⟨ht,q⟩
  have p := Ico_subset_Icc_self q
  change ∀ᶠ s in 𝓝[>] t, g s ≤ R
  rcases (show g t ≤ R from ht).lt_or_eq with lt|e
  · exact ((a t p).continuousWithinAt.eventually (gt_mem_nhds lt)).mono (fun _ h => h.le)
  obtain ⟨d,n⟩ := h t p e
  have dg : HasDerivAt g _ t :=
    d.hasFDerivAt.comp_hasDerivAt _ (ride_derivative ..)
  rw [grad_dot] at n
  filter_upwards [((dg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually
    (gt_mem_nhds n)), self_mem_nhdsWithin] with s b hs
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hs), zero_mul] at b
  exact (sub_neg.mp b).le.trans e.le

omit [Fintype ι] in
lemma path {d : Engine ι} {K : ℝ} {x : V 4} {y : V 3}
    (p : 0 < δ) (hx : x ∈ d.here z)
    (b : ∀ w ∈ d.here z, (z.collar δ w → d.n w = grad outer w) ∧
      (|d.σ w| ≤ 1/4 → d.n w = grad d.σ w) ∧ DifferentiableAt ℝ d.σ w)
    (h : ∀ t ∈ Icc 0 1, ride K x y t ∈ d.here z → d.edge z δ (ride K x y t) →
      d.n (ride K x y t) ⬝ᵥ jump K y < 0) :
    MapsTo (ride K x y) (Icc 0 1) (d.here z) ∧
    (d.σ x < 0 → d.σ (last K x y) < 0) := by
  have time (t) : ride K x y t 0 ∈ Icc d.a d.b := by rw [ride_time]; exact hx.1
  have m : MapsTo (ride K x y) (Icc 0 1) (d.here z) := by
    cases z with
    | torus => exact fun t _ => ⟨time t,trivial⟩
    | chamber R hr =>
      intro t ht
      refine ⟨time _, fence (f := outer) (R := R) hx.2
        (fun _ _ => continuous_outer.continuousAt) ?_ t ht⟩
      intro s hs e
      have c : (Zone.chamber R hr).collar δ (ride K x y s) :=
        show R - δ < outer _ from e.symm ▸ sub_lt_self _ p
      have a : _ ∈ d.here (.chamber R hr) := ⟨time s,e.le⟩
      rw [← (b _ a).1 c]
      exact ⟨(cd_outer (hr.trans_eq e.symm)).differentiableAt one_ne_zero,
        h s hs a (.inl c)⟩
  refine ⟨m,fun off => ?_⟩
  rw [← ride_one]
  have n : max (d.σ x) (-(1/4)) < 0 := max_lt off (by norm_num)
  refine lt_of_le_of_lt (fence (le_max_left ..) (fun _ ht =>
    (b _ (m ht)).2.2.continuousAt) ?_ 1 (right_mem_Icc.mpr zero_le_one)) n
  intro t ht e
  have l : |d.σ (ride K x y t)| ≤ 1 / 4 := by
    rw [e]; exact abs_le.mpr ⟨le_max_right .., n.le.trans (by norm_num)⟩
  have a := b _ (m ht)
  rw [← a.2.1 l]
  exact ⟨a.2.2,h t ht (m ht) (.inr l)⟩

lemma neg_pair {c : ℝ} (p : 0 < c) {m y : Hy (V 3)}
    (b : 1 ≲ ‖m‖) (e : ‖y + c • m‖ ≺ 1) :
    Ev (m ⬝ᵥ y < 0) := by
  have h : Ev (m ⬝ᵥ y + c * rad m ^ 2 ≤ rad m * rad (y + c • m)) :=
    .of_forall (by intro; rw [rad_sq, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add]
                   exact dotProduct_le ..)
  ugrow [h,p,b,e,rad_eqv m,rad_eqv (y + c • m)]

def shift (c : ℝ) (d : Engine ι) (x : V 4) := c • spCLM 3 (d.n x)

variable {c : ℝ} (r : Ready s z δ d)

include r

lemma inward (p : 0 < c) {x : Hy (V 4)} {y : Hy (V 3)}
    (hx : Ev (x ∈ d.here z)) (hy : Ev (y ∈ D)) (e : ‖y + shift c d x‖ ≺ 1)
    {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1))
    (hq : Ev (ride s.K x y t ∈ d.here z))
    (l : Ev (d.edge z δ (ride s.K x y t))) :
    Ev (d.n (ride s.K x y t) ⬝ᵥ jump s.K y < 0) := by
  let q : Hy (V 4) := ride s.K x y t
  have qx : ‖q - x‖ ≺ 1 := by
    simp only [q,ride,add_sub_cancel_left]
    vgrow [jump_bound s hy, large s, smallU ht]
  have g := lip_here hq hx (fun w hw => jet1 1 (r.site w hw).helm)
  have eq : Ev (y + shift c d q = y + shift c d x + c • spCLM 3 (d.n q - d.n x)) :=
    .of_forall (by intro; rw [map_sub, smul_sub]; unfold shift; abel)
  have b : ‖y + shift c d q‖ ≺ 1 := by vgrow [e,eq,g,qx]
  have n := neg_pair p ((r.site q hq).edge l) b
  filter_upwards [n, s.K_pos] with _ n hp
  rw [jump, dotProduct_smul, dot_split, sp_tx, tx_zero, mul_zero, zero_add]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hp) n

omit r in
lemma spill (P : Hy (ℝ → Prop))
    (h : ∀ c : Hy ℝ, c ≺ 1 → Ev (P c)) :
    ∃ c : ℝ, 0 < c ∧ Ev (P c) := by
  obtain ⟨U,hu,e⟩ := exists_set_of_near P (fun c hc => h c (near_zero_iff.mp hc))
  obtain ⟨c,hc,p⟩ := nonempty_of_mem (f := 𝓝[>] (0 : ℝ))
    (inter_mem (mem_nhdsWithin_of_mem_nhds hu) self_mem_nhdsWithin)
  exact ⟨c,p,e.mono fun e => e c hc⟩

lemma center : ∃ c : ℝ, 0 < c ∧ Ev (∀ x ∈ d.here z, ‖shift c d x‖ ≤ 1/4) := by
  refine spill (fun c => ∀ x ∈ d.here z, ‖shift c d x‖ ≤ 1/4) fun c hc =>
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  unfold shift
  vgrow [hc,Budget.bound_base.mp (r.site x hx).helm.val]

def Safe (K : ℝ) (z : Zone) (d : Engine ι) (x : V 4) (y : V 3) : Prop :=
  y ∈ D ∧ MapsTo (ride K x y) (Icc 0 1) (d.here z) ∧
    (d.σ x < 0 → d.σ (last K x y) < 0)

lemma radius (p : 0 < c) (b : Ev (∀ x ∈ d.here z, ‖shift c d x‖ ≤ 1/4)) :
    ∃ a : ℝ, 0 < a ∧ Ev (∀ x ∈ d.here z, ∀ y,
      ‖y + shift c d x‖ ≤ a → Safe s.K z d x y) := by
  refine spill (fun a => ∀ x ∈ d.here z, ∀ y,
      ‖y + shift c d x‖ ≤ a → Safe s.K z d x y)
    fun a ha => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_forall.mpr fun y => ev_imp.mpr fun l => ?_
  have e : ‖y + shift c d x‖ ≺ 1 := by ugrow [ha,l]
  have t : Ev (‖y + shift c d x‖ ≤ 1/4) := by ugrow [e]
  have hy : Ev (y ∈ D) := by
    filter_upwards [b,hx,t] with _ b hx t
    simpa [D] using (norm_sub_le (y+shift c d x) (shift c d x)).trans
      (show _ ≤ 1/2 by linarith [b _ hx])
  have sign : Ev (∀ t ∈ Icc 0 1, ride s.K x y t ∈ d.here z →
      d.edge z δ (ride s.K x y t) → d.n (ride s.K x y t) ⬝ᵥ jump s.K y < 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => ev_imp.mpr fun hq =>
      ev_imp.mpr (inward r p hx hy e ht hq)
  have bd : Ev (∀ w ∈ d.here z, (z.collar δ w → d.n w = grad outer w) ∧
      (|d.σ w| ≤ 1/4 → d.n w = grad d.σ w) ∧ DifferentiableAt ℝ d.σ w) :=
    ev_forall.mpr fun w => ev_imp.mpr fun hw =>
      have q := r.site w hw
      filter_all _ => ⟨¡q.outer,¡q.inner,(¡q.rim.cd).differentiableAt (by decide)⟩
  exact filter_all _ => ⟨¡hy,path r.width ¡hx ¡bd ¡sign⟩

omit r

variable (b : ContDiffBump (0 : V 3))

def kernel (c : ℝ) (d : Engine ι) (x : V 4) (y : V 3) :=
  b.normed volume (y + shift c d x)

lemma hot_val {k : Kernel} {x : V 4} {y : V 3} (h : ¬ Hot k x y) :
    k x y = 0 :=
  EventuallyEq.eq_of_nhds (not_not.mp h)

omit [Fintype ι] in
lemma works {K : ℝ} {d : Engine ι}
    (u : ∀ x ∈ d.here z, ∀ y, ‖y + shift c d x‖ ≤ b.rOut → Safe K z d x y)
    (a : ∀ x ∈ d.here z, ContDiffAt ℝ 3 (shift c d) x)
    (p : z.repeats (shift c d)) :
    Works K z d (kernel b c d) := by
  let f := fun w : V 4 × V 3 => w.2 + shift c d w.1
  have cd (x) (hx : x ∈ d.here z) (y) : ContDiffAt ℝ 3 f (x,y) :=
    contDiffAt_snd.add ((a x hx).comp (f := Prod.fst) (g := shift c d) _ contDiffAt_fst)
  have s (x) (hx : x ∈ d.here z) (y) (h : Hot (kernel b c d) x y) :
      Safe K z d x y := by
    apply u x hx
    by_contra n
    have j : f (x,y) ∉ tsupport (b.normed volume) := by
      simpa [b.tsupport_normed_eq] using n
    exact h (((notMem_tsupport_iff_eventuallyEq.mp j).comp_tendsto
      (cd x hx y).continuousAt))
  refine {
    cd := fun x hx y => (b.contDiff_normed (n := 3)).contDiffAt.comp _ (cd x hx y)
    sub := fun x hx y h => (s x hx y h).1
    normed := ?_
    per := fun e => (p e).comp (fun v y => b.normed volume (y + v))
    stays := fun x hx y h => (s x hx y h).2.1
    off := fun x hx y h => (s x hx y h).2.2 }
  intro x hx
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y n => hot_val fun h => n (s x hx y h).1)]
  exact (integral_add_right_eq_self _ _).trans b.integral_normed

include r in
theorem sprays : ∃ k : Hy Kernel, Sprays s z d k := by
  obtain ⟨c,p,t⟩ := center r
  obtain ⟨a,ha,u⟩ := radius r p t
  let b : ContDiffBump (0 : V 3) := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  let f := fun v => c • spCLM 3 v
  have cf (n) : ContDiff ℝ n f := (contDiff_const (c := c)).smul (spCLM 3).contDiff
  have j (x : Hy (V 4)) (hx : Ev (x ∈ d.here z)) : JetAt .base 2 1 (shift c d) x :=
    jet_post (u := d.n) (g := f) (r.site x hx).helm (cf _)
  refine ⟨kernel b c d, ?_, ?_, ?_⟩
  · have cd : Ev (∀ x ∈ d.here z, ContDiffAt ℝ 3 (shift c d) x) :=
      ev_forall.mpr fun x => ev_imp.mpr fun hx => (r.site x hx).cdn.mono fun h =>
        ((cf 5).contDiffAt.comp _ h).of_le (by decide)
    have per : Ev (z.repeats (shift c d)) :=
      ev_imp.mpr fun h => (r.per (ev_const.mp h)).mono fun q => by
        unfold shift; rw [q.n]; exact Periodic.const _
    exact filter_all _ => works b ¡u ¡cd ¡per
  · intro x y hx hy
    exact jet_post ((JetAt.const (Budget.bound_base.mpr (smallY hy))).add (j x hx))
      (b.contDiff_normed (n := 2))
  · intro x y hx hy
    exact jet_post ((JetAt.id (Budget.bound_base.mpr (smallY hy))).add (.const (j x hx).val))
      (b.contDiff_normed (n := 1))

end Spray

/-! ## Weighted L² methods with averages -/

section
omit [Fintype ι]

lemma translate {P : Hy (V 4) → Hy ℝ → Prop}
    (h : Major volume P) (v : Hy (V 4)) :
    Major volume (fun x A => P (x + v) A) := by
  obtain ⟨s,w,a,b,h⟩ := h
  exact ⟨fun x => s (x + v),fun x => w (x + v),
    a.mono fun e => (measurePreserving_add_right volume v).quasiMeasurePreserving.ae e,
    b.mono fun e => e.lmp (measurePreserving_add_right volume v),
    fun x A => h (x + v) A⟩

lemma slide_one (t : Hy ℝ) (h : Ev (t ∈ Icc (-1) 2)) :
    ∃ k : ℤ, Ev (t + k ∈ Icc 0 1) := by
  rcases cut 0 t with p|p
  · rcases cut t 1 with q|q
    · exact ⟨0, by simpa using p.and q⟩
    · refine ⟨-1, ?_⟩
      filter_upwards [q,h] with _ q h; constructor <;> push_cast <;> linarith [h.2]
  · refine ⟨1, ?_⟩
    filter_upwards [p,h] with _ p h; constructor <;> push_cast <;> linarith [h.1]

lemma slide {x v : Hy (V 4)} (hx : Ev (x ∈ d.cell z))
    (hv : Ev (‖v‖ ≤ 1)) (hq : Ev (x + v ∈ d.here z)) :
    ∃ k : Micro.Λ 3, Ev (x + v + lattice k ∈ d.cell z) ∧ (z = .torus ∨ k = 0) := by
  cases z with
  | chamber R hr => exact ⟨0,by simp only [lat_zero,add_zero]; exact hq,.inr rfl⟩
  | torus =>
    have span (i : Fin 3) : Ev ((x + v) i.succ ∈ Icc (-1) 2) := by
      filter_upwards [hx,hv] with _ hx hv
      have l : 0 ≤ x i.succ := hx.2.1 i
      have u : x i.succ ≤ 1 := hx.2.2 i
      have n : |v i.succ| ≤ 1 := (norm_le_pi_norm v i.succ).trans hv
      rw [Pi.add_apply]; constructor <;> linarith [(abs_le.mp n).1,(abs_le.mp n).2]
    choose k hk using fun i => slide_one _ (span i)
    refine ⟨k,?_,.inl rfl⟩
    have e : Ev (∀ i : Fin 3, (x + v) i.succ + k i ∈ Icc 0 1) :=
      eventually_all.mpr hk
    filter_upwards [hq,e] with _ hq e
    refine ⟨by simpa [lattice] using hq.1, fun i => ?_, fun i => ?_⟩
    · change 0 ≤ _ + tx _ _ _
      rw [tx_succ]; exact (e i).1
    · change _ + tx _ _ _ ≤ 1
      rw [tx_succ]; exact (e i).2

@[expose] public section

abbrev Often (z : Zone) (d : Hy (Engine ι)) (P : Hy (V 4) → Hy ℝ → Prop) : Prop :=
  Major (volume.restrict (d.cell z)) P

lemma often (z : Zone) (d : Hy (Engine ι)) :
    Often z d (fun x _ => Ev (x ∈ d.here z)) :=
  (z.on _ _).mono fun _ _ e => e.mono (fun h => z.box_sub _ _ h)

abbrev Paid (z : Zone) (d : Hy (Engine ι)) (f : Hy (V 4 → E)) (r : Hy ℝ) : Prop :=
  Pay d.ε (d.cell z) f r

variable {f g : Hy (V 4 → E)} {r : Hy ℝ}

lemma shifted {v : Hy (V 4)} (h : Paid z d f r)
    (per : Ev (z.repeats f)) (b : ‖v‖ ≺ 1) (t : Ev (v 0 = 0)) :
    Often z d (fun x A => Ev (x + v ∈ d.here z) →
      ‖f (x + v)‖ ≲ r * amplitude d.ε x A) := by
  have g := (Major.restrict_iff (.of_forall z.compact.measurableSet)).mp h.point
  have u := Major.all (fun k : Micro.Λ 3 => translate g (v + lattice k))
  majorize [z.on d.a d.b,u.restrict] with x A hx e hq
  obtain ⟨k,hk,l⟩ := slide hx (by ugrow [b]) hq
  simp only [← add_assoc] at e
  refine (e k hk).congr ?_ ?_
  · rcases l with p|rfl
    · exact per.mono fun h => congrArg Norm.norm (periodic_iff.mp (h p) _ _)
    · simp [lat_zero,ev_const]
  · filter_upwards [t] with _ t
    simp [amplitude,lattice,t]

lemma Paid.change (h : Paid z d f r) (e : Ev (EqOn g f (d.here z))) :
    Paid z d g r := by
  refine Pay.of_point ?_
  majorize [often z d,h.point] with x A hx h
  exact transfer_norm h (filter_all _ => (¡e) ¡hx)

lemma Paid.add (h : Paid z d f r) (q : Paid z d g r) : Paid z d (fun x => f x + g x) r := by
  refine Pay.of_point ?_
  majorize [h.point,q.point] with x A h q
  vgrow [h,q]

lemma Paid.sub (h : Paid z d f r) (q : Paid z d g r) : Paid z d (fun x => f x - g x) r := by
  refine Pay.of_point ?_
  majorize [h.point,q.point] with x A h q
  vgrow [h,q]

lemma Paid.zero : Paid z d (fun _ => (0 : E)) r :=
  Pay.of_point (Major.of_forall fun _ _ => by vgrow [])

lemma Paid.factor {a : Hy (V 4 → ℝ)} (h : Paid z d f r)
    (b : ∀ x : Hy (V 4), Ev (x ∈ d.here z) → a x ≲ 1) :
    Paid z d (fun x => a x • f x) r := by
  refine Pay.of_point ?_
  majorize [often z d,h.point] with x A hx h
  vgrow [h,b x hx]

lemma pi_bound {ι' : Type} [Fintype ι'] {w : Hy (ι' → E)}
    (h : ∀ i, ‖w i‖ ≲ r) : ‖w‖ ≲ r :=
  Budget.bound_base.mp (JetAt.pi (k := 0) (p := fun _ => w) (x := (0:Hy ℝ))
    (fun i => JetAt.const (Budget.bound_base.mpr (h i)))).val

lemma Paid.pi {ι' : Type} [Fintype ι'] {f : Hy (V 4 → ι' → E)}
    (h : ∀ i, Paid z d (fun x => f x i) r) : Paid z d f r := by
  refine Pay.of_point ?_
  majorize [Major.all (fun i => (h i).point)] with x A h
  exact pi_bound h

lemma Paid.average {Y : Type} [MeasureSpace Y] [TopologicalSpace Y] [Nonempty Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y] [SFinite (volume (α := Y))]
    {D : Set Y} (m : MeasurableSet D) (p : IsProbabilityMeasure (volume.restrict D))
    {g : Hy (V 4 → Y → E)}
    (c : Ev (∀ x ∈ d.here z, ∀ y ∈ D, ContinuousAt (Function.uncurry g) (x,y)))
    (h : ∀ y : Hy Y, Ev (y ∈ D) → Paid z d (fun x => g x y) r) :
    Paid z d (fun x => ∫ y in D, g x y) r := by
  let k : Hy (Y → V 4 → E) := fun y => weight d.ε (fun x => g x y)
  have a : Ev (AEStronglyMeasurable (Function.uncurry k)
      ((volume.restrict D).prod (volume.restrict (d.cell z)))) := by
    filter_upwards [c] with _ c
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (m.prod z.compact.measurableSet)
    rintro ⟨y,x⟩ ⟨hy,hx⟩
    have w : Continuous (fun v : Y × V 4 => Real.exp (d.ε * v.2 0)) := by fun_prop
    exact (w.continuousAt.smul ((c x (z.box_sub _ _ hx) y hy).comp (x := (y,x)) (f := Prod.swap)
      continuous_swap.continuousAt)).continuousWithinAt
  exact GBound.congr (GBound.lminkowskiOn (.of_forall p) (.of_forall inferInstance)
      a (· ∈ D) (.of_forall (ae_restrict_mem m)) h)
    (.of_forall (funext fun _ => integral_smul _ _))

end

namespace Spray

variable {r : Hy ℝ}

variable {F G : Hy (V 4 → V 3 → E)}

def Jointly (z : Zone) (d : Engine ι) (f : V 4 → V 3 → E) : Prop :=
  ∀ x ∈ d.here z, ∀ y ∈ D, ContinuousAt (Joint f) (x,y)

omit [NormedSpace ℝ E] in
lemma Jointly.integrable {d : Engine ι} {f : V 4 → V 3 → E} (c : Jointly z d f)
    (x : V 4) (hx : x ∈ d.here z) :
    IntegrableOn (f x) D :=
  ContinuousOn.integrableOn_compact compact fun y hy => ((c x hx y hy).comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

structure Fee (z : Zone) (d : Hy (Engine ι)) (F : Hy (V 4 → V 3 → E)) (r : Hy ℝ) : Prop where
  int : Ev (∀ x ∈ d.here z, IntegrableOn (F x) D)
  paid : Paid z d (fun x => ∫ y in D, F x y) r

namespace Fee

lemma slice (c : Ev (Jointly z d F))
    (h : ∀ y : Hy (V 3), Ev (y ∈ D) → Paid z d (fun x => F x y) r) :
    Fee z d F r :=
  ⟨c.mono Jointly.integrable, Paid.average compact.measurableSet prob c h⟩

lemma add (h : Fee z d F r) (g : Fee z d G r) :
    Fee z d (fun x y => F x y + G x y) r :=
  ⟨(filter_all _ => fun x hx => ((¡h.int) x hx).add ((¡g.int) x hx)),
   (h.paid.add g.paid).change (filter_all _ => fun x hx =>
     integral_add ((¡h.int) x hx) ((¡g.int) x hx))⟩

lemma sub (h : Fee z d F r) (g : Fee z d G r) :
    Fee z d (fun x y => F x y - G x y) r :=
  ⟨(filter_all _ => fun x hx => ((¡h.int) x hx).sub ((¡g.int) x hx)),
   (h.paid.sub g.paid).change (filter_all _ => fun x hx =>
     integral_sub ((¡h.int) x hx) ((¡g.int) x hx))⟩

lemma zero : Fee z d (fun _ _ => (0 : E)) r :=
  slice (.of_forall fun _ _ _ _ => continuousAt_const) (fun _ _ => Paid.zero)

lemma change (h : Fee z d F r) (e : Ev (∀ x ∈ d.here z, ∀ y, G x y = F x y)) :
    Fee z d G r :=
  ⟨(filter_all _ => fun x hx => by rw [funext ((¡e) x hx)]; exact (¡h.int) x hx),
   h.paid.change (filter_all _ => fun x hx => by simp only [(¡e) x hx])⟩

lemma mono (h : Fee z d F r) {q : Hy ℝ} (b : r ≲ q) : Fee z d F q :=
  ⟨h.int,h.paid.trans b⟩

lemma factor (h : Fee z d F r) {a : Hy (V 4 → ℝ)}
    (b : ∀ x : Hy (V 4), Ev (x ∈ d.here z) → a x ≲ 1) :
    Fee z d (fun x y => a x • F x y) r :=
  ⟨(filter_all _ => fun x hx => ((¡h.int) x hx).smul (a x)),
   (h.paid.factor b).change (.of_forall fun _ => integral_smul _ _)⟩

lemma sum {α : Type} [Fintype α] {F : Hy (V 4 → V 3 → α → E)}
    (h : ∀ i, Fee z d (fun x y => F x y i) r) :
    Fee z d (fun x y => ∑ i, F x y i) r := by
  classical
  generalize (Finset.univ : Finset α) = t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Fee
end Spray

@[expose] public section

/-- Spatially regularized field. -/
structure Soft (s : Scale) (z : Zone) (d : Hy (Engine ι)) (U : Hy (Field ι)) : Prop where
  cd : Ev (∀ x ∈ d.here z, ContDiffAt ℝ 3 U x)
  per : Ev (z.repeats U)
  cold : Ev (d.Cold (d.here z) U)
  close : Paid z d (U - d.u) s.K⁻¹
  bill : Paid z d (j1 U) 1
  hessian : Paid z d (hess U) s.K
  wave : Paid z d (d.op U) 1

end
end

/-! ## The regularization -/

namespace Spray

def dx (i : Fin 4) (F : V 4 → V 3 → E) (x : V 4) (y : V 3) :=
  pd i (fun w => F w y) x

def dy (i : Fin 3) (F : V 4 → V 3 → E) (x : V 4) (y : V 3) :=
  pd i (F x) y

/-- Joint regularity, and supported inside kernel support. -/
structure Wrap (z : Zone) (d : Engine ι) (k : Kernel) (n : ℕ∞ω)
    (F : V 4 → V 3 → E) : Prop where
  cd : ∀ x ∈ d.here z, ∀ y, ContDiffAt ℝ n (Joint F) (x,y)
  off : ∀ {x y}, ¬ Hot k x y → F x y = 0

namespace Wrap

omit [Fintype ι]

variable {k : Kernel} {F G : V 4 → V 3 → E} {d : Engine ι} {n m : ℕ∞ω}

lemma jointly (f : Wrap z d k n F) : Jointly z d F :=
  fun x hx y _ => (f.cd x hx y).continuousAt

lemma lower (f : Wrap z d k n F) (l : m ≤ n) : Wrap z d k m F :=
  ⟨fun x hx y => (f.cd x hx y).of_le l,f.off⟩

lemma sub (f : Wrap z d k n F) (g : Wrap z d k n G) :
    Wrap z d k n (fun x y => F x y - G x y) :=
  ⟨fun x hx y => (f.cd x hx y).sub (g.cd x hx y),
   fun h => by rw [f.off h,g.off h,sub_zero]⟩

lemma germ (f : Wrap z d k n F) {x y} (h : ¬ Hot k x y) :
    Joint F =ᶠ[𝓝 (x,y)] 0 := by
  have e : Joint k =ᶠ[𝓝 (x,y)] 0 := not_not.mp h
  filter_upwards [e.eventually_nhds] with p hp using f.off (not_not.mpr hp)

lemma x_der (f : Wrap z d k n F) (i : Fin 4) (l : m + 1 ≤ n) :
    Wrap z d k m (dx i F) := by
  refine ⟨fun x hx y => contDiffAt_pds_param (f.cd x hx y) [i] l, ?_⟩
  intro x y h
  have e : (fun w => F w y) =ᶠ[𝓝 x] 0 := (f.germ h).comp_tendsto
    (continuousAt_id.prodMk_nhds continuousAt_const)
  exact (e.pd _).eq_of_nhds.trans pd_zero

lemma y_der (f : Wrap z d k n F) (i : Fin 3) (l : m + 1 ≤ n) :
    Wrap z d k m (dy i F) := by
  refine ⟨?_,?_⟩
  · intro x hx y
    have a : ContDiffAt ℝ n (Function.uncurry fun y x => F x y) (y,x) :=
      (f.cd x hx y).comp (f := Prod.swap) (g := Joint F) _ (contDiffAt_snd.prodMk contDiffAt_fst)
    have g := (contDiffAt_pds_param a [i] l).comp (f := Prod.swap) (x,y)
      (contDiffAt_snd.prodMk contDiffAt_fst)
    exact g
  · intro x y h
    have e : F x =ᶠ[𝓝 y] 0 := (f.germ h).comp_tendsto
      (continuousAt_const.prodMk_nhds continuousAt_id)
    exact (e.pd _).eq_of_nhds.trans pd_zero

lemma spin {b : Kernel} (g : Wrap z d k n b)
    (f : ∀ x ∈ d.here z, ∀ y, Hot k x y → ContDiffAt ℝ n (Joint F) (x,y)) :
    Wrap z d k n (fun x y => b x y • F x y) := by
  refine ⟨?_, fun h => by rw [g.off h,zero_smul]⟩
  intro x hx y
  by_cases h : Hot k x y
  · exact (g.cd x hx y).smul (f x hx y h)
  refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
  filter_upwards [g.germ h] with p hp
  change Joint b p • _ = _
  rw [hp,Pi.zero_apply,zero_smul]

end Wrap

def jumpMap (K : ℝ) : V 3 →L[ℝ] V 4 :=
  K⁻¹ • (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ..)

lemma cd_last (K : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (Joint (last K)) :=
  contDiff_fst.add ((jumpMap K).contDiff.comp contDiff_snd)

def sample (K : ℝ) (k : Kernel) (f : V 4 → E) (x : V 4) (y : V 3) :=
  k x y • f (last K x y)

section
variable (K : ℝ) (d : Engine ι) (k : Kernel)

abbrev pulse := sample K k d.u
def soft (x : V 4) := ∫ y in D, pulse K d k x y
abbrev second (i j : Fin 4) := dx i (dx j (pulse K d k))
/-- Main part of `second` (neither derivative falling on the kernel). -/
abbrev main (i j : Fin 4) := sample K k (fun w => hess d.u w i j)

end

/-! ### Ordinary calculus facts -/

structure Kit (K : ℝ) (z : Zone) (d : Engine ι) (k : Kernel) : Prop extends Works K z d k where
  pos : 0 < K
  smooth : ∀ x ∈ d.here z, ContDiffAt ℝ 6 d.u x
  cold : d.Cold (d.here z) d.u
  lip : ∀ x ∈ d.here z, ContDiffAt ℝ 1 d.A x
  normal : ∀ x ∈ d.here z, d.A x 0 0 = -1

namespace Kit

variable {K : ℝ} {d : Engine ι} {k : Kernel} (h : Kit K z d k)
  {x : V 4} {y : V 3} {n : ℕ∞ω}

include h

lemma wrap : Wrap z d k 3 k :=
  ⟨h.cd,fun q => hot_val q⟩

lemma endpt (hx : x ∈ d.here z) (q : Hot k x y) : last K x y ∈ d.here z := by
  rw [← ride_one]; exact h.stays _ hx _ q (right_mem_Icc.mpr zero_le_one)

lemma take {b : Kernel} (w : Wrap z d k n b) {f : V 4 → E}
    (c : ∀ x ∈ d.here z, ContDiffAt ℝ n f x) :
    Wrap z d k n (sample K b f) :=
  w.spin (fun _ hx _ q => (c _ (h.endpt hx q)).comp (f := Joint (last K)) _ (cd_last K).contDiffAt)

lemma pul : Wrap z d k 3 (pulse K d k) :=
  h.take h.wrap (fun x hx => (h.smooth x hx).of_le (by decide))

lemma first (i : Fin 4) : Wrap z d k 2 (dx i (pulse K d k)) :=
  h.pul.x_der i (by decide)

lemma dd (i j : Fin 4) : Wrap z d k 1 (second K d k i j) :=
  (h.first j).x_der i (by decide)

lemma mainTerm (i j : Fin 4) : Wrap z d k 1 (main K d k i j) :=
  h.take (h.wrap.lower (by decide)) fun x hx =>
    ((h.smooth x hx).pd (m := 2) j (by decide)).pd i (by decide)

lemma soft_cd (hx : x ∈ d.here z) : ContDiffAt ℝ 3 (soft K d k) x :=
  contDiffAt_setIntegral_compact compact (fun y _ => h.pul.cd x hx y) (by decide)

lemma soft_pd (hx : x ∈ d.here z) (i : Fin 4) :
    grad (soft K d k) x i = ∫ y in D, dx i (pulse K d k) x y :=
  pd_setIntegral_compact compact (fun y _ => (h.pul.cd x hx y).of_le (by decide)) _

lemma soft_dd (hx : x ∈ d.here z) (i j : Fin 4) :
    hess (soft K d k) x i j = ∫ y in D, second K d k i j x y :=
  pds_setIntegral_compact compact [i,j] (fun y _ =>
    (h.pul.cd x hx y).of_le (by change (2:ℕ∞ω) ≤ 3; decide))

lemma soft_wave (hx : x ∈ d.here z) :
    d.op (soft K d k) x =
      ∫ y in D, ∑ i, ∑ j, d.A x i j • second K d k i j x y := by
  have a (i j) : IntegrableOn (fun y => d.A x i j • second K d k i j x y) D :=
    ((h.dd i j).jointly.integrable x hx).smul (d.A x i j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => a i j))]
  simp_rw [integral_finsetSum _ (fun j _ => a _ j), integral_smul, ← h.soft_dd hx]
  rfl

lemma x_cd (hx : x ∈ d.here z) (y : V 3) :
    ContDiffAt ℝ 2 (fun w => k w y) x :=
  ((h.cd x hx y).of_le (by decide)).comp (f := fun w => (w,y)) x
    (contDiffAt_id.prodMk contDiffAt_const)

lemma first_eq (hx : x ∈ d.here z) (q : Hot k x y) (i : Fin 4) :
    dx i (pulse K d k) x y =
    dx i k x y • d.u (last K x y) + k x y • grad d.u (last K x y) i := by
  have e := Copies.shift x (jump K y) d.u
  unfold last
  rw [← e.grad.eq]
  exact pd_smul ((h.x_cd hx y).differentiableAt (by decide))
    ((e.cd (h.smooth _ (h.endpt hx q))).differentiableAt (by decide))

lemma gap_eq (hx : x ∈ d.here z) (q : Hot k x y) (i j : Fin 4) :
    second K d k i j x y - main K d k i j x y =
      dx i (dx j k) x y • d.u (last K x y) +
      dx j k x y • grad d.u (last K x y) i +
      dx i k x y • grad d.u (last K x y) j := by
  have e := Copies.shift x (jump K y) d.u
  simp only [main,sample,last]
  rw [sub_eq_iff_eq_add, ← e.grad.eq, ← e.hess]
  conv_rhs => rw [add_assoc]
  exact hess_smul (h.x_cd hx y)
    (e.cd ((h.smooth _ (h.endpt hx q)).of_le (by decide))) i j

lemma soft_cold : d.Cold (d.here z) (soft K d k) := by
  have zero (f : V 3 → ι → ℝ) (e : ∀ y, f y = 0) :
      (∫ y in D, f y) = 0 := by simp only [e,integral_zero]
  constructor
  · intro x hx t
    have e (y : V 3) (q : Hot k x y) :
        d.u (last K x y) = 0 ∧ grad d.u (last K x y) = 0 :=
      Prod.mk.inj (h.cold.init _ (h.endpt hx q) ((last_time ..).trans t))
    change (soft K d k x,grad (soft K d k) x) = (0,0)
    congr 1
    · apply zero; intro y
      by_cases q : Hot k x y
      · rw [pulse,sample,(e y q).1,smul_zero]
      · exact h.pul.off q
    · funext i
      rw [h.soft_pd hx]
      apply zero; intro y
      by_cases q : Hot k x y
      · simp [h.first_eq hx q,(e y q).1,(e y q).2]
      · exact (h.first i).off q
  · intro x hx n
    apply zero; intro y
    by_cases q : Hot k x y
    · rw [pulse,sample,h.cold.off _ (h.endpt hx q) (h.off x hx y q n),smul_zero]
    · exact h.pul.off q

lemma soft_per (p : z.repeats d.u) : z.repeats (soft K d k) := by
  intro e
  apply periodic_iff.mpr
  intro x n
  have a (y : V 3) : pulse K d k (x + lattice n) y = pulse K d k x y := by
    unfold pulse sample last
    rw [periodic_iff.mp (h.per e), add_right_comm, periodic_iff.mp (p e)]
  simp only [soft,a]

end Kit

end Spray

/-! ### Pointwise method for fee bounds -/

public lemma repeats_op {d : Engine ι} (p : d.Repeats) : Periodic (d.op d.u) := by
  apply periodic_iff.mpr
  intro x k
  have e : Copies d.u (x + lattice k) d.u x := by
    have a := Copies.shift (x + lattice k) (-lattice k) d.u
    simpa only [← sub_eq_add_neg,p.u.minus,add_sub_cancel_right] using a
  rw [op,op, periodic_iff.mp p.A, e.hess]

public lemma jet_size {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : Hy X} {m : Hy ℕ} {f : Hy (X → E)} {a : Hy ℝ} (j : JetAt .base m a f x) :
    ‖f x‖ ≲ a := Budget.bound_base.mp j.val

namespace Spray

variable {k : Hy Kernel} (r : Ready s z δ d) (b : Sprays s z d k)

include r

lemma per_u : Ev (z.repeats d.u) :=
  ev_imp.mpr fun e => (r.per (ev_const.mp e)).mono Repeats.u

/-- Paying at a point translated spatially. -/
lemma at_shift {v : Hy (V 4)} (small : ‖v‖ ≺ 1) (t : Ev (v 0 = 0)) :
    Often z d (fun x A => Ev (x + v ∈ d.here z) →
      JetAt .base 1 (amplitude d.ε x A) d.u (x+v) ∧
      ‖d.op d.u (x+v)‖ ≲ amplitude d.ε x A) := by
  have p : Ev (z.repeats (j1 d.u)) :=
    (per_u r).mono fun p e => (p e).jet
  have w : Ev (z.repeats (d.op d.u)) :=
    ev_imp.mpr fun e => (r.per (ev_const.mp e)).mono repeats_op
  majorize [shifted r.bill p small t, shifted r.wave w small t] with x A g h q
  refine ⟨jet_of_j1 (filter_all _ => ((¡r.cd) _ ¡q).of_le (by decide)) ?_,?_⟩
  · simpa only [one_mul] using g q
  · simpa only [one_mul] using h q

include b

lemma kit : Ev (Kit s.K z d k) := by
  have l : Ev (∀ x ∈ d.here z, ContDiffAt ℝ 1 d.A x ∧ d.A x 0 0 = -1) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      (r.site x hx).lip.cd.and (r.site x hx).normalized
  exact filter_all _ => ⟨¡b.ok,¡s.K_pos,¡r.cd,¡r.cold,fun x hx => ((¡l) x hx).1,
    fun x hx => ((¡l) x hx).2⟩

structure Spot (s : Scale) (z : Zone) (d : Hy (Engine ι)) (k : Hy Kernel)
    (x : Hy (V 4)) (y : Hy (V 3)) (m : Hy ℝ) : Prop where
  x_mem : Ev (x ∈ d.here z)
  hot : Ev (Hot k x y)
  jet : JetAt .base 1 m d.u (last s.K x y)
  wave : ‖d.op d.u (last s.K x y)‖ ≲ m
  kernel : JetAt .base 2 1 (fun w => k w y) x

/-- Slice estimate by a pointwise rule at sampled points. -/
lemma fee {F : Hy (V 4 → V 3 → E)} {n : ℕ∞ω} {l : Hy ℝ}
    (w : Ev (Wrap z d k n F))
    (h : ∀ (x : Hy (V 4)) (y : Hy (V 3)) (m : Hy ℝ),
       Spot s z d k x y m → ‖F x y‖ ≲ l * m) :
    Fee z d F l := by
  refine .slice (w.mono Wrap.jointly) (fun y hy => Pay.of_point ?_)
  have g : ‖jump s.K y‖ ≺ 1 := by ugrow [jump_bound s hy,large s]
  majorize [often z d, at_shift r g (by simp [jump,ev_const])] with x A hx p
  by_cases a : Ev (Hot k x y)
  · have m := p (filter_all _ => (¡(kit r b)).endpt ¡hx ¡a)
    exact h x y _ ⟨hx,a,m.1,m.2,b.xjet x y hx hy⟩
  · have e : Ev (F x y = 0) := filter_all _ => (¡w).off ¡(ev_not.mpr a)
    vgrow [e]

lemma fee_val : Fee z d (pulse s.K d k) 1 := by
  refine fee r b ((kit r b).mono Kit.pul) ?_
  intro x y m q
  unfold pulse sample
  vgrow [jet_size q.jet,jet_size q.kernel]

lemma fee_first (i : Fin 4) : Fee z d (dx i (pulse s.K d k)) 1 := by
  refine fee r b ((kit r b).mono fun h => h.first i) ?_
  intro x y m q
  have e := filter_all _ => (¡(kit r b)).first_eq ¡q.x_mem ¡q.hot i
  refine transfer_norm ?_ e
  simp only [grad,dx]
  vgrow [jet_size q.jet,jet_size q.kernel,
    jet_size (q.jet.pd (k := 0) i),jet_size (q.kernel.pd (k := 1) i)]

lemma fee_gap (i j : Fin 4) :
    Fee z d (fun x y => second s.K d k i j x y - main s.K d k i j x y) 1 := by
  refine fee r b ((kit r b).mono fun h => (h.dd i j).sub (h.mainTerm i j)) ?_
  intro x y m q
  have e := filter_all _ => (¡(kit r b)).gap_eq ¡q.x_mem ¡q.hot i j
  refine transfer_norm ?_ e
  simp only [grad,dx]
  let f (v : Fin 4) := jet_size (q.jet.pd (k := 0) v)
  let g (v : Fin 4) := jet_size (q.kernel.pd (k := 1) v)
  vgrow [jet_size q.jet,f i,f j,g i,g j,
    jet_size ((q.kernel.pd (k := 1) j).pd (k := 0) i)]

omit r b in
lemma Kit.op_cd {K : ℝ} {d : Engine ι} {k : Kernel} (h : Kit K z d k)
    (x : V 4) (hx : x ∈ d.here z) : ContDiffAt ℝ 1 (d.op d.u) x :=
  (((boxJetL (ι → ℝ)).contDiff.contDiffAt).fun_comp x (h.lip x hx)).clm_apply
    (hess_cd (h.smooth x hx) (by decide))

lemma fee_wave : Fee z d (sample s.K k (d.op d.u)) 1 := by
  refine fee r b ((kit r b).mono fun h =>
    h.take (h.wrap.lower (by decide)) h.op_cd) ?_
  intro x y m q
  unfold sample
  vgrow [jet_size q.kernel,q.wave]

lemma paid_jet : Paid z d (j1 (soft s.K d k)) 1 := by
  have g : Paid z d (grad (soft s.K d k)) 1 :=
    Paid.pi fun i => (fee_first r b i).paid.change
      ((kit r b).mono fun h _ hx => h.soft_pd hx i)
  have u : Paid z d (soft s.K d k) 1 := (fee_val r b).paid
  refine Pay.of_point ?_
  majorize [g.point,u.point] with x A g u
  unfold j1
  vgrow [u,g]

omit r b

/-! ### Trading one spatial derivative -/

lemma pd_last {K : ℝ} {x : V 4} {y : V 3} {f : V 4 → E}
    (h : DifferentiableAt ℝ f (last K x y)) (i : Fin 3) :
    pd i (fun y => f (last K x y)) y = K⁻¹ • pd i.succ f (last K x y) := by
  have d : HasFDerivAt (last K x) (jumpMap K) y :=
    (jumpMap K).hasFDerivAt.const_add x
  have e : jumpMap K (Pi.single i 1) = K⁻¹ • Pi.single i.succ 1 := by
    change K⁻¹ • tx 0 _ = _
    congr 1
    ext j
    cases j using Fin.cases <;> simp [Pi.single_apply]
  change fderiv ℝ (f ∘ last K x) y _ = _
  rw [(h.hasFDerivAt.comp y d).fderiv,ContinuousLinearMap.comp_apply,e,map_smul]
  rfl

namespace Wrap

variable {K : ℝ} {d : Engine ι} {k : Kernel} {x : V 4} {n : ℕ∞ω} {F : V 4 → V 3 → E}

omit [Fintype ι] in
lemma slice_cd (w : Wrap z d k n F) (hx : x ∈ d.here z) (y : V 3) :
    ContDiffAt ℝ n (F x) y :=
  (w.cd x hx y).comp y (contDiffAt_const.prodMk contDiffAt_id)

lemma outside (w : Wrap z d k n F) (h : Kit K z d k) (hx : x ∈ d.here z)
    (y : V 3) (q : y ∉ D) : F x y = 0 :=
  w.off fun g => q (h.sub x hx y g)

lemma int (w : Wrap z d k n F) (h : Kit K z d k) (hx : x ∈ d.here z) :
    Integrable (F x) :=
  (w.jointly.integrable x hx).integrable_of_forall_notMem_eq_zero (w.outside h hx)

lemma div_zero (w : Wrap z d k 1 F) (h : Kit K z d k) (hx : x ∈ d.here z)
    (i : Fin 3) :
    (∫ y in D, dy i F x y) = 0 := by
  have u := w.y_der (m := 0) i (by decide)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (u.outside h hx)]
  simpa using! integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (g := F x)
    (μ := volume) (v := Pi.single i 1) (f := fun _ => (1:ℝ)) (by simp)
    (by simp only [one_smul]; exact u.int h hx)
    (by simp only [one_smul]; exact w.int h hx)
    (fun _ _ => differentiableAt_const _)
    (fun y _ => (w.slice_cd hx y).differentiableAt one_ne_zero)

lemma by_parts {a : Kernel} (w : Wrap z d k 1 a) (h : Kit K z d k)
    {f : V 4 → E} (c : ∀ p ∈ d.here z, ContDiffAt ℝ 1 f p)
    (hx : x ∈ d.here z) (y : V 3) (i : Fin 3) :
    sample K a (pd i.succ f) x y = K •
      (dy i (sample K a f) x y - sample K (dy i a) f x y) := by
  by_cases q : Hot k x y
  · have g := (c _ (h.endpt hx q)).differentiableAt one_ne_zero
    have b : DifferentiableAt ℝ (fun y => f (last K x y)) y :=
      g.comp y ((jumpMap K).differentiableAt.const_add x)
    unfold sample dy
    rw [pd_fun_smul ((w.slice_cd hx y).differentiableAt one_ne_zero) b, add_sub_cancel_left,
      pd_last g, smul_comm K, smul_smul K, mul_inv_cancel₀ h.pos.ne', one_smul]
  · rw [((h.take w c).y_der (m := 0) i (by decide)).off q]
    simp [sample,w.off q,(w.y_der (m := 0) i (by decide)).off q]

end Wrap

omit [Fintype ι] in
lemma Fee.scale {F : Hy (V 4 → V 3 → E)} {l : Hy ℝ}
    (f : Fee z d F l) (c : Hy ℝ) : Fee z d (fun x y => c • F x y) (c * l) := by
  refine ⟨(filter_all _ => fun x hx => ((¡f.int) x hx).smul c),?_⟩
  simp only [integral_smul]
  refine Pay.of_point ?_
  majorize [f.paid.point] with x A h
  vgrow [h]

include r b

lemma fee_div {F : Hy (V 4 → V 3 → E)} (w : Ev (Wrap z d k 1 F))
    (i : Fin 3) (l : Hy ℝ) : Fee z d (dy i F) l :=
  ⟨(filter_all _ => ((¡w).y_der (m := 0) i (by decide)).jointly.integrable),
   Paid.zero.change (filter_all _ => fun x hx => (¡w).div_zero ¡(kit r b) hx i)⟩

lemma fee_trade {a : Hy Kernel} {l : Hy ℝ} (w : Ev (Wrap z d k 1 a))
    (t : ∀ (x : Hy (V 4)) (y : Hy (V 3)), Ev (x ∈ d.here z) → Ev (Hot k x y) →
      ∀ i, ‖dy i a x y‖ ≲ l)
    (i : Fin 3) (j : Fin 4) :
    Fee z d (sample s.K a (fun p => hess d.u p i.succ j)) (s.K * l) := by
  let f : Hy (Field ι) := pd j d.u
  have c : Ev (∀ p ∈ d.here z, ContDiffAt ℝ 1 f p) :=
    r.cd.mono fun h p hx => (h p hx).pd j (by decide)
  have q := kit r b
  have g : Fee z d (dy i (sample s.K a f)) l :=
    fee_div r b (filter_all _ => (¡q).take ¡w ¡c) i l
  have h : Fee z d (sample s.K (dy i a) f) l := by
    refine fee r b (filter_all _ => (¡q).take ((¡w).y_der (m := 0) i (by decide))
      (fun p hx => ((¡c) p hx).of_le (by decide))) ?_
    intro x y m s
    unfold sample f
    vgrow [t x y s.x_mem s.hot i,jet_size (s.jet.pd (k := 0) j)]
  exact ((g.sub h).scale s.K).change (filter_all _ => fun x hx y =>
    (¡w).by_parts ¡q ¡c hx y i)

lemma fee_spatial {a : Hy Kernel} {l : Hy ℝ} (w : Ev (Wrap z d k 1 a))
    (t : ∀ (x : Hy (V 4)) (y : Hy (V 3)), Ev (x ∈ d.here z) → Ev (Hot k x y) →
      ∀ i, ‖dy i a x y‖ ≲ l)
    {i j : Fin 4} (n : ¬ (i = 0 ∧ j = 0)) :
    Fee z d (sample s.K a (fun p => hess d.u p i j)) (s.K * l) := by
  cases i using Fin.cases with
  | succ i => exact fee_trade r b w t i j
  | zero =>
    cases j using Fin.cases with
    | zero => contradiction
    | succ j =>
      apply (fee_trade r b w t j 0).change
      filter_upwards [w,kit r b] with _ w h
      intro x hx y
      simp only [sample,hess]
      by_cases q : Hot k x y
      · rw [pd_comm ((h.smooth _ (h.endpt hx q)).of_le (by decide))]
      · rw [w.off q,zero_smul,zero_smul]

lemma fee_main {i j : Fin 4} (n : ¬ (i = 0 ∧ j = 0)) :
    Fee z d (main s.K d k i j) s.K := by
  have w : Ev (Wrap z d k 1 k) :=
    (kit r b).mono fun h => h.wrap.lower (by decide)
  refine (fee_spatial r b (l := 1) w ?_ n).mono (by simp only [mul_one]; exact .rfl)
  intro x y hx q u
  have hy : Ev (y ∈ D) := filter_all _ => (¡b.ok).sub _ ¡hx _ ¡q
  unfold dy
  exact jet_size ((b.yjet x y hx hy).pd (k := 0) u)

def difference (K : ℝ) (k : Kernel) (a : V 4 → ℝ) (x : V 4) (y : V 3) :=
  k x y * (a x - a (last K x y))

omit r b in
lemma dy_diff {K : ℝ} {k : Kernel} {a : V 4 → ℝ} {x : V 4} {y : V 3}
    (c : ContDiffAt ℝ 1 (k x) y) (h : ContDiffAt ℝ 1 a (last K x y)) (i : Fin 3) :
    dy i (difference K k a) x y =
      dy i k x y * (a x - a (last K x y)) + k x y * (0 - K⁻¹ * pd i.succ a (last K x y)) := by
  have g := h.differentiableAt one_ne_zero
  have h' : DifferentiableAt ℝ (fun y => a (last K x y)) y :=
    g.comp y ((jumpMap K).differentiableAt.const_add x)
  unfold dy difference
  rw [pd_fun_mul (c.differentiableAt one_ne_zero) (h'.const_sub (a x)),
    pd_fun_sub (differentiableAt_const _) h',pd_const,pd_last g,smul_eq_mul]

lemma fee_diff {a : Hy (V 4 → ℝ)} (lip : ∀ x : Hy (V 4), Ev (x ∈ d.here z) →
      JetAt .base 1 1 a x)
    {i j : Fin 4} (n : ¬ (i = 0 ∧ j = 0)) :
    Fee z d (sample s.K (difference s.K k a) (fun p => hess d.u p i j)) 1 := by
  have c : Ev (∀ x ∈ d.here z, ContDiffAt ℝ 1 a x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (lip x hx).cd
  have w : Ev (Wrap z d k 1 (difference s.K k a)) := by
    filter_upwards [kit r b,c] with _ h c
    apply (h.wrap.lower (by decide)).spin (F := fun x y => a x - a (last s.K x y))
    intro x hx y q
    have c1 : ContDiffAt ℝ 1 (fun w => a w.1) (x,y) := (c x hx).comp _ contDiffAt_fst
    have c2 := (c _ (h.endpt hx q)).comp (f := Joint (last s.K)) (x,y)
      (cd_last s.K).contDiffAt
    exact c1.sub c2
  refine (fee_spatial r b (l := s.K⁻¹) w ?_ n).mono (by ugrow [])
  intro x y hx q v
  have m : Ev (last s.K x y ∈ d.here z) := filter_all _ => (¡(kit r b)).endpt ¡hx ¡q
  have hy : Ev (y ∈ D) := filter_all _ => (¡b.ok).sub _ ¡hx _ ¡q
  have jy := b.yjet x y hx hy
  have jl := lip _ m
  have l : ‖a x - a (last s.K x y)‖ ≲ s.K⁻¹ :=
    (lip_here hx m lip).trans (by simpa [last] using jump_bound s hy)
  refine transfer_norm ?_ (filter_all _ => dy_diff ¡jy.cd ¡jl.cd v)
  unfold dy
  ugrow [l,jet_size jy,jet_size (jy.pd (k := 0) v),jet_size (jl.pd (k := 0) v.succ)]

omit b in
lemma a_lip (i j : Fin 4) (x : Hy (V 4)) (hx : Ev (x ∈ d.here z)) :
    JetAt .base 1 1 (fun p => d.A p i j) x :=
  jet_post (g := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap)
    (r.site x hx).lip (ContinuousLinearMap.contDiff _)

omit b in
lemma a_bound (i j : Fin 4) (x : Hy (V 4)) (hx : Ev (x ∈ d.here z)) :
    d.A x i j ≲ 1 := by ugrow [jet_size (a_lip r i j x hx)]

/-- In the wave operator estimate: dragging the coefficient through
mollification. The 00 entry is constant on the support of the kernel
(both here and at the sampled point); in the other cases use Lipschitz
and move a spatial derivative. -/
lemma fee_drag (i j : Fin 4) :
    Fee z d (fun x y => (d.A x i j - d.A (last s.K x y) i j) • main s.K d k i j x y) 1 := by
  by_cases n : i = 0 ∧ j = 0
  · rcases n with ⟨rfl,rfl⟩
    apply Fee.zero.change
    filter_upwards [kit r b] with _ h
    intro x hx y
    by_cases q : Hot k x y
    · rw [h.normal x hx,h.normal _ (h.endpt hx q),sub_self,zero_smul]
    · rw [(h.mainTerm 0 0).off q,smul_zero]
  apply (fee_diff r b (a_lip r i j) n).change
  exact .of_forall fun x _ y => by
    simp only [main,sample,difference]
    rw [smul_smul,mul_comm]

lemma fee_transport (i j : Fin 4) :
    Fee z d (fun x y =>
      d.A x i j • second s.K d k i j x y - k x y •
        d.A (last s.K x y) i j • hess d.u (last s.K x y) i j) 1 := by
  apply (((fee_gap r b i j).factor (a := fun x => d.A x i j)
    (a_bound r i j)).add (fee_drag r b i j)).change
  exact .of_forall fun x _ y => by
    rw [smul_sub,sub_smul,← add_sub_assoc,sub_add_cancel,smul_comm (k x y)]
    rfl

lemma fee_box :
    Fee z d (fun x y => ∑ i, ∑ j, d.A x i j • second s.K d k i j x y) 1 := by
  have g : Fee z d (fun x y => ∑ i, ∑ j,
      (d.A x i j • second s.K d k i j x y - k x y •
        d.A (last s.K x y) i j • hess d.u (last s.K x y) i j)) 1 :=
    Fee.sum (fun i => Fee.sum (fee_transport r b i))
  apply (g.add (fee_wave r b)).change
  exact .of_forall fun x _ y => by
    simp only [Finset.sum_sub_distrib,sample,op,boxJet,Finset.smul_sum,sub_add_cancel]

lemma paid_box : Paid z d (d.op (soft s.K d k)) 1 :=
  (fee_box r b).paid.change ((kit r b).mono fun h _ hx => h.soft_wave hx)

lemma fee_dd_spatial {i j : Fin 4} (n : ¬ (i = 0 ∧ j = 0)) :
    Fee z d (second s.K d k i j) s.K := by
  apply (((fee_gap r b i j).mono (by ugrow [large s])).add (fee_main r b n)).change
  exact .of_forall fun _ _ _ => (sub_add_cancel ..).symm

lemma fee_dd (i j : Fin 4) : Fee z d (second s.K d k i j) s.K := by
  by_cases n : i = 0 ∧ j = 0
  case neg => exact fee_dd_spatial r b n
  rcases n with ⟨rfl,rfl⟩
  let F : Hy (V 4 → V 3 → Fin 4 → Fin 4 → ι → ℝ) :=
    fun x y i j => d.A x i j • second s.K d k i j x y
  have f (i j) (n : ¬ (i = 0 ∧ j = 0)) : Fee z d (fun x y => F x y i j) s.K :=
    (fee_dd_spatial r b n).factor (a_bound r i j)
  have u : Fee z d (fun x y => ∑ j : Fin 3, F x y 0 j.succ) s.K :=
    Fee.sum fun j => f _ _ (by simp)
  have v : Fee z d (fun x y => ∑ i : Fin 3, ∑ j, F x y i.succ j) s.K :=
    Fee.sum fun i => Fee.sum fun j => f _ _ (by simp)
  apply ((u.add v).sub ((fee_box r b).mono (by ugrow [large s]))).change
  filter_upwards [kit r b] with _ h
  intro x hx y
  unfold F
  -- Split the full sum on the RHS only.
  conv_rhs => arg 2; rw [Fin.sum_univ_succ,Fin.sum_univ_succ,h.normal _ hx,neg_smul,one_smul]
  abel

lemma paid_hessian : Paid z d (hess (soft s.K d k)) s.K :=
  Paid.pi fun i => Paid.pi fun j =>
    (fee_dd r b i j).paid.change ((kit r b).mono fun h _ hx => h.soft_dd hx i j)

omit r b

/-! ### Approximation -/

def rate (K : ℝ) (d : Engine ι) (k : Kernel)
    (y : V 3) (x : V 4) (t : ℝ) :=
  k x y • fderiv ℝ d.u (ride K x y t) (jump K y)

namespace Kit

variable {K : ℝ} {d : Engine ι} {k : Kernel} (h : Kit K z d k)
include h

lemma rate_cont (y : V 3) {x : V 4} (hx : x ∈ d.here z) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ContinuousAt (Function.uncurry (rate K d k y)) (x,t) := by
  by_cases q : Hot k x y
  · have a : ContinuousAt (fun p : V 4 × ℝ => k p.1 y) (x,t) :=
      (h.x_cd hx y).continuousAt.comp (g := fun w => k w y) continuousAt_fst
    have c := (h.smooth _ (h.stays _ hx _ q ht)).continuousAt_fderiv (by decide)
    have b : ContinuousAt (fun p : V 4 × ℝ => ride K p.1 y p.2) (x,t) :=
      continuousAt_fst.add (continuousAt_snd.smul continuousAt_const)
    exact a.smul ((c.comp (f := fun p : V 4 × ℝ => ride K p.1 y p.2) b).clm_apply
      continuousAt_const)
  · have u : (fun p : V 4 × ℝ => k p.1 y) =ᶠ[𝓝 (x,t)] 0 :=
      by
        have z : ContinuousAt (fun p : V 4 × ℝ => (p.1,y)) (x,t) :=
          continuousAt_fst.prodMk continuousAt_const
        exact (h.wrap.germ q).comp_tendsto z
    refine (continuousAt_const (y := (0 : ι → ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [u] with p e
    change k p.1 y • _ = _
    rw [e,Pi.zero_apply,zero_smul]

lemma rate_integral (y : V 3) {x : V 4} (hx : x ∈ d.here z) :
    pulse K d k x y - k x y • d.u x = ∫ t in Icc 0 1, rate K d k y x t := by
  by_cases q : Hot k x y
  · have g (t) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t => k x y • d.u (ride K x y t)) (rate K d k y x t) t :=
      have v := h.stays _ hx _ q (show t ∈ Icc 0 1 by simpa using ht)
      (((h.smooth _ v).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
        (ride_derivative ..)).const_smul (k x y)
    have c : ContinuousOn (rate K d k y x) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact fun t ht => ((h.rate_cont y hx ht).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt g c.intervalIntegrable]
    simp [pulse,sample,last,ride]
  · simp [rate,pulse,sample,h.wrap.off q]

lemma static_pulse : Wrap z d k 3 (fun x y => k x y • d.u x) :=
  h.wrap.spin (fun x hx y _ =>
    ((h.smooth x hx).of_le (by decide)).comp (x,y) contDiffAt_fst)

lemma soft_err {x : V 4} (hx : x ∈ d.here z) :
    soft K d k x - d.u x = ∫ y in D, pulse K d k x y - k x y • d.u x := by
  rw [integral_sub (h.pul.jointly.integrable x hx) (h.static_pulse.jointly.integrable x hx),
    integral_smul_const,h.normed _ hx,one_smul]
  rfl

end Kit

include r b

lemma paid_rate {y : Hy (V 3)} (hy : Ev (y ∈ D)) {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) :
    Paid z d (fun x => rate s.K d k y x t) s.K⁻¹ := by
  have a : ‖t • jump s.K y‖ ≺ 1 := by vgrow [smallU ht,jump_bound s hy,large s]
  apply Pay.of_point
  majorize [often z d, at_shift r a (by simp [jump,ev_const])] with x A hx p
  unfold rate ride
  by_cases q : Ev (Hot k x y)
  · have m := p (filter_all _ => (¡b.ok).stays _ ¡hx _ ¡q ¡ht)
    vgrow [jet_size (b.xjet x y hx hy),jet_size (m.1.fderiv (k := 0)),jump_bound s hy]
  · have e : Ev (k x y = 0) := (ev_not.mpr q).mono hot_val
    vgrow [e]

lemma paid_error : Paid z d (soft s.K d k - d.u) s.K⁻¹ := by
  have h := kit r b
  have u : Fee z d (fun x y => pulse s.K d k x y - k x y • d.u x) s.K⁻¹ := by
    refine .slice (h.mono fun h => (h.pul.sub h.static_pulse).jointly) ?_
    intro y hy
    have p : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) :=
      isProbabilityMeasure_iff.mpr (by simp)
    have c : Ev (∀ x ∈ d.here z, ∀ t ∈ Icc 0 1,
        ContinuousAt (Function.uncurry (rate s.K d k y)) (x,t)) :=
      h.mono fun h _ hx _ => h.rate_cont y hx
    exact (Paid.average measurableSet_Icc p c (fun _ ht => paid_rate r b hy ht)).change
      (h.mono fun h _ hx => h.rate_integral y hx)
  exact u.paid.change (h.mono fun h _ hx => h.soft_err hx)

end Spray

open Spray

public theorem Ready.soften (r : Ready s z δ d) : ∃ U : Hy (Field ι), Soft s z d U := by
  obtain ⟨k,b⟩ := sprays r
  have h := kit r b
  exact ⟨soft s.K d k,
    h.mono (fun h _ hx => h.soft_cd hx),
    (filter_all _ => (¡h).soft_per ¡(per_u r)),
    h.mono Kit.soft_cold,
    paid_error r b,
    paid_jet r b,
    paid_hessian r b,
    paid_box r b⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine
