module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace.Pace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calculus for testing secants

For PRS I.D.5–7. We need both estimates and linearity of response
along trial secants. Use three secants at once under a linear relation.
A `Fan` ties together the scale of each secant and the coefficients.
Secants may be based at different trials, but all tend to a common
stationary trial (on a window). We'll use this for compactness,
Lipschitz estimates, identifying a Fourier symbol as linear, and
testing the same symbol on secants pulled back from other windows.

Also: setup for these tests in a space of trials (see `Scene`,
`Panel`, `Lens`, `Lens.Plays`); ultrapower calculus; notation `x ⇢ a` for `Near (𝓝 a) x`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open Ultra.Extensions
open scoped FilterAll

open Set Filter Topology
open MeasureTheory (volume)
open scoped MeasureTheory
open scoped ContDiff FastInstances

section
namespace PRS.Seam

open Ultra

scoped notation:50 x:51 " ⇢ " a:51 => Near (𝓝 a) x

end PRS.Seam
end

section
namespace Ultra

open scoped PRS.Seam

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y : Hy E} {a : E} {u v w : Hy ℝ} {c : ℝ}

/-! ## More limit calculus -/

lemma near0V : x ⇢ 0 ↔ ‖x‖ ≺ 1 := by rw [near_nhds_iff]; simp

alias ⟨Near.tinyV, StrictBound.zeroV⟩ := near0V
alias ⟨Near.tinyS, StrictBound.zeroS⟩ := near_zero_iff

lemma Near.bV (h : x ⇢ a) : ‖x‖ ≲ 1 := by
  obtain ⟨_, _, h⟩ := h.bounded
  exact bound_one_iff.mpr ⟨_, filter_all _ => (abs_norm _).trans_le (le_of_lt ¡h)⟩

lemma Near.bS (h : u ⇢ c) : u ≲ 1 := (abs_same _).2.trans h.bV

lemma Bound.nearV [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ a, x ⇢ a := by
  obtain ⟨_, h⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (filter_all _ => (abs_norm _).symm.trans_le ¡h)

lemma Bound.nearS (h : u ≲ 1) : ∃ c, u ⇢ c := h.abs.nearV

lemma Near.diffV (h : x ⇢ a) (g : y ⇢ a) : x - y ⇢ 0 := by
  simpa only [sub_self] using h.sub g

lemma Near.of_diffV (h : x ⇢ a) (g : y - x ⇢ 0) : y ⇢ a := by simpa using g.add h

lemma Near.ibS (h : u ⇢ c) (hc : c ≠ 0) : 1 ≲ u := by
  by_contra huv
  exact hc (h.unique (near_zero_iff.mpr huv))

lemma Near.expS (h : u ⇢ c) : Real.exp u ⇢ Real.exp c := h.tendsto.rexp

-- As in Sphere.Adia.Frozen

lemma Near.rectS (h : u ⇢ c) {d : ℝ} (g : v ⇢ d) (e : Ev (w ∈ Icc u v)) :
    ∃ x ∈ Icc c d, w ⇢ x := by
  obtain ⟨x, _, hw⟩ := isCompact_Icc.exists_near (x := w) (filter_all _ =>
    ⟨(¡((Near.const _).ev_lt h (sub_one_lt _))).le.trans (¡e).1,
      (¡e).2.trans (¡(g.ev_lt (.const _) (lt_add_one _))).le⟩)
  exact ⟨x, ⟨h.le hw (filter_all _ => (¡e).1), hw.le g (filter_all _ => (¡e).2)⟩, hw⟩

lemma Near.uIccS (h : u ⇢ c) {d : ℝ} (g : v ⇢ d) (e : Ev (w ∈ uIcc u v)) :
    ∃ x ∈ uIcc c d, w ⇢ x := (h.min g).rectS (h.max g) e

/-! ### More estimate calculus -/

lemma Bound.transV (h : u ≲ v) (e : Ev (‖x‖ ≤ u)) : ‖x‖ ≲ v :=
  .trans (.of_le (filter_all _ => norm_nonneg _) e) h

lemma Bound.transS (h : u ≲ v) (e : Ev (|w| ≤ u)) : w ≲ v :=
  .trans (.of_abs_le (filter_all _ => (¡e).trans (le_abs_self _))) h

lemma Bound.addV (h : ‖x‖ ≲ u) (g : ‖y‖ ≲ u) : ‖x+y‖ ≲ u :=
  (h.add g).transV (filter_all _ => norm_add_le ..)

lemma Bound.subV (h : ‖x‖ ≲ u) (g : ‖y‖ ≲ u) : ‖x-y‖ ≲ u :=
  (h.add g).transV (filter_all _ => norm_sub_le ..)

lemma Bound.mulLS (h : u ≲ 1) (g : v ≲ w) : u*v ≲ w := by
  simpa only [one_mul] using h.mul g

lemma Bound.mulRS (h : u ≲ v) (g : w ≲ 1) : u*w ≲ v := by
  simpa only [mul_one] using h.mul g

lemma Bound.pairV {y : Hy F} (h : ‖x‖ ≲ u) (g : ‖y‖ ≲ u) : ‖(x,y)‖ ≲ u :=
  (h.add g).transV (filter_all _ => max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _)))

lemma Bound.fstV {x : Hy (E × F)} (h : ‖x‖ ≲ u) : ‖x.1‖ ≲ u :=
  h.transV (filter_all _ => le_max_left ..)

lemma Bound.sndV {x : Hy (E × F)} (h : ‖x‖ ≲ u) : ‖x.2‖ ≲ u :=
  h.transV (filter_all _ => le_max_right ..)

lemma Bound.rV (h : u ≲ v) : ‖u‖ ≲ v := h.abs

lemma Bound.rS (h : ‖u‖ ≲ v) : u ≲ v := (abs_same _).2.trans h

lemma StrictBound.mulRS (h : u ≺ v) (g : w ≲ 1) : u*w ≺ v := by
  simpa using h.mul_bound g (ev_const.mpr one_ne_zero)

lemma Near.squeezeV (h : u ⇢ 0) (e : Ev (‖x‖ ≤ u)) : x ⇢ 0 :=
  ((Bound.rfl.transV e).trans_strict h.tinyS).zeroV

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma Bound.smulV (h : u ≲ v) (g : ‖x‖ ≲ w) : ‖u • x‖ ≲ v*w :=
  (h.abs.mul g).transV (filter_all _ => (norm_smul ..).le)

lemma Near.smulV (h : u ⇢ 0) (g : ‖x‖ ≲ 1) : u • x ⇢ 0 := by
  apply ((h.tinyV.mulRS g).zeroS).squeezeV
  exact filter_all _ => (norm_smul ..).le

lemma Bound.applyV {f : Hy (E →L[ℝ] F)} (h : ‖f‖ ≲ u) (g : ‖x‖ ≲ v) :
    ‖f x‖ ≲ u*v :=
  (h.mul g).transV (filter_all _ => f.le_opNorm x)

lemma Near.applyV {f : Hy (E →L[ℝ] F)} (h : f ⇢ 0) (g : ‖x‖ ≲ 1) : f x ⇢ 0 :=
  ((h.tinyV.mulRS g).zeroS).squeezeV (filter_all _ => f.le_opNorm x)

/-! ### Normalization -/

lemma Bound.zoomV (h : ‖x‖ ≲ u) : ‖u⁻¹ • x‖ ≲ 1 := by
  apply (Bound.rfl.smulV h).trans
  exact .of_abs_le (filter_all _ => by by_cases hu : u = 0 <;> simp [hu])

lemma Bound.unzoomV (h : ‖u⁻¹ • x‖ ≲ 1) (e : Ev (u ≠ 0)) : ‖x‖ ≲ u := by
  refine ((Bound.refl u).smulV h).congr ?_ (filter_all _ => mul_one _)
  exact filter_all _ => by rw [smul_inv_smul₀ ¡e]

lemma Little.zoomV (h : ‖x‖ ≺₀ u) : u⁻¹ • x ⇢ 0 := by
  apply near0V.mpr
  simp only [norm_smul]
  refine little_one_iff.mp ((Bound.rfl.rV.mul_little h).trans_bound ?_)
  exact .of_abs_le (filter_all _ => by by_cases hu : u = 0 <;> simp [hu])

end Ultra
end

namespace PRS.Seam
open Ultra

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-! ### Function norm convergence -/

section

variable {A : Type} [TopologicalSpace A] [CompactSpace A]
  {f : Hy C(A, E)} {g : C(A, E)} {x : Hy A} {a : A} {d : Hy ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.evalC (h : ‖f‖ ≲ d) (x : Hy A) : ‖f x‖ ≲ d :=
  h.transV (filter_all _ => f.norm_coe_le_norm x)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.evalC (h : f ⇢ g) (e : x ⇢ a) : f x ⇢ g a := by
  refine (e.map_nhds g.continuous.continuousAt).of_diffV ?_
  exact (h.diffV (.const _)).tinyV.zeroS.squeezeV (filter_all _ =>
    (f-g).norm_coe_le_norm x)

variable [Nonempty A]

lemma attainC (f : Hy C(A, E)) : ∃ x : Hy A, Ev (‖f‖ ≤ ‖f x‖) := by
  apply (ev_exists (P := fun x => ‖f‖ ≤ ‖f x‖)).mp
  filter_upwards with i
  obtain ⟨x, -, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    f.continuous.norm.continuousOn
  exact ⟨x, f.norm_le_of_nonempty.mpr (fun _ => h trivial)⟩

lemma boundC (h : ∀ x : Hy A, ‖f x‖ ≲ d) : ‖f‖ ≲ d := by
  obtain ⟨x, hx⟩ := attainC f
  exact (h x).transV hx

lemma zeroC (h : ∀ x : Hy A, f x ⇢ 0) : f ⇢ 0 := by
  obtain ⟨x, hx⟩ := attainC f
  exact (h x).tinyV.zeroS.squeezeV hx

lemma nearC (h : ∀ a (x : Hy A), x ⇢ a → f x ⇢ g a) : f ⇢ g := by
  refine (Near.const g).of_diffV (zeroC ?_)
  intro x
  obtain ⟨a, ha⟩ := exists_near_of_compactSpace x
  exact (h a x ha).diffV (ha.map_nhds g.continuous.continuousAt)

end

lemma continuous_shadow {A : Type} [TopologicalSpace A] [FirstCountableTopology A]
    {f : Hy (A → E)} {g : A → E} (h : ∀ a (x : Hy A), x ⇢ a → f x ⇢ g a) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S, hS, h1⟩ := exists_set_of_near (fun x => dist (f x) (g a) ≤ ε/2)
    (fun x (hx : x ⇢ a) => (h a x hx).mem (Metric.closedBall_mem_nhds _ (half_pos hε)))
  filter_upwards [hS] with x hx
  have hx' := h x _ (.const x)
  exact lt_of_le_of_lt ((hx'.dist (.const _)).le (.const _)
    (filter_all _ => (¡h1) x hx)) (half_lt_self hε)

lemma shadowC {A : Type} [TopologicalSpace A] [CompactSpace A]
    [FirstCountableTopology A] [Nonempty A] {f : Hy C(A, E)}
    (h : ∀ a, ∃ b, ∀ x : Hy A, x ⇢ a → f x ⇢ b) : ∃ g, f ⇢ g := by
  choose g hg using h
  exact ⟨⟨g, continuous_shadow hg⟩, nearC hg⟩

/-! ### Integration -/

open intervalIntegral

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

section

variable {a b d : Hy ℝ} {f : Hy (ℝ → E)}

lemma boundInt
    (h : ∀ x : Hy ℝ, Ev (x ∈ uIcc a b) → ‖f x‖ ≲ d) :
    ‖∫ t in a..b, f t‖ ≲ d * (b-a) := by
  obtain ⟨C, -, hC⟩ := uniformizeBound (fun x => x ∈ uIcc a b)
    (fun x => ‖f x‖) (fun _ => d) h
  apply Bound.of_at C
  filter_upwards [hC] with i hi
  rw [abs_mul, ← mul_assoc, abs_norm]
  exact norm_integral_le_of_norm_le_const
    (fun x hx => le_trans (le_abs_self _) (hi x (uIoc_subset_uIcc hx)))

lemma zeroInt (hlen : b-a ≲ 1)
    (h : ∀ x : Hy ℝ, Ev (x ∈ uIcc a b) → f x ⇢ 0) :
    (∫ t in a..b, f t) ⇢ 0 := by
  obtain ⟨C,hC,he⟩ := hlen
  apply near0V.mpr
  rw [← little_one_iff]
  intro D hD
  have h1 : Ev (∀ x ∈ uIcc a b, ‖f x‖ ≤ D/C) := by
    refine ev_forall.mpr (fun x => ev_imp.mpr (fun hx => ?_))
    simpa only [abs_norm, abs_one, mul_one] using
      (h x hx).tinyV.little (div_pos hD hC)
  filter_upwards [he, h1] with i hi hi'
  rw [abs_one, mul_one] at hi ⊢
  rw [abs_norm]
  exact (norm_integral_le_of_norm_le_const
    (fun x hx => hi' x (uIoc_subset_uIcc hx))).trans
      ((mul_le_mul_of_nonneg_left hi (div_pos hD hC).le).trans
        (div_mul_cancel₀ D hC.ne').le)

lemma nearInt (a b : ℝ) {g : ℝ → E}
    (hf : Ev (IntervalIntegrable f volume a b))
    (hg : ContinuousOn g (uIcc a b))
    (h : ∀ t ∈ uIcc a b, ∀ x : Hy ℝ, Ev (x ∈ uIcc a b) → x ⇢ t → f x ⇢ g t) :
    (∫ t in a..b, f t) ⇢ (∫ t in a..b, g t) := by
  have h0 := zeroInt (a := a) (b := b) (f := fun t => f t - g t) (.const _) (by
    intro x hx
    obtain ⟨t, ht, e⟩ := isCompact_uIcc.exists_near hx
    exact (h t ht x hx e).diffV ((e.within hx).map (hg t ht)))
  exact (Near.const _).of_diffV (h0.congr (filter_all _ =>
    integral_sub ¡hf hg.intervalIntegrable))

end

/-! ### Secant calculus -/

export Pace (sec)

lemma strict_sec {x y : Hy E} {a : E} {d : Hy ℝ} {f : E → F} {f' : E →L[ℝ] F}
    (hx : x ⇢ a) (hy : y ⇢ a) (h : ‖x-y‖ ≲ d) (hf : HasStrictFDerivAt f f' a) :
    sec d (f x) (f y) - f' (sec d x y) ⇢ 0 := by
  have he : ‖f x - f y - f' (x-y)‖ ≺₀ ‖x-y‖ :=
    .of_littleO (hf.isLittleO.comp_tendsto (hx.prodMk hy).tendsto).norm_norm
  exact (he.trans_bound h).zoomV.congr (filter_all _ => by
    rw [smul_sub]; simp only [sec, map_smul])

lemma limit_sec {x y : Hy E} {a b : E} {d : Hy ℝ} {f : E → F} {f' : E →L[ℝ] F}
    (hd : Ev (d ≠ 0)) (hx : x ⇢ a) (hy : y ⇢ a) (h : sec d x y ⇢ b)
    (hf : HasStrictFDerivAt f f' a) :
    sec d (f x) (f y) ⇢ f' b :=
  (h.map_nhds f'.continuous.continuousAt).of_diffV
    (strict_sec hx hy (h.bV.unzoomV hd) hf)

lemma sec_integral {a b : ℝ} {f g : ℝ → E} (d : ℝ)
    (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    (∫ t in a..b, sec d (f t) (g t)) =
      sec d (∫ t in a..b, f t) (∫ t in a..b, g t) := by
  unfold sec
  rw [integral_smul, integral_sub hf hg]

/-! ## Fans -/

abbrev Tri := Fin 3

/-- A test along three pairs of trials (true minus false), at scales d.
Coefficients w need not be nonzero; for a bounds-only test set w=0. -/
structure Fan where
  d : Hy (Tri → ℝ)
  w : Tri → ℝ
  pos : ∀ i : Tri, Ev (0 < d i)
  tiny : ∀ i : Tri, d i ⇢ 0

namespace Fan

variable (p : Fan)

lemma nz (i : Tri) : Ev (p.d i ≠ 0) := filter_all _ => (¡(p.pos i)).ne'

def mix (x : Tri → E) : E :=
  p.w 0 • x 0 + p.w 1 • x 1 + p.w 2 • x 2

/-- Bounded quantities satisfying a linear relation to infinitesimal error. -/
structure Beam (x : Hy (Tri → E)) : Prop where
  b : ∀ i : Tri, ‖x i‖ ≲ 1
  bal : p.mix x ⇢ 0

/-- Common macroscopic state; secants pass the test. -/
structure Lit (a : E) (x : Hy (Tri → Bool → E)) : Prop where
  lim : ∀ (i : Tri) (b : Bool), x i b ⇢ a
  beam : p.Beam (fun i => sec (p.d i) (x i true) (x i false))

lemma mix_lim {x : Hy (Tri → E)} {a : Tri → E} (h : ∀ i : Tri, x i ⇢ a i) :
    p.mix x ⇢ p.mix a :=
  (((Near.const _).smul (h 0)).add ((Near.const _).smul (h 1))).add
    ((Near.const _).smul (h 2))

variable {p}

namespace Beam

variable {x y : Hy (Tri → E)} {z : Hy (Tri → F)}

lemma of_lim {a : Tri → E} (h : ∀ i : Tri, x i ⇢ a i)
    (e : p.mix a = 0) : p.Beam x :=
  ⟨fun i => (h i).bV, e ▸ p.mix_lim h⟩

lemma eq_of_lim (hx : p.Beam x) {a : Tri → E}
    (h : ∀ i : Tri, x i ⇢ a i) : p.mix a = 0 :=
  (p.mix_lim h).unique hx.bal

lemma of_tiny (h : ∀ i : Tri, x i ⇢ 0) : p.Beam x :=
  of_lim h (by simp [mix])

lemma of_zero (e : p.w = 0) (h : ∀ i : Tri, ‖x i‖ ≲ 1) : p.Beam x :=
  ⟨h, by simp only [mix, e, Pi.zero_apply, zero_smul, add_zero]; exact .const _⟩

lemma congr (hx : p.Beam x) (e : ∀ i : Tri, Ev (x i = y i)) : p.Beam y where
  b i := (hx.b i).congr (filter_all _ => congrArg _ ¡(e i)) (ev_const.mpr rfl)
  bal := hx.bal.congr (filter_all _ => by rw [mix, mix, ¡(e 0), ¡(e 1), ¡(e 2)])

lemma pair (hx : p.Beam x) (hz : p.Beam z) : p.Beam (fun i => (x i, z i)) where
  b i := (hx.b i).pairV (hz.b i)
  bal := hx.bal.prodMk hz.bal

lemma map (hx : p.Beam x) (f : E →L[ℝ] F) : p.Beam (fun i => f (x i)) where
  b i := by simpa using (Near.const f).bV.applyV (hx.b i)
  bal := by simpa [mix] using hx.bal.map_nhds f.continuous.continuousAt

lemma add (hx : p.Beam x) (hy : p.Beam y) : p.Beam (fun i => x i + y i) :=
  (hx.pair hy).map (ContinuousLinearMap.fst .. + ContinuousLinearMap.snd ..)

lemma sub (hx : p.Beam x) (hy : p.Beam y) : p.Beam (fun i => x i - y i) :=
  (hx.pair hy).map (ContinuousLinearMap.fst .. - ContinuousLinearMap.snd ..)

lemma change (hx : p.Beam x) (e : ∀ i : Tri, y i - x i ⇢ 0) : p.Beam y :=
  ((of_tiny e).add hx).congr (fun _ => filter_all _ => sub_add_cancel ..)

lemma apply (hx : p.Beam x) {f : Hy (Tri → E →L[ℝ] F)} {f₀ : E →L[ℝ] F}
    (hf : ∀ i : Tri, f i ⇢ f₀) : p.Beam (fun i => f i (x i)) := by
  refine (hx.map f₀).change ?_
  intro i
  exact ((hf i).diffV (.const _)).applyV (hx.b i)

lemma smul (hx : p.Beam x) {u : Hy (Tri → ℝ)} {u₀ : ℝ}
    (h : ∀ i : Tri, u i ⇢ u₀) : p.Beam (fun i => u i • x i) :=
  hx.apply (fun i => (h i).smul (.const (ContinuousLinearMap.id ℝ E)))

lemma mul {x u : Hy (Tri → ℝ)} {u₀ : ℝ} (hx : p.Beam x)
    (h : ∀ i : Tri, u i ⇢ u₀) : p.Beam (fun i => x i * u i) :=
  (hx.smul h).congr (fun _ => filter_all _ => mul_comm ..)

lemma integral {a b : Hy ℝ} {f : Hy (Tri → ℝ → E)}
    (hlen : b-a ≲ 1)
    (hf : ∀ i : Tri, Ev (IntervalIntegrable (f i) volume a b))
    (h : ∀ t : Hy ℝ, Ev (t ∈ uIcc a b) → p.Beam (fun i => f i t)) :
    p.Beam (fun i => ∫ t in a..b, f i t) where
  b i := (boundInt (fun t ht => (h t ht).b i)).trans (Bound.rfl.mulLS hlen)
  bal := by
    apply (zeroInt (f := fun t => p.mix fun i => f i t) hlen (fun t ht => (h t ht).bal)).congr
    filter_upwards [hf 0, hf 1, hf 2] with j h0 h1 h2
    unfold mix
    have H0 := h0.smul (p.w 0)
    have H1 := h1.smul (p.w 1)
    refine (integral_add (H0.add H1) (h2.smul (p.w 2))).trans ?_
    exact congrArg₂ (· + ·) ((integral_add H0 H1).trans
      (congrArg₂ (· + ·) (integral_smul ..) (integral_smul ..))) (integral_smul ..)

lemma piC {A : Type} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {f : Hy (Tri → C(A, E))}
    (h : ∀ t : Hy A, p.Beam (fun i => f i t)) : p.Beam f where
  b i := boundC (fun t => (h t).b i)
  bal := zeroC (fun t => (h t).bal)

lemma evalC {A : Type} [TopologicalSpace A] [CompactSpace A] {f : Hy (Tri → C(A, E))}
    (h : p.Beam f) (t : Hy A) : p.Beam (fun i => f i t) where
  b i := (h.b i).evalC t
  bal := h.bal.tinyV.zeroS.squeezeV (filter_all _ => (p.mix f).norm_coe_le_norm t)

end Beam

namespace Lit

variable {a : E} {b : F} {x y : Hy (Tri → Bool → E)} {z : Hy (Tri → Bool → F)}

lemma diff (hx : p.Lit a x) (i : Tri) : ‖x i true - x i false‖ ≲ p.d i :=
  (hx.beam.b i).unzoomV (p.nz i)

lemma mk' (h : ∀ i : Tri, x i false ⇢ a)
    (hb : p.Beam (fun i => sec (p.d i) (x i true) (x i false))) : p.Lit a x where
  lim i bit := by
    cases bit
    · exact h i
    · exact (h i).of_diffV (((hb.b i).unzoomV (p.nz i)).trans_strict
        (p.tiny i).tinyS).zeroV
  beam := hb

lemma flat {x : Hy (Tri → E)} (h : ∀ i : Tri, x i ⇢ a) :
    p.Lit a (fun i _ => x i) :=
  mk' h (Beam.of_tiny (fun _ => by simp only [sec, sub_self, smul_zero]; exact .const _))

lemma const (a : E) : p.Lit a (fun _ _ => a) :=
  flat fun _ => .const _

lemma pair (hx : p.Lit a x) (hz : p.Lit b z) : p.Lit (a,b) (fun i j => (x i j, z i j)) :=
  ⟨fun i j => (hx.lim i j).prodMk (hz.lim i j), hx.beam.pair hz.beam⟩

lemma congr (hx : p.Lit a x) (h : ∀ (i : Tri) (j : Bool), Ev (x i j = y i j)) :
    p.Lit a y where
  lim i j := (hx.lim i j).congr (h i j)
  beam := hx.beam.congr (fun i => filter_all _ => by rw [¡(h i true), ¡(h i false)])

lemma conv (hx : p.Lit a x) {a' : E} (e : a = a')
    (h : ∀ (i : Tri) (j : Bool), Ev (x i j = y i j)) : p.Lit a' y :=
  e ▸ hx.congr h

/-- Closure under C¹ maps. -/
lemma map (hx : p.Lit a x) {f : E → F} (hf : ContDiffAt ℝ 1 f a) :
    p.Lit (f a) (fun i j => f (x i j)) where
  lim i j := (hx.lim i j).map_nhds hf.continuousAt
  beam := (hx.beam.map _).change (fun i =>
    strict_sec (hx.lim i true) (hx.lim i false) (hx.diff i)
      (hf.hasStrictFDerivAt one_ne_zero))

lemma fst {a : E × F} {x : Hy (Tri → Bool → E × F)}
    (hx : p.Lit a x) : p.Lit a.1 (fun i j => (x i j).1) :=
  hx.map contDiffAt_fst

lemma snd {a : E × F} {x : Hy (Tri → Bool → E × F)}
    (hx : p.Lit a x) : p.Lit a.2 (fun i j => (x i j).2) :=
  hx.map contDiffAt_snd

lemma neg (hx : p.Lit a x) : p.Lit (-a) (fun i j => -x i j) :=
  hx.map contDiffAt_id.neg

lemma add (hx : p.Lit a x) {b : E} (hy : p.Lit b y) :
    p.Lit (a + b) (fun i j => x i j + y i j) :=
  (hx.pair hy).map (contDiffAt_fst.add contDiffAt_snd)

lemma sub (hx : p.Lit a x) {b : E} (hy : p.Lit b y) :
    p.Lit (a - b) (fun i j => x i j - y i j) :=
  (hx.pair hy).map (contDiffAt_fst.sub contDiffAt_snd)

variable {u v : Hy (Tri → Bool → ℝ)} {c d : ℝ}

lemma smul (hu : p.Lit c u) (hx : p.Lit a x) :
    p.Lit (c • a) (fun i j => u i j • x i j) :=
  (hu.pair hx).map (contDiffAt_fst.smul contDiffAt_snd)

lemma mul (hu : p.Lit c u) (hv : p.Lit d v) :
    p.Lit (c*d) (fun i j => u i j * v i j) :=
  hu.smul hv

lemma div (hu : p.Lit c u) (hv : p.Lit d v) (hd : d ≠ 0) :
    p.Lit (c/d) (fun i j => u i j / v i j) :=
  (hu.pair hv).map (contDiffAt_fst.div contDiffAt_snd hd)

lemma pow (hu : p.Lit c u) (n : ℕ) : p.Lit (c^n) (fun i j => u i j ^ n) :=
  hu.map (contDiffAt_id.pow n)

lemma integral {a b : ℝ} {f : Hy (Tri → Bool → ℝ → E)} {g : ℝ → E}
    (hf : ∀ (i : Tri) (j : Bool), Ev (IntervalIntegrable (f i j) volume a b))
    (hg : ContinuousOn g (uIcc a b))
    (h : ∀ t ∈ uIcc a b, ∀ x : Hy ℝ, Ev (x ∈ uIcc a b) → x ⇢ t →
      p.Lit (g t) (fun i j => f i j x)) :
    p.Lit (∫ t in a..b, g t) (fun i j => ∫ t in a..b, f i j t) where
  lim i j := nearInt a b (hf i j) hg (fun t ht x hx e => (h t ht x hx e).lim i j)
  beam := by
    have hs (i : Tri) : Ev (IntervalIntegrable
        (fun t => sec (p.d i) (f i true t) (f i false t)) volume a b) :=
      filter_all _ => ((¡(hf i true)).sub ¡(hf i false)).smul (p.d i)⁻¹
    refine (Beam.integral (.const _) hs ?_).congr
      (fun i => filter_all _ => sec_integral _ ¡(hf i true) ¡(hf i false))
    intro x hx
    obtain ⟨t, ht, e⟩ := isCompact_uIcc.exists_near hx
    exact (h t ht x hx e).beam

lemma piC {A : Type} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {f : Hy (Tri → Bool → C(A, E))} {g : C(A, E)}
    (h : ∀ t (x : Hy A), x ⇢ t → p.Lit (g t) (fun i j => f i j x)) : p.Lit g f where
  lim i j := nearC (fun t x e => (h t x e).lim i j)
  beam := by
    apply Beam.piC
    intro x
    obtain ⟨t, e⟩ := exists_near_of_compactSpace x
    exact (h t x e).beam

lemma evalC {A : Type} [TopologicalSpace A] [CompactSpace A]
    {f : Hy (Tri → Bool → C(A, E))} {g : C(A, E)}
    (hf : p.Lit g f) {x : Hy A} {t : A} (e : x ⇢ t) :
    p.Lit (g t) (fun i j => f i j x) where
  lim i j := (hf.lim i j).evalC e
  beam := hf.beam.evalC x

end Lit

end Fan

/-! ## Windows

A scene is a set of trials under consideration, called good; at
each time-window a station in [−1,1] is marked.

A panel of three pairs of windows (with a common station) carries
a fan. At later windows we allow associate panels: following a
single pair forward in time by t, and rescaling by exp(c*t). Or
bounded t of either sign.

A lens selects which panels we want to test (in terms of what we
already know for their *inputs*). Selection through future windows
is called `Fits`. At associated panels we can skip testing for
cancellation; the purpose of these panels is to give estimates
weighted on the full future.

The tests will be that some field `Plays` or even `Glows` under
this lens. The distinction is whether we look at exactly synchronized
times in all three windows, or slightly vary the time between lanes
(a test for smoothing).
-/

/-- t is no earlier than s, up to finite error. -/
def After (s t : Hy ℝ) : Prop := ∃ c : ℝ, Ev (s + c ≤ t)

namespace After
variable {s t v : Hy ℝ}

lemma of_le (h : Ev (s ≤ t)) : After s t :=
  ⟨0, filter_all _ => (add_zero _).trans_le ¡h⟩

lemma trans (h : After s t) (g : After t v) : After s v := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b, filter_all _ =>
    (add_assoc ..).symm.trans_le ((add_le_add_left ¡ha _).trans ¡hb)⟩

lemma split (h : After s t) : Ev (s ≤ t) ∨ t-s ≲ 1 := by
  by_cases H : Ev (s ≤ t)
  · exact .inl H
  right
  obtain ⟨c,hc⟩ := h
  refine bound_one_iff.mpr ⟨-c, ?_⟩
  filter_upwards [hc, ev_not.mpr H] with i hi hi'
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hi'))]
  exact neg_le_neg (le_sub_iff_add_le'.mpr hi)

lemma of_sub (h : t-s ≲ 1) : After s t := by
  obtain ⟨c,hc⟩ := bound_one_iff.mp h
  exact ⟨-c, filter_all _ => le_sub_iff_add_le'.mp (abs_le.mp ¡hc).1⟩

lemma add (h : t ≲ 1) : After s (s+t) := of_sub (by simpa)

end After

/-- Growth weight at t based at s. -/
def cost (c s d t : ℝ) : ℝ := d * Real.exp (c * (t-s))

lemma cost_pos (c s : ℝ) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    0 < cost c s d t :=
  mul_pos hd (Real.exp_pos _)

lemma cost_trans (c s d t v : ℝ) :
    cost c t (cost c s d t) v = cost c s d v := by
  unfold cost
  rw [mul_assoc, ← Real.exp_add, ← mul_add]
  rw [add_comm (_ - _), sub_add_sub_cancel]

lemma cost_local (c : ℝ) {s d t : Hy ℝ}
    (h : t-s ≲ 1) : cost c s d t ≐ d := by
  obtain ⟨r, hr⟩ := h.nearS
  have he := ((Near.const c).mul hr).expS
  simpa only [cost, mul_one] using
    (SameOrder.refl d).mul ⟨he.bS, he.ibS (Real.exp_pos _).ne'⟩

variable {A : Type}

structure Scene (A : Type) where
  c : ℝ
  good : Hy A → Prop
  sees : Hy A → Hy ℝ → ℝ → Prop
  covered : ∀ {x : Hy A}, good x → ∀ s : Hy ℝ,
    ∃ a ∈ Icc (-1) 1, sees x s a

structure Scene.Mark (S : Scene A) (x : Hy A) (s : Hy ℝ) (a : ℝ) : Prop where
  good : S.good x
  mem : a ∈ Icc (-1) 1
  sees : S.sees x s a

variable {S : Scene A}

lemma Scene.cover {x : Hy A} (h : S.good x) (s : Hy ℝ) : ∃ a, S.Mark x s a :=
  let ⟨a, ha, e⟩ := S.covered h s
  ⟨a, h, ha, e⟩

structure Panel (S : Scene A) extends Fan where
  u : Hy (Tri → Bool → A)
  s : Hy (Tri → ℝ)
  a : ℝ
  mark : ∀ (i : Tri) (b : Bool), S.Mark (u i b) (s i) a

lemma Panel.mem (P : Panel S) : P.a ∈ Icc (-1) 1 := (P.mark 0 true).mem

structure Lens (S : Scene A) where
  test : Panel S → Prop
  flat : ∀ P, P.w = 0 → (∀ i : Tri, Ev (P.u i true = P.u i false)) → test P

def Panel.one (S : Scene A) (x : Hy (Bool → A)) (s d : Hy ℝ)
    (hd : Ev (0 < d)) (he : d ⇢ 0) (a : ℝ)
    (ha : ∀ b : Bool, S.Mark (x b) s a) : Panel S where
  d _ := d
  w := 0
  pos _ := hd
  tiny _ := he
  u _ := x
  s _ := s
  a := a
  mark _ := ha

/-- Selected also in future windows, as long as the new scale
is still microscopic. -/
structure Lens.Fits (L : Lens S) (P : Panel S) : Prop where
  test : L.test P
  future : ∀ (i : Tri) (t : Hy ℝ), After (P.s i) t →
    ∀ e : cost S.c (P.s i) (P.d i) t ⇢ 0,
      ∃ a ha, L.test (Panel.one S (P.u i) t _
        (filter_all _ => cost_pos _ _ ¡(P.pos i) _) e a ha)

namespace Lens

variable {L L' : Lens S} {P : Panel S}

lemma Fits.shift (h : L.Fits P) (i : Tri) (t : Hy ℝ)
    (ht : After (P.s i) t) (e : cost S.c (P.s i) (P.d i) t ⇢ 0) :
    ∃ a ha, L.Fits (Panel.one S (P.u i) t _
      (filter_all _ => cost_pos _ _ ¡(P.pos i) _) e a ha) := by
  obtain ⟨a, ha, g⟩ := h.future i t ht e
  refine ⟨a, ha, g, ?_⟩
  intro _ v hv
  simpa only [Panel.one, cost_trans] using h.future i v (ht.trans hv)

lemma Fits.widen (h : L.Fits P) (g : ∀ Q, L.Fits Q → L'.test Q) : L'.Fits P where
  test := g P h
  future i t ht e := by
    obtain ⟨a,ha,Q⟩ := h.shift i t ht e
    exact ⟨_, _, g _ Q⟩

lemma single (L : Lens S) {x : Hy A} {s : Hy ℝ} {a : ℝ} (hx : S.Mark x s a) :
    ∃ d : Hy ℝ, ∃ hd e, L.Fits (Panel.one S (fun _ => x) s d hd e a (fun _ => hx)) := by
  obtain ⟨d,h⟩ := exists_near (𝓝[>] (0:ℝ))
  refine ⟨d, h.mem_of_within, h.of_within, L.flat _ rfl (fun _ => filter_all _ => rfl), ?_⟩
  intro _ t _ _
  obtain ⟨_,g⟩ := Scene.cover hx.good t
  exact ⟨_, fun _ => g, L.flat _ rfl (fun _ => filter_all _ => rfl)⟩

/-- Test at synchronized times. -/
def Plays (L : Lens S) (f : A → ℝ → E) (g : ℝ → E) : Prop :=
  ∀ ⦃Q : Panel S⦄, L.Fits Q → ∀ t : Hy ℝ, t ≲ 1 →
    Q.Lit (g Q.a) (fun i b => f (Q.u i b) (Q.s i + t))

/-- Also passing the smoothing test. -/
def Glows (L : Lens S) (f : A → ℝ → E) (g : ℝ → E) : Prop :=
  ∀ ⦃Q : Panel S⦄, L.Fits Q → ∀ {v : ℝ} (t : Hy (Tri → ℝ)),
    (∀ i : Tri, t i ⇢ v) →
      Q.Lit (g Q.a) (fun i b => f (Q.u i b) (Q.s i + t i))

variable {f : A → ℝ → E} {g : ℝ → E} {x : Hy A} {s : Hy ℝ} {a : ℝ}

lemma Glows.plays (h : L.Glows f g) : L.Plays f g := by
  intro Q hQ t ht
  obtain ⟨_,e⟩ := ht.nearS
  exact h hQ _ (fun _ => e)

lemma Plays.here (h : L.Plays f g) (p : L.Fits P) :
    P.Lit (g P.a) (fun i b => f (P.u i b) (P.s i)) := by
  simpa only [add_zero] using h p 0 .zero

lemma Plays.lim (h : L.Plays f g) (hx : S.Mark x s a) : f x s ⇢ g a := by
  obtain ⟨_,_,_,p⟩ := L.single hx
  exact (h.here p).lim 0 true

lemma Plays.b (h : L.Plays f g) (hx : S.good x) (t : Hy ℝ) : ‖f x t‖ ≲ 1 := by
  obtain ⟨_,e⟩ := Scene.cover hx t
  exact (h.lim e).bV

lemma Plays.costs (h : L.Plays f g) (p : L.Fits P) (i : Tri)
    (t : Hy ℝ) (ht : After (P.s i) t) :
    ‖f (P.u i true) t - f (P.u i false) t‖ ≲ cost S.c (P.s i) (P.d i) t := by
  by_cases e : 1 ≲ cost S.c (P.s i) (P.d i) t
  · exact ((h.b (P.mark ..).good t).subV (h.b (P.mark ..).good t)).trans e
  obtain ⟨_,_,q⟩ := p.shift i t ht (near_zero_iff.mpr e)
  exact (h.here q).diff 0

end Lens

end PRS.Seam

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
