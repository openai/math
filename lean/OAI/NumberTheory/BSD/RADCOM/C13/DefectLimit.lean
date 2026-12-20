module
import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import OAI.NumberTheory.BSD.RADCOM.C13.Sparse
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open Filter Topology

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

structure Meter (A : Type*) where
  r : A → ℝ
  d : A → ℝ
  /-- Call parameter u uses the expression degree + u · rank. -/
  c : ℝ → A → ℝ

variable {A : Type*}

def Meter.sound (m : Meter A) (b : A) : Prop :=
  (∀ u, m.d b + u * m.r b ≤ m.c u b) ∧
  Tendsto (fun u => m.c u b - u * m.r b) atTop (𝓝 (m.d b))

variable [AddCommGroup A] [Module ℚ A]

def back (f : A → ℝ) (b p : A) := f b + f (b-p-p) - 2 * f (b-p)

def Along (D : Set A) (p : A) (f : A → ℝ) : Prop :=
  ∀ ⦃b⦄, b ∈ D → ∀ ⦃s : ℚ⦄, 0 < s → d2 f b (s • p) (s • p) = 0

def Upward (D : Set A) (p : A) : Prop :=
  ∀ ⦃b⦄, b ∈ D → ∀ ⦃s : ℚ⦄, 0 ≤ s → b + s • p ∈ D

private def LeftDiff (f : A → ℝ) (p v b : A) (δ : ℝ) : Prop :=
  Tendsto (fun t : ℚ => (diff f b v - diff f (b - t • p) v) / t)
    (𝓝[>] (0:ℚ)) (𝓝 δ)

/-- Data for the directional squeeze. -/
structure Squeeze (D : Set A) (L : Submodule ℚ A) (p v : A) (m k : Meter A)
    : Prop where
  stable : Stable D L
  vm : v ∈ L
  up : Upward D p
  down ⦃b⦄ : b ∈ D → ∃ s : ℚ, s < 0 ∧ b + s • p ∈ D
  ra : Along D p (fun x => m.r x + k.r x)
  da : Along D p (fun x => m.d x + k.d x)
  cut ⦃b⦄ : b ∈ D → m.sound b
  quot ⦃b⦄ : b ∈ D → k.sound b
  rk : FibreConst D L m.r
  growth ⦃b⦄ (hb : b ∈ D) (s : ℚ) : diff m.d b (s • v) = s * diff m.d b v
  inc ⦃b x⦄ (hb : b ∈ D) (hx : x ∈ L) : diff m.d (b+x) v = diff m.d b v
  mono ⦃b⦄ (hb : b ∈ D) (u : ℝ) ⦃s : ℚ⦄ (hs : 0 ≤ s) :
    m.c u b ≤ m.c u (b + s • p)
  mono' ⦃b⦄ (hb : b ∈ D) (u : ℝ) ⦃s : ℚ⦄ (hs : 0 ≤ s) :
    k.c u b ≤ k.c u (b + s • p)
  slow ⦃b⦄ (hb : b ∈ D) (u : ℝ) ⦃s : ℚ⦄ (hs : 0 ≤ s) :
    m.c u (b + s • v) ≤ m.c u b + diff m.d b (s • v)
  convex ⦃b⦄ (hb : b ∈ D) (u : ℝ) ⦃s : ℚ⦄ (hs : 0 < s) :
    0 ≤ d2 (m.c u) b (s • p) (s • p)

/-- Backward row on mixed step has nonnegative defect bounded above by
the defects of the product of rows in pure directions. -/
def MixedStep (D : Set A) (p v X : A) (m : Meter A) : Prop :=
  ∀ ⦃h : ℚ⦄, 0 < h → ∀ b u,
    let L := (5*h) • p
    let M := (5/h) • v
    let J := h • p + X + h⁻¹ • v
    b-J-J ∈ D → b-M-M ∈ D → b-M-L-L ∈ D →
    0 ≤ back (m.c u) b J ∧
      back (m.c u) b J ≤ 2 * back (m.c u) (b-M) L + back (m.c u) b M

variable {D : Set A} {L : Submodule ℚ A} {p v b : A}

theorem Upward.mem (h : Upward D p) {s t : ℚ}
    (hs : b + s • p ∈ D) (hst : s ≤ t) : b + t • p ∈ D := by
  rw [← sub_add_cancel t s, add_smul,
    add_comm ((t-s) • p), ← add_assoc]
  exact h hs (sub_nonneg.mpr hst)

theorem Along.secant {f : A → ℝ}
    (h : Along D p f) (hu : Upward D p)
    (hb : b ∈ D) {s : ℚ} (hs : b + s • p ∈ D) :
    f (b + s • p) = f b + s * diff f b p := by
  have hs0 : b + min s 0 • p ∈ D := by
    rcases le_total s 0 with h|h
    · rwa [min_eq_left h]
    · simpa [min_eq_right h]
  have ha : MidAffine (min s 0) (fun t => f (b + t • p)) := by
    intro t y ht hy
    simp only [add_smul, ← add_assoc]
    have e := h (hu.mem hs0 ht) hy
    unfold d2 diff at e
    linear_combination -e
  simpa [diff] using ha.eq_zero (min_le_right ..) (min_le_left ..)

namespace Squeeze

variable {m k : Meter A} (w : Squeeze D L p v m k)
include w

/-- Energy convexity from large positive twists. -/
private theorem inc_convex (hb : b ∈ D) {s : ℚ} (hs : 0 < s) :
    diff m.d (b + s • p) v + diff m.d (b + s • p) v ≤
    diff m.d b v + diff m.d (b + s • p + s • p) v := by
  have hb₁ := w.up hb hs.le
  have hb₂ := w.up hb₁ hs.le
  by_contra! h
  let a := b + s • p
  let a' := b + s • p + s • p
  have hp : 0 < 2 * diff m.d a v - (diff m.d b v + diff m.d a' v) :=
    sub_pos.mpr (by rw [two_mul]; exact h)
  obtain ⟨n,hn⟩ := Archimedean.arch (1 + m.c 0 b + m.c 0 a' - 2 * m.d a) hp
  rw [nsmul_eq_mul] at hn
  let t := (n:ℚ)
  have tp : 0 ≤ t := by positivity
  have vm := L.smul_mem t w.vm
  have lo := (w.cut (w.stable hb₁ vm)).1 0
  have eq : m.d (a + t • v) - m.d a = t * diff m.d a v := w.growth hb₁ t
  have up := w.slow hb 0 tp
  have up' := w.slow hb₂ 0 tp
  rw [w.growth hb₂] at up'
  rw [w.growth hb] at up
  have cv := w.convex (w.stable hb vm) 0 hs
  unfold d2 diff at cv
  rw [add_right_comm b, add_right_comm (b + _)] at cv
  rw [show (n:ℝ) = (t:ℝ) by simp [t]] at hn
  apply not_le_of_gt (show (0:ℝ) < 1 from zero_lt_one)
  linear_combination hn + up + up' + cv + 2 * lo - 2 * eq

private theorem exists_leftDiff (hb : b ∈ D) : ∃ δ, LeftDiff m.d p v b δ := by
  obtain ⟨s,sp,hb'⟩ := w.down hb
  have cv : MidConvex s (fun t => diff m.d (b + t • p) v) := by
    intro x y hx hy
    simp only [add_smul, ← add_assoc]
    exact w.inc_convex (w.up.mem hb' hx) hy
  simpa [LeftDiff, sub_eq_add_neg] using cv.left_deriv sp

private theorem sandwich (hb : b ∈ D) {s : ℚ}
    (sp : 0 ≤ s) (hs : b - s • p ∈ D) {t : ℚ} (tp : 0 ≤ t) (u : ℝ) :
    let Md := diff (fun x => m.d x + k.d x) b p
    let Mr := diff (fun x => m.r x + k.r x) b p
    m.c u (b - s • p + t • v) - t * diff m.d (b - s • p) v - u * m.r b ∈
    Set.Icc (m.d b + k.d b - (k.c u b - u * k.r b) - s*Md - u*s*Mr)
      (m.c u b - u * m.r b) := by
  let z := b - s • p
  have tpd := L.smul_mem t w.vm
  have hb' : b + -s • p ∈ D := by simpa [sub_eq_add_neg] using hs
  have md := w.da.secant w.up hb hb'
  have mr := w.ra.secant w.up hb hb'
  rw [neg_smul, ← sub_eq_add_neg, Rat.cast_neg] at md mr
  constructor
  · have lo := (w.cut (w.stable hs tpd)).1 u
    have eq : m.d (z + t • v) - m.d z = t * diff m.d z v := w.growth hs t
    rw [w.rk hs tpd] at lo
    have hi := (w.quot hs).1 u |>.trans (w.mono' hs u sp)
    rw [sub_add_cancel] at hi
    linear_combination hi + lo - eq - md - u * mr
  · have lo := w.mono hs u sp
    rw [sub_add_cancel] at lo
    have hi := w.slow hs u tp
    rw [w.growth hs] at hi
    linear_combination hi + lo

omit w
local notation "l" => 𝓝[>] (0:ℚ)

private theorem lt0 : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin

private theorem id0 : Tendsto (fun t => t) l (𝓝 0) :=
  tendsto_id.mono_right nhdsWithin_le_nhds

private theorem cast0 {f : ℚ → ℚ} (h : Tendsto f l (𝓝 0)) :
    Tendsto (fun t => (f t : ℝ)) l (𝓝 0) := by
  simpa [Function.comp_def] using (Rat.continuous_coe_real.tendsto 0).comp h

private theorem sh0 (σ : ℚ) :
    Tendsto (fun t => σ*t^2) l (𝓝 0) := by
  simpa using (id0.pow 2).const_mul σ

private theorem u_top :
    Tendsto (fun t => (t : ℝ)⁻¹ : ℚ → ℝ) l atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (cast0 id0)
  filter_upwards [lt0] with t ht
  exact Set.mem_Ioi.mpr (by exact_mod_cast ht)

include w

private theorem eventually (hb : b ∈ D) (σ : ℚ) :
    ∀ᶠ t in l, b - (σ*t^2) • p ∈ D := by
  obtain ⟨s,sp,hb'⟩ := w.down hb
  filter_upwards [(sh0 σ).eventually (gt_mem_nhds (neg_pos.mpr sp))] with t ht
  have hb'' := w.up.mem hb' (show s ≤ -(σ*t^2) from le_neg.mpr ht.le)
  rwa [neg_smul, ← sub_eq_add_neg] at hb''

private theorem tendsto_centered (hb : b ∈ D) {σ θ : ℚ} (hs : 0 ≤ σ) (ht : 0 ≤ θ) :
    Tendsto (fun t : ℚ =>
      m.c (t:ℝ)⁻¹ (b - (σ*t^2) • p + (θ/t^2) • v) -
       ((θ/t^2 : ℚ) : ℝ) * diff m.d (b - (σ*t^2) • p) v - (t:ℝ)⁻¹ * m.r b)
      l (𝓝 (m.d b)) := by
  let Md := diff (fun x => m.d x + k.d x) b p
  let Mr := diff (fun x => m.r x + k.r x) b p
  have up := (w.cut hb).2.comp u_top
  have lo := (w.quot hb).2.comp u_top
  have prod0 : Tendsto (fun t : ℚ => (t:ℝ)⁻¹ * (↑(σ*t^2 : ℚ))) l (𝓝 0) := by
    have g : Tendsto (fun t : ℚ => (σ:ℝ) * t) l (𝓝 0) := by
      simpa using (cast0 id0).const_mul (σ:ℝ)
    refine g.congr' ?_
    filter_upwards [lt0] with t tp
    push_cast
    have : 0 < (t:ℝ) := by exact_mod_cast tp
    field_simp
  have lo' := ((lo.const_sub (m.d b + k.d b)).sub
    ((cast0 (sh0 σ)).mul_const Md)).sub (prod0.mul_const Mr)
  rw [add_sub_cancel_right, zero_mul, zero_mul, sub_zero, sub_zero] at lo'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo' up
  · filter_upwards [w.eventually hb σ] with t hd
    exact (w.sandwich hb (by positivity) hd (div_nonneg ht (sq_nonneg t)) _).1
  · filter_upwards [w.eventually hb σ] with t hd
    exact (w.sandwich hb (by positivity) hd (div_nonneg ht (sq_nonneg t)) _).2

private theorem leftDiff_add {δ : ℝ} (hδ : LeftDiff m.d p v b δ)
    (hb : b ∈ D) {x : A} (hx : x ∈ L) :
    LeftDiff m.d p v (b+x) δ := by
  refine hδ.congr' ?_
  obtain ⟨s,sp,hb'⟩ := w.down hb
  filter_upwards [id0.eventually (gt_mem_nhds (neg_pos.mpr sp))] with t ht
  have hb'' := w.up.mem hb' (show s ≤ -t from le_neg.mpr ht.le)
  rw [neg_smul, ← sub_eq_add_neg] at hb''
  rw [w.inc hb hx, show b+x-t•p = b-t•p+x by abel, w.inc hb'' hx]

omit w

/-- Shift the base cross by x, lag the marker by `σ*t^2` and advance
the unrestricted width by `θ/t^2`. -/
private def shifted (p v b x : A) (σ θ t : ℚ) :=
  b+x - (σ*t^2) • p + (θ/t^2) • v

include w

private theorem expansion {δ : ℝ} (hδ : LeftDiff m.d p v b δ)
    (hb : b ∈ D) {x : A} (hx : x ∈ L)
    {σ θ : ℚ} (hs : 0 ≤ σ) (ht : 0 ≤ θ) :
    Tendsto (fun t : ℚ =>
      m.c (t:ℝ)⁻¹ (shifted p v b x σ θ t) -
      ((θ/t^2 : ℚ) : ℝ) * diff m.d b v - (t:ℝ)⁻¹ * m.r b)
      l (𝓝 (m.d (b+x) - θ * (σ * δ))) := by
  have h := w.tendsto_centered (w.stable hb hx) hs ht
  rw [← w.inc hb hx, ← w.rk hb hx]
  obtain se|sp := hs.eq_or_lt
  · subst σ
    simpa [shifted] using h
  have sh : Tendsto (fun t => σ*t^2) l l := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (sh0 σ)
    filter_upwards [lt0] with t tp
    exact mul_pos sp (by positivity)
  refine (h.sub (((w.leftDiff_add hδ hb hx).comp sh).const_mul _ |>.const_mul _)).congr' ?_
  filter_upwards [lt0] with t tp
  dsimp only [Function.comp_apply, shifted]
  push_cast
  have sp' : (σ:ℝ) ≠ 0 := by exact_mod_cast sp.ne'
  rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ sp']
  ring

/-- Expansion for second differences (backward form), with lag σ and advance θ
at final step; step increments C,F,y for lag (backward lag increase),
advance, cross. -/
private theorem back_lim {δ : ℝ} (hδ : LeftDiff m.d p v b δ)
    (hb : b ∈ D) {x y : A} (hx : x ∈ L) (hy : y ∈ L)
    (σ θ C F : ℚ) (hs : 0 ≤ σ) (hc : 0 ≤ C)
    (hf : 0 ≤ F) (ht : F + F ≤ θ) :
    Tendsto (fun t : ℚ => back (m.c (t:ℝ)⁻¹) (shifted p v b x σ θ t)
      ((C*t^2) • p + y + (F/t^2) • v))
      l (𝓝 (back m.d (b+x) y + 2 * F * C * δ)) := by
  have e0 := w.expansion hδ hb hx hs (show 0 ≤ θ from (add_nonneg hf hf).trans ht)
  have e1 := w.expansion hδ hb (L.sub_mem hx hy) (add_nonneg hs hc)
    (show 0 ≤ θ-F from sub_nonneg.mpr ((le_add_of_nonneg_right hf).trans ht))
  have e2 := w.expansion hδ hb (L.sub_mem (L.sub_mem hx hy) hy)
    (add_nonneg (add_nonneg hs hc) hc)
    (show 0 ≤ θ-F-F by rwa [sub_sub, sub_nonneg])
  have lim := (e0.add e2).sub (e1.const_mul 2)
  convert lim using 2
  · rename_i t
    have step (x : A) (σ θ : ℚ) :
        shifted p v b x σ θ t - ((C*t^2) • p + y + (F/t^2) • v) =
        shifted p v b (x-y) (σ+C) (θ-F) t := by
      unfold shifted
      module
    rw [back, step, step]
    push_cast
    ring
  · unfold back
    simp only [add_sub_assoc b]
    push_cast
    ring

private theorem shifted_mem (hb : b ∈ D) {x : A} (hx : x ∈ L) (σ θ : ℚ) :
    ∀ᶠ t in l, shifted p v b x σ θ t ∈ D := by
  filter_upwards [w.eventually (w.stable hb hx) σ] with t ht
  exact w.stable ht (L.smul_mem _ w.vm)

omit w
omit [Module ℚ A] in
private theorem back_zero (f : A → ℝ) (b : A) : back f b 0 = 0 := by
  rw [back, sub_zero, sub_zero]
  ring

include w

private theorem q_eq {δ : ℝ} (hδ : LeftDiff m.d p v b δ) (hb : b ∈ D)
    {X : A} (hx : X ∈ L) (mix : MixedStep D p v X m) :
    q m.d b X X = δ := by
  let x := X+X
  have hx2 : x ∈ L := L.add_mem hx hx
  have hL := w.back_lim hδ hb hx2 L.zero_mem 0 5 5 0
    le_rfl (by norm_num) le_rfl (by norm_num)
  have hM := w.back_lim hδ hb hx2 L.zero_mem 0 10 0 5
    le_rfl le_rfl (by norm_num) (by norm_num)
  have hJ := w.back_lim hδ hb hx2 hx 0 10 1 1
    le_rfl (by norm_num) (by norm_num) (by norm_num)
  simp only [zero_mul, zero_div, zero_smul, zero_add, add_zero, back_zero, Rat.cast_zero,
    mul_zero] at hL hM
  simp only [one_mul, one_div, Rat.cast_one, mul_one] at hJ
  have lag : ∀ᶠ t : ℚ in l,
      let z := shifted p v b x 0 10 t
      let z' := shifted p v b x 0 5 t
      let lstep := (5*t^2) • p
      let M := (5/t^2) • v
      let J := t^2 • p + X + (t^2)⁻¹ • v
      let c := m.c (t:ℝ)⁻¹
      0 ≤ back c z J ∧ back c z J ≤ 2 * back c z' lstep + back c z M := by
    filter_upwards [lt0, w.shifted_mem hb L.zero_mem 2 8, w.shifted_mem hb hx2 0 0,
      w.shifted_mem hb hx2 10 5] with t tp h1 h2 h3
    intro z z' ls M J c
    rw [show z' = z - M by dsimp [z',z,M,shifted]; module]
    apply mix (h := t^2) (by positivity)
    · rw [show z-J-J = shifted p v b 0 2 8 t by dsimp [z,J,shifted,x]; module]
      exact h1
    · rw [show z-M-M = shifted p v b x 0 0 t by dsimp [z,M,shifted]; module]
      exact h2
    · rw [show z-M-ls-ls = shifted p v b x 10 5 t by dsimp [z,M,ls,shifted]; module]
      exact h3
  have lo := ge_of_tendsto hJ (lag.mono fun _ ht => ht.1)
  have up := le_of_tendsto_of_tendsto hJ ((hL.const_mul 2).add hM) (lag.mono fun _ ht => ht.2)
  have e := le_antisymm (by simpa using up) lo
  rw [back, show b+x-X = b+X by dsimp [x]; abel, add_sub_cancel_right,
    show b+x = b+X+X by dsimp [x]; abel] at e
  unfold q d2 diff
  linear_combination -e/2

theorem good_dir {X : A} (hx : X ∈ L) (mix : MixedStep D p v X m) :
    GoodDir D L m.d X := by
  intro b y hb hy
  obtain ⟨δ,hδ⟩ := w.exists_leftDiff hb
  have e := (w.q_eq (w.leftDiff_add hδ hb hy) (w.stable hb hy) hx mix).trans
    (w.q_eq hδ hb hx mix).symm
  unfold q at e
  linear_combination -2*e

theorem q_eq_unit {X : A} (hx : X ∈ L) (mix : MixedStep D p v X m)
    (ha : Along D p (fun b => diff m.d b v)) (hb : b ∈ D) :
    q m.d b X X = diff m.d (b+p) v - diff m.d b v := by
  refine w.q_eq ?_ hb hx mix
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨s,sp,hb'⟩ := w.down hb
  filter_upwards [lt0,id0.eventually (gt_mem_nhds (neg_pos.mpr sp))] with t tp ht
  have h := ha.secant w.up hb (w.up.mem hb' (show s ≤ -t from le_neg.mpr ht.le))
  rw [neg_smul, ← sub_eq_add_neg, Rat.cast_neg] at h
  apply (eq_div_iff (by exact_mod_cast tp.ne')).mpr
  unfold diff at *
  linear_combination h

end Squeeze

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
