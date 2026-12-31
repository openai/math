module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Dial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Normalizing the bridge chart

Final part of the bridge chart construction (Hb3.1).

* `Selector`: choose a simple root in a fixed interval.
* `Panel`: normalize around the point where the longitudinal derivative
  is 1. We resize all coordinates isotropically.
* `Recipe`: also include choice of dial for making the clock.
* `Recipe.build`: construct the chart with all the required properties.

This proves `ChartAPI`, using `DialAPI`. Later the same recipe will be used
to give the stronger result on metrics (`SkillAPI`) and its complexity
bound. For that, `Recipe.build` allows a density requirement, so that we can
choose the zoom parameters (frame, etc.) computable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed
open scoped Snappy

open SmoothBranching.Extensions

open LA Stencil

/-! ## Scalar calculus and root selection -/

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter I}

lemma partial_deriv {m n} {F : I → E → ℝ → ℝ} {F₀ : E → ℝ → ℝ} {e a}
    (t : TendsCAt m l (fun i z => F i z.1 z.2) (fun z => F₀ z.1 z.2) (e, a))
    (hn : n+1 ≤ m) :
    TendsCAt n l (fun i z => deriv (F i z.1) z.2) (fun z => deriv (F₀ z.1) z.2) (e, a) :=
  (t.fderiv2 hn).clm_apply (tendsCAt_fixed (c := 1))

lemma variation_deriv {m n} {F : I → ℝ → ℝ} {F₀ : ℝ → ℝ} {a}
    (t : TendsCAt m l F F₀ a) (hn : n+1 ≤ m) :
    TendsCAt n l (fun i => deriv (F i)) (deriv F₀) a :=
  (t.fderiv_right hn).clm_apply (tendsCAt_fixed (c := 1))

lemma invertible_of_deriv {f : ℝ → ℝ} {x} (h : deriv f x ≠ 0) :
    (fderiv ℝ f x).IsInvertible := by
  refine ⟨equiv (fderiv ℝ f x) (bij_of_ker _ ?_), ?_⟩
  · intro v hv
    apply mul_right_cancel₀ h
    rw [zero_mul, ← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul,
      smul_eq_mul, mul_one, hv]
  · exact ContinuousLinearMap.ext fun _ => rfl

structure Selector where
  a : ℚ
  b : ℚ

namespace Selector
variable (s : Selector)

def domain : Set ℝ := Icc s.a s.b
def core : Set ℝ := Ioo s.a s.b

lemma subset : s.core ⊆ s.domain := Ioo_subset_Icc_self

def Fall (f : ℝ → ℝ) : Prop := ∀ x ∈ s.domain, deriv f x < 0

def mark (f : ℝ → ℝ) : ℝ := Classical.epsilon fun x => x ∈ s.core ∧ f x = 1

def Locked (f : ℝ → ℝ) : Prop :=
  s.Fall f ∧ ∃ x ∈ s.core, f x = 1

lemma exists_of_mem {U : Set ℝ} {x} (h : U ∈ 𝓝 x) :
    ∃ s : Selector, x ∈ s.core ∧ s.domain ⊆ U := by
  obtain ⟨a, b, hx, ha⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hx.1
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn hx.2
  exact ⟨⟨r, t⟩, ⟨hr', ht⟩, fun _ hy => ha ⟨hr.trans_le hy.1, hy.2.trans_lt ht'⟩⟩

variable {s} {f : ℝ → ℝ}

lemma Fall.strict (h : s.Fall f) : StrictAntiOn f s.domain := by
  have hd x (hx : x ∈ s.domain) : DifferentiableAt ℝ f x := by
    by_contra hn
    exact (h x hx).ne (deriv_zero_of_not_differentiableAt hn)
  exact strictAntiOn_of_deriv_neg (convex_Icc ..)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (interior_subset hx))

lemma Locked.mark (h : s.Locked f) : s.mark f ∈ s.core ∧ f (s.mark f) = 1 :=
  Classical.epsilon_spec h.2

lemma Locked.mem (h : s.Locked f) : s.mark f ∈ s.domain := s.subset h.mark.1

lemma Locked.unique (h : s.Locked f) {x} (hx : x ∈ s.domain) (hf : f x = 1) :
    x = s.mark f :=
  h.1.strict.injOn hx h.mem (hf.trans h.mark.2.symm)

variable {m : ℕ∞ω} {e : E} {F : I → E → ℝ → ℝ} {F₀ : E → ℝ → ℝ}

lemma Fall.persists (h : s.Fall (F₀ e)) (hm : 1 ≤ m)
    (t : ∀ a ∈ s.domain, TendsCAt m l (fun i z => F i z.1 z.2) (fun z => F₀ z.1 z.2) (e, a)) :
    ∀ᶠ i in l ×ˢ 𝓝 e, s.Fall (F i.1 i.2) :=
  isCompact_Icc.eventually_all fun a ha =>
    (variation_deriv (freeze (t a ha)) (n := 0) (by simpa)).tendsto.eventually (gt_mem_nhds (h a ha))

lemma Locked.variation [CompleteSpace E] (h : s.Locked (F₀ e)) (hm : 1 ≤ m)
    (t : ∀ a ∈ s.domain, TendsCAt m l (fun i z => F i z.1 z.2) (fun z => F₀ z.1 z.2) (e, a)) :
    (∀ᶠ i in l ×ˢ 𝓝 e, s.Locked (F i.1 i.2)) ∧
      TendsCAt m l (fun i y => s.mark (F i y)) (fun y => s.mark (F₀ y)) e := by
  have hn := h.1 _ h.mem
  have hi : (fderiv ℝ (fun x => F₀ e x - 1) (s.mark (F₀ e))).IsInvertible := by
    rw [fderiv_sub_const]; exact invertible_of_deriv hn.ne
  obtain ⟨g, g₀, tg, he, hg, hg₀, -⟩ := ((t _ h.mem).sub tendsCAt_fixed).exists_implicit
    hm (sub_eq_zero.mpr h.mark.2) hi
  have hc : ∀ᶠ x in 𝓝 (g₀ e), x ∈ s.core := by
    rw [he]; exact isOpen_Ioo.eventually_mem h.mark.1
  have aux {f x} (hf : s.Fall f) (hx : x ∈ s.core) (he : f x - 1 = 0) :
      s.Locked f ∧ x = s.mark f :=
    let hl : s.Locked f := ⟨hf, x, hx, sub_eq_zero.mp he⟩
    ⟨hl, hl.unique (s.subset hx) (sub_eq_zero.mp he)⟩
  have h₁ : ∀ᶠ i in l ×ˢ 𝓝 e, s.Locked (F i.1 i.2) ∧ g i.1 i.2 = s.mark (F i.1 i.2) := by
    filter_upwards [h.1.persists hm t, tg.tendsto.eventually hc, hg] with i hf hx he
    exact aux hf hx he
  refine ⟨h₁.mono fun _ h => h.1, tg.congr (h₁.mono fun _ h => h.2) ?_⟩
  have hf := h.1.persists (l := pure ()) (F := fun _ => F₀) hm
    (fun a ha => (t a ha).contDiffAt.tendsCAt)
  filter_upwards [mem_pure.mp hf.curry, tg.contDiffAt.continuousAt.eventually hc, hg₀]
    with y hf hx he using (aux hf hx he).2

end Selector

/-! ## Axial normalization -/

lemma normal_of_affine {f : ℝ → ℝ} {x k} (hf : ContDiffAt ℝ 2 f x) (hk : k ≠ 0)
    (hf' : deriv f x = 1) (hf'' : deriv (deriv f) x * k = -2) :
    Dial.Normal (fun a => k⁻¹ * (f (x + k*a) - x)) := by
  let g a := x + k*a
  let F a := k⁻¹ * (f (g a) - x)
  have hd a : HasDerivAt g k a := by
    simpa only [mul_one] using ((hasDerivAt_id' a).const_mul k).const_add x
  have hz : g 0 = x := by simp [g]
  rw [← hz] at hf hf' hf''
  have he : deriv F =ᶠ[𝓝 0] deriv f ∘ g := by
    filter_upwards [(hd 0).continuousAt.eventually (hf.eventually (by decide))] with a ha
    have hu := (ha.differentiableAt (by decide)).hasDerivAt.comp a (hd a)
    exact ((hu.sub_const x).const_mul k⁻¹).deriv.trans (by
      rw [mul_comm _ k, inv_mul_cancel_left₀ hk]; rfl)
  have hu := (hf.derivWithin (m := 1) le_rfl).differentiableAt_one
  exact ⟨he.self_of_nhds.trans hf',
    he.deriv_eq.trans ((hu.hasDerivAt.comp 0 (hd 0)).deriv.trans hf'')⟩

structure Panel where
  p : Stage
  s : Selector
  fits : ∀ x ∈ s.domain, |x| < p.d.S

namespace Panel

variable (b : Panel) (D : System)

def slope : ℝ → ℝ := deriv (b.p.d.core D)
def anchor : ℝ := b.s.mark (b.slope D)
def scale : ℝ := -2 / deriv (b.slope D) (b.anchor D)
def scalar (a : ℝ) : ℝ := b.anchor D + b.scale D * a

def N (u : BP) : BP := axis (b.anchor D) + b.scale D • u
def W (u : BP) : BP := (b.scale D)⁻¹ • (u - axis (b.anchor D))

def coords : Phase → BP := b.W D ∘ b.p.coords D
def ray : BP → Phase := b.p.ray D ∘ b.N D
def step : BP → BP := b.W D ∘ b.p.d.step D ∘ b.N D
def gauge : BP → ℝ := b.p.d.gauge D ∘ b.N D
def f (a : ℝ) : ℝ := (b.step D (axis a)).1.1

lemma N_wing (s a v) :
    b.N D (wing s a v) = wing s (b.scalar D a) (b.scale D • v) := by
  cases s <;> simp [N, wing, scalar, axis, bp]

lemma N_axis (a) : b.N D (axis a) = axis (b.scalar D a) := by
  rw [← wing_zero .stable, N_wing, smul_zero, wing_zero]

lemma scalar_zero : b.scalar D 0 = b.anchor D := by simp [scalar]

lemma N_zero : b.N D 0 = axis (b.anchor D) := by simp [N]

lemma N_P (u) : (b.N D u).1.2 = b.scale D • u.1.2 := by simp [N, axis, bp]
lemma N_Q (u) : (b.N D u).2 = b.scale D • u.2 := by simp [N, axis, bp]

lemma W_wing (s a v) :
    b.W D (wing s a v) =
      wing s ((b.scale D)⁻¹ * (a - b.anchor D)) ((b.scale D)⁻¹ • v) := by
  cases s <;> simp [W, wing, axis, bp]

lemma has_N (u) : HasFDerivAt (b.N D) (b.scale D • ContinuousLinearMap.id ℝ BP) u :=
  ((hasFDerivAt_id _).const_smul (b.scale D)).const_add _

lemma has_W (u) : HasFDerivAt (b.W D) ((b.scale D)⁻¹ • ContinuousLinearMap.id ℝ BP) u :=
  ((hasFDerivAt_id _).sub_const (axis (b.anchor D))).const_smul (b.scale D)⁻¹

lemma f_eq (a) : b.f D a = (b.scale D)⁻¹ * (b.p.d.core D (b.scalar D a) - b.anchor D) := by
  rw [f, step, Function.comp_apply, Function.comp_apply, N_axis]; rfl

structure Tuned : Prop where
  pass : b.p.d.Pass D
  locked : b.s.Locked (b.slope D)

namespace Tuned

variable {b D} (h : b.Tuned D)

include h

lemma anchor_mem : |b.anchor D| < b.p.d.S :=
  b.fits _ h.locked.mem

lemma bends : deriv (b.slope D) (b.anchor D) < 0 :=
  h.locked.1 _ h.locked.mem

lemma pos : 0 < b.scale D := div_pos_of_neg_of_neg (by norm_num) h.bends

lemma normal : Dial.Normal (b.f D) := by
  rw [funext (b.f_eq D)]
  apply normal_of_affine ((h.pass.cd_core h.anchor_mem.le).of_le (by decide))
    h.pos.ne' h.locked.mark.2
  exact mul_div_cancel₀ _ h.bends.ne

lemma N_W (u) : b.N D (b.W D u) = u := by simp [N, W, h.pos.ne']

lemma W_N (u) : b.W D (b.N D u) = u := by simp [N, W, h.pos.ne']

lemma N_step (u) : b.N D (b.step D u) = b.p.d.step D (b.N D u) := h.N_W _

variable {u : BP}

lemma slope (hu : ‖b.N D u‖ ≤ b.p.d.S) :
    b.p.d.toRail.Slope (fderiv ℝ (b.step D) u) := by
  have hd := (h.pass.cd_step hu).differentiableAt (by decide)
  have he : fderiv ℝ (b.step D) u = fderiv ℝ (b.p.d.step D) (b.N D u) := by
    rw [step, ((b.has_W D _).comp u (hd.hasFDerivAt.comp u (b.has_N D u))).fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    change (b.scale D)⁻¹ • fderiv ℝ (b.p.d.step D) (b.N D u) (b.scale D • v) = _
    rw [map_smul, inv_smul_smul₀ h.pos.ne']
  rw [he]
  exact (h.pass.tests hu).slope

lemma transverse (hu : ‖b.N D u‖ ≤ b.p.d.S) :
    ‖(b.step D u).1.2‖ ≤ b.p.d.r * ‖u.1.2‖ ∧ ‖u.2‖ ≤ b.p.d.r * ‖(b.step D u).2‖ := by
  have hp := h.pass.transverse hu
  rw [← h.N_step] at hp
  simpa only [N_P, N_Q, norm_smul, Real.norm_of_nonneg h.pos.le,
    mul_left_comm b.p.d.r (b.scale D), mul_le_mul_iff_right₀ h.pos] using hp

lemma wing_step {s a v} (hw : ‖b.N D (wing s a v)‖ ≤ b.p.d.S) :
    b.step D (wing s a v) = wing s (b.f D a) (side s (b.step D (wing s a v))) := by
  rw [N_wing] at hw
  obtain ⟨v', he⟩ := (h.pass.wing_step hw).1
  rw [norm_wing] at hw
  have ha := (le_max_left ..).trans hw
  rw [step, Function.comp_apply, Function.comp_apply, N_wing, he, W_wing,
    f_eq, h.pass.core ha, side_wing]

end Tuned

/-! ## Variation under motion -/

section

variable {m : ℕ} {D : I → E → System} {D₀ : E → System} {e : E}
    [CompleteSpace E] {b}

namespace Tuned

section
variable (h : b.Tuned (D₀ e))
    (t : Motion (m+24) l D D₀ e) (hm : m+22 ≤ b.p.d.c.k)
include h t hm

lemma vary_slope {a} (ha : |a| ≤ b.p.d.S) :
    TendsCAt (m+21 : ℕ) l (fun i z => b.slope (D i z.1) z.2)
      (fun z => b.slope (D₀ z.1) z.2) (e, a) := by
  refine partial_deriv (m := (m+22 : ℕ))
    (F := fun i y => b.p.d.core (D i y)) (F₀ := fun y => b.p.d.core (D₀ y)) ?_ (by norm_cast)
  exact (((tendsCAt_fst (p := (e,a))).prodMk
      (tendsCAt_snd.andThen axisL.contDiff.contDiffAt.tendsCAt)).andThen
    (h.pass.variation_step t hm (u := axis a) (by rwa [norm_axis]))).fst.fst

lemma vary_anchor :
    (∀ᶠ i in l ×ˢ 𝓝 e, b.s.Locked (b.slope (D i.1 i.2))) ∧
      TendsCAt (m+20 : ℕ) l (fun i y => b.anchor (D i y)) (fun y => b.anchor (D₀ y)) e :=
  h.locked.variation (m := (m+20 : ℕ)) (F := fun i y => b.slope (D i y))
    (F₀ := fun y => b.slope (D₀ y))
    (by exact_mod_cast (show 1 ≤ m+20 by omega))
    (fun _ ha => (h.vary_slope t hm (b.fits _ ha).le).of_le (Nat.cast_le.mpr (Nat.le_succ _)))

lemma vary_scale :
    TendsCAt (m+20 : ℕ) l (fun i y => b.scale (D i y)) (fun y => b.scale (D₀ y)) e := by
  have ta := (h.vary_anchor t hm).2
  have td := partial_deriv (n := (m+20 : ℕ)) (F := fun i y => b.slope (D i y))
    (F₀ := fun y => b.slope (D₀ y)) (h.vary_slope t hm h.anchor_mem.le) (by norm_cast)
  exact (tendsCAt_fixed (c := -(2:ℝ))).div ((tendsCAt_id.prodMk ta).andThen td) h.bends.ne

lemma vary_N {u} :
    TendsCAt (m+20 : ℕ) l (fun i z => b.N (D i z.1) z.2)
      (fun z => b.N (D₀ z.1) z.2) (e, u) :=
  ((h.vary_anchor t hm).2.fst'.andThen axisL.contDiff.contDiffAt.tendsCAt).add
    ((h.vary_scale t hm).fst'.smul tendsCAt_snd)

lemma vary_W {u} :
    TendsCAt (m+20 : ℕ) l (fun i z => b.W (D i z.1) z.2)
      (fun z => b.W (D₀ z.1) z.2) (e, u) :=
  ((h.vary_scale t hm).inv h.pos.ne').fst'.smul
    (tendsCAt_snd.sub ((h.vary_anchor t hm).2.fst'.andThen axisL.contDiff.contDiffAt.tendsCAt))

omit h t hm in
private lemma le : ((m+20 : ℕ) : ℕ∞ω) ≤ ↑(m+22 : ℕ) :=
  Nat.cast_le.mpr (by omega)

lemma vary_coords {x} (hx : x ∈ b.p.domain) :
    TendsCAt (m+20 : ℕ) l (fun i z => b.coords (D i z.1) z.2)
      (fun z => b.coords (D₀ z.1) z.2) (e, x) := by
  change ‖b.p.s.zoom x‖ < _ at hx
  have tv := ((tendsCAt_fst (p := (e,x))).prodMk
    (tendsCAt_snd.andThen b.p.s.cd_zoom.contDiffAt.tendsCAt)).andThen
    ((h.pass.variation_back t hm hx.le).of_le le)
  exact (tendsCAt_fst.prodMk tv).andThen (h.vary_W t hm)

variable {u : BP}

lemma vary_ray (hu : ‖b.N (D₀ e) u‖ ≤ b.p.d.S) :
    TendsCAt (m+20 : ℕ) l (fun i z => b.ray (D i z.1) z.2)
      (fun z => b.ray (D₀ z.1) z.2) (e, u) :=
  ((tendsCAt_fst.prodMk (h.vary_N t hm (u := u))).andThen
    ((h.pass.variation_X t hm (hu.trans b.p.d.fits.le)).of_le le)).andThen
    b.p.s.cd_phys.contDiffAt.tendsCAt

lemma vary_gauge (hu : ‖b.N (D₀ e) u‖ ≤ b.p.d.S) :
    TendsCAt (m+20 : ℕ) l (fun i z => b.gauge (D i z.1) z.2)
      (fun z => b.gauge (D₀ z.1) z.2) (e, u) :=
  (tendsCAt_fst.prodMk (h.vary_N t hm (u := u))).andThen
    ((h.pass.variation_gauge t hm (hu.trans b.p.d.fits.le)).of_le le)

lemma vary_step (hu : ‖b.N (D₀ e) u‖ ≤ b.p.d.S) :
    TendsCAt (m+20 : ℕ) l (fun i z => b.step (D i z.1) z.2)
      (fun z => b.step (D₀ z.1) z.2) (e, u) := by
  have tv := (tendsCAt_fst.prodMk (h.vary_N t hm (u := u))).andThen
    ((h.pass.variation_step t hm hu).of_le le)
  exact (tendsCAt_fst.prodMk tv).andThen (h.vary_W t hm)

lemma vary_f {a} (ha : ‖b.N (D₀ e) (axis a)‖ ≤ b.p.d.S) :
    TendsCAt (m+20 : ℕ) l (fun i z => b.f (D i z.1) z.2)
      (fun z => b.f (D₀ z.1) z.2) (e, a) :=
  (((tendsCAt_fst (p := (e,a))).prodMk
    (tendsCAt_snd.andThen axisL.contDiff.contDiffAt.tendsCAt)).andThen
    (h.vary_step t hm ha)).fst.fst

end

lemma persists (h : b.Tuned (D₀ e)) (t : Motion 24 l D D₀ e) :
    ∀ᶠ i in l ×ˢ 𝓝 e, b.Tuned (D i.1 i.2) :=
  ((h.pass.persists t).and (h.vary_anchor (m := 0) t b.p.d.base).1).mono
    fun _ hi => ⟨hi.1, hi.2⟩

end Tuned
end

namespace Tuned
variable {b D} (h : b.Tuned D) {u : BP}
include h

lemma cd_coords {x} (hx : x ∈ b.p.domain) : ContDiffAt ℝ 20 (b.coords D) x :=
  (freeze (vary_coords (m := 0) (D₀ := fun _ => D) h h.pass.clear.still b.p.d.base hx)).contDiffAt

lemma cd_ray (hu : ‖b.N D u‖ ≤ b.p.d.S) : ContDiffAt ℝ 20 (b.ray D) u :=
  (freeze (vary_ray (m := 0) (D₀ := fun _ => D) h h.pass.clear.still b.p.d.base hu)).contDiffAt

lemma cd_gauge (hu : ‖b.N D u‖ ≤ b.p.d.S) : ContDiffAt ℝ 20 (b.gauge D) u :=
  (freeze (vary_gauge (m := 0) (D₀ := fun _ => D) h h.pass.clear.still b.p.d.base hu)).contDiffAt

lemma cd_step (hu : ‖b.N D u‖ ≤ b.p.d.S) : ContDiffAt ℝ 20 (b.step D) u :=
  (freeze (vary_step (m := 0) (D₀ := fun _ => D) h h.pass.clear.still b.p.d.base hu)).contDiffAt

lemma zero : ‖b.N D 0‖ < b.p.d.S := by simpa [N_zero] using h.anchor_mem

lemma cd_f : ContDiffAt ℝ 20 (b.f D) 0 :=
  ((h.cd_step (u := axis 0) h.zero.le).comp 0 (show ContDiffAt ℝ 20 axis 0 from
    axisL.contDiff.contDiffAt)).fst.fst

end Tuned

end Panel

/-! ## Final choices and tests -/

structure Recipe where
  b : Panel
  q : Dial
  outer : ℝ
  n : ℕ
  depth : b.p.d.c.k = n+22
  dial : q.Works n
  lt : q.input < outer

namespace Recipe

variable (r : Recipe)

def chart (D : System) : Chart where
  coords := r.b.coords D
  ray := r.b.ray D
  step := r.b.step D
  gauge := r.b.gauge D
  clock := r.q.clock (r.b.f D)

def win : Window where
  domain := r.b.p.domain
  outer := r.outer
  r := r.q.r
  bound := r.q.r
  z := r.b.p.z
  tests := r.b.p.d.tests

def Curved (f : ℝ → ℝ) (a : ℝ) : Prop :=
  1/2 < deriv f a ∧ deriv (deriv f) a < -1

lemma Curved.persists {f a} (h : Curved f a) {F : I → ℝ → ℝ} (t : TendsCAt 20 l F f a) :
    ∀ᶠ i in l ×ˢ 𝓝 a, Curved (F i.1) i.2 := by
  have t₁ := variation_deriv t (n := 1) (by decide)
  have t₂ := variation_deriv t₁ (n := 0) (by decide)
  exact (t₁.tendsto.eventually (lt_mem_nhds h.1)).and
    (t₂.tendsto.eventually (gt_mem_nhds h.2))

structure Tests (D : System) : Prop where
  tuned : r.b.Tuned D
  fits {u} : ‖u‖ ≤ r.outer → ‖r.b.N D u‖ < r.b.p.d.S
  smaller {u} : ‖u‖ ≤ r.q.r → ‖r.b.step D u‖ < r.outer
  curved {a} : |a| ≤ r.q.r → Curved (r.b.f D) a
  clock : r.q.accepts (r.b.f D)

structure Admits (G : Datum) : Prop where
  stage : r.b.p.accepts G
  tests : r.Tests (r.b.p.D G)

def kit : Kit where
  input := r.b.p.s.input
  accepts := r.Admits
  win := r.win
  chart G := r.chart (r.b.p.D G)

lemma larger : r.q.r < r.outer := r.dial.lt.trans r.lt

namespace Tests

variable {r}

lemma small {D} (h : r.Tests D) {u} (hu : ‖u‖ ≤ r.q.r) :
    ‖r.b.N D u‖ ≤ r.b.p.d.S :=
  (h.fits (hu.trans r.larger.le)).le

section

variable {D : I → E → System} {D₀ : E → System} {e} [CompleteSpace E]

lemma persists (h : r.Tests (D₀ e)) (t : Motion 24 l D D₀ e) :
    ∀ᶠ i in l ×ˢ 𝓝 e, r.Tests (D i.1 i.2) := by
  have tu := h.tuned.persists t
  have hf : ∀ᶠ i in l ×ˢ 𝓝 e, ∀ u, ‖u‖ ≤ r.outer → ‖r.b.N (D i.1 i.2) u‖ < r.b.p.d.S :=
    (compact_disk _).eventually_all fun u hu =>
      (freeze (h.tuned.vary_N (m := 0) t r.b.p.d.base)).tendsto.norm.eventually
        (gt_mem_nhds (h.fits hu))
  have hs : ∀ᶠ i in l ×ˢ 𝓝 e, ∀ u, ‖u‖ ≤ r.q.r → ‖r.b.step (D i.1 i.2) u‖ < r.outer :=
    (compact_disk _).eventually_all fun u hu =>
      let ts := freeze (h.tuned.vary_step (m := 0) t r.b.p.d.base (h.small hu))
      ts.tendsto.norm.eventually (gt_mem_nhds (h.smaller hu))
  have tf : TendsCOn 20 (l ×ˢ 𝓝 e) (fun i => r.b.f (D i.1 i.2)) (r.b.f (D₀ e)) r.q.domain := by
    intro a ha
    have ha : ‖axis a‖ ≤ r.outer := by rw [norm_axis]; exact (abs_le.mpr ha).trans r.lt.le
    exact freeze (h.tuned.vary_f (m := 0) t r.b.p.d.base (h.fits ha).le)
  have hc : ∀ᶠ i in l ×ˢ 𝓝 e, ∀ a, |a| ≤ r.q.r → Curved (r.b.f (D i.1 i.2)) a :=
    (compact_disk _).eventually_all fun a ha =>
      (h.curved ha).persists (tf _ (abs_le.mp (ha.trans r.dial.lt.le)))
  have hq := r.dial.accepts h.clock tf (tu.mono fun _ hi => hi.normal)
  filter_upwards [tu, hf, hs, hc, hq] with i hi hf hs hc hq
  exact ⟨hi, hf _, hs _, hc _, hq⟩

lemma variation {m : ℕ} (h : r.Tests (D₀ e)) (t : Motion (m+24) l D D₀ e) (hm : m ≤ r.n) :
    TendsChartAt m r.win l (fun i y => r.chart (D i y)) (fun y => r.chart (D₀ y)) e := by
  have hk : m+22 ≤ r.b.p.d.c.k := by rw [r.depth]; omega
  have hle : (m:ℕ∞ω) ≤ ↑(m+20 : ℕ) := Nat.cast_le.mpr (by omega)
  refine ⟨fun _ hx => (h.tuned.vary_coords t hk hx).of_le hle,
    fun _ hu => (h.tuned.vary_ray t hk (h.fits hu).le).of_le hle,
    fun _ hu => (h.tuned.vary_step t hk (h.small hu)).of_le hle,
    fun _ hu => (h.tuned.vary_gauge t hk (h.fits hu).le).of_le hle, ?_⟩
  have t' := t.of_le (show 24 ≤ m+24 by omega)
  have t₀ : Motion 24 (pure ()) (fun _ => D₀) D₀ e :=
    ⟨fun u hu => (t'.step u hu).contDiffAt.tendsCAt, t'.block.contDiffAt.tendsCAt⟩
  intro s σ σ₀ a x hs hn ht ho
  refine r.dial.regular (F := fun i y => r.b.f (D i y)) (f := fun y => r.b.f (D₀ y)) hm ?_
    ((mem_pure.mp (h.persists t₀).curry).mono fun _ hi => hi.clock)
    ((h.persists t').mono fun _ hi => hi.clock) hs hn ht ho
  intro z hz
  have hz : ‖axis z‖ ≤ r.outer := by rw [norm_axis]; exact (abs_le.mpr hz).trans r.lt.le
  exact h.tuned.vary_f t hk (h.fits hz).le

end

variable {D : System} (h : r.Tests D)
include h

lemma clock_laws : r.q.Laws (r.b.f D) := r.dial.laws h.clock

lemma clock_chart : (r.chart D).ClockLaws r.win := by
  have c := h.clock_laws
  exact ⟨c.abel, c.slip, c.slope, c.zero_slope, fun s => ⟨_, c.asymptote s⟩⟩

lemma reg : (r.chart D).IsReg r.win :=
  ⟨fun _ hx => (h.tuned.cd_coords hx).of_le (by decide),
    fun _ hu => (h.tuned.cd_ray (h.fits hu).le).of_le (by decide),
    fun _ hu => (h.tuned.cd_step (h.small hu)).of_le (by decide),
    fun _ hu => (h.tuned.cd_gauge (h.fits hu).le).of_le (by decide),
    h.clock_laws.cd⟩

lemma axial {a} (ha : |a| ≤ r.q.r) : |r.b.scalar D a| ≤ r.b.p.d.S := by
  have := h.small (u := axis a) (by rwa [norm_axis])
  rwa [r.b.N_axis, norm_axis] at this

lemma blocks :
    Hyperbolic (r.chart D).blocks ∧ (r.chart D).blocks ∈ interior r.win.tests := by
  have hs := h.tuned.slope h.tuned.zero.le
  rw [Rail.chart_blocks _ ((h.tuned.cd_step h.tuned.zero.le).differentiableAt (by decide))]
  exact ⟨hs.hyper, hs.test⟩

end Tests

/-! ## Chart laws -/

namespace Admits

variable {r} {G} (h : r.Admits G) {u : BP}

local notation "D" => r.b.p.D G

include h

lemma pair_ray (hu : ‖u‖ ≤ r.q.r) (v) :
    pair (r.b.ray D u) (fderiv ℝ (r.b.ray D) u v) =
      r.b.scale D * pair (r.b.p.ray D (r.b.N D u))
        (fderiv ℝ (r.b.p.ray D) (r.b.N D u) v) := by
  have hd := (h.stage.cd_ray (h.tests.small hu)).differentiableAt (by decide)
  rw [Panel.ray, (hd.hasFDerivAt.comp u (r.b.has_N D u)).fderiv]
  change cov _ (fderiv ℝ (r.b.p.ray D) (r.b.N D u) (r.b.scale D • v)) = _
  rw [map_smul, map_smul]; rfl

lemma affine {a} (ha : |a| ≤ r.q.r) :
    r.b.p.z (r.b.ray D (axis a)) =
      r.b.p.z (r.b.ray D (axis 0)) + (r.b.p.s.size * r.b.scale D) * a := by
  have hz := h.tests.axial (a := 0) (by simpa using r.dial.pos.le)
  simp only [Panel.ray, Function.comp_apply, Panel.N_axis]
  rw [h.stage.z_ray (h.tests.axial ha), h.stage.z_ray hz,
    Panel.scalar_zero, Panel.scalar, mul_add, ← add_assoc, mul_assoc]

lemma dynamics : (r.chart D).Dynamics r.win := by
  have ht := h.tests.tuned
  refine ⟨fun {u} hu => ?_, ⟨_, mul_pos r.b.p.pos ht.pos, fun _ => h.affine⟩,
    ht.normal.1, ht.normal.2, fun ha => ?_, ?_,
    h.tests.blocks.1, h.tests.blocks.2, fun _ hu => (ht.slope (h.tests.small hu)).jac⟩
  · change 0 < pair (r.b.ray D u) (fderiv ℝ (r.b.ray D) u longitudinal)
    rw [h.pair_ray hu]
    exact mul_pos ht.pos (h.stage.coor (h.tests.small hu))
  · exact ⟨(h.tests.curved ha).1.le, (h.tests.curved ha).2.le⟩
  · exact ⟨_, r.b.p.d.rates.rate, fun _ hu => ht.transverse (h.tests.small hu)⟩

lemma spin {s a v} (hw : ‖wing s a v‖ ≤ r.q.r) :
    (r.chart D).spin G (wing s a v) =
      ((D).F (r.b.p.d.X D (axis (r.b.scalar D a)))).2 := by
  let w := wing s a v
  change r.b.p.d.gauge D (r.b.N D w) +
      turn G (r.b.p.ray D (r.b.N D w)) -
      r.b.p.d.gauge D (r.b.N D (r.b.step D w)) = _
  have hu := h.tests.small hw
  rw [(h.stage.ret_step hu).2, h.tests.tuned.N_step]
  unfold w
  rw [Panel.N_wing]
  rw [Panel.N_wing] at hu
  exact (h.stage.pass.wing_step hu).2

lemma wings (hc : ∀ x ∈ r.kit.input, ContactAt (ret G) x) :
    (r.chart D).WingLaws r.win G := by
  refine ⟨fun hw => h.tests.tuned.wing_step (h.tests.small hw), ?_, ?_⟩
  · intro s a v hw w
    have hu := h.tests.small hw
    change pair (r.b.ray D (wing s a v)) (fderiv ℝ (r.b.ray D) _ _) = 0
    rw [h.pair_ray hw, Panel.N_wing]
    rw [Panel.N_wing] at hu
    rw [h.stage.legend hc hu w, mul_zero]
  · intro s a v hw
    rw [h.spin hw, ← wing_zero s a]
    rw [norm_wing] at hw
    exact (h.spin (v := 0) (by rw [wing_zero, norm_axis]; exact (le_max_left ..).trans hw)).symm

lemma left {x} (hx : x ∈ r.b.p.domain) : r.b.ray D (r.b.coords D x) = x := by
  simp only [Panel.ray, Panel.coords, Function.comp_apply, h.tests.tuned.N_W]
  exact h.stage.left hx

lemma right (hu : ‖u‖ ≤ r.outer) :
    r.b.ray D u ∈ r.b.p.domain ∧ r.b.coords D (r.b.ray D u) = u := by
  obtain ⟨hx, he⟩ := h.stage.right (h.tests.fits hu).le
  exact ⟨hx, (congrArg (r.b.W D) he).trans (h.tests.tuned.W_N _)⟩

lemma ret_step (hu : ‖u‖ ≤ r.q.r) : ret G (r.b.ray D u) = r.b.ray D (r.b.step D u) := by
  simp only [Panel.ray, Function.comp_apply, h.tests.tuned.N_step]
  exact (h.stage.ret_step (h.tests.small hu)).1

lemma valid (hc : ∀ x ∈ r.kit.input, ContactAt (ret G) x) :
    Valid r.win G (r.chart D) :=
  ⟨r.b.p.open_domain, r.dial.pos, r.larger, r.dial.pos, h.tests.reg,
    fun _ => h.left, h.right, fun hu => ⟨h.tests.smaller hu, h.ret_step hu⟩,
    h.dynamics, h.wings hc, h.tests.clock_chart⟩

lemma persists {F : I → Datum} (t : TendsCOn 24 l F G r.kit.input) :
    ∀ᶠ i in l, r.Admits (F i) := by
  have m := (Drift.still.wind r.b.p.pos h.stage.seed.light.level t).motion
  have tt := (tendsto_id.prodMk tendsto_const_nhds).eventually
    (h.tests.persists (D₀ := fun _ => r.b.p.D G) m)
  exact ((h.stage.persists t).and tt).mono fun _ hi => ⟨hi.1, hi.2⟩

end Admits

lemma local_kit {G G'} (he : EqOn G G' r.kit.input) :
    (r.kit.accepts G ↔ r.kit.accepts G') ∧ r.kit.chart G = r.kit.chart G' := by
  obtain ⟨he, ha⟩ := r.b.p.local_stage he
  refine ⟨⟨?_, ?_⟩, congrArg r.chart he⟩
  · rintro ⟨h, ht⟩
    exact ⟨ha.mp h, by rwa [← he]⟩
  · rintro ⟨h, ht⟩
    exact ⟨ha.mpr h, by rwa [he]⟩

lemma works : Works r.n r.kit := by
  refine ⟨r.b.p.s.compact, r.b.p.subset, ?_,
    fun he => (r.local_kit he).2, fun h => Admits.valid h, ?_⟩
  · intro _ _ _ _ h t
    exact Admits.persists h (fun x hx => (t x hx).of_le (by decide))
  · intro I E _ _ _ m l F F₀ e hm h t
    change r.Admits _ at h
    have hle : ((m+24 : ℕ) : ℕ∞ω) ≤ m+50 := by norm_cast; omega
    have tm := r.b.p.motion (F := F) (F₀ := F₀) h.stage (fun x hx => (t x hx).of_le hle)
    exact h.tests.variation (D₀ := fun y => r.b.p.D (F₀ y)) tm hm

end Recipe

/-! ## Final construction -/

lemma Panel.build {p : Stage} {D x t} (h : p.d.Pass D) (ht : p.Tip D x t) :
    ∃ b : Panel, b.p = p ∧ b.Tuned D ∧ b.ray D 0 = x ∧ b.step D 0 = 0 := by
  have hz := (h.cd_core ht.small.le).derivWithin (m := 1) (by decide)
  have h₁ := (continuous_abs.tendsto t).eventually (gt_mem_nhds ht.small)
  have h₂ := (hz.derivWithin (m := 0) le_rfl).continuousAt.eventually (gt_mem_nhds ht.bends)
  obtain ⟨s, hs, he⟩ := Selector.exists_of_mem (h₁.and h₂)
  let b : Panel := ⟨p, s, fun _ ha => (he ha).1⟩
  have hu : b.Tuned D := ⟨h, fun _ ha => (he ha).2, t, hs, ht.slope⟩
  have ha : b.anchor D = t := (hu.locked.unique (s.subset hs) ht.slope).symm
  have hz : b.N D 0 = axis t := by rw [N_zero, ha]
  have hfix : p.d.step D (axis t) = axis t := by
    rw [h.axis_step ht.small.le, ← h.core ht.small.le, ht.fixed]
  refine ⟨b, rfl, hu, (congrArg (p.ray D) hz).trans ht.center, ?_⟩
  change b.W D (p.d.step D (b.N D 0)) = 0
  rw [hz, hfix, ← hz, hu.W_N]

lemma Recipe.build [DialRecipe] [DialAPI]
    (n : ℕ) {stamp} (hr : Rich stamp)
    {G : Datum} {x w U} (hu : U ∈ 𝓝 x) (hg : ContDiffAt ℝ 25 G x)
    (hb : Bridge w (ret G) x) :
    ∃ r : Recipe, r.n = n ∧ stamp r.b.p.s ∧ DialRecipe.ready r.q ∧
      r.kit.input ⊆ U ∧ r.kit.win.tests = w ∧ r.kit.accepts G ∧
      (r.kit.chart G).ray 0 = x ∧ (r.kit.chart G).d = 0 := by
  obtain ⟨p, hk, hw, hs, hi, hp, t, ht⟩ := Stage.build n hr hu hg hb
  obtain ⟨b, rfl, ht, hx, hz⟩ := Panel.build hp.pass ht
  let D := b.p.D G
  obtain ⟨o, ho, _, hfit⟩ := exists_radius
    ((b.has_N D 0).continuousAt.norm.eventually (gt_mem_nhds ht.zero)) zero_lt_one
  have hz' : ‖b.step D 0‖ < o := by rw [hz, norm_zero]; exact ho
  obtain ⟨a, ha, ha', hstep⟩ := exists_radius
    ((ht.cd_step ht.zero.le).continuousAt.norm.eventually (gt_mem_nhds hz')) ho
  have hc : Curved (b.f (b.p.D G)) 0 := by
    rw [Curved, ht.normal.1, ht.normal.2]
    norm_num
  obtain ⟨c, hc, hc', hcurve⟩ := exists_radius
    (mem_pure.mp (hc.persists (l := pure ()) ht.cd_f.tendsCAt).curry) ha
  obtain ⟨q, hq, hqr, hqi, hqa⟩ := DialAPI.make n hc ht.cd_f ht.normal
  let r : Recipe := ⟨b, q, o, n, hk, hq, hqi.trans_lt (hc'.trans ha')⟩
  have hsmall : q.r ≤ c := hq.lt.le.trans hqi
  have had : r.Admits G :=
    ⟨hp, ht, hfit _, fun hu => hstep _ (hu.trans (hsmall.trans hc'.le)),
      fun ha => hcurve _ (ha.trans hsmall), hqa⟩
  exact ⟨r, rfl, hs, hqr, hi, hw, had, hx, congrArg (fun u => u.1.1) hz⟩

/-- The extra data, up to choice of zoom parameters. (We won't actually
need this field; the later complexity results start directly with
`Recipe.build`, also requesting parameters in an explicit dense set.) -/
@[instance_reducible]
def technique [DialRecipe] : Technique where
  ready k := ∃ r : Recipe, k = r.kit ∧ DialRecipe.ready r.q

theorem chartAPI [DialRecipe] [DialAPI] : @ChartAPI technique := by
  let := technique
  constructor
  intro n w G x U hu hg _ hb
  obtain ⟨r, rfl, _, hr, hi, hw, ha, hx, hd⟩ :=
    Recipe.build n rich_all hu (hg.of_le (by decide)) hb
  exact ⟨_, r.works, ⟨r, rfl, hr⟩, hi, hw, ha, hx, hd⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Make.technique SmoothBranching.Hb.Make.chartAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make
