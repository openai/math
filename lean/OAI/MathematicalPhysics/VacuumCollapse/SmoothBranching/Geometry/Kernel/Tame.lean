module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# Tame operations

For slow quantities (frame, chart coefficients, densities) we'll
often need smoothness and estimates for jets. The same operations
are also used in the sample-array calculus for fast quantities.

* `Touch`: two points with negligible difference
* `Tame`: smooth with bounded jets, at the given point and all touching points
* `Slow`: controlled jets on a prescribed neighborhood
* `Window`: estimating widths and densities
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

variable {E F G H : Type}
  [NormedAddCommGroup E]
  [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {B : Budget}

/-! ## Touching -/

structure Touch (B : Budget) (x y : Hy E) : Prop where
  small : ‖x - y‖ ≺[B] 1

namespace Touch

variable {x y z : Hy E}

lemma refl (x : Hy E) : Touch B x x := ⟨by simp only [sub_self, norm_zero]; ugrow []⟩

lemma rfl : Touch B x x := refl _

lemma symm (h : Touch B x y) : Touch B y x :=
  ⟨by simpa only [norm_sub_rev] using h.small⟩

lemma trans (h : Touch B x y) (g : Touch B y z) : Touch B x z := by
  have : ‖(x-y) + (y-z)‖ ≺[B] 1 := by vgrow [h.small, g.small]
  exact ⟨by simpa only [sub_add_sub_cancel] using this⟩

lemma of_eq (h : Ev (x = y)) : Touch B x y :=
  ⟨by ugrow [show Ev (‖x-y‖ = 0) from h.mono fun e => by rw [e, sub_self, norm_zero]]⟩

lemma norm (h : Touch B x y) : ‖x‖ - ‖y‖ ≺[B] 1 := by
  ugrow [h.small, show Ev (|‖x‖-‖y‖| ≤ ‖x-y‖) from .of_forall (abs_norm_sub_norm_le ..)]

lemma bound (h : Touch B x y) (hy : ‖y‖ ≲[B] 1) : ‖x‖ ≲[B] 1 := by
  ugrow [h.norm, hy]

lemma order (h : Touch B x y) (hy : ‖y‖ ≐[B] 1) : ‖x‖ ≐[B] 1 := by
  ugrow [h.norm, hy]

lemma prod {u v : Hy F} (h : Touch B x y) (g : Touch B u v) :
    Touch B (x,u) (y,v) :=
  ⟨show ‖(x-y, u-v)‖ ≺[B] 1 by vgrow [h.small, g.small]⟩

lemma scalar {x y : Hy ℝ} (h : Touch B x y) : x-y ≺[B] 1 := by
  vgrow [h.small]

lemma positive {x y : Hy ℝ} (h : Touch B x y) (hp : Ev (0 < y)) (hy : 1 ≲[B] y) :
    Ev (0 < x) := by
  ugrow [hp, hy, h.scalar]

end Touch

/-! ## Tame operations -/

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

structure Tame (B : Budget) (f : Hy (E → F)) (x : Hy E) : Prop where
  around : ∀ {y : Hy E}, Touch B y x → SmoothJetAt B 1 f y

namespace Tame

variable {f g : Hy (E → F)} {x y : Hy E}

lemma jet (h : Tame B f x) (n : ℕ) : JetAt B n 1 f x :=
  (h.around .rfl).jet n

lemma val (h : Tame B f x) : ‖f x‖ ≲[B] 1 := (h.around .rfl).val

lemma cd (h : Tame B f x) : Ev (ContDiffAt ℝ ∞ f x) := (h.around .rfl).sm

lemma move (h : Tame B f x) (hy : Touch B y x) : Tame B f y :=
  ⟨fun hz => h.around (hz.trans hy)⟩

lemma lip (h : Tame B f x) (hy : Touch B y x) :
    ‖f y - f x‖ ≲[B] ‖y-x‖ := by
  simpa only [one_mul] using mean_jet (y := y) (x := x)
    (fun _ hz => (h.move ⟨by ugrow [hz, hy.small]⟩).jet 1)

lemma touch (h : Tame B f x) (hy : Touch B y x) : Touch B (f y) (f x) :=
  ⟨by ugrow [h.lip hy, hy.small]⟩

lemma congr (h : Tame B f x) (he : Ev (g = f)) : Tame B g x where
  around hy := (h.around hy).congr (he.mono fun e => by rw [e])

lemma const {c : Hy F} (hc : ‖c‖ ≲[B] 1) :
    Tame B (fun _ => c) x := ⟨fun _ => .const hc⟩

lemma fixed (c : F) : Tame B (fun _ => c) x := const (.const _)

lemma id (hx : ‖x‖ ≲[B] 1) : Tame B (fun y => y) x :=
  ⟨fun hy => .id (hy.bound hx)⟩

lemma comp {g : Hy (F → G)} (hg : Tame B g (f x)) (hf : Tame B f x) :
    Tame B (fun y => g (f y)) x where
  around hy := (hf.around hy).comp_left (hg.around (hf.touch hy))

lemma deriv (h : Tame B f x) : Tame B (fderiv ℝ f) x where
  around hy := (h.around hy).fderiv

lemma map (L : F →L[ℝ] G) (h : Tame B f x) :
    Tame B (fun y => L (f y)) x where
  around hy := (h.around hy).map L

lemma pair (hf : Tame B f x) {g : Hy (E → G)} (hg : Tame B g x) :
    Tame B (fun y => (f y, g y)) x where
  around hy := (hf.around hy).prodMk (hg.around hy)

lemma fst {f : Hy (E → F × G)} (h : Tame B f x) :
    Tame B (fun y => (f y).1) x :=
  h.map (ContinuousLinearMap.fst ..)

lemma snd {f : Hy (E → F × G)} (h : Tame B f x) :
    Tame B (fun y => (f y).2) x :=
  h.map (ContinuousLinearMap.snd ..)

lemma pi {ι : Type} [Fintype ι] {f : Hy (E → ι → F)}
    (h : ∀ i, Tame B (fun y => f y i) x) : Tame B f x where
  around hy := .pi fun i => (h i).around hy

lemma apply {ι : Type} [Fintype ι] {f : Hy (E → ι → F)}
    (h : Tame B f x) (i : ι) : Tame B (fun y => f y i) x :=
  h.map (ContinuousLinearMap.proj i)

lemma neg (h : Tame B f x) : Tame B (fun y => -f y) x where
  around hy := (h.around hy).neg

lemma add (hf : Tame B f x) (hg : Tame B g x) :
    Tame B (fun y => f y + g y) x where
  around hy := (hf.around hy).add (hg.around hy)

lemma sub (hf : Tame B f x) (hg : Tame B g x) :
    Tame B (fun y => f y - g y) x where
  around hy := (hf.around hy).sub (hg.around hy)

lemma sum {ι : Type} (s : Finset ι) (f : Hy (ι → E → F))
    (h : ∀ i ∈ s, Tame B (f i) x) : Tame B (fun y => ∑ i ∈ s, f i y) x where
  around hy := .sum fun i hi => (h i hi).around hy

lemma bilin (C : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hf : Tame B f x) (hg : Tame B g x) : Tame B (fun y => C (f y) (g y)) x where
  around hy := ((hf.around hy).bilinear C (hg.around hy)).mono (by ugrow [])

lemma clm_apply {f : Hy (E → F →L[ℝ] G)}
    (hf : Tame B f x) (hg : Tame B g x) :
    Tame B (fun y => f y (g y)) x :=
  hf.bilin (ContinuousLinearMap.id ..) hg

lemma smul {f : Hy (E → ℝ)} (hf : Tame B f x) (hg : Tame B g x) :
    Tame B (fun y => f y • g y) x :=
  hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hg

section Scalar

variable {f g : Hy (E → ℝ)}

lemma scalar (h : Tame B f x) : f x ≲[B] 1 := by vgrow [h.val]

lemma mul (hf : Tame B f x) (hg : Tame B g x) :
    Tame B (fun y => f y * g y) x :=
  hf.smul hg

lemma inv (hf : Tame B f x) (hx : 1 ≲[B] f x) :
    Tame B (fun y => (f y)⁻¹) x where
  around {y} hy := by
    have : 1 ≲[B] ‖f y‖ := by vgrow [hx, (hf.touch hy).scalar]
    exact ((hf.around hy).inv (by ugrow [this]) this).mono (by ugrow [])

lemma div (hf : Tame B f x) (hg : Tame B g x) (hx : 1 ≲[B] g x) :
    Tame B (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hx)

lemma pow (hf : Tame B f x) (n : ℕ) : Tame B (fun y => f y ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact fixed _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma prod {ι : Type} (s : Finset ι) (f : Hy (ι → E → ℝ))
    (h : ∀ i ∈ s, Tame B (f i) x) : Tame B (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact fixed _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Scalar

end Tame

/-! ### Stretch factors with varying powers -/

section

variable {n : ℕ} {x : Hy E} {a : Hy ℝ} {f : Hy (E → ℝ)}

private lemma normalize_jet (h : JetAt B n a f x) (hx : a ≲[B] f x) :
    JetAt B n 1 (fun y => (f x)⁻¹ * f y) x :=
  (h.const_smul (c := (f x)⁻¹) .rfl).mono (by ugrow [hx])

lemma log_jet (h : JetAt B n a f x) (hp : Ev (0 < f x)) (hx : a ≲[B] f x)
    (hl : Real.log (f x) ≲[B] 1) :
    JetAt B n 1 (fun y => Real.log (f y)) x := by
  have g : JetAt B n 1 Real.log ((f x)⁻¹ * f x) :=
    .of_compact (s := {1}) isCompact_singleton
      (by rintro _ rfl; exact contDiffAt_id.log one_ne_zero)
      (hp.mono fun hp => inv_mul_cancel₀ hp.ne')
  refine (((normalize_jet h hx).comp_left g (.const _)).add
    (.const (c := Real.log (f x)) (by vgrow [hl]))).congr ?_
  filter_upwards [h.cd, hp] with i h hp
  filter_upwards [h.continuousAt.eventually_ne hp.ne'] with y hy
  rw [Real.log_mul (inv_ne_zero hp.ne') hy, Real.log_inv]
  abel

lemma rpow_jet (h : JetAt B n a f x) (hp : Ev (0 < f x)) (hx : a ≲[B] f x)
    {t : Hy ℝ} (ht : Ev (t ∈ band)) :
    JetAt B n (f x ^ t) (fun y => f y ^ t) x := by
  have g : JetAt B n 1 (fun p : ℝ × ℝ => p.1 ^ p.2) ((f x)⁻¹ * f x, t) :=
    .of_compact (s := ({1}:Set ℝ) ×ˢ band) (isCompact_singleton.prod band_compact)
      (fun _ hp => contDiffAt_fst.rpow contDiffAt_snd (by rw [hp.1]; exact one_ne_zero))
      (by filter_upwards [hp, ht] with i hp ht using ⟨inv_mul_cancel₀ hp.ne', ht⟩)
  have j := ((normalize_jet h hx).prodMk (.const (c := t)
    (by vgrow [band_bound (B := B) ht]))).comp_left g (.const _)
  refine ((j.const_smul (c := f x ^ t) .rfl).mono (by ugrow [])).congr ?_
  filter_upwards [h.cd, hp] with i h hp
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  rw [smul_eq_mul, ← Real.mul_rpow hp.le (mul_nonneg (inv_nonneg.mpr hp.le) hy.le),
      mul_inv_cancel_left₀ hp.ne']

lemma sqrt_jet (h : JetAt B n 1 f x) (hp : Ev (0 < f x)) (hx : 1 ≲[B] f x) :
    JetAt B n 1 (fun y => Real.sqrt (f y)) x := by
  simp only [Real.sqrt_eq_rpow]
  exact (rpow_jet h hp hx (.of_forall (by intro; constructor <;> norm_num))).mono
    (by vgrow [h.val,hp])

lemma Tame.sqrt (h : Tame B f x) (hp : Ev (0 < f x)) (hx : 1 ≲[B] f x) :
    Tame B (fun y => Real.sqrt (f y)) x where
  around {y} hy := by
    have hp := (h.touch hy).positive hp hx
    exact ⟨fun k => sqrt_jet ((h.move hy).jet k) hp (by ugrow [hx, (h.touch hy).scalar]),
      fun _ => by filter_upwards [(h.move hy).cd, hp] with i h hp using h.sqrt hp.ne'⟩

lemma log_bound (hp : Ev (0 < a)) (ha : a ≐[B] 1) :
    Real.log a ≲[B] 1 := by
  have lo : Ev (-Real.log a ≤ a⁻¹ - 1) := hp.mono fun h => by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  ugrow [ha, lo, hp.mono Real.log_le_sub_one_of_pos]

lemma log_bound_of_same {r : Hy ℝ} (hp : Ev (0 < a)) (hr : Ev (0 < r)) (ha : a ≐[B] r)
    (hl : Real.log r ≲[B] 1) :
    Real.log a ≲[B] 1 := by
  have h := log_bound (a := a/r) (B := B) (by ugrow [hp,hr]) (by ugrow [ha,hp])
  have he : Ev (Real.log (a/r) = Real.log a - Real.log r) := by
    filter_upwards [hp,hr] with i ha hr using Real.log_div ha.ne' hr.ne'
  ugrow [h,he,hl]

lemma rpow_bound {t r : Hy ℝ} (ht : Ev (t ∈ band)) (hp : Ev (0 < a)) (hr : Ev (0 < r))
    (ha : a ≲[B] r) :
    a ^ t ≲[B] r ^ t := by
  have h : a ^ t / r ^ t ≲[B] max 1 (a/r) := by
    apply Budget.Bound.of_le (by ugrow [hp,hr])
    filter_upwards [ht,hp,hr] with i ht ha hr
    rw [← Real.div_rpow ha.le hr.le]
    rcases le_total (a/r) 1 with ho|ho
    · exact (Real.rpow_le_one (div_nonneg ha.le hr.le) ho ht.1).trans (le_max_left ..)
    · exact le_trans (by simpa using Real.rpow_le_rpow_of_exponent_le ho ht.2) (le_max_right ..)
  have h' : max 1 (a/r) ≲[B] 1 := .max .rfl (by ugrow [ha])
  ugrow [h,h',hr]

lemma rpow_same {t r : Hy ℝ} (ht : Ev (t ∈ band)) (hp : Ev (0 < a)) (hr : Ev (0 < r))
    (ha : a ≐[B] r) :
    a ^ t ≐[B] r ^ t :=
  ⟨rpow_bound ht hp hr ha.1, rpow_bound ht hr hp ha.2⟩

end

/-! ### Matrix operations -/

namespace Tame

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  {x : Hy E} {f : Hy (E → Matrix m n ℝ)}

lemma entries (h : ∀ i j, Tame B (fun y => f y i j) x) : Tame B f x :=
  pi fun i => pi (h i)

lemma entry (hf : Tame B f x) (i : m) (j : n) : Tame B (fun y => f y i j) x :=
  hf.map (entryL i j)

lemma transpose (hf : Tame B f x) : Tame B (fun y => (f y)ᵀ) x :=
  hf.map transposeL

lemma mmul {g : Hy (E → Matrix n p ℝ)} (hf : Tame B f x) (hg : Tame B g x) :
    Tame B (fun y => f y * g y) x :=
  hf.bilin matrixMulB hg

lemma mulVec {g : Hy (E → n → ℝ)} (hf : Tame B f x) (hg : Tame B g x) :
    Tame B (fun y => f y *ᵥ g y) x :=
  hf.bilin mulVecB hg

lemma dot {f g : Hy (E → n → ℝ)} (hf : Tame B f x) (hg : Tame B g x) :
    Tame B (fun y => f y ⬝ᵥ g y) x :=
  hf.bilin dotProductB hg

section

variable [DecidableEq n] {f : Hy (E → Matrix n n ℝ)}

lemma det (hf : Tame B f x) : Tame B (fun y => (f y).det) x := by
  simp only [Matrix.det_apply']
  exact sum _ _ fun σ _ => (fixed _).mul (prod _ _ fun i _ => hf.entry (σ i) i)

lemma adjugate (hf : Tame B f x) : Tame B (fun y => (f y).adjugate) x := by
  refine entries fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine det (entries fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : a = j
  · simp only [ite_eq_left h]; exact fixed _
  · simp only [ite_eq_right h]; exact hf.entry a b

lemma minv (hf : Tame B f x) (hd : 1 ≲[B] (f x).det) :
    Tame B (fun y => (f y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hf.det.inv hd).smul hf.adjugate

end

end Tame

lemma Tame.of_bounded [ProperSpace E] {f : E → F} (h : ContDiff ℝ ∞ f)
    {x : Hy E} {R : ℝ} (hx : Ev (‖x‖ ≤ R)) : Tame B f x where
  around {y} hy := by
    refine .of_compact (isCompact_closedBall (0:E) (1+R)) (fun _ _ => h.contDiffAt) ?_
    have : Ev (‖y-x‖ ≤ 1) := by ugrow [hy.small]
    filter_upwards [hx, this] with i hx hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hy hx)

/-! ## Slow functions

We also use quantities which are controlled only on one neighborhood
of prescribed radius (and to finite order, with weight).
-/

structure Rad (B : Budget) where
  r : Hy ℝ
  pos : Ev (0 < r)
  small : r ≺[B] 1

namespace Rad

omit [NormedSpace ℝ E] [NormedSpace ℝ F]

structure Close (R : Rad B) (x y : Hy E) : Prop where
  bound : ‖x-y‖ ≲[B] R.r

namespace Close

variable {R : Rad B} {x y z : Hy E}

lemma touch (h : R.Close x y) : Touch B x y :=
  ⟨by ugrow [h.bound, R.small]⟩

lemma rfl : R.Close x x :=
  ⟨by simp only [sub_self, norm_zero]; ugrow []⟩

lemma symm (h : R.Close x y) : R.Close y x :=
  ⟨by simpa only [norm_sub_rev] using h.bound⟩

lemma trans (h : R.Close x y) (g : R.Close y z) : R.Close x z := by
  have : ‖(x-y) + (y-z)‖ ≲[B] R.r := by vgrow [h.bound, g.bound]
  exact ⟨by simpa only [sub_add_sub_cancel] using this⟩

lemma zero (hx : ‖x‖ ≲[B] R.r) : R.Close x 0 :=
  ⟨by simpa only [sub_zero] using hx⟩

lemma bound_zero (hx : R.Close x 0) : ‖x‖ ≲[B] R.r := by
  simpa only [sub_zero] using hx.bound

lemma add (hx : ‖x‖ ≲[B] R.r) : R.Close (y+x) y :=
  ⟨by simpa using hx⟩

lemma prod (h : R.Close x y) {u v : Hy F} (g : R.Close u v) :
    R.Close (x,u) (y,v) :=
  ⟨show ‖(x-y,u-v)‖ ≲[B] R.r by vgrow [h.bound, g.bound]⟩

lemma fst {x y : Hy (E × F)} (h : R.Close x y) : R.Close x.1 y.1 :=
  ⟨show ‖(x-y).1‖ ≲[B] R.r by vgrow [h.bound]⟩

lemma snd {x y : Hy (E × F)} (h : R.Close x y) : R.Close x.2 y.2 :=
  ⟨show ‖(x-y).2‖ ≲[B] R.r by vgrow [h.bound]⟩

open Metric

lemma nhds (p : Hy (E → Prop)) (h : ∀ z : Hy E, R.Close z x → Ev (p z))
    (hy : R.Close y x) :
    Ev (∀ᶠ z in 𝓝 y, p z) := by
  have he : Ev (∀ z ∈ closedBall y R.r, p z) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => h z (.trans ⟨?_⟩ hy)
    vgrow [show Ev (dist z y ≤ R.r) from hz]
  filter_upwards [he, R.pos] with i he hr using mem_of_superset (closedBall_mem_nhds _ hr) he

end Close

end Rad

structure Slow (R : Rad B) (n : ℕ) (a : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop where
  jet : ∀ {y : Hy E}, R.Close y x → JetAt B n a f y

section

variable {n k : ℕ} {a b : Hy ℝ} {R : Rad B}

lemma compose_jet {f : Hy (E → F)} {x : Hy E} {c : Hy F} {g : Hy (F → G)}
    (hg : JetAt B n a g (f x)) (hf : JetAt B n 1 (fun y => f y - c) x) :
    JetAt B n a (fun y => g (f y)) x := by
  apply hg.comp_centered _ (.const _)
  simpa only [sub_sub_sub_cancel_right] using hf.sub (.const hf.val)

lemma offset_jet {x y : Hy E} (hy : ‖y-x‖ ≲[B] 1) :
    JetAt B n 1 (fun z => z-x) y := by
  simp only [← neg_add_eq_sub] at *
  exact JetAt.comp_add_left (f := fun z => z) (-x) (.id hy)

lemma Tame.slow {x : Hy E} {f : Hy (E → F)} (h : Tame B f x) :
    Slow R n 1 f x := ⟨fun hy => (h.move hy.touch).jet _⟩

namespace Slow

variable {x y : Hy E} {f g : Hy (E → F)}

lemma val (h : Slow R n a f x) : ‖f x‖ ≲[B] a := (h.jet .rfl).val

lemma cd (h : Slow R n a f x) : Ev (ContDiffAt ℝ n f x) := (h.jet .rfl).cd

lemma diff (h : Slow R n a f x) (hn : 1 ≤ n) : Ev (DifferentiableAt ℝ f x) :=
  h.cd.mono fun h => h.differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hn)

lemma move (h : Slow R n a f x) (hy : R.Close y x) : Slow R n a f y :=
  ⟨fun hz => h.jet (hz.trans hy)⟩

lemma cut (h : Slow R n a f x) (hk : k ≤ n) : Slow R k a f x :=
  ⟨fun hy => (h.jet hy).of_le (.of_forall hk)⟩

lemma mono (h : Slow R n a f x) (ha : a ≲[B] b) : Slow R n b f x :=
  ⟨fun hy => (h.jet hy).mono ha⟩

lemma congr (h : Slow R n a f x)
    (he : ∀ z : Hy E, R.Close z x → Ev (g z = f z)) :
    Slow R n a g x :=
  ⟨fun hy => (h.jet hy).congr (hy.nhds (fun z => g z = f z) he)⟩

lemma const {c : Hy F} (hc : ‖c‖ ≲[B] a) : Slow R n a (fun _ => c) x :=
  ⟨fun _ => .const hc⟩

lemma id (hx : ‖x‖ ≲[B] 1) : Slow R n 1 (fun y => y) x :=
  (Tame.id hx).slow

lemma offset : Slow R n 1 (fun y => y-x) x :=
  ⟨fun hy => offset_jet (by ugrow [hy.bound, R.small])⟩

lemma deriv (h : Slow R (n+1) a f x) : Slow R n a (fderiv ℝ f) x :=
  ⟨fun hy => (h.jet hy).fderiv⟩

lemma map (L : F →L[ℝ] G) (h : Slow R n a f x) :
    Slow R n a (fun y => L (f y)) x :=
  ⟨fun hy => (h.jet hy).map L⟩

lemma neg (h : Slow R n a f x) : Slow R n a (fun y => -f y) x :=
  ⟨fun hy => (h.jet hy).neg⟩

lemma add (hf : Slow R n a f x) (hg : Slow R n a g x) :
    Slow R n a (fun y => f y + g y) x :=
  ⟨fun hy => (hf.jet hy).add (hg.jet hy)⟩

lemma sub (hf : Slow R n a f x) (hg : Slow R n a g x) :
    Slow R n a (fun y => f y - g y) x :=
  ⟨fun hy => (hf.jet hy).sub (hg.jet hy)⟩

lemma prod {g : Hy (E → G)} (hf : Slow R n a f x) (hg : Slow R n a g x) :
    Slow R n a (fun y => (f y, g y)) x :=
  ⟨fun hy => (hf.jet hy).prodMk (hg.jet hy)⟩

lemma bilin (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hf : Slow R n a f x) (hg : Slow R n b g x) :
    Slow R n (a*b) (fun y => L (f y) (g y)) x :=
  ⟨fun hy => (hf.jet hy).bilinear L (hg.jet hy) (.const _)⟩

lemma smul {f : Hy (E → ℝ)} (hf : Slow R n a f x) (hg : Slow R n b g x) :
    Slow R n (a*b) (fun y => f y • g y) x :=
  hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hg

lemma mul {f g : Hy (E → ℝ)} (hf : Slow R n a f x) (hg : Slow R n b g x) :
    Slow R n (a*b) (fun y => f y * g y) x :=
  hf.smul hg

lemma apply {f : Hy (E → F →L[ℝ] G)}
    (hf : Slow R n a f x) (hg : Slow R n 1 g x) :
    Slow R n a (fun y => f y (g y)) x := by
  simpa only [mul_one, ContinuousLinearMap.id_apply] using hf.bilin (ContinuousLinearMap.id ..) hg

lemma fst {f : Hy (E → F × G)} (hf : Slow R n a f x) :
    Slow R n a (fun y => (f y).1) x :=
  hf.map (ContinuousLinearMap.fst ..)

lemma snd {f : Hy (E → F × G)} (hf : Slow R n a f x) :
    Slow R n a (fun y => (f y).2) x :=
  hf.map (ContinuousLinearMap.snd ..)

lemma lip (h : Slow R n a f x) (hn : 1 ≤ n) (hy : R.Close y x) :
    ‖f y - f x‖ ≲[B] a * ‖y-x‖ :=
  mean_jet fun _ hz => (h.cut hn).jet ⟨hz.trans hy.bound⟩

lemma close (h : Slow R n 1 f x) (hn : 1 ≤ n) (hy : R.Close y x) :
    R.Close (f y) (f x) :=
  ⟨by ugrow [h.lip hn hy, hy.bound]⟩

lemma close' {c : Hy F} (h : Slow R n 1 (fun y => f y - c) x)
    (hn : 1 ≤ n) (hy : R.Close y x) :
    R.Close (f y) (f x) :=
  ⟨by simpa only [sub_sub_sub_cancel_right] using (h.close hn hy).bound⟩

lemma comp {g : Hy (F → G)} (hg : Slow R n a g (f x))
    (hf : Slow R n 1 f x) (hn : 1 ≤ n) :
    Slow R n a (fun y => g (f y)) x :=
  ⟨fun hy => (hf.jet hy).comp_left (hg.jet (hf.close hn hy)) (.const _)⟩

lemma post {g : Hy (F → G)} (hf : Slow R n 1 f x)
    (hg : Tame B g (f x)) (hn : 1 ≤ n) :
    Slow R n 1 (fun y => g (f y)) x :=
  hg.slow.comp hf hn

lemma comp' {c : Hy F} {g : Hy (F → G)} (hg : Slow R n a g (f x))
    (hf : Slow R n 1 (fun y => f y - c) x) (hn : 1 ≤ n) :
    Slow R n a (fun y => g (f y)) x :=
  ⟨fun hy => compose_jet (hg.jet (hf.close' hn hy)) (hf.jet hy)⟩

lemma fst_pre {x : Hy (E × G)} (h : Slow R n a f x.1) :
    Slow R n a (fun y => f y.1) x where
  jet hy := compose_jet (h.jet hy.fst) ((Slow.offset (x := x)).fst.jet hy)

lemma snd_pre {x : Hy (G × E)} (h : Slow R n a f x.2) :
    Slow R n a (fun y => f y.2) x where
  jet hy := compose_jet (h.jet hy.snd) ((Slow.offset (x := x)).snd.jet hy)

end Slow

/-! ## Evaluation -/

open Hue

variable {P : Palette}

lemma Color.touch {f : Hy (Ω → E)} (h : Color P steady 1 f) (i j : Hy Ω) :
    Touch P.B (f i) (f j) :=
  ⟨by ugrow [h.diff i j]⟩

lemma Reg.post {f : Hy (Ω → E → F)} {g : Hy (F → G)}
    (hf : Reg P n steady 1 f)
    (hg : ∀ (i : Hy Ω) (x : Hy E), ‖x‖ ≲[P.B] 1 → Tame P.B g (f i x)) :
    Reg P n steady 1 (fun i x => g (f i x)) where
  jet i hx := (hf.jet i hx).comp_left ((hg i _ hx).jet n) (.const _)
  color hx := .of_steady (fun i => (hg i _ hx).val)
    (fun i j => .inr ((hg j _ hx).touch ((hf.color hx).touch i j)).small)

/-- Inputs attached to a center for the slow calculus. -/
structure Visit (P : Palette) (R : Rad P.B) (n : ℕ) (x : Hy F)
    (f : Hy (Ω → E → F)) : Prop where
  delta : Reg P n rough R.r (fun i y => f i y - x)

namespace Visit

variable {R : Rad P.B} {x : Hy F} {f : Hy (Ω → E → F)}

lemma close (h : Visit P R n x f) (i : Hy Ω) {y : Hy E} (hy : ‖y‖ ≲[P.B] 1) :
    R.Close (f i y) x :=
  ⟨h.delta.val i hy⟩

lemma cut (h : Visit P R n x f) (hk : k ≤ n) : Visit P R k x f :=
  ⟨h.delta.cut hk⟩

lemma zero {c : Hue} (h : Reg P n c R.r f) : Visit P R n 0 f :=
  ⟨by simpa only [sub_zero] using h.relax (le_rough c)⟩

lemma prod {z : Hy G} {g : Hy (Ω → E → G)}
    (hf : Visit P R n x f) (hg : Visit P R n z g) :
    Visit P R n (x,z) (fun i y => (f i y, g i y)) :=
  ⟨hf.delta.prod hg.delta⟩

lemma fst_pre (h : Visit P R n x f) :
    Visit P R n x (fun i (y : E × G) => f i y.1) :=
  ⟨h.delta.fst_pre⟩

lemma add {c : Hue} {g : Hy (Ω → E → F)}
    (hf : Visit P R n x f) (hg : Reg P n c R.r g) :
    Visit P R n x (fun i y => f i y + g i y) where
  delta := by
    simp only [add_sub_right_comm]
    exact hf.delta.add (hg.relax (le_rough c))

lemma const : Visit P R n x (fun _ (_ : E) => x) where
  delta := by simp only [sub_self]; exact .zero

end Visit

namespace Slow

variable {R : Rad P.B} {x : Hy F} {f : Hy (Ω → E → F)} {g : Hy (F → G)}

lemma eval (hg : Slow R n a g x) (hf : Visit P R n x f) (hn : 1 ≤ n) :
    Reg P n steady a (fun i y => g (f i y)) where
  jet i hy :=
    compose_jet (hg.jet (hf.close i hy)) ((hf.delta.jet i hy).mono (by ugrow [R.small]))
  color hy := (Color.const hg.val).near fun i => by
    ugrow [hg.lip hn (hf.close i hy), (hf.close i hy).touch.small]

end Slow

/-! ## FTC and Taylor under evaluations -/

variable {c : Hue}

lemma Reg.ftc [CompleteSpace F] {f : Hy (Ω → E → ℝ → F)} {g : Hy (Ω → E × ℝ → F)}
    (hg : Reg P n c a g)
    (hd : ∀ (i : Hy Ω) (z : Hy (E × ℝ)), ‖z‖ ≲[P.B] 1 →
      Ev (HasDerivAt (f i z.1) (g i z) z.2)) :
    Reg P n c a (fun i x => f i x 1 - f i x 0) := by
  refine (hg.integrate MeasureTheory.volume band_compact).congr fun i x hx => ?_
  have h : Ev (∀ t ∈ band, HasDerivAt (f i x) (g i (x,t)) t ∧
      ContinuousAt (fun u => g i (x,u)) t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have hz : ‖(x,t)‖ ≲[P.B] 1 := by vgrow [hx, band_bound (B := P.B) ht]
    filter_upwards [hd i _ hz, hg.cd i hz] with j d c
    exact ⟨d, c.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)⟩
  filter_upwards [h] with j h
  rw [band_interval]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (ContinuousOn.intervalIntegrable ?_)
  · rw [Set.uIcc_of_le zero_le_one]
    exact fun _ ht => (h _ ht).1
  · rw [Set.uIcc_of_le zero_le_one]
    exact fun _ ht => (h _ ht).2.continuousWithinAt

private lemma step (x v : E) (t : ℝ) : HasDerivAt (fun u => x + u • v) v t := by
  simpa using (((hasDerivAt_id' t).smul_const v).const_add x)

namespace Reg

lemma apply_left {f : Hy (Ω → E → F →L[ℝ] G)} {g : Hy (Ω → E → F)}
    (hf : Reg P n steady a f) (hg : Reg P n c b g) :
    Reg P n c (a*b) (fun i x => f i x (g i x)) :=
  hf.bilin_steady (ContinuousLinearMap.id ..) hg

lemma bilin_left {f : Hy (Ω → E → F)} {g : Hy (Ω → E → G)}
    (L : F →L[ℝ] G →L[ℝ] H) (hf : Reg P n steady 1 f) (hg : Reg P n c a g) :
    Reg P n c a (fun i x => L (f i x) (g i x)) := by
  simpa only [one_mul] using hf.bilin_steady L hg

lemma bilin_right {f : Hy (Ω → E → F)} {g : Hy (Ω → E → G)}
    (L : F →L[ℝ] G →L[ℝ] H) (hf : Reg P n c a f) (hg : Reg P n steady 1 g) :
    Reg P n c a (fun i x => L (f i x) (g i x)) :=
  hg.bilin_left L.flip hf

lemma left {f : Hy (Ω → E → ℝ)} {g : Hy (Ω → E → F)}
    (hf : Reg P n steady 1 f) (hg : Reg P n c a g) :
    Reg P n c a (fun i x => f i x • g i x) :=
  hf.bilin_left (ContinuousLinearMap.lsmul ℝ ℝ) hg

lemma along {f : Hy (Ω → E → F)} (hf : Reg P n c a f) :
    Reg P n c a (fun i (z : E × ℝ) => z.2 • f i z.1) :=
  self.snd.left hf.fst_pre

variable [CompleteSpace G] {g : Hy (F → G)} {f v : Hy (Ω → E → F)}

lemma increment_of_deriv (hv : Reg P n c b v)
    (hg : Reg P n steady a (fun i (z : E × ℝ) =>
      fderiv ℝ g (f i z.1 + z.2 • v i z.1)))
    (hd : ∀ (i : Hy Ω) (z : Hy (E × ℝ)), ‖z‖ ≲[P.B] 1 →
      Ev (DifferentiableAt ℝ g (f i z.1 + z.2 • v i z.1))) :
    Reg P n c (a*b) (fun i x => g (f i x + v i x) - g (f i x)) := by
  simpa only [one_smul, zero_smul, add_zero] using ftc
    (f := fun i x t => g (f i x + t • v i x))
    (hg.apply_left hv.fst_pre)
    (fun i z hz => (hd i z hz).mono fun h => h.hasFDerivAt.comp_hasDerivAt _ (step ..))

lemma increment (hf : Reg P n steady 1 f) (hv : Reg P n c b v) (hb : b ≺[P.B] 1)
    (hg : ∀ (i : Hy Ω) (x : Hy E), ‖x‖ ≲[P.B] 1 → Tame P.B g (f i x)) :
    Reg P n c b (fun i x => g (f i x + v i x) - g (f i x)) := by
  have h (i : Hy Ω) (z : Hy (E × ℝ)) (hz : ‖z‖ ≲[P.B] 1) :
      Tame P.B g (f i z.1 + z.2 • v i z.1) := by
    refine (hg i z.1 (by vgrow [hz])).move ⟨?_⟩
    simp only [add_sub_cancel_left]
    ugrow [hv.along.val i hz, hb]
  simpa only [one_mul] using hv.increment_of_deriv
    ((hf.fst_pre.add (hv.along.small (.inr hb))).post (fun i z hz => (h i z hz).deriv))
    (fun i z hz => (h i z hz).cd.mono fun h => h.differentiableAt (by simp))

end Reg

namespace Slow

variable {R : Rad P.B} {x : Hy F} {f v : Hy (Ω → E → F)} {g : Hy (F → G)}
    [CompleteSpace G]

lemma increment (hg : Slow R (n+1) a g x) (hn : 1 ≤ n)
    (hf : Visit P R n x f) (hv : Reg P n c b v) (hb : b ≲[P.B] R.r) :
    Reg P n c (a*b) (fun i y => g (f i y + v i y) - g (f i y)) := by
  have he := hf.fst_pre.add (hv.along.mono hb)
  exact hv.increment_of_deriv (hg.deriv.eval he hn)
    fun i z hz => (hg.move (he.close i hz)).diff (by omega)

lemma taylor (hg : Slow R (n+2) a g x) (hn : 1 ≤ n)
    (hf : Visit P R n x f) (hv : Reg P n steady b v) (hb : b ≲[P.B] R.r) :
    Reg P n steady (a*b^2) (fun i y =>
      g (f i y + v i y) - fderiv ℝ g (f i y) (v i y) - g (f i y)) := by
  have h := (hg.deriv.increment hn hf.fst_pre hv.along hb).apply_left hv.fst_pre
  have he := hf.fst_pre.add (hv.along.mono hb)
  simpa only [one_smul, zero_smul, add_zero, sub_zero, sq, mul_assoc] using
    h.ftc (f := fun i y t => g (f i y + t • v i y) - t • fderiv ℝ g (f i y) (v i y))
      (fun i z hz => by
        filter_upwards [(hg.move (he.close i hz)).diff (by omega)] with j hg
        refine (hg.hasFDerivAt.comp_hasDerivAt _ (step ..)).sub ?_
        simpa using ((hasDerivAt_id' z.2).smul_const (fderiv ℝ g (f i z.1) (v i z.1))))

end Slow

/-! ## Width estimates -/

/-- Wavelength or scale: small positive, with bounded logarithm. -/
structure Wavelength (B : Budget) (ε : Hy ℝ) : Prop where
  pos : Ev (0 < ε)
  small : ε ≺[B] 1
  log : Real.log ε ≲[B] 1

lemma Wavelength.lt {ε : Hy ℝ} (h : Wavelength B ε) : Ev (ε < 1) := by
  ugrow [h.small]

/-- A variable scale (or any slowly varying positive quantity). -/
structure Mellow (R : Rad B) (n : ℕ) (a : Hy ℝ) (e : Hy (E → ℝ)) (x : Hy E) : Prop where
  slow : Slow R n a e x
  pos : ∀ {y : Hy E}, R.Close y x → Ev (0 < e y)
  size : ∀ {y : Hy E}, R.Close y x → e y ≐[B] a

lemma inv_jet {f : Hy (E → ℝ)} {x : Hy E} (h : JetAt B n a f x) (hp : Ev (f x ≠ 0))
    (hx : a ≲[B] f x) :
    JetAt B n a⁻¹ (fun y => (f y)⁻¹) x := by
  have g := normalize_jet h hx
  have q : Ev ((f x)⁻¹ * f x = 1) := hp.mono inv_mul_cancel₀
  have w := (Tame.id (B := B) (x := (f x)⁻¹ * f x) (by vgrow [q])).inv (by ugrow [q])
  refine (((g.comp_left (w.jet n) (.const _)).const_smul
    (c := (f x)⁻¹) .rfl).mono (by vgrow [hp,hx,h.val])).congr ?_
  filter_upwards [hp] with i hp
  filter_upwards with y
  rw [smul_eq_mul, mul_inv, inv_inv, inv_mul_cancel_left₀ hp]

namespace Mellow

variable {x : Hy E} {e : Hy (E → ℝ)}

lemma cut (h : Mellow R n a e x) (hk : k ≤ n) : Mellow R k a e x :=
  ⟨h.slow.cut hk, h.pos, h.size⟩

lemma inv (h : Mellow R n a e x) :
    Mellow R n a⁻¹ (fun y => (e y)⁻¹) x where
  slow := ⟨fun hy => inv_jet (h.slow.jet hy) ((h.pos hy).mono fun h => h.ne') (h.size hy).2⟩
  pos hy := by ugrow [h.pos hy]
  size hy := by ugrow [h.pos hy, h.size hy]

lemma log (h : Mellow R n a e x) (ha : Wavelength B a) :
    Slow R n 1 (fun y => Real.log (e y)) x where
  jet hy := log_jet (h.slow.jet hy) (h.pos hy) (h.size hy).2
    (log_bound_of_same (h.pos hy) ha.pos (h.size hy) ha.log)

lemma rpow (h : Mellow R n a e x) (ha : Wavelength B a)
    {t : Hy ℝ} (ht : Ev (t ∈ band)) :
    Mellow R n (a ^ t) (fun y => (e y) ^ t) x where
  slow := ⟨fun hy => (rpow_jet (h.slow.jet hy) (h.pos hy) (h.size hy).2 ht).mono
    (rpow_bound ht (h.pos hy) ha.pos (h.size hy).1)⟩
  pos hy := by ugrow [h.pos hy]
  size hy := rpow_same ht (h.pos hy) ha.pos (h.size hy)

lemma fst_pre {x : Hy (E × F)} (h : Mellow R n a e x.1) :
    Mellow R n a (fun y => e y.1) x :=
  ⟨h.slow.fst_pre, fun hy => h.pos hy.fst, fun hy => h.size hy.fst⟩

end Mellow

open Flat (stretch)

structure StretchOK (B : Budget) (ε : Hy ℝ) (f : ℝ) (σ : Hy ℝ) : Prop where
  base : Wavelength B ε
  nonneg : 0 ≤ f
  lt : f < 1
  mem : Ev (σ ∈ band)

namespace StretchOK

variable {ε σ : Hy ℝ} {f : ℝ}

lemma exponent (h : StretchOK B ε f σ) : Ev (1 - f * σ ∈ band) :=
  h.mem.mono fun t =>
    ⟨sub_nonneg.mpr ((mul_le_of_le_one_right h.nonneg t.2).trans h.lt.le),
      sub_le_self _ (mul_nonneg h.nonneg t.1)⟩

lemma pos (h : StretchOK B ε f σ) : Ev (0 < stretch f ε σ) :=
  h.base.pos.mono fun hp => Flat.stretch_pos _ hp _

lemma lo (h : StretchOK B ε f σ) : ε ≲[B] stretch f ε σ := by
  apply Budget.Bound.of_le (by ugrow [h.base.pos])
  filter_upwards [h.base.pos, h.base.lt, h.exponent] with i hp hs he
  simpa only [stretch, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hs.le he.2

lemma hi (h : StretchOK B ε f σ) : stretch f ε σ ≲[B] ε ^ (1-f) := by
  apply Budget.Bound.of_le (by ugrow [h.pos])
  filter_upwards [h.base.pos, h.base.lt, h.mem] with i hp hs ht
  exact Real.rpow_le_rpow_of_exponent_ge hp hs.le
    (sub_le_sub_left (mul_le_of_le_one_right h.nonneg ht.2) 1)

lemma log (h : StretchOK B ε f σ) :
    Real.log (stretch f ε σ) ≲[B] 1 := by
  have he : Ev (Real.log (stretch f ε σ) = (1 - f * σ) * Real.log ε) :=
    h.base.pos.mono fun hp => Real.log_rpow hp _
  ugrow [he, band_bound (B := B) h.exponent, h.base.log]

variable {x : Hy E} {e : Hy (E → ℝ)}

lemma mellow (h : StretchOK B ε f σ) (he : Mellow R n ε e x) :
    Mellow R n (stretch f ε σ) (fun y => stretch f (e y) σ) x :=
  he.rpow h.base h.exponent

lemma width (h : StretchOK B ε f σ) (he : Mellow R n ε e x) :
    Slow R n (stretch f ε σ) (fun y => Flat.width f (e y) σ) x :=
  (h.mellow he).slow.sub (he.slow.mono h.lo)

lemma factor (h : StretchOK B ε f σ) (he : Mellow R n ε e x) :
    Slow R n (stretch f ε σ ^ 2) (fun y => Flat.factor f (e y) σ) x :=
  (((h.mellow he).slow.mul
    ((he.log h.base).mul (.const (Budget.Bound.const ‖-f‖)))).mul (h.width he)).mono
    (by ugrow [])

end StretchOK

end

/-! ### Window

Both widths, indexed by a point of the parameter square. Nominal
thickness d in the v-direction; b (between d and √d) in the three
transverse directions.
-/

open Flat (stretch Param square Shape)
open Flat.Shape

structure Window (B : Budget) (ε : Hy ℝ) where
  p : Hy Param
  wave : Wavelength B ε
  mem : Ev (p ∈ square)

variable {ε : Hy ℝ}

namespace Window

variable (W : Window B ε)

def d : Hy ℝ := stretch 0.8 ε W.p.1

def b : Hy ℝ := stretch 0.5 W.d W.p.2

lemma first : StretchOK B ε 0.8 W.p.1 :=
  ⟨W.wave, by norm_num, by norm_num, W.mem.mono fun h => h.1⟩

lemma d_pos : Ev (0 < W.d) := W.first.pos

lemma lo : ε ≲[B] W.d := W.first.lo

lemma hi : W.d ≲[B] ε ^ (0.2 : ℝ) := by
  rw [show (0.2 : ℝ) = 1 - 0.8 by norm_num]
  exact W.first.hi

lemma d_small : W.d ≺[B] 1 := by
  ugrow [W.hi, W.wave.small, W.wave.pos]

lemma second : StretchOK B W.d 0.5 W.p.2 :=
  ⟨⟨W.d_pos, W.d_small, W.first.log⟩, by norm_num, by norm_num, W.mem.mono fun h => h.2⟩

lemma b_pos : Ev (0 < W.b) := W.second.pos

lemma db : W.d ≲[B] W.b := W.second.lo

lemma bs : W.b ≲[B] Real.sqrt W.d := by
  simp only [Real.sqrt_eq_rpow, show (1/2 : ℝ) = 1 - 0.5 by norm_num]
  exact W.second.hi

lemma sq : W.b^2 ≲[B] W.d := by ugrow [W.bs,W.d_pos]

lemma root_hi : Real.sqrt W.d ≲[B] ε ^ (0.1 : ℝ) := by
  ugrow [W.hi,W.d_pos,W.wave.pos]

lemma top : W.b ≲[B] ε ^ (0.1 : ℝ) := W.bs.trans W.root_hi

lemma b_small : W.b ≺[B] 1 := by ugrow [W.bs,W.d_small,W.d_pos]

def thick (i : Fin 4) : Hy ℝ :=
  if i = Flat.v then W.d else W.b

lemma thick_pos (i) : Ev (0 < W.thick i) := by
  unfold thick
  split
  · exact W.d_pos
  · exact W.b_pos

lemma thick_min (i) : W.d ≲[B] W.thick i := by
  unfold thick
  split
  · exact .rfl
  · exact W.db

lemma thick_max (i) : W.thick i ≲[B] W.b := by
  unfold thick
  split
  · exact W.db
  · exact .rfl

def mass : Shape → Hy ℝ
  | low => 1
  | outer | glancing => W.d^2
  | nested => W.d^2 * W.b^2

lemma mass_pos (s) : Ev (0 < W.mass s) := by
  cases s <;> simp only [mass]
  · ugrow []
  · ugrow [W.d_pos]
  · ugrow [W.d_pos]
  · ugrow [W.b_pos,W.d_pos]

/-- Scale endpoints required in the estimates. -/
def Used : Shape → Prop
  | low => W.d ≐[B] ε ^ (0.2 : ℝ)
  | glancing => W.b ≐[B] Real.sqrt W.d
  | _ => True

def activate (s : Shape) : Window B ε where
  p := Flat.active s W.p
  wave := W.wave
  mem := W.mem.mono fun h => Flat.active_mem s h

lemma activate_used (s) : (W.activate s).Used s := by
  cases s with
  | outer | nested => trivial
  | low =>
    change stretch 0.8 ε 1 ≐[B] ε ^ (0.2 : ℝ)
    simp only [stretch, mul_one, show (1 : ℝ) - 0.8 = 0.2 by norm_num]
    ugrow []
  | glancing =>
    change stretch 0.5 W.d 1 ≐[B] Real.sqrt W.d
    simp only [stretch, mul_one, Real.sqrt_eq_rpow, show (1 : ℝ) - 0.5 = 1/2 by norm_num]
    ugrow []

section

variable {n : ℕ} {x : Hy E} {R : Rad B} {e : Hy (E → ℝ)}

def core : Hy (ℝ → ℝ) := fun z => stretch 0.8 z W.p.1

def full : Hy (ℝ → ℝ) := fun z => stretch 0.5 (W.core z) W.p.2

def size (i : Fin 4) : Hy (ℝ → ℝ) := if i = Flat.v then W.core else W.full

lemma core_mellow (he : Mellow R n ε e x) :
    Mellow R n W.d (fun y => W.core (e y)) x :=
  W.first.mellow he

lemma full_mellow (he : Mellow R n ε e x) :
    Mellow R n W.b (fun y => W.full (e y)) x :=
  W.second.mellow (W.core_mellow he)

lemma size_mellow (he : Mellow R n ε e x) (i : Fin 4) :
    Mellow R n (W.thick i) (fun y => W.size i (e y)) x := by
  by_cases h : i = Flat.v
  · simpa only [size, thick, ite_eq_left h] using W.core_mellow he
  · simpa only [size, thick, ite_eq_right h] using W.full_mellow he

lemma density (he : Mellow R n ε e x) (s : Shape) :
    Slow R n (W.mass s) (fun y => Flat.density s (e y) W.p) x := by
  cases s with
  | low => exact .const (Budget.Bound.const _)
  | outer | glancing => exact W.first.factor he
  | nested => exact (W.first.factor he).mul (W.second.factor (W.core_mellow he))

open Radial

def row (i : Fin 4) : (Offset →L[ℝ] V 4) →L[ℝ] Offset →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ..) (ContinuousLinearMap.proj i)

private lemma offsetTrue (he : Mellow R n ε e x) :
    Slow R n W.d (fun y => Flat.width 0.8 (e y) W.p.1 • block true) x :=
  ((W.first.width he).smul (.const (Budget.Bound.const _))).mono
      (by simp only [mul_one]; exact .rfl)

lemma offsets (he : Mellow R n ε e x) :
    Slow R n W.b (fun y => Flat.offsets (e y) W.p) x :=
  ((W.offsetTrue he).mono W.db).add
    (((W.second.width (W.core_mellow he)).smul (.const (Budget.Bound.const _))).mono
      (by simp only [mul_one]; exact .rfl))

lemma offsets_row (he : Mellow R n ε e x) (i : Fin 4) :
    Slow R n (W.thick i) (fun y => row i (Flat.offsets (e y) W.p)) x := by
  unfold thick
  by_cases hi : i = Flat.v
  · simp only [ite_eq_left hi]
    have hz : row i (block false) = 0 := by
      ext z
      change block false z i = 0
      rw [block_apply, hi, ite_eq_right (by decide)]
    simp only [Flat.offsets, shift, map_add, map_smul, hz, smul_zero, add_zero]
    have h := (W.offsetTrue he).map (row i)
    simpa only [map_smul] using h
  · simp only [ite_eq_right hi]
    exact (W.offsets he).map _

/-- Lift an axis to both copies of the offsets. -/
def spread (i : Fin 4) : Offset := fun j => Flat.axis i j.2

lemma offset_lift (i : Fin 4) :
    Ev (∀ z, Flat.offsets z W.p (spread i) + z • Flat.axis i =
      W.size i z • Flat.axis i) := by
  have slot (s : Bool) :
      block s (spread i) = if i ∈ directions s then Flat.axis i else 0 := by
    ext j
    rw [block_apply]
    by_cases h : j = i
    · subst j
      split <;> rfl
    · split_ifs <;> simp [spread, Flat.axis, h]
  have ht : i ∈ directions true := Finset.mem_univ _
  have hf : i ∈ directions false ↔ i ≠ Flat.v := by fin_cases i <;> decide
  refine .of_forall ?_
  intro _ z
  rw [Flat.offsets, shift_apply, slot, slot, ite_eq_left ht]
  by_cases h : i = Flat.v
  · rw [ite_eq_right (by simpa only [hf,not_not] using h), smul_zero, add_zero, size, ite_eq_left h]
    rw [← add_smul, Flat.width, sub_add_cancel]
    rfl
  · rw [ite_eq_left (hf.mpr h), size, ite_eq_right h, ← add_smul, ← add_smul]
    simp only [Flat.width, full, core]
    congr 1
    abel

end

end Window

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
