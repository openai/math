module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageCharts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Stage construction: positioning charts

SB Xb1–Xb2, V.C5.5. We realize similarity charts I,E by explicit choices
of coordinates (`height` as function of chamber radius; similarity clock
offsets). Then we fill in the end and assemble the stage
up to a kit installing the fields.

* `bridge`: we want both clock offsets prescribed throughout the overlap of
  their nominal ranges (around radii 0.11–0.14). This dictates the radius
  as an exponential; solve for the height y. Indeed in this region
  `w + lagI - lagE` is a strictly increasing function of y (`level`);
  set equal to `100 log(8 r)`. Normalize the additive constant by y=mid
  at r=1/8.
* `height`: interpolate with strictly positive derivative between the
  prescribed increasing pieces around marks and ends. Also give `radius`,
  its smooth inverse.
* `Riser`, `Active`: hypotheses (in a family). All the auxiliary choices are
  made smoothly, even as parameters vary.

We also construct the clocks themselves (`lagI`/`lagE`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped DecArith RealArith
open Real (exp log)

abbrev Param := ℝ × ℝ

structure Riser where
  δ : ℝ
  ε : ℝ
  k : ℕ
  shot : Param → Shot
  b : Param → ℝ

namespace Riser

/-! ## Monotone interpolation -/

def ramp (a b t : ℝ) : ℝ := Real.smoothTransition ((t-a)/(b-a))

def blend (a b t f g : ℝ) : ℝ := (1 - ramp a b t)*f + ramp a b t*g

section

variable {a b t f g : ℝ}

theorem ramp_mono (h : a < b) : Monotone (ramp a b) := fun _ _ he =>
  Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right he _) (sub_nonneg.mpr h.le))

theorem ramp_zero (h : a < b) (he : t ≤ a) : ramp a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sub_nonneg.mpr h.le))

theorem ramp_one (h : a < b) (he : b ≤ t) : ramp a b t = 1 :=
  Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr h)).mpr (by rarith [he]))

theorem ramp_nonneg : 0 ≤ ramp a b t := Real.smoothTransition.nonneg _

theorem ramp_le_one : ramp a b t ≤ 1 := Real.smoothTransition.le_one _

theorem blend_left (h : a < b) (he : t ≤ a) : blend a b t f g = f := by
  rw [blend, ramp_zero h he, zero_mul, add_zero, sub_zero, one_mul]

theorem blend_right (h : a < b) (he : b ≤ t) : blend a b t f g = g := by
  rw [blend, ramp_one h he, sub_self, zero_mul, zero_add, one_mul]

theorem blend_mem {s : Set ℝ} (hc : Convex ℝ s) (hf : f ∈ s) (hg : g ∈ s) :
    blend a b t f g ∈ s :=
  hc hf hg (sub_nonneg.mpr ramp_le_one) ramp_nonneg (sub_add_cancel _ _)

theorem blend_pos (hf : 0 < f) (hg : 0 < g) : 0 < blend a b t f g :=
  blend_mem (convex_Ioi _) hf hg

theorem cd_ramp : ContDiff ℝ ∞ (ramp a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

end

theorem cd_blend {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ∞ω} (hk : k ≤ ∞)
    {a b : ℝ} {t f g : X → ℝ} {x : X}
    (h : a < b)
    (ht : ContDiffAt ℝ k t x)
    (hf : t x ≤ b → ContDiffAt ℝ k f x)
    (hg : a ≤ t x → ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun x => blend a b (t x) (f x) (g x)) x := by
  rcases lt_or_ge (t x) a with hl | hl
  · exact (hf (hl.trans h).le).congr_of_eventuallyEq
      ((ht.continuousAt.eventually (gt_mem_nhds hl)).mono fun _ hh => blend_left h hh.le)
  rcases lt_or_ge b (t x) with hr | hr
  · exact (hg hl).congr_of_eventuallyEq
      ((ht.continuousAt.eventually (lt_mem_nhds hr)).mono fun _ hh => blend_right h hh.le)
  have hd := ((cd_ramp (a := a) (b := b)).of_le hk).comp_contDiffAt x ht
  exact ((contDiffAt_const.sub hd).mul (hf hr)).add (hd.mul (hg hl))

def Up (f : ℝ → ℝ) (x : ℝ) : Prop := 0 < deriv f x

variable {x : ℝ}

namespace Up
variable {f : ℝ → ℝ}

theorem mk {d} (hd : HasDerivAt f d x) (h : 0 < d) : Up f x :=
  h.trans_eq hd.deriv.symm

theorem pos (h : Up f x) : 0 < deriv f x := h

theorem diff (h : Up f x) : DifferentiableAt ℝ f x := by
  by_contra h0
  exact h.pos.ne' (deriv_zero_of_not_differentiableAt h0)

theorem congr {g : ℝ → ℝ} (h : Up f x) (he : g =ᶠ[𝓝 x] f) : Up g x := by
  rw [Up, he.deriv_eq]; exact h

end Up

theorem up_blend {a b : ℝ} {f g : ℝ → ℝ}
    (h : a < b)
    (hf : x ≤ b → Up f x)
    (hg : a ≤ x → Up g x)
    (hfg : a ≤ x → x ≤ b → f x ≤ g x) :
    Up (fun x => blend a b x (f x) (g x)) x := by
  rcases lt_or_ge x a with hl | hl
  · apply (hf (hl.trans h).le).congr
    filter_upwards [gt_mem_nhds hl] with t ht
    exact blend_left h (le_of_lt ht)
  rcases lt_or_ge b x with hr | hr
  · apply (hg hl).congr
    filter_upwards [lt_mem_nhds hr] with t ht
    exact blend_right h (le_of_lt ht)
  have hd := (cd_ramp (a := a) (b := b)).differentiable (by simp) x |>.hasDerivAt
  apply Up.mk (((hd.const_sub 1).mul (hf hr).diff.hasDerivAt).add
    (hd.mul (hg hl).diff.hasDerivAt))
  have hp := blend_pos (a := a) (b := b) (t := x) (hf hr).pos (hg hl).pos
  rw [blend] at hp

  rarith [hp, mul_le_mul_of_nonneg_left (hfg hl hr) ((ramp_mono h).deriv_nonneg (x := x))]

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Lift (k : ℕ) (f : P → ℝ → ℝ) (p : P) (x : ℝ) : Prop where
  cd : ContDiffAt ℝ k (fun q => f q.1 q.2) (p, x)
  up : Up (f p) x

variable {k : ℕ} {p : P}

theorem lift_blend {f g : P → ℝ → ℝ} {a b : ℝ}
    (h : a < b)
    (hf : x ≤ b → Lift k f p x)
    (hg : a ≤ x → Lift k g p x)
    (hfg : a ≤ x → x ≤ b → f p x ≤ g p x) :
    Lift k (fun p x => blend a b x (f p x) (g p x)) p x :=
  ⟨cd_blend (nat_le_top _) h contDiffAt_snd (fun e => (hf e).cd) (fun e => (hg e).cd),
    up_blend h (fun e => (hf e).up) (fun e => (hg e).up) hfg⟩

theorem Lift.comp {f g : P → ℝ → ℝ} (hf : Lift k f p (g p x)) (hg : Lift k g p x) :
    Lift k (fun p x => f p (g p x)) p x :=
  ⟨(hf.cd.comp (p, x) (contDiffAt_fst.prodMk hg.cd) :),
    Up.mk (hf.up.diff.hasDerivAt.comp _ hg.up.diff.hasDerivAt) (mul_pos hf.up.pos hg.up.pos)⟩

/-- A local left inverse near a point of positive derivative also has positive
derivative and is smooth in the family parameters. -/
theorem Lift.inv [CompleteSpace P] {f g : P → ℝ → ℝ} (hf : Lift k f p x)
    (hk : (k : ℕ∞ω) ≠ 0)
    (hg : ∀ᶠ q : P × ℝ in 𝓝 (p, x), g q.1 (f q.1 q.2) = q.2) :
    Lift k g p (f p x) := by
  let F (z : (P × ℝ) × ℝ) := f z.1.1 z.2 - z.1.2
  let y := (p, f p x)
  have hF : ContDiffAt ℝ k F (y, x) :=
    (hf.cd.comp (y, x) (contDiffAt_fst.fst.prodMk contDiffAt_snd) :).sub contDiffAt_fst.snd
  have hd : HasFDerivAt (fun w => (y, w)) (.inr ℝ (P × ℝ) ℝ) x :=
    (hasFDerivAt_const y x).prodMk (hasFDerivAt_id x)
  have hi : (fderiv ℝ F (y, x) ∘L .inr ℝ (P × ℝ) ℝ).IsInvertible := by
    rw [← ((hF.differentiableAt hk).hasFDerivAt.comp x hd).fderiv]
    have hp : HasDerivAt (F ∘ Prod.mk y) _ x := hf.up.diff.hasDerivAt.sub_const (f p x)

    rw [hp.hasFDerivAt.fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hf.up.pos.ne'), rfl⟩
  let G := hF.implicitFunction hk hi
  have h0 : G y = x := hF.implicitFunction_apply_self hk hi
  have hc : ContDiffAt ℝ k G y := hF.contDiffAt_implicitFunction hk hi
  have he : ∀ᶠ z in 𝓝 y, f z.1 (G z) = z.2 :=
    (hF.eventually_apply_implicitFunction hk hi).mono fun z hz =>
      sub_eq_zero.mp (hz.trans (sub_self _))
  have ht : Tendsto (fun z => (z.1, G z)) (𝓝 y) (𝓝 (p, x)) :=
    (continuousAt_fst.prodMk hc.continuousAt).tendsto.trans (by rw [h0])
  have he' : (fun z => g z.1 z.2) =ᶠ[𝓝 y] G := by
    filter_upwards [he, ht.eventually hg] with z hz hz'
    exact (congrArg (g z.1) hz.symm).trans hz'
  have t : Tendsto (Prod.mk p) (𝓝 (f p x)) (𝓝 y) := continuousAt_const.prodMk continuousAt_id
  have e : Up (G ∘ Prod.mk p) (f p x) := by
    apply Up.mk (HasDerivAt.of_local_left_inverse (hc.continuousAt.tendsto.comp t)
      (_ : HasDerivAt (f p) (deriv (f p) x) _) hf.up.pos.ne' (t.eventually he)) (inv_pos.mpr hf.up.pos)
    change HasDerivAt _ _ (G y)
    rw [h0]
    exact hf.up.diff.hasDerivAt
  exact ⟨hc.congr_of_eventuallyEq he', e.congr (t.eventually he')⟩

end

variable {k : ℕ} {p : Param}

/-! ## Positioning -/

section
variable (s : Riser)

abbrev c (p : Param) := (s.shot p).c
abbrev Y (p : Param) := (s.shot p).Y
abbrev h (p : Param) := (s.shot p).h
abbrev w (p : Param) := (s.shot p).w

def mid (p : Param) : ℝ := (s.c p + s.Y p)/2
def overlap (p : Param) : Set ℝ := Ioo (s.c p) (s.Y p - s.h p)

structure Good (p : Param) : Prop where
  double : (s.shot p).Double s.δ s.ε (s.b p) p.2
  δ_pos : 0 < s.δ
  ε_range : s.ε ∈ Ioc 0 0.000001
  m_bound : |p.2| < 0.000001 * s.b p ^ 2
  order : (s.k : ℕ∞ω) ≠ 0
  high : Shot.High s.k s.shot p (-(2*s.b p))
  b_cd : ContDiffAt ℝ s.k s.b p

structure Active (p : Param) : Prop extends s.Good p where
  around : ∀ᶠ q in 𝓝 p, s.Good q

def core (p : Param) (r : ℝ) : ℝ := -1 - s.Y p / r

def mark (p : Param) (r : ℝ) : ℝ := s.c p + (r - 0.1)

/-- The desired value of `w + lagI - lagE` for lag match. -/
def target (r : ℝ) : ℝ := 100 * log (8*r)

/-- Value of `w + lagI - lagE` in the overlap of nominal lag ranges. -/
def level (p : Param) (y : ℝ) : ℝ :=
  s.w p y - s.w p (s.mid p) + 0.02 * (y - s.mid p)

def bridge (p : Param) (r : ℝ) : ℝ :=
  Function.invFunOn (s.level p) (s.overlap p) (target r)

def neck (p : Param) (r : ℝ) : ℝ := s.Y p + 35 * s.b p * (r - 0.17)

def roof (p : Param) (r : ℝ) : ℝ := s.Y p + (1 + 1/diskSize r)

def block1 (p : Param) (r : ℝ) : ℝ := blend 0.04 0.08 r (s.core p r) (s.mark p r)

def block2 (p : Param) (r : ℝ) : ℝ := blend 0.211 0.22 r (s.neck p r) (s.roof p r)

def block3 (p : Param) (r : ℝ) : ℝ := blend 0.142 0.145 r (s.bridge p r) (s.block2 p r)

def height (p : Param) (r : ℝ) : ℝ := blend 0.103 0.106 r (s.block1 p r) (s.block3 p r)

def radius (p : Param) : ℝ → ℝ := Function.invFunOn (s.height p) (Ioi 0)

end

/-! ## Auxiliary calculations -/

variable {s : Riser} {y r : ℝ}

theorem Active.mk' (h : ∀ᶠ q in 𝓝 p, s.Good q) : s.Active p := ⟨h.self_of_nhds, h⟩

theorem Active.eventually (h : s.Active p) : ∀ᶠ q in 𝓝 p, s.Active q :=
  h.around.eventually_nhds.mono fun _ h' => mk' h'

theorem lift_target (hr : 0 < r) : Lift k (fun _ => target) p r := by
  have hp : 0 < 8*r := by rarith [hr]
  exact ⟨contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_snd).log hp.ne'),

    Up.mk ((((hasDerivAt_id' r).const_mul (8 : ℝ)).log hp.ne').const_mul _) (by positivity)⟩

theorem target_bounds (hr : r ∈ Icc 0.1 0.145) : target r ∈ Icc (-100) 100 := by
  have hp : 0 < 8*r := by darith [hr.1]
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₂
  have h₃ : (8*r)⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ hp]; darith [hr.1]
  rw [target]
  exact ⟨by rarith [h₂, h₃], by darith [h₁, hr.2]⟩

theorem diskSize_deriv (hr : 0 < r) :
    HasDerivAt diskSize (-99*exp (-(100*log (8*r)))) r := by
  have hp : 0 < 8*r := by rarith [hr]
  have hd := (((hasDerivAt_id' r).const_mul (8 : ℝ)).log hp.ne').const_mul (100 : ℝ)
  refine (hd.neg.exp.mul (hasDerivAt_id' r)).congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem diskSize_anti : StrictAntiOn diskSize (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun r h =>
    (diskSize_deriv h).continuousAt.continuousWithinAt) ?_
  intro r hr
  rw [(diskSize_deriv (interior_subset hr)).deriv]
  exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)

theorem diskSize_le (hr : 0.125 ≤ r) : diskSize r ≤ 0.125 := by
  have h := diskSize_anti.antitoneOn
    (show (0 : ℝ) < 0.125 by norm_num) (show 0 < r by darith [hr]) hr
  exact h.trans (by rw [diskSize]; norm_num)

theorem strictMono_up {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ} (h : ∀ x ∈ D, Up f x) :
    StrictMonoOn f D :=
  strictMonoOn_of_deriv_pos hD
    (fun x hx => (h x hx).diff.continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).pos)

/-! ## The bridge -/

namespace Active

variable (H : s.Active p)
include H

private theorem ε_inv : 1000000 ≤ s.ε⁻¹ := by
  have he := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 0.000001) H.ε_range.1).mpr H.ε_range.2
  exact le_trans (by norm_num) he

theorem c_large : 1000000 < s.c p := H.ε_inv.trans_lt H.double.c_large

theorem length_large : 1000000 < s.Y p - s.c p :=
  lt_trans (by rarith [H.ε_inv]) H.double.length_large

theorem c_pos : 0 < s.c p := by rarith [H.c_large]

theorem Y_pos : 0 < s.Y p := by rarith [H.c_large, H.length_large]

theorem b_pos : 0 < s.b p := H.double.b_range.1

theorem b_lt : s.b p < 1 := H.double.b_range.2

theorem h_lt_one : s.h p < 1 := lt_trans H.double.h_range.2 H.b_lt

theorem range_pos : 0 < s.Y p - s.h p := by
  rarith [H.length_large, H.c_pos, H.h_lt_one]

theorem mid_bounds :
    s.c p + 100000 < s.mid p ∧ s.mid p < s.Y p - 100000 := by
  rw [mid]; constructor <;> rarith [H.length_large]

theorem mid_mem : s.mid p ∈ s.overlap p :=
  ⟨by rarith [H.mid_bounds], by rarith [H.mid_bounds, H.h_lt_one]⟩

theorem c_cd : ContDiffAt ℝ s.k s.c p := H.high.c

theorem Y_cd : ContDiffAt ℝ s.k s.Y p := H.high.Y

theorem mid_cd : ContDiffAt ℝ s.k s.mid p := (H.c_cd.add H.Y_cd).div_const _

theorem w_cd (hy : y ∈ s.overlap p) :
    ContDiffAt ℝ s.k (fun z => s.w z.1 z.2) (p, y) :=
  H.high.w y hy.1 hy.2

theorem w_mid_cd : ContDiffAt ℝ s.k (fun p => s.w p (s.mid p)) p :=
  ((H.w_cd H.mid_mem).comp p (contDiffAt_id.prodMk H.mid_cd) :)

theorem w_up (hy : y ∈ s.overlap p) : Up (s.w p) y :=
  Up.mk (H.double.matching y hy.1 hy.2).dw (one_div_pos.mpr (H.double.qI_pos y hy.1 hy.2))

theorem w_mono : StrictMonoOn (s.w p) (s.overlap p) :=
  strictMono_up (convex_Ioo _ _) (fun _ => H.w_up)

theorem near_overlap (hy : y ∈ s.overlap p) :
    ∀ᶠ q : Param × ℝ in 𝓝 (p, y), q.2 ∈ s.overlap q.1 := by
  have ha := H.c_cd.continuousAt.tendsto.comp
    (continuousAt_fst (p := (p, y))).tendsto
  have hb := (H.Y_cd.continuousAt.sub H.high.h).tendsto.comp
    (continuousAt_fst (p := (p, y))).tendsto
  exact (ha.eventually_lt continuousAt_snd hy.1).and
    (continuousAt_snd.tendsto.eventually_lt hb hy.2)

theorem lift_level (hy : y ∈ s.overlap p) : Lift s.k s.level p y where
  cd := ((H.w_cd hy).sub (H.w_mid_cd.comp (f := Prod.fst) _ contDiffAt_fst)).add
    (contDiffAt_const.mul
      (contDiffAt_snd.sub (H.mid_cd.comp (f := Prod.fst) _ contDiffAt_fst)))
  up := Up.mk (((H.w_up hy).diff.hasDerivAt.sub_const _).add
    (((hasDerivAt_id' y).sub_const _).const_mul _))
    (add_pos (H.w_up hy).pos (by norm_num))

theorem level_mono : StrictMonoOn (s.level p) (s.overlap p) :=
  strictMono_up (convex_Ioo _ _) (fun _ hy => (H.lift_level hy).up)

theorem level_mid' : s.bridge p 0.125 = s.mid p := by
  have he : s.level p (s.mid p) = target 0.125 := by rw [level, target]; norm_num
  rw [bridge, ← he]
  exact H.level_mono.injOn.leftInvOn_invFunOn H.mid_mem

theorem bridge_ok (hr : r ∈ Icc 0.1 0.145) :
    s.bridge p r ∈ s.overlap p ∧
    s.c p + 100 ≤ s.bridge p r ∧ s.bridge p r ≤ s.Y p - 100 ∧
    s.level p (s.bridge p r) = target r := by

  have hab : s.c p + 100 ≤ s.Y p - 100 := by rarith [H.mid_bounds]
  have hs : Icc (s.c p + 100) (s.Y p - 100) ⊆ s.overlap p :=
    fun _ hx => ⟨by rarith [hx.1], by rarith [hx.2, H.h_lt_one]⟩
  have hc : ContinuousOn (s.level p) (Icc (s.c p + 100) (s.Y p - 100)) :=
    fun y hy => (H.lift_level (hs hy)).up.diff.continuousAt.continuousWithinAt
  have hl := H.w_mono (hs (left_mem_Icc.mpr hab)) H.mid_mem (by rarith [H.mid_bounds])
  have hu := H.w_mono H.mid_mem (hs (right_mem_Icc.mpr hab)) (by rarith [H.mid_bounds])
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hab hc
    (show target r ∈ Icc _ _ from
      ⟨by rw [level]; darith [hl, H.mid_bounds, (target_bounds hr).1],
       by rw [level]; darith [hu, H.mid_bounds, (target_bounds hr).2]⟩)
  have eq : s.bridge p r = y := by
    rw [bridge, ← he]
    exact H.level_mono.injOn.leftInvOn_invFunOn (hs hy)
  rw [eq]
  exact ⟨hs hy, hy.1, hy.2, he⟩

theorem lift_bridge (hr : r ∈ Icc 0.1 0.145) : Lift s.k s.bridge p r := by
  refine Lift.comp (f := fun p => Function.invFunOn (s.level p) (s.overlap p)) ?_
    (lift_target (by darith [hr.1]))
  obtain ⟨hy, _, _, he⟩ := H.bridge_ok hr
  rw [← he]
  apply (H.lift_level hy).inv H.order

  filter_upwards [continuousAt_fst.eventually H.eventually, H.near_overlap hy] with q hq hq'
  exact hq.level_mono.injOn.leftInvOn_invFunOn hq'

/-! ## Height -/

theorem lift_core (hr : 0 < r) : Lift s.k s.core p r where
  cd := contDiffAt_const.sub
    ((H.Y_cd.comp (f := Prod.fst) (p, r) contDiffAt_fst).div contDiffAt_snd hr.ne')
  up := Up.mk
    (((hasDerivAt_const r (s.Y p)).div (hasDerivAt_id' r) hr.ne').const_sub _) (by
      rw [zero_mul, mul_one, zero_sub, neg_div, neg_neg]
      exact div_pos H.Y_pos (sq_pos_of_pos hr))

theorem lift_mark : Lift s.k s.mark p r where
  cd := (H.c_cd.comp (f := Prod.fst) (p, r) contDiffAt_fst).add
    (contDiffAt_snd.sub contDiffAt_const)
  up := Up.mk (((hasDerivAt_id' r).sub_const _).const_add _) zero_lt_one

theorem lift_neck : Lift s.k s.neck p r where
  cd := (H.Y_cd.comp (f := Prod.fst) (p, r) contDiffAt_fst).add
    ((contDiffAt_const.mul (H.b_cd.comp (f := Prod.fst) _ contDiffAt_fst)).mul
      (contDiffAt_snd.sub contDiffAt_const))
  up := Up.mk ((((hasDerivAt_id' r).sub_const _).const_mul _).const_add _)
    (by rarith [H.b_pos])

theorem lift_roof (hr : 0 < r) : Lift s.k s.roof p r where
  cd := (H.Y_cd.comp (f := Prod.fst) (p, r) contDiffAt_fst).add
    (contDiffAt_const.add (contDiffAt_const.div
      ((diskSize_cd (k := s.k) hr).comp (f := Prod.snd) (p, r) contDiffAt_snd :) (diskSize_pos hr).ne'))
  up := Up.mk ((((hasDerivAt_const r (1 : ℝ)).div (diskSize_deriv hr)
    (diskSize_pos hr).ne').const_add _).const_add _) (by

      rw [zero_mul, one_mul, zero_sub, neg_mul, neg_neg]
      exact div_pos (by positivity) (sq_pos_of_pos (diskSize_pos hr)))

end Active

theorem block1_mark (hr : 0.08 ≤ r) : s.block1 p r = s.mark p r :=
  blend_right (by norm_num) hr

theorem block2_neck (hr : r ≤ 0.211) : s.block2 p r = s.neck p r :=
  blend_left (by norm_num) hr

theorem block3_bridge (hr : r ≤ 0.142) : s.block3 p r = s.bridge p r :=
  blend_left (by norm_num) hr

theorem height_early (hr : r ≤ 0.103) : s.height p r = s.block1 p r :=
  blend_left (by norm_num) hr

theorem height_late (hr : 0.145 ≤ r) : s.height p r = s.block2 p r := by
  rw [height, blend_right (by norm_num) (by darith [hr]), block3,
    blend_right (by norm_num) hr]

theorem height_core (hr : r ≤ 0.04) : s.height p r = s.core p r := by
  rw [height_early (by darith [hr]), block1, blend_left (by norm_num) hr]

theorem height_mark (hr : r ∈ Icc 0.08 0.103) :
    s.height p r = s.c p + (r - 0.1) := by
  rw [height_early hr.2, block1_mark hr.1, mark]

theorem height_c : s.height p 0.1 = s.c p := by
  rw [height_mark (by constructor <;> norm_num), sub_self, add_zero]

theorem height_bridge (hr : r ∈ Icc 0.106 0.142) :
    s.height p r = s.bridge p r := by
  rw [height, blend_right (by norm_num) hr.1, block3_bridge hr.2]

theorem height_neck (hr : r ∈ Icc 0.145 0.211) :
    s.Y p - s.height p r = -35 * s.b p * (r - 0.17) := by
  rw [height_late hr.1, block2_neck hr.2, neck, neg_mul, neg_mul,
      sub_add_eq_sub_sub, sub_self, zero_sub]

theorem height_end (hr : 0.22 ≤ r) :
    s.Y p - s.height p r = -1 - 1/diskSize r := by
  rw [height_late (by darith [hr]), block2, blend_right (by norm_num) hr, roof]; rarith

namespace Active
variable (H : s.Active p)
include H

theorem height_mid : s.height p 0.125 = s.mid p := by
  rw [height_bridge (by constructor <;> norm_num), H.level_mid']

theorem height_bridge_ok (hr : r ∈ Icc 0.106 0.142) :
    s.height p r ∈ s.overlap p ∧ s.level p (s.height p r) = target r := by
  have hh := H.bridge_ok (show r ∈ Icc 0.1 0.145 from
    ⟨by darith [hr.1], by darith [hr.2]⟩)
  rw [height_bridge hr]; exact ⟨hh.1, hh.2.2.2⟩

theorem lift_block1 (hr : 0 < r) : Lift s.k s.block1 p r := by
  unfold block1
  apply lift_blend (by norm_num) (fun _ => H.lift_core hr) (fun _ => H.lift_mark)
  intro hl _
  rw [core, mark]
  darith [hl, H.c_pos, div_pos H.Y_pos hr]

private theorem neck_bounds (hl : 0.142 ≤ r) (hu : r ≤ 0.22) :
    s.neck p r ∈ Icc (s.Y p - 2) (s.Y p + 2) := by
  rw [neck]

  constructor
  · darith [mul_le_mul_of_nonneg_left hl H.b_pos.le, H.b_lt]
  · darith [mul_le_mul_of_nonneg_left hu H.b_pos.le, H.b_lt]

theorem lift_block2 (hr : 0 < r) : Lift s.k s.block2 p r := by
  unfold block2
  apply lift_blend (by norm_num) (fun _ => H.lift_neck) (fun _ => H.lift_roof hr)
  intro hl hu
  have hd := diskSize_le (show 0.125 ≤ r by darith [hl])
  have hp : 1 ≤ 1/diskSize r := (le_div_iff₀ (diskSize_pos hr)).mpr (by darith [hd])
  rw [roof]; rarith [(H.neck_bounds (by darith [hl]) hu).2, hp]

theorem lift_block3 (hr : 0.103 ≤ r) : Lift s.k s.block3 p r := by
  have hp : 0.1 ≤ r := by darith [hr]
  unfold block3
  apply lift_blend (by norm_num) (fun hu => H.lift_bridge ⟨hp, hu⟩)
    (fun _ => H.lift_block2 (by darith [hr]))
  intro hl hu
  rw [block2_neck (by darith [hu])]
  rarith [(H.bridge_ok ⟨hp, hu⟩).2.2.1,
    (H.neck_bounds hl (by darith [hu])).1]

theorem lift_height (hr : 0 < r) : Lift s.k s.height p r := by
  unfold height
  apply lift_blend (by norm_num) (fun _ => H.lift_block1 hr) H.lift_block3
  intro hl hu
  rw [block1_mark (by darith [hl]), block3_bridge (by darith [hu]), mark]
  have hp : r ∈ Icc 0.1 0.145 := ⟨by darith [hl], by darith [hu]⟩
  darith [(H.bridge_ok hp).2.1, hu]

theorem height_mono : StrictMonoOn (s.height p) (Ioi 0) :=
  strictMono_up (convex_Ioi _) fun _ hr => (H.lift_height hr).up

theorem height_surj (y : ℝ) : ∃ r, 0 < r ∧ s.height p r = y := by
  have hp : 0 < 1 + |y| := by positivity
  let r₁ := min 0.04 (s.Y p / (1 + |y|))
  let d := min (diskSize 0.22) (1 / (1 + |y|))
  let r₂ := annSize d
  have hr : 0 < r₁ := lt_min (by norm_num) (div_pos H.Y_pos hp)
  have hd : 0 < d := lt_min (diskSize_pos (by norm_num)) (by positivity)
  have hl : r₁ ≤ 0.04 := min_le_left ..
  have he : diskSize r₂ = d := disk_ann hd
  have hu : 0.22 ≤ r₂ := by
    rw [← diskSize_anti.le_iff_ge (annSize_pos hd)
        (show (0 : ℝ) < 0.22 by norm_num), he]
    exact min_le_left ..
  have h₁ : 1 + |y| ≤ s.Y p / r₁ := by
    rw [le_div_iff₀ hr, mul_comm, ← le_div_iff₀ hp]; exact min_le_right ..
  have h₂ : 1 + |y| ≤ 1 / diskSize r₂ := by
    rw [he, le_div_iff₀ hd, mul_comm, ← le_div_iff₀ hp]; exact min_le_right ..
  have hc : ContinuousOn (s.height p) (Icc r₁ r₂) :=
    fun _ hx => (H.lift_height (hr.trans_le hx.1)).up.diff.continuousAt.continuousWithinAt

  have hm : y ∈ Icc (s.height p r₁) (s.height p r₂) :=
    ⟨by rw [height_core hl, core]; rarith [h₁, neg_le_abs y],
     by rarith [height_end (s := s) (p := p) hu, h₂, H.Y_pos, le_abs_self y]⟩
  obtain ⟨r, hr', eq⟩ := intermediate_value_Icc (by darith [hl, hu]) hc hm
  exact ⟨r, hr.trans_le hr'.1, eq⟩

/-! ## Radius -/

theorem radius_height (hr : 0 < r) : s.radius p (s.height p r) = r :=
  H.height_mono.injOn.leftInvOn_invFunOn hr

theorem radius_pos (y) : 0 < s.radius p y := by
  obtain ⟨r, hr, rfl⟩ := H.height_surj y
  rwa [H.radius_height hr]

theorem height_radius (y) : s.height p (s.radius p y) = y := by
  obtain ⟨r, hr, rfl⟩ := H.height_surj y
  rw [H.radius_height hr]

theorem lift_radius (y) : Lift s.k s.radius p y := by
  obtain ⟨r, hr, rfl⟩ := H.height_surj y
  apply (H.lift_height hr).inv H.order
  filter_upwards [continuousAt_fst.eventually H.eventually,
    continuousAt_snd.eventually (lt_mem_nhds hr)] with q hq hq'
  exact hq.radius_height hq'

theorem radius_mono : StrictMono (s.radius p) := by
  intro a b hab
  rwa [← H.height_mono.lt_iff_lt (H.radius_pos _) (H.radius_pos _),
    H.height_radius, H.height_radius]

theorem radius_mid : s.radius p (s.mid p) = 0.125 := by
  rw [← H.height_mid, H.radius_height (by norm_num)]

theorem radius_c : s.radius p (s.c p) = 0.1 := by
  rw [← height_c, H.radius_height (by norm_num)]

theorem radius_bridge (hr : s.radius p y ∈ Icc 0.106 0.142) :
    y ∈ s.overlap p ∧ s.level p y = target (s.radius p y) := by
  have hb := H.height_bridge_ok hr; rwa [H.height_radius] at hb

theorem left_zone (hr : s.radius p y ≤ 0.142) : y < s.Y p - s.h p := by
  have hh := H.height_mono.monotoneOn (H.radius_pos _)
    (show (0 : ℝ) < 0.142 by norm_num) hr
  rw [H.height_radius] at hh
  exact hh.trans_lt (H.height_bridge_ok ⟨by norm_num, le_rfl⟩).1.2

theorem right_zone (hr : 0.106 ≤ s.radius p y) : s.c p < y := by
  rw [← H.radius_mono.lt_iff_lt, H.radius_c]
  darith [hr]

end Active

/-! ## Nominal clock

Affine of slope 0.01 for y≥b; for y≤a it agrees with the usual Minkowski
core choice up to an additive constant. Interpolate their *derivatives* so
the temporal condition is respected.
-/

def coreRate (y : ℝ) : ℝ := 1 / (y*(y+1))

structure Dial where
  a : ℝ
  b : ℝ
  low : -6 ≤ a
  lt : a < b
  high : b ≤ -2

namespace Dial
variable (d : Dial)

def rate (y : ℝ) : ℝ := blend d.a d.b y (coreRate y) 0.01

def clock (y : ℝ) : ℝ := ∫ x in (0 : ℝ)..y, d.rate x

def price : ℝ := exp (d.clock d.a) * (1 + 1/d.a)

theorem price_pos : 0 < d.price := mul_pos (Real.exp_pos _) (by
  have ha : d.a < 0 := by rarith [d.lt, d.high]
  have he : -1 < 1/d.a := (lt_div_iff_of_neg ha).mpr (by rarith [d.lt, d.high])
  rarith [he])

private theorem den_pos (hy : y ≤ d.b) : 0 < y*(y+1) :=
  mul_pos_of_neg_of_neg (by rarith [hy, d.high]) (by rarith [hy, d.high])

theorem rate_cd : ContDiff ℝ ∞ d.rate :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    cd_blend le_rfl d.lt contDiffAt_id
      (fun hy => contDiffAt_const.div
        (contDiffAt_id.mul (contDiffAt_id.add contDiffAt_const)) (d.den_pos hy).ne')
      (fun _ => contDiffAt_const)

theorem clock_deriv (y : ℝ) : HasDerivAt d.clock (d.rate y) y :=
  let hc := d.rate_cd.continuous
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt

theorem clock_cd : ContDiff ℝ ∞ d.clock := by
  rw [contDiff_infty_iff_deriv, show deriv d.clock = d.rate from funext fun y => (d.clock_deriv y).deriv]
  exact ⟨fun y => (d.clock_deriv y).differentiableAt, d.rate_cd⟩

private theorem constant {f : ℝ → ℝ} {D : Set ℝ} (h : Convex ℝ D)
    (hd : ∀ x ∈ D, HasDerivAt f 0 x) (hx : x ∈ D) (hy : y ∈ D) : f x = f y := by
  have hc : ContinuousOn f D := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have he : DifferentiableOn ℝ f (interior D) := fun x hx =>
    (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have m := monotoneOn_of_deriv_nonneg h hc he
    (fun x hx => (hd x (interior_subset hx)).deriv.ge)
  have n := antitoneOn_of_deriv_nonpos h hc he
    (fun x hx => (hd x (interior_subset hx)).deriv.le)
  rcases le_total x y with h | h
  · exact le_antisymm (m hx hy h) (n hx hy h)
  · exact le_antisymm (n hy hx h) (m hy hx h)

theorem rate_plain (hy : d.b ≤ y) : d.rate y = 0.01 := blend_right d.lt hy

theorem rate_core (hy : y ≤ d.a) : d.rate y = coreRate y := blend_left d.lt hy

theorem clock_plain (hy : d.b ≤ y) : d.clock y = 0.01*y := by
  have he (x : ℝ) (hx : x ∈ Ici d.b) :
      HasDerivAt (fun x => d.clock x - 0.01*x) 0 x :=
    ((d.clock_deriv x).sub ((hasDerivAt_id' x).const_mul _)).congr_deriv
      (by rw [d.rate_plain hx, mul_one, sub_self])
  have hc := constant (convex_Ici _) he hy (show (0 : ℝ) ∈ Ici d.b by rw [mem_Ici]; rarith [d.high])

  have z : d.clock 0 = 0 := by rw [clock, intervalIntegral.integral_same]
  rw [z, mul_zero, sub_self] at hc
  exact sub_eq_zero.mp hc

theorem clock_core (hy : y ≤ d.a) : exp (d.clock y) * (1 + 1/y) = d.price := by
  apply constant (f := fun x => exp (d.clock x) * (1 + 1/x)) (convex_Iic _) _ hy
    (mem_Iic.mpr le_rfl)
  intro x hx
  rw [mem_Iic] at hx
  have hn : x ≠ 0 := by rarith [hx, d.lt, d.high]
  have hn' : x+1 ≠ 0 := by rarith [hx, d.lt, d.high]
  refine ((d.clock_deriv x).exp.mul
    (((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hn).const_add _)).congr_deriv ?_
  rw [d.rate_core hx, coreRate]
  simp only [Pi.div_apply]
  field_simp
  ring

theorem rate_pos : 0 < d.rate y := by
  rcases le_total y d.b with h | h
  · exact blend_pos (one_div_pos.mpr (d.den_pos h)) (by norm_num)
  rw [d.rate_plain h]; norm_num

/-- Temporal condition for the clock. -/
theorem rate_good {q : ℝ}
    (h₁ : y ≤ d.b → q = -(y^2 + 2*y)/2)
    (h₂ : d.b ≤ y → -20 ≤ q) :
    0 < 1 + q * d.rate y := by
  rcases le_total d.b y with h | h
  · rw [d.rate_plain h]; darith [h₂ h]
  have hp : 0 < 1 + q * coreRate y := by
    rw [coreRate, ← mul_div_assoc, mul_one, add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ (d.den_pos h)]
    rarith [h₁ h, sq_pos_of_ne_zero (show y ≠ 0 by rarith [h, d.high])]

  rcases le_total y d.a with hl | hl
  · rwa [d.rate_core hl]
  have hlo := d.low.trans hl
  have hhi := h.trans d.high
  have hb := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)
  have hp' : 0 < 1 + q * 0.01 := by darith [h₁ h, hlo, hhi, hb]
  have hp'' := blend_pos (a := d.a) (b := d.b) (t := y) hp hp'
  rw [rate, blend]
  rw [blend] at hp''
  rarith [hp'']

end Dial

abbrev dial : Dial := ⟨-6, -5, le_rfl, by norm_num, by norm_num⟩

/-! ## Extending clocks over their charts

Take nominal clocks plus additive constants chosen so the combination
`w+lagI-lagE` equals `level` in the chart overlap. We already arranged
`level=target` on the bridge. Put the needed corrections entirely into I
at large radius and entirely into E at small radius to keep each nominal
clock intact in its respective zone.
-/

section
variable (s : Riser)

def offset (p : Param) := -s.w p (s.mid p) - 0.01*s.c p

def CI (p : Param) := exp (s.offset p) * dial.price

def defect (p : Param) (y : ℝ) := s.level p y - target (s.radius p y)

def repairI (p : Param) (y : ℝ) := blend 0.106 0.142 (s.radius p y) 0 (s.defect p y)

def repairE (p : Param) (y : ℝ) := blend 0.106 0.142 (s.radius p y) (s.defect p y) 0

def lagI (p : Param) (y : ℝ) := s.offset p + dial.clock y - s.repairI p y

def lagE (p : Param) (x : ℝ) := dial.clock x + s.repairE p (s.Y p - x)

end

theorem CI_pos : 0 < s.CI p := mul_pos (Real.exp_pos _) dial.price_pos

private theorem clock_cd' : ContDiffAt ℝ k (fun q => dial.clock q.2) (p, y) :=
  (dial.clock_cd.of_le (nat_le_top _)).comp_contDiffAt (p, y) contDiffAt_snd

namespace Active
variable (H : s.Active p)
include H

theorem offset_cd : ContDiffAt ℝ s.k s.offset p :=
  H.w_mid_cd.neg.sub (contDiffAt_const.mul H.c_cd)

theorem CI_cd : ContDiffAt ℝ s.k s.CI p := H.offset_cd.exp.mul contDiffAt_const

theorem repair_match (hy : y ∈ s.overlap p) :
    s.w p y + s.lagI p y - s.lagE p (s.Y p - y) = target (s.radius p y) := by
  have h₁ : -5 ≤ y := by rarith [H.c_pos, hy.1]
  have h₂ : -5 ≤ s.Y p - y := by rarith [hy.2, H.double.h_range.1]
  rw [lagI, lagE, sub_sub_cancel, dial.clock_plain h₁, dial.clock_plain h₂, repairI, repairE]
  unfold blend defect level offset mid
  darith

theorem defect_cd (hy : y ∈ s.overlap p) :
    ContDiffAt ℝ s.k (fun q => s.defect q.1 q.2) (p, y) :=
  (H.lift_level hy).cd.sub ((lift_target (H.radius_pos y)).comp (H.lift_radius y)).cd

theorem repairI_cd (hy : y < s.Y p - s.h p) :
    ContDiffAt ℝ s.k (fun q => s.repairI q.1 q.2) (p, y) :=
  cd_blend (nat_le_top _) (by norm_num) (H.lift_radius y).cd
    (fun _ => contDiffAt_const) (fun hr => H.defect_cd ⟨H.right_zone hr, hy⟩)

theorem repairE_cd (hy : s.c p < y) :
    ContDiffAt ℝ s.k (fun q => s.repairE q.1 q.2) (p, y) :=
  cd_blend (nat_le_top _) (by norm_num) (H.lift_radius y).cd
    (fun hr => H.defect_cd ⟨hy, H.left_zone hr⟩) (fun _ => contDiffAt_const)

theorem lagI_cd (hy : y < s.Y p - s.h p) :
    ContDiffAt ℝ s.k (fun q => s.lagI q.1 q.2) (p, y) :=
  ((H.offset_cd.comp (f := Prod.fst) (p, y) contDiffAt_fst).add clock_cd').sub (H.repairI_cd hy)

theorem lagE_cd (hx : x < s.Y p - s.c p) :
    ContDiffAt ℝ s.k (fun q => s.lagE q.1 q.2) (p, x) :=
  clock_cd'.add ((H.repairE_cd (lt_sub_comm.mp hx)).comp (p, x)
    (contDiffAt_fst.prodMk
      ((H.Y_cd.comp (f := Prod.fst) _ contDiffAt_fst).sub contDiffAt_snd)) :)

theorem defect_zero (hr : s.radius p y ∈ Icc 0.106 0.142) :
    s.defect p y = 0 :=
  sub_eq_zero.mpr (H.radius_bridge hr).2

theorem lagI_eq (hr : s.radius p y ≤ 0.142) :
    s.lagI p y = s.offset p + dial.clock y := by
  rw [lagI, repairI]
  rcases le_total (s.radius p y) 0.106 with he | he
  · rw [blend_left (by norm_num) he, sub_zero]
  rw [H.defect_zero ⟨he, hr⟩, blend, mul_zero, mul_zero, add_zero, sub_zero]

theorem lagE_eq (hr : 0.106 ≤ s.radius p (s.Y p - x)) :
    s.lagE p x = dial.clock x := by
  rw [lagE, repairE]
  rcases le_total 0.142 (s.radius p (s.Y p - x)) with he | he
  · rw [blend_right (by norm_num) he, add_zero]
  rw [H.defect_zero ⟨hr, he⟩, blend, mul_zero, mul_zero, add_zero, add_zero]

theorem lagI_core (hy : y ≤ -6) :
    exp (s.lagI p y) * (1 + 1/y) = s.CI p := by
  have hr : s.radius p y ≤ 0.142 := by
    have h := H.radius_mono.monotone (show y ≤ s.c p by rarith [hy, H.c_pos])
    rw [H.radius_c] at h
    darith [h]

  rw [H.lagI_eq hr, Real.exp_add, mul_assoc, dial.clock_core hy, CI]

theorem lagE_end (hx : x ≤ -6) : exp (s.lagE p x) * (1 + 1/x) = dial.price := by
  have h := H.radius_mono.monotone
    (show s.mid p ≤ s.Y p - x by rarith [hx, H.mid_bounds])
  rw [H.radius_mid] at h
  rw [H.lagE_eq (by darith [h]), dial.clock_core hx]

theorem lagI_mark (hy : -5 ≤ y) (hr : s.radius p y ≤ 0.141) :
    s.lagI p y = s.lagI p (s.c p) + 0.01*(y - s.c p) := by
  rw [H.lagI_eq (by darith [hr]), H.lagI_eq (by rw [H.radius_c]; norm_num),
      dial.clock_plain hy, dial.clock_plain (by change -5 ≤ _; rarith [H.c_pos])]
  rarith

theorem lagE_neck (hx : -5 ≤ x) (hr : 0.111 ≤ s.radius p (s.Y p - x)) :
    s.lagE p x = 0.01*x := by rw [H.lagE_eq (by darith [hr]), dial.clock_plain hx]

theorem lagI_rate (hr : s.radius p y ≤ 0.141) : deriv (s.lagI p) y = dial.rate y := by
  refine (((dial.clock_deriv y).const_add (s.offset p)).congr_of_eventuallyEq ?_).deriv
  have hc := (H.lift_radius y).up.diff.continuousAt
  exact (hc.eventually (ge_mem_nhds (show s.radius p y < 0.142 by darith [hr]))).mono
    fun _ h => H.lagI_eq h

theorem lagE_rate (hr : 0.111 ≤ s.radius p (s.Y p - x)) :
    deriv (s.lagE p) x = dial.rate x := by
  refine ((dial.clock_deriv x).congr_of_eventuallyEq ?_).deriv
  have hc : ContinuousAt (fun x => s.radius p (s.Y p - x)) x :=
    (H.lift_radius _).up.diff.continuousAt.comp (continuousAt_const.sub continuousAt_id)
  exact (hc.eventually (le_mem_nhds
    (show 0.106 < s.radius p (s.Y p - x) by darith [hr]))).mono fun _ h => H.lagE_eq h

end Active
end Riser
/-!
# Stage construction: filler and radial assembly

SB Xb1–Xb2, V.C5.5. Complete the construction of radial data (`Dry`/`SetUp`):
fill in the E chart and establish sign properties. `Riser.Active` keeps track
of the hypotheses. Obtain the needed family from a `Shot.Work` by slightly
shrinking the radius in the shot parameter.

The metric and gas fields are still placeholders in `Riser.stage`. At the
end of this file, the rest of the construction (filling in these fields and
proving their properties) is isolated as a sufficient condition for `Stages`.
-/

/-- Recipe for the two fields, given the stage with zero in those slots. -/
structure Kit where
  g : Stage → Cyl.Fabric
  root : Stage → V 4 → V 3 → ℝ

def blank (S : Stage) : Stage := { S with g := 0, root := 0 }

def Kit.install (K : Kit) (S : Stage) : Stage :=
  { S with g := K.g S.blank, root := K.root S.blank }

structure Prepared (K : Kit) (S : Stage) (n : ℕ) : Prop extends S.SetUp n where
  g_eq : S.g = K.g S.blank
  root_eq : S.root = K.root S.blank

def Kit.Completes (K : Kit) : Prop :=
  ∀ (F : Param → Stage) (p : Param) (n : ℕ),
    SoftAt (n+2) F p → (∀ᶠ q in 𝓝 p, Prepared K (F q) n) →
    (F p).Valid n ∧ SmoothAt n F p

namespace Riser

/-! ## Filler -/

def flat (x : ℝ) : ℝ := -(x^2 + 2*x)/2

section
variable (s : Riser)

def slope (p : Param) : ℝ := 0.0001 * (s.shot p).κ

def line (p : Param) (x : ℝ) : ℝ := s.slope p * (x+3)

def pad (p : Param) (x : ℝ) : ℝ := blend (-5) (-4) x (flat x) (s.line p x)

def qE (p : Param) (x : ℝ) : ℝ :=
  blend (-1.8) (-1.6) (x / s.b p) (s.pad p x) ((s.shot p).E.q x)

def RE (p : Param) (x : ℝ) : ℝ :=
  blend (-1.8) (-1.6) (x / s.b p) (-x) ((s.shot p).E.R x)

/-- Radial data ready for the stage. `g` and `root` placeholders. -/
def stage (p : Param) : Stage where
  shot := s.shot p
  δ := s.δ
  ε := s.ε
  b := s.b p
  m := p.2
  CI := s.CI p
  CE := dial.price
  height := s.height p
  radius := s.radius p
  lagI := s.lagI p
  lagE := s.lagE p
  qE := s.qE p
  RE := s.RE p
  g := 0
  root := 0

end

variable {s : Riser} {p : Param} {x y r : ℝ}

theorem pad_left (hx : x ≤ -5) : s.pad p x = flat x := blend_left (by norm_num) hx

theorem pad_right (hx : -4 ≤ x) : s.pad p x = s.line p x :=
  blend_right (by norm_num) hx

theorem flat_cd {k : ℕ∞ω} : ContDiff ℝ k flat :=
  (((contDiff_id.pow _).add (contDiff_const.mul contDiff_id)).neg).div_const _

theorem flat_up (hx : x ≤ -4) : Up flat x :=
  Up.mk ((((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul _)).neg).div_const _)
    (by norm_num; rarith [hx])

theorem flat_le (hx : x ≤ -4) : flat x ≤ -4 := by
  rw [flat]; rarith [hx, sq_nonneg (x+4)]

theorem flat_lower (hl : -5 ≤ x) (hx : x ≤ -4) : -20 ≤ flat x := by
  rw [flat]; rarith [hl, hx, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hx)]

theorem dline : HasDerivAt (s.line p) (s.slope p) x :=
  (((hasDerivAt_id' x).add_const _).const_mul _).congr_deriv (mul_one _)

namespace Active
variable (H : s.Active p)
include H

theorem slope_pos : 0 < s.slope p := mul_pos (by norm_num) H.double.κ_pos

theorem slope_le : s.slope p ≤ 1 := by rw [slope]; darith [H.double.κ_le]

theorem line_lower (hl : -5 ≤ x) : -2 ≤ s.line p x := by
  rw [line]; rarith [mul_le_mul_of_nonneg_left hl H.slope_pos.le, H.slope_le]

theorem pad_up : Up (s.pad p) x :=
  up_blend (by norm_num) flat_up (fun _ => Up.mk dline H.slope_pos)
    (fun hl hu => le_trans (flat_le hu) (le_trans (by norm_num) (H.line_lower hl)))

theorem pad_mono : StrictMono (s.pad p) :=
  strictMonoOn_univ.mp (strictMono_up convex_univ (fun _ _ => H.pad_up))

theorem pad_lower (hl : -5 ≤ x) : -20 ≤ s.pad p x := by
  apply le_trans _ (H.pad_mono.monotone hl)
  rw [pad_left le_rfl]
  exact flat_lower le_rfl (by norm_num)

omit H in
theorem pad_root : s.pad p (-3) = 0 := by
  rw [pad_right (by norm_num), line, neg_add_cancel, mul_zero]

theorem pad_pos (hl : -3 < x) : 0 < s.pad p x := by
  have h := H.pad_mono hl; rwa [pad_root] at h

theorem qE_left (hx : x ≤ -2) : s.qE p x = s.pad p x :=
  blend_left (by norm_num) ((div_le_iff₀ H.b_pos).mpr (by darith [hx, H.b_lt]))

theorem RE_left (hx : x ≤ -2) : s.RE p x = -x :=
  blend_left (by norm_num) ((div_le_iff₀ H.b_pos).mpr (by darith [hx, H.b_lt]))

theorem qE_end (hx : x ≤ -5) : s.qE p x = flat x := by
  rw [H.qE_left (by rarith [hx]), pad_left hx]

theorem qE_right (hx : -1.5*s.b p < x) : s.qE p x = (s.shot p).E.q x :=
  blend_right (by norm_num) ((le_div_iff₀ H.b_pos).mpr (by darith [hx, H.b_pos]))

theorem RE_right (hx : -1.5*s.b p < x) : s.RE p x = (s.shot p).E.R x :=
  blend_right (by norm_num) ((le_div_iff₀ H.b_pos).mpr (by darith [hx, H.b_pos]))

theorem qE_root : s.qE p (-3) = 0 := by rw [H.qE_left (by norm_num), pad_root]

theorem qE_neg (hx : x < -3) : s.qE p x < 0 := by
  have h := H.pad_mono hx; rw [pad_root] at h
  rwa [H.qE_left (by rarith [hx])]

private theorem eq_pad (hx : x < -2) : s.qE p =ᶠ[𝓝 x] s.pad p :=
  (eventually_le_nhds hx).mono fun _ => H.qE_left

theorem qE_up (hx : x ≤ -3) : Up (s.qE p) x :=
  H.pad_up.congr (H.eq_pad (by rarith [hx]))

theorem dqE_root : deriv (s.qE p) (-3) = s.slope p := by
  rw [(H.eq_pad (by norm_num)).deriv_eq]
  exact (dline.congr_of_eventuallyEq
    ((eventually_ge_nhds (by norm_num)).mono fun _ => pad_right)).deriv

private theorem overlap_true (hx : -1.8 ≤ x / s.b p) : -(2*s.b p) < x := by
  darith [(le_div_iff₀ H.b_pos).mp hx, H.b_pos]

private theorem blend_fill {D : Set ℝ} {f g : ℝ} (hD : Convex ℝ D)
    (hf : x < 0 → f ∈ D) (hg : -(2*s.b p) < x → g ∈ D) :
    blend (-1.8) (-1.6) (x / s.b p) f g ∈ D := by
  rcases le_total (-1.6) (x / s.b p) with hr | hr
  · rw [blend_right (by norm_num) hr]
    exact hg (H.overlap_true (by darith [hr]))
  have hp : x < 0 := by darith [(div_le_iff₀ H.b_pos).mp hr, H.b_pos]
  rcases le_total (x / s.b p) (-1.8) with hl | hl
  · rw [blend_left (by norm_num) hl]; exact hf hp
  exact blend_mem hD (hf hp) (hg (H.overlap_true hl))

theorem qE_lower (hl : -5 ≤ x) (hx : x < s.Y p - s.c p) : -20 ≤ s.qE p x :=
  H.blend_fill (convex_Ici _) (fun _ => H.pad_lower hl)
    (fun h => le_trans (by norm_num) (H.double.qE_bound _ h hx).1.le)

theorem RE_pos (hx : x < s.Y p - s.c p) : 0 < s.RE p x :=
  H.blend_fill (convex_Ioi _) (fun h => neg_pos.mpr h)
    (fun h => (H.double.frozenE _ h hx).R_pos)

theorem slope_cd : ContDiffAt ℝ s.k s.slope p :=
  contDiffAt_const.mul
    (((H.high.I _ H.double.c_lt).k.comp p (contDiffAt_id.prodMk H.c_cd) :).neg)

theorem pad_cd : ContDiffAt ℝ s.k (fun z => s.pad z.1 z.2) (p, x) :=
  cd_blend (nat_le_top _) (by norm_num) contDiffAt_snd
    (fun _ => ((flat_cd (k := s.k)).comp_contDiffAt (p, x) contDiffAt_snd :))
    (fun _ => (H.slope_cd.comp (f := Prod.fst) (p, x) contDiffAt_fst).mul
      (contDiffAt_snd.add contDiffAt_const))

private theorem scale_cd : ContDiffAt ℝ s.k (fun z => z.2 / s.b z.1) (p, x) :=
  contDiffAt_snd.div (H.b_cd.comp (f := Prod.fst) (p, x) contDiffAt_fst) H.b_pos.ne'

theorem qE_cd (hx : x < s.Y p - s.c p) :
    ContDiffAt ℝ s.k (fun z => s.qE z.1 z.2) (p, x) :=
  cd_blend (nat_le_top _) (by norm_num) H.scale_cd (fun _ => H.pad_cd)
    (fun h => (H.high.E _ (H.overlap_true h) hx).q)

theorem RE_cd (hx : x < s.Y p - s.c p) :
    ContDiffAt ℝ s.k (fun z => s.RE z.1 z.2) (p, x) :=
  cd_blend (nat_le_top _) (by norm_num) H.scale_cd (fun _ => contDiffAt_snd.neg)
    (fun h => (H.high.E _ (H.overlap_true h) hx).R)

theorem soft (K : Kit) : SoftAt s.k (K.install ∘ s.stage) p where
  high := H.high
  b := H.b_cd
  CI := H.CI_cd
  CE := contDiffAt_const
  height hr := (H.lift_height hr).cd
  radius y := (H.lift_radius y).cd
  lagI hy := H.lagI_cd hy
  lagE hx := H.lagE_cd hx
  qE hx := H.qE_cd hx
  RE hx := H.RE_cd hx

end Active

/-! ## Two convexity bounds -/

private theorem convex {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hd : ∀ y ∈ D, HasDerivAt f (f' y) y)
    (hd' : ∀ y ∈ D, ∃ d : ℝ, HasDerivAt f' d y ∧ 0 ≤ d) : ConvexOn ℝ D f := by
  refine convexOn_of_hasDerivWithinAt2_nonneg hD
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (f'' := deriv f') ?_ ?_
  · intro y hy
    obtain ⟨_, hd, _⟩ := hd' y (interior_subset hy)
    exact hd.differentiableAt.hasDerivAt.hasDerivWithinAt
  · intro y hy
    obtain ⟨_, hd, h⟩ := hd' y (interior_subset hy)
    rwa [hd.deriv]

private theorem dk_term {I : Radial} (h : I.FrozenAt y) :
    0 ≤ 2 + (-2 + 3*I.A y + 3*I.C y) := by
  have ha : 0 < I.A y := mul_pos (mul_pos (by norm_num) h.l_pos) h.P_pos
  have hc : 0 ≤ I.C y := mul_nonneg (sq_nonneg _) <|
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun z hz =>
      div_nonneg (mul_nonneg (sq_nonneg _) (zpow_nonneg (le_of_lt hz) _)) (le_of_lt hz)
  rarith [ha, hc]

namespace Active
variable (H : s.Active p)
include H

theorem convexI :
    ConvexOn ℝ (Iio (s.Y p - s.h p)) (fun y => y^2 - (s.shot p).I.q y) := by
  apply convex (f' := fun y => 2*y + (s.shot p).I.k y) (convex_Iio _)
  · intro y hy
    exact ((hasDerivAt_pow 2 y).sub (H.double.frozenI y hy).dq).congr_deriv
      (by norm_num [sub_neg_eq_add])
  · intro y hy
    have h := H.double.frozenI y hy
    have hl : HasDerivAt (fun y => 2*y) 2 y :=
      ((hasDerivAt_id' y).const_mul _).congr_deriv (mul_one _)
    exact ⟨_, hl.add h.dk, dk_term h⟩

/-- Just left of c, a chord over `[c-1,c]` suffices. -/
theorem qI_chord {d : ℝ} (hd : d ∈ Icc 0 0.02) :
    -1 < (s.shot p).I.q (s.c p - d) := by
  have hc : s.c p < _ := H.double.c_lt
  have ha : s.c p - 1 < s.Y p - s.h p := by rarith [hc]
  have hm := H.convexI.2 ha hc hd.1 (show 0 ≤ 1-d by darith [hd.2]) (by rarith)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show d*(s.c p - 1) + (1-d)*s.c p = s.c p - d by rarith] at hm

  have h0 : (s.shot p).I.q (s.c p) = 0 := H.double.qI_c
  simp only [h0] at hm
  have hb := H.double.qI_bound _ (by rarith [H.c_pos]) ha
  darith [hm, hd.2, mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hd.1, sq_nonneg d]

theorem qI_mark (hr : r ∈ Icc 0.08 0.103) :
    -1 < (s.shot p).I.q (s.height p r) := by
  rw [height_mark hr]
  rcases le_or_gt r 0.1 with h | h
  · rw [← neg_sub 0.1, ← sub_eq_add_neg]
    exact H.qI_chord ⟨by darith [h], by darith [hr.1]⟩
  exact (by norm_num : (-1 : ℝ) < 0).trans
    (H.double.qI_pos _ (by rarith [h]) (by darith [hr.2, H.length_large, H.h_lt_one]))

/-- Lower bound in the detuned neck. -/
theorem quadraticE (hx : |x| < 2*s.b p) :
    p.2 + 0.2*x^2 ≤ (s.shot p).E.q x := by
  let D := Ioo (-(2*s.b p)) (2*s.b p)
  let q := (s.shot p).E.q
  have hub : 2*s.b p < s.Y p - s.c p := by rarith [H.b_lt, H.length_large]
  have hd (y) (hy : y ∈ D) :
      HasDerivAt (fun x => q x - 0.2*x^2) (deriv q y - 0.4*y) y := by
    have h := H.double.frozenE y hy.1 (hy.2.trans hub)
    exact h.dq.differentiableAt.hasDerivAt.sub
      (((hasDerivAt_pow 2 y).const_mul _).congr_deriv (by norm_num; darith))

  have hc : ConvexOn ℝ D (fun x => q x - 0.2*x^2) := by
    apply convex (convex_Ioo _ _) hd
    intro y hy
    have h : 0.49 < deriv (deriv q) y := (H.double.convex y (abs_lt.mpr hy)).1
    have hu : Up (deriv q) y := lt_trans (by norm_num) h
    exact ⟨_, hu.diff.hasDerivAt.sub ((hasDerivAt_id' y).const_mul _), by darith [h]⟩
  have h0 : 0 ∈ D := ⟨by rarith [H.b_pos], by rarith [H.b_pos]⟩
  have dz : deriv q 0 = 0 :=
    (H.double.frozenE 0 h0.1 (h0.2.trans hub)).dq.deriv.trans (by rw [H.double.k_zero, neg_zero])
  have hz : IsMinOn (fun x => q x - 0.2*x^2) D 0 := by
    refine hc.isMinOn_of_rightDeriv_eq_zero (mem_interior_iff_mem_nhds.mpr (isOpen_Ioo.mem_nhds h0)) ?_
    rw [(hd 0 h0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _), dz,
      mul_zero, sub_zero]
  have hm : q 0 - 0.2*0^2 ≤ q x - 0.2*x^2 := hz (abs_lt.mp hx)
  change _ ≤ q x
  rarith [hm, (show q 0 = p.2 from H.double.value)]

private theorem quadratic_pos (hx : |x| < 2*s.b p) (hd : 0.1*s.b p ≤ |x|) :
    0 < (s.shot p).E.q x := by
  have h := pow_le_pow_left₀ (by darith [H.b_pos]) hd 2
  rw [sq_abs] at h
  darith [h, H.quadraticE hx, (abs_lt.mp H.m_bound).1, sq_nonneg (s.b p)]

theorem h_lt : s.h p < 0.1*s.b p := by
  rcases le_or_gt 0 p.2 with hm | hm
  · have e : s.h p = 0 := H.double.h_zero hm
    darith [e, H.b_pos]
  by_contra! hn
  have hh : s.h p < s.b p := H.double.h_range.2
  have hx : |s.h p| < 2*s.b p :=
    abs_lt.mpr ⟨by darith [hn, H.b_pos], by rarith [hh, H.b_pos]⟩
  exact (H.quadratic_pos hx (hn.trans (le_abs_self _))).ne' (H.double.h_split hm).2

theorem qE_shoulder (hl : -3 < x) (hu : x ≤ -0.1*s.b p) : 0 < s.qE p x := by
  refine H.blend_fill (convex_Ioi _) (fun _ => H.pad_pos hl) (fun hx => ?_)
  exact H.quadratic_pos (abs_lt.mpr ⟨hx, by darith [hu, H.b_pos]⟩)
    (by rarith [hu, neg_le_abs x])

theorem qE_pos_double (hm : p.2 = 0) (hl : -3 < x) (hu : x < s.Y p - s.c p)
    (hx : x ≠ 0) : 0 < s.qE p x := by

  refine H.blend_fill (convex_Ioi _) (fun _ => H.pad_pos hl) (fun he => ?_)
  change 0 < (s.shot p).E.q x
  rcases le_or_gt x 0 with he' | he'
  · apply lt_of_lt_of_le _ (H.quadraticE (abs_lt.mpr ⟨he, by rarith [he', H.b_pos]⟩))
    darith [hm, sq_pos_of_ne_zero hx]
  exact H.double.qE_pos x ((H.double.h_zero hm.ge).trans_lt he') hu

/-! ## Bringing the radial pieces together -/

private theorem qI_lower (hl : -5 ≤ y) (hu : y < s.Y p - s.h p) :
    -20 ≤ (s.shot p).I.q y := by
  rcases le_total y (-4) with h | h
  · rw [(H.double.core y h).q]
    exact flat_lower hl h
  exact (abs_le.mp (H.double.qI_bound y h hu)).1

theorem lagI_deriv (hr : s.radius p y ≤ 0.141) :
    0 < deriv (s.lagI p) y ∧ 0 < 1 + (s.shot p).I.q y * deriv (s.lagI p) y := by
  rw [H.lagI_rate hr]
  have hy := H.left_zone (le_trans hr (by norm_num))
  exact ⟨dial.rate_pos, dial.rate_good (fun h => (H.double.core y (by change y ≤ -5 at h; rarith [h])).q)
    (fun h => H.qI_lower h hy)⟩

theorem lagE_deriv (hr : 0.111 ≤ s.radius p (s.Y p - x)) :
    0 < deriv (s.lagE p) x ∧ 0 < 1 + s.qE p x * deriv (s.lagE p) x := by
  rw [H.lagE_rate hr]
  have hx := lt_sub_comm.mp (H.right_zone (le_trans (by norm_num) hr))
  exact ⟨dial.rate_pos, dial.rate_good H.qE_end (fun h => H.qE_lower h hx)⟩

theorem dry (K : Kit) : (K.install (s.stage p)).Dry where
  double := H.double
  δ_pos := H.δ_pos
  ε_range := H.ε_range
  m_bound := H.m_bound
  h_lt := H.h_lt
  radius_pos := H.radius_pos
  height_radius := H.height_radius
  radius_height := H.radius_height
  height_mono := H.height_mono
  height_core hr := height_core (s := s) (p := p) hr.2
  height_mark := height_mark (s := s) (p := p)
  height_mid := H.height_mid
  height_neck := height_neck (s := s) (p := p)
  height_end := height_end (s := s) (p := p)
  lag_match hl hu := H.repair_match ⟨hl, hu⟩
  CI_pos := CI_pos (s := s) (p := p)
  CE_pos := dial.price_pos
  lagI_core := H.lagI_core
  lagE_end := H.lagE_end
  lagI_mark := H.lagI_mark
  lagE_neck := H.lagE_neck
  lagI_deriv := H.lagI_deriv
  lagE_deriv := H.lagE_deriv
  qI_mark := H.qI_mark
  RE_pos := H.RE_pos
  RE_eq hl _ := H.RE_right hl
  qE_eq hl _ := H.qE_right hl
  RE_end hx := H.RE_left (le_trans hx (by norm_num))
  qE_end := H.qE_end
  qE_left := H.qE_neg
  dqE_left := H.qE_up
  qE_root := H.qE_root
  dqE_root := H.dqE_root
  qE_shoulder := H.qE_shoulder
  qE_pos_double hm := H.qE_pos_double hm

variable {n : ℕ}

theorem prepared (K : Kit) (hk : s.k = n+2) (hn : 3 ≤ n) :
    Prepared K (K.install (s.stage p)) n where
  toDry := H.dry K
  order := hn
  soft := by rw [← hk]; exact (H.soft K).freeze
  g_eq := rfl
  root_eq := rfl

theorem complete {K : Kit} (hK : K.Completes) (hk : s.k = n+2) (hn : 3 ≤ n) :
    (K.install (s.stage p)).Valid n ∧ SmoothAt n (K.install ∘ s.stage) p :=
  hK _ _ _ (by rw [← hk]; exact H.soft K)
    (H.eventually.mono fun _ h => h.prepared K hk hn)

end Active
end Riser

/-! ## From a working family to a family of stages -/

namespace Production

variable {δ ε : ℝ} {n : ℕ}
variable (W : Shot.Work δ ε (n+2))

def data : Riser where
  δ := δ
  ε := ε
  k := n+2
  shot := Function.uncurry W.shot
  b := fun p => W.b p.1

def cap (a : ℝ) : ℝ := 0.000001 * W.b a ^ 2

def radius (a : ℝ) : ℝ := W.radius a * cap W a / (W.radius a + cap W a)

theorem cap_pos (a) : 0 < cap W a := by
  have hb := (W.geometry a 0 (by rw [abs_zero]; exact W.radius_pos a)).b_range.1
  exact mul_pos (by norm_num) (sq_pos_of_pos hb)

theorem den_pos (a) : 0 < W.radius a + cap W a := add_pos (W.radius_pos a) (cap_pos W a)

theorem radius_pos (a) : 0 < radius W a :=
  div_pos (mul_pos (W.radius_pos a) (cap_pos W a)) (den_pos W a)

theorem radius_cd : ContDiff ℝ ∞ (radius W) := by
  have hc : ContDiff ℝ ∞ (cap W) := contDiff_const.mul (W.smooth_b.pow _)
  exact (W.smooth_radius.mul hc).div (W.smooth_radius.add hc)
    (fun a => (den_pos W a).ne')

variable {a m : ℝ}

theorem allowed (h : |m| < radius W a) : |m| < W.radius a :=
  h.trans_le ((div_le_iff₀ (den_pos W a)).mpr (by rarith [sq_nonneg (W.radius a)]))

theorem capped (h : |m| < radius W a) : |m| < cap W a :=
  h.trans_le ((div_le_iff₀ (den_pos W a)).mpr (by rarith [sq_nonneg (cap W a)]))

variable (hd : 0 < δ) (he : ε ∈ Ioc 0 0.000001)
include hd he

theorem good {p : Param} (h : |p.2| < radius W p.1) : (data W).Good p where
  double := W.geometry _ _ (allowed W h)
  δ_pos := hd
  ε_range := he
  m_bound := capped W h
  order := (zero_lt_one.trans_le (one_le n)).ne'
  high := W.high _ _ (allowed W h)
  b_cd := ((W.smooth_b.of_le (nat_le_top (n+2))).comp contDiff_fst).contDiffAt

theorem active (h : |m| < radius W a) : (data W).Active (a, m) := by
  have hevent : ∀ᶠ p : Param in 𝓝 (a, m), |p.2| < radius W p.1 :=
    (isOpen_lt continuous_snd.abs ((radius_cd W).continuous.comp continuous_fst)).mem_nhds h
  exact Riser.Active.mk' (hevent.mono fun _ => good W hd he)

include W in
theorem produce (hn : 3 ≤ n) {K : Kit} (hK : K.Completes) :
    Nonempty (Show δ ε n) :=
  ⟨{
    stage := fun p m => K.install ((data W).stage (p, m))
    radius := radius W
    b := W.b
    radius_pos := radius_pos W
    smooth_radius := radius_cd W
    smooth_b := W.smooth_b
    valid := fun _ _ h => ((active W hd he h).complete hK rfl hn).1
    δ_eq := fun _ _ => rfl
    ε_eq := fun _ _ => rfl
    b_eq := fun _ _ => rfl
    m_eq := fun _ _ => rfl
    smooth := fun _ _ h => ((active W hd he h).complete hK rfl hn).2
    sameI := fun _ _ h => W.sameI _ _ (allowed W h)
    access := fun _ _ h => W.access _ _ (allowed W h)
    tiny := W.tiny
  }⟩

end Production

theorem Kit.stages [Shots] {K : Kit} (hK : K.Completes) : Stages := by
  obtain ⟨δ, hd, d⟩ := Shots.exists_work
  refine ⟨δ, hd, ?_⟩
  intro ε he n hn
  obtain ⟨W⟩ := d ε he.1 (n+2)
  exact Production.produce W hd he hn hK

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage
