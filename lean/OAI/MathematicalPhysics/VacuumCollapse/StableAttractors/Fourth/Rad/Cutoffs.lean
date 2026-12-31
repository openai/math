module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.Evolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRounding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT

/-!
# Periodic weights

Within the proof of the radiative solver, we build:

* Shutters as needed in `Rad.Evolution` (`Stage.setup`).
* Weights for spatial localization of the evolution and its packets.
* Cutoffs for the transverse positive commutator.

We use fixed one-dimensional `Profile`s with constant tails. Rescale
twice, subtract, exponentiate, etc., to get the pre-periodization
function (`Recipe`) with uniform symbol bounds. `Paint` periodicizes
and lifts to Q. Whenever the rescaling price is low enough,
`Recipe.low` guarantees spectral localization as needed.

In particular, along any one axis, the exponential of a negative
cutoff times a squared log gives a "shutter" with controlled logarithmic
derivative (`Stage.Axis`). We use this for temporal damping and for a
spatial iris weight; in contrast, our Morawetz weights use a primitive
of a narrow squared bump, with wider tail correction.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad

set_option autoImplicit false

open scoped Dominance Price

open Scale Torus Q Window
open scoped Real ContDiff Topology

namespace Cut

/-! ### Lifting a cutoff profile to a torus coordinate -/

section
open Real.Angle

def wrap (t : ℝ) := (t : Real.Angle).toReal

lemma wrap_mem {t : ℝ} (h : t ∈ Set.Ioc (-π) π) : wrap t = t :=
  toReal_coe_eq_self_iff.mpr h

lemma wrap_small {t : ℝ} (h : |t| ≤ 2) : wrap t = t := by
  apply wrap_mem
  rw [abs_le] at h
  exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

lemma wrap_zero : wrap 0 = 0 := wrap_small (by norm_num)

lemma wrap_shift (t : ℝ) : ∃ k : ℤ, wrap t - t = 2 * π * k :=
  angle_eq_iff_two_pi_dvd_sub.mp (coe_toReal _)

def wall (i : Fin 4) (c : ℝ) (f : ℝ → ℝ) (x : X 4) : ℝ :=
  f (wrap (x i - c))

lemma wall_per (i : Fin 4) (c : ℝ) (f : ℝ → ℝ) : Per (wall i c f) := by
  intro x k
  simp only [wall, Pi.add_apply, step_apply, wrap]
  congr 2
  exact angle_eq_iff_two_pi_dvd_sub.mpr ⟨k i, by ring⟩

def Tail (f : ℝ → ℝ) : Prop := ∀ t u, 2 ≤ |t| → 2 ≤ |u| → f t = f u

lemma wall_germ (i : Fin 4) (c : ℝ) {f : ℝ → ℝ} (h : Tail f) (x : X 4) :
    wall i c f =ᶠ[𝓝 x] fun y => f (y i + (wrap (x i - c) - x i)) := by
  let t (y : X 4) := y i + (wrap (x i - c) - x i)
  have ht : Continuous t := by unfold t; fun_prop
  have tx : t x ∈ Set.Ioc (-π) π := by
    simpa only [t, wrap, add_sub_cancel] using toReal_mem_Ioc (↑(x i - c))
  filter_upwards [ht.continuousAt (Ioo_mem_nhds tx.1 (show t x < π+1 by linarith [tx.2]))]
    with y ⟨lo, hi⟩
  change f (wrap (y i - c)) = f (t y)
  have e : ((t y : ℝ) : Real.Angle) = ↑(y i - c) := by
    obtain ⟨k, hk⟩ := wrap_shift (x i - c)
    exact angle_eq_iff_two_pi_dvd_sub.mpr ⟨k, by unfold t; linarith⟩
  unfold wrap
  rw [← e]
  by_cases hy : t y ≤ π
  · rw [toReal_coe_eq_self_iff.mpr ⟨lo, hy⟩]
  · have := Real.pi_gt_three
    rw [toReal_coe_eq_self_sub_two_pi_iff.mpr ⟨by linarith, by linarith⟩]
    exact h _ _ (by linarith [neg_le_abs (t y - 2*π)]) (by linarith [le_abs_self (t y)])

end

lemma wall_derivative (i j : Fin 4) (c : ℝ) {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    (h : Tail f) (x : X 4) :
    pd j (cx (wall i c f)) x = (if j = i then ↑(wall i c (deriv f) x) else 0) := by
  let p : X 4 → ℝ := fun y => y i + (wrap (x i - c) - x i)
  have e : p x = wrap (x i - c) := by simp [p]
  have hp : HasFDerivAt p (Axes.coord i) x := (Axes.coord i).hasFDerivAt.add_const _
  have hfp := ((hd (p x)).hasDerivAt.comp_hasFDerivAt x hp).congr_of_eventuallyEq (wall_germ i c h x)
  have hh := Complex.ofRealCLM.hasFDerivAt.comp x hfp
  change fderiv ℝ (Complex.ofRealCLM ∘ wall i c f) x (axis (X 4) j) = _
  rw [hh.fderiv, e]
  simp [wall]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

abbrev Paint (K : Scale) (i : Fin 4) (c : ℋ ℝ) (f : ℋ (ℝ → ℝ)) : Q K :=
  Q.mk K (cx (wall i c f))

/-- One-dimensional symbol bounds; tails constant, so ready to periodicize. -/
structure Recipe (K : Scale) (a p : ℝ) (f : ℋ (ℝ → ℝ)) : Prop where
  tail : Ev (Tail f)
  pigment (t : ℋ ℝ) : K.g.Sym ⊤ f t (fun _ => K.val ^ a) (K.val ^ p)

variable {K : Scale} {a p : ℝ} {f : ℋ (ℝ → ℝ)}

namespace Recipe

variable (h : Recipe K a p f) (i : Fin 4) (c : ℋ ℝ)
include h

lemma diff : Ev (Differentiable ℝ f) := Ev.forall_iff.mpr fun t => (h.pigment t).uc.diff le_top

lemma sym (x : ℋ (X 4)) :
    K.g.Sym ⊤ (cx (wall i c f)) x (fun _ => K.val ^ a) (K.val ^ p) := by
  let shift : ℋ (X 4 → ℝ) := fun y => y i + (wrap (x i - c) - x i)
  have hd : K.g.Drift ⊤ shift x (fun _ => K.val ^ a) (K.val ^ (-a)) :=
    (Gauge.Drift.of_linear (Axes.coord i) (fun _ => by dominance)).add (.const _)
  apply Gauge.Sym.clm _ Complex.ofRealCLM
  apply ((h.pigment _).comp (hd.fits (fun _ => by dominance))).congr
  evt [h.tail]
  exact wall_germ i c ‹_› x

omit h in
lemma per : Ev (Per (cx (wall i c f))) := by
  evt []
  exact (wall_per i c f).comp _

lemma paint : Rep (cx (wall i c f)) (Paint K i c f) :=
  rep_mk (.of_sym (per i c) p a (h.sym i c))

lemma real : bar (Paint K i c f) = Paint K i c f :=
  (h.paint i c).bar_eq

lemma size : U p (Paint K i c f) := by
  apply (h.paint i c).u.mpr
  intro x
  dominance only [(h.sym i c x).val]

lemma dv_size : U (p+a) (dv i (Paint K i c f)) := by
  apply ((h.paint i c).dv i).u.mpr
  intro x
  have hp := ((h.sym i c x).pd i (l := ⊤) le_top).val
  dominance only [hp]

lemma derivative : Rep (cx (wall i c (deriv f))) (dv i (Paint K i c f)) := by
  apply ((h.paint i c).dv i).congr
  evt [h.diff, h.tail]
  funext x
  rw [wall_derivative _ _ _ ‹_› ‹_›, ite_eq_left rfl]
  rfl

lemma off (j : Fin 4) (hne : j ≠ i) : dv j (Paint K i c f) = 0 := by
  refine Rep.eq ?_ Rep.zero
  apply ((h.paint i c).dv j).congr
  evt [h.diff, h.tail]
  funext x
  rw [wall_derivative _ _ _ ‹_› ‹_›, ite_eq_right hne]
  rfl

lemma time : Time (Paint K 0 c f) :=
  time_of_dv (fun j => h.off 0 c _ j.succ_ne_zero)

end Recipe

lemma Recipe.low {s : Stage} (h : Recipe s.K a p f) (i : Fin 4) (c : ℋ ℝ) (ha : a ≤ s.low) :
    s.Low (Paint s.K i c f) := by
  intro k hk
  have hf := ((regT_sym_iff (per i c) (fun _ => a) p).mp (h.sym i c)).2.2
  apply Stage.slow_of_all
  intro j
  exact (hf k ((h.paint i c).sp.mp hk) j).mono ha

/-! ### Rescaling fixed profiles -/

structure Profile (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  pos (x : ℝ) : 2 ≤ x → g x = g 2
  neg (x : ℝ) : x ≤ -2 → g x = g (-2)

lemma Profile.pigment {g : ℝ → ℝ} (hg : Profile g) {R : ℋ ℝ}
    (hr : K.Bd a R⁻¹) (x : ℋ ℝ) :
    K.g.Sym ⊤ (fun t => g (t / R)) x (fun _ => K.val ^ a) (K.val ^ (0:ℝ)) := by
  let u : ℋ (ℝ → ℝ) := fun y => y / R
  have drift : K.g.Drift ⊤ u x (fun _ => K.val ^ a) 1 := by
    unfold u
    simp only [div_eq_inv_mul]
    apply Gauge.Drift.of_linear (R⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    intro i
    change K.g.Dom (R⁻¹ * axis ℝ i) _
    dominance only [hr]
  suffices K.g.Sym ⊤ (fun y => g (u y)) x (fun _ => K.val ^ a) 1 from
    this.mono (by dominance)
  have cont : Ev (Continuous u) := by evt []; unfold u; fun_prop
  by_cases hp : Ev (2 < u x)
  · apply (Gauge.Sym.fixed (g 2)).congr
    evt [hp, cont]
    filter_upwards [cont.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact hg.pos _ hy.le
  by_cases hn : Ev (u x < -2)
  · apply (Gauge.Sym.fixed (g (-2))).congr
    evt [hn, cont]
    filter_upwards [cont.continuousAt.eventually (gt_mem_nhds hn)] with y hy
    exact hg.neg _ hy.le
  apply drift.smooth (fun _ _ => hg.smooth.contDiffAt)
  apply Gauge.Safe.of_compact (isCompact_Icc (a := -2) (b := 2))
  rw [← Ev.not_iff] at hp hn
  evt [hp, hn]
  exact ⟨not_lt.mp hn, not_lt.mp hp⟩

lemma Recipe.exp (h : Recipe K a 0 f) (hn : Ev (∀ t, f t ≤ 0)) :
    Recipe K a 0 (fun t => Real.exp (f t)) where
  tail := by
    have ht := h.tail
    evt [ht]
    exact fun t u h₁ h₂ => congrArg Real.exp (ht t u h₁ h₂)
  pigment t := by
    apply ((h.pigment t).drift.mono (by dominance)).exp
    have : Ev (|Real.exp (f t)| ≤ 1) := by
      evt [hn]
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; apply hn
    dominance only [this]

def ρ (x : ℝ) := Real.smoothTransition (2 - x*x)

lemma ρ_nonneg (x : ℝ) : 0 ≤ ρ x := Real.smoothTransition.nonneg _

lemma ρ_le (x : ℝ) : ρ x ≤ 1 := Real.smoothTransition.le_one _

lemma ρ_zero {x : ℝ} (hx : 2 ≤ |x|) : ρ x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs x]

lemma ρ_one {x : ℝ} (hx : |x| ≤ 1) : ρ x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [sq_abs x, abs_nonneg x]

lemma profile_of_tail {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) {c : ℝ}
    (h : ∀ x, 2 ≤ |x| → g x = c) : Profile g where
  smooth := hs
  pos x hx := (h _ (hx.trans (le_abs_self _))).trans (h _ (by simp)).symm
  neg x hx := (h _ (by linarith [neg_le_abs x])).trans (h _ (by simp)).symm

lemma profile_ρ : Profile ρ :=
  profile_of_tail (Real.smoothTransition.contDiff.comp (by fun_prop)) (fun _ => ρ_zero)

def bump (r t : ℝ) := ρ (t / r)

lemma bump_one {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ r) : bump r t = 1 := by
  apply ρ_one
  rw [abs_div, abs_of_pos hr]
  exact (div_le_one hr).mpr ht

lemma bump_zero {r t : ℝ} (hr : 0 < r) (ht : 2*r ≤ |t|) : bump r t = 0 := by
  apply ρ_zero
  rw [abs_div, abs_of_pos hr]
  exact (le_div_iff₀ hr).mpr ht

structure Width (K : Scale) (a : ℝ) (R : ℋ ℝ) : Prop where
  pos : Ev (0 < R)
  small : Ev (R ≤ 1)
  mag : K.Mag (-a) R

variable {R : ℋ ℝ}

namespace Width

lemma of_mag (h : K.Mag (-a) R) (hp : Ev (0 < R)) (ha : 0 < a) :
    Width K a R :=
  ⟨hp, by dominance, h⟩

lemma pw (K : Scale) {a : ℝ} (ha : 0 < a) : Width K a (K.val ^ (-a)) :=
  of_mag (by dominance) (by evt []; exact Real.rpow_pos_of_pos K.pos _) ha

lemma inv (h : Width K a R) : K.Bd a R⁻¹ := by dominance only [h.mag]

lemma bump_recipe (h : Width K a R) : Recipe K a 0 (bump R) where
  tail := by
    evt [h.pos, h.small]
    intro t u ht hu
    rw [bump_zero ‹_› (by linarith), bump_zero ‹_› (by linarith)]
  pigment := profile_ρ.pigment h.inv

end Width

/-! ### Exponential weights and their derivatives -/

def ink (r t : ℝ) := (Real.log r)^2 * (bump r t - 1)

def veil (r t : ℝ) := Real.exp (ink r t)

lemma ink_nonpos (r t : ℝ) : ink r t ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (ρ_le _))

lemma ink_zero {t r : ℝ} (hr : 0 < r) (ht : |t| ≤ r) : ink r t = 0 := by
  simp [ink, bump_one hr ht]

lemma veil_plateau {t r : ℝ} (ht : |t| < r) : veil r t = 1 ∧ deriv (ink r) t = 0 := by
  have hr := (abs_nonneg _).trans_lt ht
  have h : ink r =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with x hx
    exact ink_zero hr hx.le
  exact ⟨by simp [veil, h.self_of_nhds], by rw [h.deriv_eq]; simp⟩

lemma ink_sign {r : ℝ} (t : ℝ) (hr : 0 < r) :
    ∃ q, 0 ≤ q ∧ deriv (ink r) t = q * (-t) := by
  let v (x : ℝ) := 2 - x / r * (x / r)
  have hd : DifferentiableAt ℝ Real.smoothTransition (v t) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _
  let q := deriv Real.smoothTransition (v t)
  have : 0 ≤ q := Real.smoothTransition.monotone.deriv_nonneg
  refine ⟨(Real.log r)^2 * q * (2 / r^2), by positivity, ?_⟩
  have hv : HasDerivAt v ((2 / r^2)*(-t)) t := by
    have h := (hasDerivAt_id' t).div_const r
    convert! (h.mul h).const_sub 2 using 1
    ring
  have hg := (((hd.hasDerivAt.comp t hv).sub_const 1).const_mul ((Real.log r)^2)).deriv
  change deriv (ink r) t = (Real.log r)^2 * (q * (2 / r^2 * -t)) at hg
  rw [hg]
  ring

lemma ink_damping {r s : ℝ} (hs : |s| < r) (t : ℝ) :
    (s ≤ t → deriv (ink r) t ≤ 0) ∧ (t ≤ s → 0 ≤ deriv (ink r) t) := by
  by_cases ht : |t| < r
  · simp [(veil_plateau ht).2]
  obtain ⟨q, hq, he⟩ := ink_sign t ((abs_nonneg _).trans_lt hs)
  rw [he]
  rw [abs_lt] at hs ht
  constructor
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos hq (by grind)
  · intro h; exact mul_nonneg hq (by grind)

namespace Width

variable (h : Width K a R)
include h

lemma ink_recipe : Recipe K a 0 (ink R) where
  tail := by
    have hb := h.bump_recipe.tail
    evt [hb]
    intro t u ht hu
    unfold ink
    rw [hb t u ht hu]
  pigment t := by
    have hp : K.g.Dom ((Real.log R)^2) 1 := by dominance only [h.mag.log]
    exact ((Gauge.Sym.const hp).mul
      ((h.bump_recipe.pigment t).sub (.const (by dominance)))).mono (by dominance)

lemma veil_recipe : Recipe K a 0 (veil R) :=
  h.ink_recipe.exp (by evt []; exact ink_nonpos R)

lemma tail_negl (ha : 0 < a) (t : ℋ ℝ) (ht : Ev (2*R ≤ |t|)) : K.Negl (veil R t) := by
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (-b/a)
  have hn' : (n:ℝ)*(-a) ≤ b := by
    linarith [(div_lt_iff₀ ha).mp hn]
  have small : Ev (R ≤ Real.exp (-n)) := by
    have hp : 0 < Real.exp (-n) := Real.exp_pos _
    dominance only [hp, h.mag, ha]
  have bound : Ev (|veil R t| ≤ R^n) := by
    evt [small, h.pos, ht]
    have hlo : Real.log R ≤ -n := (Real.log_le_iff_le_exp ‹_›).mpr small
    rw [veil, abs_of_pos (Real.exp_pos _), ← Real.le_log_iff_exp_le (pow_pos ‹_› _),
      Real.log_pow, ink, bump_zero ‹_› ht]
    nlinarith [show (0:ℝ) ≤ n by positivity]
  dominance only [h.mag, hn', bound]

end Width

end Cut

namespace Stage
open Cut

/-- An exponentially shuttered coordinate. -/
structure Axis (s : Stage) where
  i : Fin 4
  c : ℋ ℝ
  a : ℝ
  R : ℋ ℝ
  pos : 0 < a
  low : a ≤ s.low
  width : Width s.K a R

namespace Axis

variable {s : Stage} (A : s.Axis)

def ζ := Paint s.K A.i A.c (veil A.R)
def rate := dv A.i (Paint s.K A.i A.c (ink A.R))

lemma low_ζ : s.Low A.ζ := A.width.veil_recipe.low _ _ A.low
lemma low_rate : s.Low A.rate := (A.width.ink_recipe.low _ _ A.low).dv_low _

lemma size : U 0 A.ζ := A.width.veil_recipe.size _ _
lemma size_rate : U A.a A.rate :=
  (A.width.ink_recipe.dv_size _ _).mono (zero_add _).le

lemma rep_ζ : Rep (cx (wall A.i A.c (veil A.R))) A.ζ :=
  A.width.veil_recipe.paint _ _
lemma rep_rate : Rep (cx (wall A.i A.c (deriv (ink A.R)))) A.rate :=
  A.width.ink_recipe.derivative _ _

lemma off (j : Fin 4) (hne : j ≠ A.i) : dv j A.ζ = 0 := A.width.veil_recipe.off _ _ _ hne

lemma der : dv A.i A.ζ = A.rate * A.ζ := by
  apply (A.width.veil_recipe.derivative _ _).real_eq (A.rep_rate.real_mul A.rep_ζ)
  have hd := A.width.ink_recipe.diff
  evt [hd]
  funext x
  unfold wall veil
  rw [((hd _).hasDerivAt.exp).deriv]
  ring

variable {x : ℋ (X 4)}

lemma plateau (hx : Ev (|wrap (x A.i - A.c)| < A.R)) :
    eval x A.ζ = 1 ∧ eval x A.rate = 0 := by
  refine ⟨A.rep_ζ.real_one_at (by evt [hx]; exact (veil_plateau hx).1),
    A.rep_rate.real_zero_at.mpr ?_⟩
  have : Ev (wall A.i A.c (deriv (ink A.R)) x = 0) := by evt [hx]; exact (veil_plateau hx).2
  dominance only [this]

lemma reach (hne : eval x A.ζ ≠ 0) : Ev (|wrap (x A.i - A.c)| < 2*A.R) := by
  by_contra hn
  rw [← Ev.not_iff] at hn
  exact hne (A.rep_ζ.real_zero_at.mpr (A.width.tail_negl A.pos _ (by evt [hn]; exact not_lt.mp hn)))

end Axis

/-! ### Shutters and the Galerkin cuts -/

section
variable (s : Stage) {b : ℝ} (hb : 6 < b)

lemma w_pos : Ev (0 < s.W.deck.w) := (scales_pos s.scene).1
lemma w_mag : s.K.Mag (-s.δ) s.W.deck.w := s.scene.shutter

def clock : s.Axis where
  i := 0
  c := 0
  a := s.δ
  R := b * s.W.deck.w
  pos := s.δ_pos
  low := by price [s.sc]
  width := by
    have hp : 0 < b := by linarith
    exact .of_mag (by dominance only [s.w_mag, hp]) (by evt [s.w_pos]; exact mul_pos hp ‹_›)
      s.δ_pos

include hb
lemma clock_start : Ev (|s.start| < b*s.W.deck.w) := by
  have : Ev (2*s.W.deck.w ≤ |s.start| ∧ |s.start| ≤ 5*s.W.deck.w) := s.scene.entry
  evt [this, s.w_pos]
  exact this.2.trans_lt (mul_lt_mul_of_pos_right (by linarith) ‹_›)

lemma clock_reach {x : ℋ (X 4)} (hne : eval x (s.clock hb).ζ ≠ 0) :
    Ev (|wrap (x 0 - 0)| < 2 * (b*s.W.deck.w)) :=
  (s.clock hb).reach hne

lemma clock_plateau {x : ℋ (X 4)} (hx : Ev (|wrap (x 0 - 0)| < b*s.W.deck.w)) :
    eval x (s.clock hb).ζ = 1 ∧ eval x (s.clock hb).rate = 0 :=
  (s.clock hb).plateau hx

def shutter : s.Shutter where
  ζ := (s.clock hb).ζ
  a := (s.clock hb).rate
  low := (s.clock hb).low_ζ
  low_a := (s.clock hb).low_rate
  time := (s.clock hb).width.veil_recipe.time _
  time_a := Fq.dv ((s.clock hb).width.ink_recipe.time _) _
  size := (s.clock hb).size
  size_a := (s.clock hb).size_rate
  real := (s.clock hb).rep_ζ.bar_eq
  damping := by
    refine ⟨wall 0 0 (deriv (ink (b*s.W.deck.w))), (s.clock hb).rep_rate, ?_⟩
    evt [s.clock_start hb]
    intro x hx
    rw [wall, sub_zero, wrap_mem (hx _)]
    exact ink_damping ‹_› _
  short := by
    intro x hx hne
    have hr := s.clock_reach hb hne
    have : Ev (|x 0| < 2 * (b*s.W.deck.w)) := by
      evt [hr, hx]
      rwa [sub_zero, wrap_mem (hx _)] at hr
    have hm : s.K.Mag (-s.δ) (b*s.W.deck.w) := (s.clock hb).width.mag
    have h2 : s.K.Bd (-s.δ) (2*(b*s.W.deck.w)) := by dominance only [hm]
    exact h2.mono_left (by evt [this]; exact this.le.trans (le_abs_self _))
  phase x hx := by
    apply s.clock_plateau hb
    have hs : Ev (b*s.W.deck.w ≤ 1) := (s.clock hb).width.small
    change Ev (|x 0| ≤ 6*s.W.deck.w) at hx
    evt [hx, s.w_pos, hs]
    have lt := hx.trans_lt (mul_lt_mul_of_pos_right hb ‹_›)
    rwa [sub_zero, wrap_small (by linarith)]
  der := (s.clock hb).der

end

end Stage

open Cut

def hand (t : ℝ) := t * ρ t

def makeCuts (W : Window) : Cuts where
  big := cx (wall 0 0 (veil (32 * W.deck.w)))
  small := cx (wall 0 0 (veil (8 * W.deck.w)))
  hand := cx (wall 0 0 hand)

namespace Stage

variable (s : Stage)

lemma hand_recipe : Recipe s.K 0 0 hand := by
  have hz : ∀ t, 2 ≤ |t| → hand t = 0 := fun t ht => by simp [hand, ρ_zero ht]
  have hg : Profile hand := profile_of_tail (contDiff_id.mul profile_ρ.smooth) hz
  refine ⟨?_, ?_⟩
  · evt []
    exact fun t u ht hu => (hz t ht).trans (hz u hu).symm
  · simpa only [div_one] using hg.pigment (K := s.K) (a := 0) (R := 1) (by dominance)

lemma hand_deriv (t : ℝ) (ht : |t| < 1) : deriv hand t = 1 := by
  have h : hand =ᶠ[𝓝 t] id := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with y hy
    simp [hand, ρ_one hy.le]
  rw [h.deriv_eq, deriv_id]

lemma big_num : (6:ℝ) < 32 := by norm_num
lemma small_num : (6:ℝ) < 8 := by norm_num

lemma inside (x : ℋ (X 4)) (hn : eval x (s.shutter small_num).ζ ≠ 0) :
    eval x (s.shutter big_num).ζ = 1 ∧ eval x (s.shutter big_num).a = 0 := by
  have hr := s.clock_reach small_num hn
  exact s.clock_plateau big_num (by evt [hr, s.w_pos]; linarith)

lemma plateau_mul {K : Scale} {z w : Q K}
    (h : ∀ x : ℋ (X 4), eval x z ≠ 0 → eval x w = 1) : z*w = z :=
  Q.ext fun x => by
    rw [map_mul]
    by_cases hz : eval x z = 0
    · rw [hz, zero_mul]
    · rw [h x hz, mul_one]

def setup : s.CutSetup (makeCuts s.W) where
  big := s.shutter big_num
  small := s.shutter small_num
  hand := Paint s.K 0 0 hand
  rep_big := (s.clock big_num).rep_ζ
  rep_small := (s.clock small_num).rep_ζ
  rep_hand := s.hand_recipe.paint _ _
  hand_low := s.hand_recipe.low _ _ (by price [s.sc])
  unit := plateau_mul fun x hz => by
    have hr := s.clock_reach big_num hz
    have hs : Ev (2*(32*s.W.deck.w) ≤ 1) := by dominance only [s.w_mag, s.δ_pos]
    apply (s.hand_recipe.derivative 0 0).real_one_at
    evt [hr, hs]
    exact hand_deriv _ (hr.trans_le hs)
  nested := plateau_mul fun x hz => (s.inside x hz).1
  nested_a := Q.ext fun x => by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_left]
    exact fun hz => (s.inside x hz).2

/-! ### Spatial localization -/

def Located (pos : (ℋ (X 3)) → Prop) (z : Q s.K) : Prop :=
  ∀ x : ℋ (X 4), eval x z ≠ 0 → pos (X.tail x)

/-- A spatial weight with small logarithmic derivatives. -/
structure Iris (z : Q s.K) : Prop where
  low : s.Low z
  static : dv 0 z = 0
  rate (i : Fin 4) : ∃ g, U (0.8*s.δ) g ∧ dv i z = g * z

def pane (x : ℋ (X 4)) (j : Fin 3) : s.Axis where
  i := j.succ
  c := x j.succ
  a := 0.8*s.δ
  R := s.K.val ^ (-(0.8*s.δ))
  pos := by price [s.sc]
  low := by price [s.sc]
  width := .pw _ (by price [s.sc])

def iris (x : ℋ (X 4)) : Q s.K :=
  ∏ j, (s.pane x j).ζ

lemma pane_ok (x : ℋ (X 4)) (j : Fin 3) : s.Iris (s.pane x j).ζ where
  low := (s.pane x j).low_ζ
  static := (s.pane x j).off 0 j.succ_ne_zero.symm
  rate i := by
    by_cases h : i = (s.pane x j).i
    · subst i
      exact ⟨_, (s.pane x j).size_rate, (s.pane x j).der⟩
    · exact ⟨0, .zero, by rw [(s.pane x j).off _ h, zero_mul]⟩

variable {s} {z w : Q s.K} {x y : ℋ (X 4)} {pos : (ℋ (X 3)) → Prop}

lemma Iris.mul (hz : s.Iris z) (hw : s.Iris w) : s.Iris (z*w) where
  low := hz.low.mul hw.low
  static := by rw [dv_mul, hz.static, hw.static]; simp
  rate i := by
    obtain ⟨g, hg, dg⟩ := hz.rate i
    obtain ⟨h, hh, dh⟩ := hw.rate i
    exact ⟨g+h, hg.add hh, by rw [dv_mul, dg, dh]; ring⟩

lemma iris_ok (s : Stage) (x : ℋ (X 4)) : s.Iris (s.iris x) := by
  rw [iris, Fin.prod_univ_three]
  exact ((s.pane_ok x _).mul (s.pane_ok x _)).mul (s.pane_ok x _)

lemma iris_self (s : Stage) (x : ℋ (X 4)) : eval x (s.iris x) = 1 := by
  rw [iris, map_prod]
  apply Finset.prod_eq_one
  intro j _
  refine ((s.pane x j).plateau ?_).1
  change Ev (|wrap (x j.succ - x j.succ)| < (s.pane x j).R)
  have hp := (s.pane x j).width.pos
  evt [hp]
  rwa [sub_self, wrap_zero, abs_zero]

lemma iris_pos (hp : PosStable s.K s.δ pos) (hy : pos (X.tail y)) (hn : eval y (s.iris x) ≠ 0) :
    pos (X.tail x) := by
  rw [iris, map_prod, Finset.prod_ne_zero_iff] at hn
  let R : ℋ ℝ := 2 * s.K.val ^ (-(0.8*s.δ))
  have hw : Ev (∀ j : Fin 3, |wrap (y j.succ - x j.succ)| < R) :=
    Ev.forall_finite.mpr fun j => (s.pane x j).reach (hn j (Finset.mem_univ _))
  have he : Ev (∃ k : Z 3, ‖X.tail x - X.tail y - step k‖ ≤ R) := by
    evt [hw]
    choose k hk using (fun j : Fin 3 => wrap_shift (y j.succ - x j.succ))
    have hr := (abs_nonneg _).trans (hw 0).le
    refine ⟨k, (pi_norm_le_iff_of_nonneg hr).mpr fun j => ?_⟩
    rw [Pi.sub_apply, Pi.sub_apply, step_apply]
    change |x j.succ - y j.succ - _| ≤ R
    rw [← hk]
    convert! (hw j).le using 1
    rw [← abs_neg]
    congr 1
    ring
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp he
  apply hp _ _ hy k
  have hr : s.K.Bd (-(0.55*s.δ)) R := by unfold R; dominance only [s.sc]
  exact hr.mono_left (by evt [hk]; exact hk.trans (le_abs_self _))

lemma located_iff (hp : PosStable s.K s.δ pos) :
    s.Located pos z ↔ ∀ x : ℋ (X 4), ¬ pos (X.tail x) → s.iris x * z = 0 := by
  constructor
  · intro h x hx
    apply Q.ext
    intro y
    rw [map_mul, map_zero]
    by_contra hn
    have hn := mul_ne_zero_iff.mp hn
    exact hx (iris_pos hp (h y hn.2) hn.1)
  · intro h x hn
    by_contra hx
    have := congrArg (eval x) (h x hx)
    rw [map_mul, s.iris_self, one_mul, map_zero] at this
    exact hn this

namespace Iris

variable {p : ℝ}

lemma dx_cost (hz : s.Iris z) (i : Fin 3) (hl : L p (z*w)) :
    L (p + 0.8*s.δ - s.m) (cm (mx z) (s.dx i) w) := by
  obtain ⟨g, hg, dg⟩ := hz.rate i.succ
  rw [s.cm_mx_dx, LinearMap.neg_apply, mx_apply, dx, D_apply, dg, smul_mul_assoc, mul_assoc]
  exact (((hg.mulL hl).smul s.Mi_bd).mono (by price)).neg

lemma gentle (hz : s.Iris z) : s.Gentle (mx z) (s.m - 0.8*s.δ) (mx z) where
  keeps := .mx hz.low
  relative := .inr ⟨rfl, by price [s.sc]⟩
  mult _ := by rw [cm_mx]; exact .zero
  deriv i := by
    refine ⟨(Keeps.mx hz.low).cm (s.dx_good i).keeps, ?_⟩
    intro w p _ hl
    exact (hz.dx_cost i hl).mono (by price [s.sc])

lemma comm (hz : s.Iris z) {w : Q s.K} {p : ℝ} (hw : s.Work w) (hl : L p (mx z w)) :
    L (p + 0.9*s.δ) (cm (mx z) s.gen w) := by
  have hp := (s.par_adj.comm hz.gentle).rel hw hl
  have hv : L (p + (3*s.slack - (s.m - 0.8*s.δ))) (cm (mx z) s.vert w) := by
    rw [vert, cm_mul, cm_mx, zero_mul, zero_add, Module.End.mul_apply, mx_apply]
    exact (s.v_ok.size.mulL (hz.dx_cost 0 hl)).mono (by price [s.sc])
  rw [gen, map_smul, map_sub]
  exact ((hp.sub hv).smul s.M_bd).mono (by price [s.sc])

end Iris

end Stage

namespace Cut

/-! ### Localized positive derivatives for Morawetz -/

def primB (t : ℝ) := ∫ x in (0:ℝ)..t, ρ x * ρ x

lemma smooth_ρsq : ContDiff ℝ ∞ (fun t => ρ t * ρ t) :=
  profile_ρ.smooth.mul profile_ρ.smooth

lemma primB_der (t : ℝ) : HasDerivAt primB (ρ t * ρ t) t := by
  have hc := smooth_ρsq.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma primB_tail {x y : ℝ} (h : ∀ t ∈ Set.uIcc y x, 2 ≤ |t|) : primB x = primB y := by
  have hz : (∫ t in y..x, ρ t * ρ t) = (∫ _t in y..x, (0 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    simp [ρ_zero (h t ht)]
  have hc := smooth_ρsq.continuous
  unfold primB
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 y)
    (hc.intervalIntegrable y x), hz]
  simp

lemma profile_B : Profile primB where
  smooth := by
    have e : deriv primB = fun t => ρ t * ρ t := funext fun t => (primB_der t).deriv
    rw [contDiff_infty_iff_deriv, e]
    exact ⟨fun t => (primB_der t).differentiableAt, smooth_ρsq⟩
  pos t ht := by
    apply primB_tail
    rw [Set.uIcc_of_le ht]
    exact fun x hx => hx.1.trans (le_abs_self _)
  neg t ht := by
    apply primB_tail
    rw [Set.uIcc_of_ge ht]
    exact fun x hx => by linarith [hx.2, neg_le_abs x]

def bulge (r s t : ℝ) := r * (primB (t/r) - primB (t/s))

lemma bulge_der {r s : ℝ} (hr : 0 < r) (t : ℝ) :
    deriv (bulge r s) t = bump r t * bump r t - r / s * (bump s t * bump s t) := by
  have hd (u : ℝ) : HasDerivAt (fun x => primB (x/u)) (bump u t * bump u t * (1/u)) t :=
    HasDerivAt.comp (h := fun x => x/u) t (primB_der _) ((hasDerivAt_id' t).div_const u)
  have h := (((hd r).sub (hd s)).const_mul r).deriv
  refine h.trans ?_
  rw [mul_sub]
  congr 1
  · field_simp
  · ring

lemma bulge_zero {r s t : ℝ} (hr : 0 < r) (hrs : r ≤ s) (ht : 2*s ≤ |t|) : bulge r s t = 0 := by
  have hs := hr.trans_le hrs
  unfold bulge
  rcases le_abs.mp ht with hp | hn
  · rw [profile_B.pos _ ((le_div_iff₀ hr).mpr (by linarith)),
        profile_B.pos _ ((le_div_iff₀ hs).mpr (by linarith)), sub_self, mul_zero]
  · rw [profile_B.neg _ ((div_le_iff₀ hr).mpr (by linarith)),
        profile_B.neg _ ((div_le_iff₀ hs).mpr (by linarith)), sub_self, mul_zero]

lemma Width.bulge_recipe {K : Scale} {a b : ℝ} {r s : ℋ ℝ}
    (hr : Width K a r) (hs : Width K b s) (hba : b ≤ a) (hrs : Ev (r ≤ s)) :
    Recipe K a (-a) (bulge r s) where
  pigment t := by
    have hp : K.g.Dom r (K.val ^ (-a)) := by dominance only [hr.mag]
    exact ((Gauge.Sym.const hp).mul
      ((profile_B.pigment hr.inv t).sub (profile_B.pigment (hs.inv.mono hba) t))).mono (by dominance)
  tail := by
    evt [hr.pos, hrs, hs.small]
    intro t u ht hu
    rw [bulge_zero ‹_› hrs (by linarith), bulge_zero ‹_› hrs (by linarith)]

end Cut

namespace Stage

variable (s : Stage)

structure Path (a b : ℝ) : Prop where
  nonneg : 0 ≤ b
  lt : b < a
  low : a ≤ s.low

abbrev width (a : ℝ) : ℋ ℝ := s.K.val ^ (-a)

abbrev mid (i : Fin 2) : ℋ ℝ := s.W.deck.mid i

abbrev stain (i : Fin 2) := Paint s.K i.succ.succ (s.mid i)

def rib (i : Fin 2) (a : ℝ) := s.stain i (bump (s.width a))
def ramp (i : Fin 2) (a b : ℝ) := s.stain i (bulge (s.width a) (s.width b / 2))

variable {s} {a b : ℝ}

lemma width_ok (ha : 0 ≤ a) : Width s.K a (s.width a) := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    exact ⟨by evt []; simp [width], by evt []; simp [width], by unfold width; dominance⟩
  · exact .pw _ ha

namespace Path

variable (h : s.Path a b)
include h

lemma pos : 0 < a := h.nonneg.trans_lt h.lt

lemma inner : Width s.K a (s.width a) := width_ok h.pos.le

lemma outer : Width s.K b (s.width b / 2) := by
  have ho : Width s.K b (s.width b) := width_ok h.nonneg
  exact ⟨by evt [ho.pos]; linarith, by evt [ho.small]; linarith, by dominance only [ho.mag]⟩

lemma nesting : Ev (s.width a ≤ s.width b / 2) := by
  dominance only [h.inner.mag, h.outer.mag, h.outer.pos, h.lt]

lemma recipe : Recipe s.K a (-a) (bulge (s.width a) (s.width b / 2)) :=
  h.inner.bulge_recipe h.outer h.lt.le h.nesting

variable (i : Fin 2)

lemma rib_real : bar (s.rib i a) = s.rib i a := h.inner.bump_recipe.real _ _
lemma rib_size : U 0 (s.rib i a) := h.inner.bump_recipe.size _ _
lemma rib_low : s.Low (s.rib i a) := h.inner.bump_recipe.low _ _ h.low
lemma rib_der : U a (dv i.succ.succ (s.rib i a)) :=
  (h.inner.bump_recipe.dv_size _ _).mono (zero_add _).le

lemma ramp_real : bar (s.ramp i a b) = s.ramp i a b := h.recipe.real _ _
lemma ramp_size : U (-a) (s.ramp i a b) := h.recipe.size _ _
lemma ramp_low : s.Low (s.ramp i a b) := h.recipe.low _ _ h.low
lemma ramp_der : U 0 (dv i.succ.succ (s.ramp i a b)) :=
  (h.recipe.dv_size _ _).mono (by price)

lemma ramp_off (j : Fin 4) (hne : j ≠ i.succ.succ) : dv j (s.ramp i a b) = 0 :=
  h.recipe.off _ _ _ hne

lemma ramp_soft : s.Soft 0 (s.ramp i a b) where
  low := h.ramp_low i
  size := (h.ramp_size i).mono (by price [h.pos])
  space j := by
    by_cases he : j.succ = i.succ.succ
    · rw [he]; exact h.ramp_der i
    · rw [h.ramp_off i _ he]; exact .zero

lemma error : U (b-a) (dv i.succ.succ (s.ramp i a b) - s.rib i a * s.rib i a) := by
  have hr := h.inner.bump_recipe.paint i.succ.succ (s.mid i)
  have hd := h.recipe.derivative i.succ.succ (s.mid i)
  intro x
  apply ((hd.real_sub (hr.real_mul hr)).real_bd_iff x).mpr
  have hf : s.K.Bd (b-a) (s.width a / (s.width b / 2)) := by
    dominance only [h.inner.mag, h.outer.mag]
  apply hf.mono_left
  evt [h.inner.pos]
  simp only [wall]
  rw [bulge_der ‹_›, sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    rw [norm_mul]
    unfold bump
    rw [Real.norm_of_nonneg (ρ_nonneg _)]
    exact (mul_le_of_le_one_left (ρ_nonneg _) (ρ_le _)).trans (ρ_le _))

lemma nested : s.rib i b * s.ramp i a b = s.ramp i a b := by
  have hp := h.recipe.paint i.succ.succ (s.mid i)
  have hw : Width s.K b (s.width b) := width_ok h.nonneg
  apply ((hw.bump_recipe.paint _ _).real_mul hp).real_eq hp
  evt [hw.pos, h.inner.pos, h.nesting]
  funext x
  simp only [wall]
  generalize wrap _ = t
  rcases le_total |t| (s.width b) with ht | ht
  · rw [bump_one ‹_› ht, one_mul]
  · rw [bulge_zero ‹_› ‹_› (by linarith), mul_zero]

lemma plateau {x : ℋ (X 4)} {c : ℝ} (hx : s.K.Bd c (s.W.deck.radius x)) (hc : c < -a) :
    eval x (s.rib i a) = 1 := by
  apply (h.inner.bump_recipe.paint _ _).real_one_at
  have hr : Ev (s.W.deck.radius x ≤ s.width a) := by
    dominance only [hx, hc, h.inner.mag, h.inner.pos]
  evt [hr, h.inner.small, h.inner.pos]
  have hi : |x i.succ.succ - s.mid i| ≤ s.width a :=
    (norm_le_pi_norm (X.tail (X.tail x) - s.W.deck.mid) i).trans hr
  rw [wall, wrap_small (hi.trans (by linarith))]
  exact bump_one ‹_› hi

end Path

lemma radius_strong (s : Stage) {x : ℋ (X 4)} (hx : Ev (x ∈ s.W.deck.strong)) :
    s.K.Bd (-0.99*s.h) (s.W.deck.radius x) := by
  have hl : s.K.Mag (-s.h) s.W.deck.ℓ := s.scene.waist
  have hp := (scales_pos s.scene).2.1
  have hu : s.K.Bd (-0.99*s.h) (s.W.deck.ℓ ^ (0.99 : ℝ)) := by dominance only [hl, hp]
  apply hu.mono_left
  have hs := s.scene.table.strong_info
  evt [hx, hs]
  rw [Real.norm_of_nonneg (show 0 ≤ s.W.deck.radius x from norm_nonneg _)]
  exact (hs x hx).2.2.trans (le_abs_self _)

end Stage

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad
