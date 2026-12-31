module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelLie
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Pole shear and slow system

## The pole shear

We peel starting at `p=+∞`. Thus on the good region the clock shear
is the integral from p to infinity of

`κ / (q²/2 + gap)²`.

Here we always use its compact formula (`q = p + t/(1-t)`).
We need estimates (including derivatives) and continuation to
D either sign and negative p. To make this easy we regularize
the compact formula by inserting a homogeneous cutoff away from the good region.

## Flat functions stay smooth under the shear

After composition with S we truncate to D positive. For arbitrary k,
`D^(k+4)` times the derivative of S extends C^k. This gives the inductive
step for C^(k+1): the other factor is a sheared flat function again.

## Solving the slow system

We solve from p = 0 to variable p; initial data will be our two-sided labels.
Conversion to escaping data uses the phase-independent system run up to
the limiting speed. In fact the two solution operators agree for D ≤ 0.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Real ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed

set_option maxSynthPendingDepth 3

/-! ## Pole shear -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

local notation "I" => unitInterval

namespace Clock

/-- Regularized reciprocal square. -/
def ψ (x : Pair) : ℝ := cut x.1 x.2 / x.1^2

theorem ψ_cd {x : Pair} (hx : x ≠ 0) : ContDiffAt ℝ ∞ ψ x := by
  by_cases h : x.1 = 0
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((cut_eventually_zero hx h).mono fun y hy => by rw [ψ, hy, zero_div])
  exact (cut_cd hx).div (contDiffAt_fst.pow _) (pow_ne_zero _ h)

theorem ψ_weight (n : ℕ) :
    ContDiff ℝ n (fun x => x.2^(n+3) * ψ x) := by
  apply HomSmooth.contDiff
  constructor
  · exact (congrArg (· * ψ 0) (zero_pow (Nat.succ_ne_zero (n+2)))).trans (zero_mul _)
  · exact fun _ hx => (contDiffAt_snd.pow _).mul (ψ_cd hx)
  intro r hr x
  change (r * x.2)^(n+3) * (cut (r*x.1) (r*x.2) / (r * x.1)^2) =
    r^(n+1) * (_ * (_ / _))
  rw [cut_scale hr.ne', mul_pow, mul_pow, pow_add r (n+1) 2,
    mul_div, mul_right_comm _ (r^2), mul_right_comm _ (r^2)]
  rw [mul_comm _ (r^2), mul_div_mul_left _ _ (pow_ne_zero _ hr.ne'), mul_assoc,
    mul_div, mul_div]

/-- Denominator after compactification. Arguments are (D, p), t. -/
def den (x : Pair) (t : ℝ) := x.1 * (1-t)^2 + x.2*t*(1-t) + t^2/2

def integrand (x : Pair) (t : ℝ) :=
  ((1-t)^2 * 100) * ψ (10*den x t, x.1)

def tail (x : Pair) := avg (integrand x)

theorem den_cd {σ : ℕ∞ω} {x : Pair × ℝ} :
    ContDiffAt ℝ σ (Function.uncurry den) x := by
  have a := contDiffAt_const (𝕜 := ℝ) (n := σ) (x := x) (c := (1 : ℝ))
  have b := a.sub contDiffAt_snd
  exact ((contDiffAt_fst.fst.mul (b.pow 2)).add
    ((contDiffAt_fst.snd.mul contDiffAt_snd).mul b)).add
      ((contDiffAt_snd.pow 2).div_const _)

theorem tail_cd {x : Pair} (hx : x.1 ≠ 0) : ContDiffAt ℝ ∞ tail x := by
  apply Family.cd
  intro t _
  apply (((contDiffAt_const.sub contDiffAt_snd).pow _).mul contDiffAt_const).mul
  apply (ψ_cd ?_).comp _ ((contDiffAt_const.mul den_cd).prodMk contDiffAt_fst.fst)
  exact fun e => hx (congrArg Prod.snd e)

theorem tail_weight (n : ℕ) (x : Pair) :
    ContDiffAt ℝ n (fun y => y.1^(n+3) * tail y) x := by
  let u (y : Pair) (t : ℝ) :=
    ((1-t)^2 * 100) * (y.1^(n+3) * ψ (10*den y t, y.1))
  have e : (fun y : Pair => y.1^(n+3) * tail y) = fun y => avg (u y) := by
    ext y
    refine (avg_smul _).symm.trans (avg_congr ?_)
    exact fun t _ => mul_left_comm _ _ _
  rw [e]
  apply Family.cd
  intro t _
  exact (((contDiffAt_const.sub contDiffAt_snd).pow _).mul contDiffAt_const).mul
    ((ψ_weight n).contDiffAt.comp (f := fun y : Pair × ℝ => (10*den y.1 y.2,y.1.1)) _
      ((contDiffAt_const.mul den_cd).prodMk contDiffAt_fst.fst))

structure Ok (x : Pair) : Prop where
  pos : 0 < x.1
  small : x.1 ≤ 1/2
  p : 0 ≤ x.2

variable {x : Pair} {t : ℝ}

theorem den_lower (h : Ok x) (ht : t ∈ I) : x.1/2 ≤ den x t := by
  rw [den]
  have h₁ := mul_nonneg (mul_nonneg h.p ht.1) (sub_nonneg.mpr ht.2)
  have h₂ := mul_nonneg (sub_nonneg.mpr h.small) (sq_nonneg t)
  have h₃ := mul_nonneg h.pos.le (sq_nonneg (1-2*t))
  linarith only [h₁,h₂,h₃]

theorem den_pos (h : Ok x) (ht : t ∈ I) : 0 < den x t :=
  (half_pos h.pos).trans_le (den_lower h ht)

def exactFn (x : Pair) (t : ℝ) := (1-t)^2 / den x t ^ 2

theorem exactFn_eventually (h : Ok x) (ht : t ∈ I) :
    Function.uncurry integrand =ᶠ[𝓝 (x,t)] Function.uncurry exactFn := by
  have c : ContinuousAt (fun y : Pair × ℝ => |10*den y.1 y.2|/2) (x,t) :=
    (continuousAt_const.mul (den_cd (σ := ω)).continuousAt).abs.div_const _
  have hl : |x.1| < |10*den x t|/2 := by
    rw [abs_of_pos h.pos, abs_of_pos (mul_pos (by norm_num) (den_pos h ht))]
    linarith only [den_lower h ht, h.pos]
  filter_upwards [continuousAt_fst.fst.abs.eventually_lt c hl] with y hy
  have hn : 10*den y.1 y.2 ≠ 0 :=
    abs_pos.mp (((abs_nonneg _).trans_lt hy).trans_le (half_le_self (abs_nonneg _)))
  change (_ * 100) * (cut (10*den y.1 y.2) y.1.1 / (10*den y.1 y.2)^2) = _ / _
  rw [cut_eq_one hn hy.le, mul_pow, mul_div, mul_one, mul_comm _ (100 : ℝ)]
  norm_num
  exact mul_div_mul_left _ _ (by norm_num)

theorem integrand_eq (h : Ok x) (ht : t ∈ I) : integrand x t = exactFn x t :=
  (exactFn_eventually h ht).self_of_nhds

theorem family (h : Ok x) : Family ω integrand x :=
  fun t ht => (((contDiffAt_const.sub contDiffAt_snd).pow _).div
    ((den_cd (x := (x,t))).pow _) (pow_ne_zero _ (den_pos h ht).ne')).congr_of_eventuallyEq
      (exactFn_eventually h ht)

theorem analytic (h : Ok x) : ContDiffAt ℝ ω tail x := (family h).cd

private theorem dx_quot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} {f g : E → ℝ} {f' g' : ℝ}
    (hf : Dx x v f f') (hg : Dx x v g g') (hn : g x ≠ 0) :
    Dx x v (fun y => f y / g y ^ 2) ((f'*g x - 2*f x*g') / g x ^ 3) := by
  refine (hf.div (hg.pow _) (pow_ne_zero _ hn)).congr ?_
  rw [← mul_div_mul_left (f'*g x - _) _ hn]
  congr 1 <;> ring

private def rate (x : Pair) (t : ℝ) :=
  (-2 * (1-t)^3 * (x.2 * (1-t) + t)) / den x t ^ 3

theorem den_cont {x : Pair} {t : ℝ} : ContinuousAt (den x) t :=
  (den_cd (σ := ω)).continuousAt.comp (f := fun t => (x,t))
    (continuousAt_const.prodMk_nhds continuousAt_id)

private theorem rate_cont (h : Ok x) : ContinuousOn (rate x) I := by
  intro t ht
  have a : ContinuousAt (fun s => 1-s) t := continuousAt_const.sub continuousAt_id
  exact (((continuousAt_const.mul (a.pow _)).mul
    ((continuousAt_const.mul a).add continuousAt_id)).div (den_cont.pow _)
      (pow_ne_zero _ (den_pos h ht).ne')).continuousWithinAt

private theorem rate_dx (h : Ok x) (ht : t ∈ I) :
    Dx x (x.2,1) (fun y => integrand y t) (rate x t) := by
  refine Dx.congr_of_eventuallyEq ?_ (without_expected_type
    (exactFn_eventually h ht).comp_tendsto
    (tendsto_id.prodMk_nhds tendsto_const_nhds))
  have i := Dx.id x (x.2,1)
  have d : Dx x (x.2,1) (fun y => den y t)
      (x.2 * (1-t)^2 + 1*t*(1-t)) :=
    ((i.fst.mul_const _).add ((i.snd.mul_const _).mul_const _)).add_const _
  refine (dx_quot (Dx.const _ _ ((1-t)^2)) d (den_pos h ht).ne').congr ?_
  rw [rate]
  congr 1
  generalize 1-t = z
  ring

private theorem rate_deriv (h : Ok x) (ht : t ∈ I) :
    HasDerivAt (fun s => (1-s)^4 / den x s ^ 2) (rate x t) t := by
  apply Dx.hasDerivAt
  have i := Dx.id t 1
  have j := i.const_sub 1
  have d := (((j.pow 2).const_mul x.1).add ((i.const_mul x.2).mul j)).add
    ((i.pow 2).div_const 2)
  refine (dx_quot (g := den x) (j.pow 4) d (den_pos h ht).ne').congr ?_
  rw [rate]
  congr 1
  rw [den]
  ring

theorem rate_tail (h : Ok x) : Dx x (x.2,1) tail (-1 / x.1^2) := by
  refine ((family h).dx (fun t ht => rate_dx h ht)).congr ?_
  rw [avg_ftc (fun t ht => rate_deriv h ht) (rate_cont h)]
  simp [den, neg_div]

private def arc (u v : ℝ) :=
  Real.arctan ((v-u)/(v+u)) + u*v/(u^2 + v^2)

private theorem arc_deriv {u v : ℝ → ℝ} {du dv : ℝ}
    (hu : Dx t 1 u du) (hv : Dx t 1 v dv)
    (hs : v t + u t ≠ 0) (hr : u t^2 + v t^2 ≠ 0) :
    HasDerivAt (fun s => arc (u s) (v s))
      (2 * (u t * dv - v t * du) * u t^2 / (u t^2 + v t^2)^2) t := by
  have h₁ : HasDerivAt (fun s => Real.arctan ((v s-u s)/(v s+u s)))
      ((u t * dv - v t * du) / (u t^2 + v t^2)) t := by
    convert ((hv.sub hu).div (hv.add hu) hs).hasDerivAt.arctan using 1
    rw [one_div_mul_eq_div, div_div, div_pow,
      mul_add (_^2), mul_div_cancel₀ _ (pow_ne_zero _ hs), mul_one,
      ← mul_div_mul_left (u t * dv - v t * du) _ (two_ne_zero' ℝ)]
    congr 1 <;> ring
  convert h₁.add (((hu.mul hv).div ((hu.pow 2).add (hv.pow 2)) hr).hasDerivAt) using 1 <;> try rfl
  rw [← mul_div_mul_right (u t * dv - v t * du) _ hr, ← sq, ← add_div]
  congr 1
  ring

theorem turn (h : Ok x) (hp : x.2 = 0) :
    tail x = π / √(2*x.1)^3 := by
  set a := √(2*x.1)
  have hpos := mul_pos (show (0:ℝ) < 2 by norm_num) h.pos
  have ha : 0 < a := Real.sqrt_pos.mpr hpos
  have he : a^2 = 2*x.1 := Real.sq_sqrt hpos.le
  let f (t : ℝ) := arc (a*(1-t)) t
  have hd : ∀ t ∈ I, HasDerivAt f ((a^3/2) • integrand x t) t := by
    intro t ht
    have hs : t + a*(1-t) ≠ 0 := by
      rcases ht.1.eq_or_lt with e|hl
      · rw [← e, sub_zero, mul_one, zero_add]; exact ha.ne'
      · exact (add_pos_of_pos_of_nonneg hl (mul_nonneg ha.le (sub_nonneg.mpr ht.2))).ne'
    have hr : (a*(1-t))^2 + t^2 = 2*den x t := by
      rw [mul_pow, he, den, hp]
      ring
    have i := Dx.id t 1
    have j := arc_deriv ((i.const_sub 1).const_mul a) i hs
      (by rw [hr]; exact mul_ne_zero (by norm_num) (den_pos h ht).ne')
    rw [hr, mul_pow 2, div_mul_eq_div_div] at j
    rw [smul_eq_mul, integrand_eq h ht, exactFn, mul_div]
    convert j using 2
    ring
  have hf := avg_ftc hd ((continuousOn_const (c := a^3/2)).smul (family h).continuous)
  rw [avg_smul, smul_eq_mul] at hf
  simp only [f, arc, sub_self, mul_zero, sub_zero, add_zero, div_self one_ne_zero,
    Real.arctan_one, mul_one, zero_sub, zero_add, neg_div, div_self ha.ne',
    Real.arctan_neg, zero_div] at hf
  rw [eq_div_iff (pow_ne_zero _ ha.ne'), tail]
  linarith only [hf]

open MeasureTheory intervalIntegral in
theorem large (h : Ok x) (hp : x.2 ≤ 1) : 1/16 / x.1 ≤ tail x := by
  have hx := h.pos
  have hb := h.small.trans one_half_lt_one.le
  have hi := avg_integrable (family h).continuous
  have hi' : IntervalIntegrable (integrand x) volume 0 x.1 := hi.mono_set (by
    rw [uIcc_of_le hx.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hb)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] integrand x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [integrand_eq h ⟨ht.1.le,ht.2⟩]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  refine le_trans ?_ (integral_mono_interval le_rfl hx.le hb hn hi)
  have he : 1/16 / x.1 = ∫ _ in (0 : ℝ)..x.1, (1/2)^2 / (2*x.1)^2 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
    ring
  rw [he]
  apply integral_mono_on hx.le intervalIntegrable_const hi'
  intro t ht
  have hI : t ∈ I := ⟨ht.1, ht.2.trans hb⟩
  rw [integrand_eq h hI, exactFn]
  have hy : 0 ≤ 1-t := sub_nonneg.mpr hI.2
  have hd : den x t ≤ 2*x.1 := by
    have h₁ := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := 2) hy (sub_le_self _ ht.1)) hx.le
    have h₂ := mul_le_mul_of_nonneg_right hp (mul_nonneg ht.1 hy)
    rw [den]
    linarith only [h₁,h₂,sq_nonneg t,ht.2]
  exact div_le_div₀ (sq_nonneg _)
    (pow_le_pow_left₀ one_half_pos.le (by linarith only [ht.2,h.small]) _)
    (pow_pos (den_pos h hI) _) (pow_le_pow_left₀ (den_pos h hI).le hd _)

end Clock

variable {M Z : Type}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Problem M Z} {T : Tube P}

namespace Problem

variable (P)

def τ (x : Point M Z) := P.κ x.m * Clock.tail (P.D x, x.p)

def φ (x : Point M Z) := P.freq x.m x.L * P.τ x

/-- The peeling shear, from label to pole coordinates. -/
def S (x : Point M Z) := x.add (P.φ x) (P.τ x)

def unshear (x : Point M Z) := x.add (-P.φ x) (-P.τ x)

def Ok (x : Point M Z) := Clock.Ok (P.D x, x.p)

theorem good_ok : ∀ᶠ x in P.good, P.Ok x := by
  filter_upwards [P.good_mem,
    P.good_le_near (P.tendsto_D.eventually (ge_mem_nhds one_half_pos))]
    with x h hs using ⟨h.2, hs, h.1⟩

variable {P} {x : Point M Z}

theorem Nice.analytic_τ (hx : P.Nice x) (h : P.Ok x) : ContDiffAt ℝ ω P.τ x :=
  hx.cd_κ.mul ((Clock.analytic h).comp (g := Clock.tail) x
    (hx.cd_D.prodMk contDiffAt_fst.snd))

theorem Nice.cd_S (hx : P.Nice x) (hd : P.D x ≠ 0) : ContDiffAt ℝ ∞ P.S x := by
  have ht : ContDiffAt ℝ ∞ P.τ x :=
    hx.cd_κ.mul ((Clock.tail_cd (x := (P.D x,x.p)) hd).comp (g := Clock.tail) x
      (hx.cd_D.prodMk contDiffAt_fst.snd))
  exact Point.contDiffAt_add contDiffAt_id (hx.cd_freq.mul ht) ht

theorem S_sub (P : Problem M Z) (x : Point M Z) :
    P.S x - x = (0, drift (P.φ x) (P.τ x)) :=
  Prod.ext (sub_self _) (Prod.ext (Prod.ext
    (Prod.ext (add_sub_cancel_left ..) (sub_self _)) (sub_self _))
      (Prod.ext (add_sub_cancel_left ..) (sub_self _)))

theorem Nice.cd_spin_weight (hx : P.Nice x) (n : ℕ) :
    ContDiffAt ℝ n (fun y => P.D y ^ (n+3) • (P.S y - y)) x := by
  have ht : ContDiffAt ℝ n (fun y => P.D y ^ (n+3) * P.τ y) x := by
    refine (hx.cd_κ.mul ((Clock.tail_weight n _).comp x
      (hx.cd_D.prodMk contDiffAt_fst.snd))).congr_of_eventuallyEq ?_
    exact .of_forall fun y => mul_left_comm _ _ _
  have ha : ContDiffAt ℝ n (fun y => P.D y ^ (n+3) * P.φ y) x :=
    (hx.cd_freq.mul ht).congr_of_eventuallyEq (.of_forall fun y => mul_left_comm _ _ _)
  suffices e : ∀ y, P.D y ^ (n+3) • (P.S y - y) =
      (0,drift (P.D y ^ (n+3) * P.φ y) (P.D y ^ (n+3) * P.τ y)) from
    (funext e).symm ▸ contDiffAt_const.prodMk (((ha.prodMk contDiffAt_const).prodMk
      contDiffAt_const).prodMk (ht.prodMk contDiffAt_const))
  intro y
  rw [S_sub]
  exact Prod.ext (smul_zero _) (Prod.ext (Prod.ext
    (Prod.ext rfl (smul_zero _)) (smul_zero _)) (Prod.ext rfl (smul_zero _)))

theorem Nice.cd_S_weight (hx : P.Nice x) (n : ℕ) :
    ContDiffAt ℝ n (fun y => P.D y ^ (n+3) • P.S y) x :=
  ((hx.cd_spin_weight n).add ((hx.cd_D.pow (n+3)).smul contDiffAt_id)).congr_of_eventuallyEq
    (.of_forall fun y => by
      change _ = _ + P.D y ^ (n+3) • y
      rw [smul_sub, sub_add_cancel])

theorem rate_τ (h : P.Ok x) :
    Dx x.p 1 (fun s => P.τ (x.atP s)) (-P.κ x.m / P.D x ^ 2) := by
  have hd : Dx x.p 1 (fun s => P.D (x.atP s)) x.p :=
    ((((Dx.id x.p 1).pow 2).div_const 2).add_const (P.gap x)).congr (by ring)
  refine (((Clock.rate_tail h).comp (f := fun s => (P.D (x.atP s),s))
    (hd.prodMk (Dx.id _ _))).const_mul (P.κ x.m)).congr ?_
  rw [mul_div, mul_neg_one]

theorem rate_φ (h : P.Ok x) :
    Dx x.p 1 (fun s => P.φ (x.atP s))
      (-P.κ x.m * P.freq x.m x.L / P.D x ^ 2) :=
  ((rate_τ h).const_mul (P.freq x.m x.L)).congr (by rw [mul_div, mul_comm])

theorem Nice.dx_S [FiniteDimensional ℝ Z] (hx : P.Nice x) (h : P.Ok x) :
    Dx x pDir P.S (P.susp P.pole (P.S x)) := by
  have hd := (high_diff (hx.cd_S h.pos.ne')).dx pDir
  refine hd.congr ?_
  refine (hd.comp (f := x.atP) (x.dx_atP _)).eq.symm.trans ?_
  rw [susp, P.field_pole (x := P.S x) hx.L_pos.ne' h.pos.ne']
  exact (((Dx.const _ _ x.m).prodMk (Dx.id x.p 1)).prodMk
    (((((rate_φ h).const_add x.θ).prodMk (Dx.const _ _ x.L)).prodMk
      (Dx.const _ _ x.z)).prodMk (((rate_τ h).const_add x.t).prodMk
        (Dx.const _ _ x.h)))).eq

/-! ### Symplecticity of the shear -/

/-- A convenient matrix description of the fiber derivative. -/
private def matrix (a b f : ℝ) (v : Ext Z) : Ext Z :=
  let t := b * (f * v.1.1.2 + v.2.2)
  ((((v.1.1.1 + (a*v.1.1.2 + f*t)), v.1.1.2), v.1.2), v.2.1 + t, v.2.2)

private theorem matrix_symp (a b f : ℝ) (u v : Ext Z) :
    P.Ω (matrix a b f u) (matrix a b f v) = P.Ω u v := by
  rw [Ω_apply, Ω_apply]
  dsimp only [matrix]
  ring

private theorem scalar_dx {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ∞ f x) :
    ∃ b : ℝ, ∀ v : ℝ, Dx x v f (b*v) :=
  ⟨_, fun v => (Dx.of_hasDerivAt (high_diff h).hasDerivAt v).congr (mul_comm _ _)⟩

private theorem fiber_matrix (hx : P.Nice x) (hd : P.D x ≠ 0) :
    ∃ a b f : ℝ, ∀ v, fiberD P.S x v = matrix a b f v := by
  let g (d : ℝ) := P.κ x.m * Clock.tail (d,x.p)
  have hg : ContDiffAt ℝ ∞ g (P.D x) :=
    contDiffAt_const.mul ((Clock.tail_cd (x := (P.D x,x.p)) hd).comp
      (f := fun d => (d,x.p)) _ (contDiffAt_id.prodMk contDiffAt_const))
  have hf : ContDiffAt ℝ ∞ (P.freq x.m) x.L :=
    contDiffAt_const.div (contDiffAt_id.pow _) (pow_ne_zero _ hx.L_pos.ne')
  obtain ⟨a,ha⟩ := scalar_dx hf
  obtain ⟨b,hb⟩ := scalar_dx hg
  refine ⟨a * P.τ x,b,P.freq x.m x.L,fun v => ?_⟩
  let t := b * (P.freq x.m x.L * v.1.1.2 + v.2.2)
  have ht : Dx x.2 v (fun y => P.τ (x.1,y)) t :=
    (hb _).comp (f := fun y => P.D (x.1,y)) (P.dx_D hx.L_pos.ne' v)
  have i := Dx.id x.2 v
  have hp : Dx x.2 v (fun y => P.φ (x.1,y))
      (a * P.τ x * v.1.1.2 + P.freq x.m x.L * t) :=
    (((ha _).comp (f := fun y : Ext Z => y.1.1.2) i.fst.fst.snd).mul ht).congr
      (congrArg (· + _) (mul_right_comm _ _ _))
  exact ((((i.fst.fst.fst.add hp).prodMk i.fst.fst.snd).prodMk i.fst.snd).prodMk
    ((i.snd.fst.add ht).prodMk i.snd.snd)).eq

theorem Nice.preserves_S (hx : P.Nice x) (hd : P.D x ≠ 0) :
    Preserves P.Ω P.Ω (fiberD P.S x) := by
  obtain ⟨a,b,f,e⟩ := fiber_matrix hx hd
  intro u v
  rw [e,e]
  exact matrix_symp ..

theorem Nice.dx_S_J (hx : P.Nice x) (hd : P.D x ≠ 0) (J : Z → ℝ) :
    Dx x (P.Jdir J x) P.S (P.Jdir J (P.S x)) := by
  have hs := high_diff (hx.cd_S hd)
  obtain ⟨a,b,f,e⟩ := fiber_matrix hx hd
  have ha (z : Z) : matrix a b f (angular z) = angular z := by
    simp [matrix, angular]
  unfold Jdir
  refine (hs.dx _).congr ?_
  rw [hs.vertical_eq (fun _ => rfl), e, ha]
  rfl

variable (P)

theorem S_add (x : Point M Z) (a b : ℝ) :
    P.S (x.add a b) = (P.S x).add a b :=
  x.add_comm a b (P.φ x) (P.τ x)

theorem canonical_S : Canonical P P.good P.S where
  tendsto _ h := (P.add_good h).mono fun _ hx => hx _ _
  params _ := rfl
  energy := .of_forall fun _ => rfl
  smooth := by
    filter_upwards [P.good_le_near P.eventually_nice, P.good_mem]
      with x hx hd using hx.cd_S hd.2.ne'
  preserves := by
    filter_upwards [P.good_le_near P.eventually_nice, P.good_mem]
      with x hx hd using hx.preserves_S hd.2.ne'
  periodic := .of_forall fun _ _ _ => P.S_add ..
  sym := .of_forall fun _ _ _ => rfl
  conserved := .of_forall fun _ _ _ => rfl

theorem inverse_S : Inverse P.good P.S P.unshear where
  tendsto _ h := (P.add_good h).mono fun _ hx => hx _ _
  left := .of_forall fun x => by
    change (x.add (P.φ x) (P.τ x)).add (-P.φ x) (-P.τ x) = x
    rw [Point.add_add, add_neg_cancel, add_neg_cancel, Point.add_zero]
  right := .of_forall fun x => by
    change (x.add (-P.φ x) (-P.τ x)).add (P.φ x) (P.τ x) = x
    rw [Point.add_add, neg_add_cancel, neg_add_cancel, Point.add_zero]

variable {P}

theorem turn_S (h : P.Ok x) (hp : x.p = 0) :
    P.S (P.rev (P.shear x)) = P.rev (P.S x) := by
  have hd : P.D x = P.gap x := by rw [Pole.D, hp]; ring
  have ht : P.span x.m x.h x.L = 2 * P.τ x := by
    rw [τ, Clock.turn h hp, Pole.span]
    change _ / √(2 * P.gap x)^3 = 2 * (_ * (π / √(2 * P.D x)^3))
    rw [hd, mul_div, mul_div, mul_comm (P.κ _) π, mul_assoc]
  have hr : P.τ (P.rev x) = P.τ x := by
    change _ * Clock.tail (P.D (P.rev x), -x.p) = _ * Clock.tail (P.D x, x.p)
    rw [D_rev, hp, neg_zero]
    rfl
  have hr' : P.φ (P.rev x) = P.φ x := congrArg (P.freq x.m x.L * ·) hr
  have ha : P.angle x.m x.h x.L = 2 * P.φ x := by
    rw [Pole.angle, ht, mul_left_comm]
    rfl
  have e (a : ℝ) : a + -(2*a) = -a := by ring
  rw [Pole.shear, rev_add, S_add, S, S, rev_add, Point.add_add, ht, ha, hr', hr, e, e]

theorem escape_τ (P : Problem M Z) :
    ∀ᶠ x in P.near, 0 ≤ x.p → P.D x = 0 →
      Tendsto (fun s => P.τ (x.atP s)) (𝓝[>] x.p) atTop := by
  have h : ∀ᶠ x in P.good, P.Ok x ∧ x.p ≤ 1 :=
    P.good_ok.and (P.good_le_near (P.tendsto_p.eventually (ge_mem_nhds zero_lt_one)))
  filter_upwards [P.eventually_nice, P.atP_escape h] with x hx he hp hd
  have he' := he hp hd
  have ht : Tendsto (fun s => P.D (x.atP s)) (𝓝[>] x.p) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hd ▸ (hx.continuous_D.tendsto.comp x.tendsto_atP).mono_left nhdsWithin_le_nhds,
        he'.mono fun _ a => a.1.pos⟩
  refine Tendsto.const_mul_atTop (r := P.κ x.m) hx.κ_pos ?_
  refine tendsto_atTop_mono' _ (he'.mono fun _ a => Clock.large a.1 a.2) ?_
  simp only [div_eq_mul_inv]
  exact Tendsto.const_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp ht)

end Problem

end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

/-! ## Smooth extension of the slow system -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

open Asymptotics

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

private def matrix (d : E → ℝ) (f : E → F) (n : ℕ) (x : E) : Lin E F :=
  df (fun y => d y ^ (n+1) • f y) x -
    (df d x).smulRight (((n+1 : ℕ):ℝ) • d x ^ n • f x)

section
variable {d : E → ℝ} {f : E → F} {x : E} {n : ℕ}

private theorem matrix_cd {k : ℕ∞ω}
    (hd : ContDiffAt ℝ (k+1) d x)
    (hf : ContDiffAt ℝ k (fun y => d y ^ n • f y) x)
    (hg : ContDiffAt ℝ (k+1) (fun y => d y ^ (n+1) • f y) x) :
    ContDiffAt ℝ k (matrix d f n) x :=
  (hg.fderiv_right le_rfl).sub
    ((hd.fderiv_right le_rfl).smulRight (contDiffAt_const.smul hf))

private theorem matrix_eq (hd : DiffAt d x) (hf : DiffAt f x) :
    matrix d f n x = d x ^ (n+1) • df f x := by
  refine ContinuousLinearMap.ext fun v => ?_
  have e := (((hd.dx v).pow (n+1)).smul (hf.dx v)).eq
  change fderiv ℝ (fun y => d y ^ (n+1) • f y) x v -
    df d x v • (_ : F) = d x ^ (n+1) • df f x v
  rw [e, Nat.add_sub_cancel, mul_comm (_ * _) (df d x v), mul_smul, mul_smul,
    add_sub_cancel_left]

private theorem flat_diff (hd : DiffAt d x) (hx : d x = 0)
    (hz : f x = 0) (hf : f =O[𝓝 x] fun y => d y ^ 2) :
    HasFDerivAt f (0 : Lin E F) x := by
  rw [hasFDerivAt_iff_isLittleO]
  simp only [hz, sub_zero, zero_apply]
  have ht : Tendsto d (𝓝 x) (𝓝 0) := hx ▸ hd.continuousAt.tendsto
  have hb := hd.isBigO_sub
  simp only [hx, sub_zero] at hb
  exact hf.trans_isLittleO (((isLittleO_pow_id one_lt_two).comp_tendsto ht).trans_isBigO hb)

end

variable {M Z : Type}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Problem M Z} {T : Tube P}

/-- Shear and truncate. -/
def Problem.spin (P : Problem M Z) (f : Point M Z → E) (x : Point M Z) : E :=
  if 0 < P.D x then f (P.S x) else 0

variable {f : Point M Z → E} {x : Point M Z}

namespace Problem

omit [NormedSpace ℝ E]

theorem spin_pos (h : 0 < P.D x) : P.spin f x = f (P.S x) := ite_eq_left h

theorem spin_zero (h : P.D x ≤ 0) : P.spin f x = 0 := ite_eq_right h.not_gt

theorem Nice.spin_pos (hx : P.Nice x) (h : 0 < P.D x) :
    P.spin f =ᶠ[𝓝 x] f ∘ P.S :=
  (hx.continuous_D.eventually (lt_mem_nhds h)).mono fun _ => Problem.spin_pos

theorem Nice.spin_neg (hx : P.Nice x) (h : P.D x < 0) :
    P.spin f =ᶠ[𝓝 x] fun _ => 0 :=
  (hx.continuous_D.eventually (gt_mem_nhds h)).mono fun _ hd => spin_zero hd.le

end Problem

namespace Tube

theorem tendsto_S (T : Tube P) : Tendsto P.S T.l T.l :=
  fun _ h => (T.add h).mono fun _ hx => hx _ _

structure Flat (T : Tube P) (f : Point M Z → E) : Prop where
  reg : T.Reg ∞ f
  order (n : ℕ) : T.Order n f

namespace Flat

theorem der (h : T.Flat f) : T.Flat (df f) :=
  ⟨h.reg.fderiv high_add, fun n => (h.order (n+1)).der⟩

private theorem off (h : T.Flat f) :
    ∀ᶠ x in T.l, P.D x ≠ 0 → ContDiffAt ℝ ∞ (P.spin f) x := by
  filter_upwards [T.nice, T.tendsto_S.eventually h.reg.cd] with x hx hs hd
  rcases lt_or_gt_of_ne hd with hn|hp
  · exact contDiffAt_const.congr_of_eventuallyEq (hx.spin_neg hn)
  exact (hs.comp x (hx.cd_S hd)).congr_of_eventuallyEq (hx.spin_pos hp)

variable [CompleteSpace E]

theorem divide (h : T.Flat f) (n : ℕ) : T.Flat (P.quotient n f) :=
  ⟨h.reg.quotient le_rfl (h.order n), fun m => (h.order (m+n)).quotient⟩

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

theorem spin_zero (h : T.Flat f) :
    ∀ᶠ x in T.l, P.D x ≤ 0 → HasFDerivAt (P.spin f) (0 : Lin _ E) x := by
  have h₀ : P.spin f =O[T.l] (f ∘ P.S) := isBigO_of_le _ (fun x => by
    rw [Problem.spin]
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _)
  have h₁ : P.spin f =O[T.l] fun x => P.D x ^ 2 :=
    h₀.trans (((h.order 2).isBigO h.reg).comp_tendsto T.tendsto_S)
  obtain ⟨C,hC⟩ := isBigO_iff.mp h₁
  filter_upwards [T.nice, T.locally hC] with x hx hb hd
  rcases hd.eq_or_lt with he|hl
  · exact flat_diff (high_diff (σ := ∞) hx.cd_D) he (Problem.spin_zero hd)
      (isBigO_iff.mpr ⟨C,hb⟩)
  exact (hasFDerivAt_const ..).congr_of_eventuallyEq (hx.spin_neg hl)

private theorem diff (h : T.Flat f) : ∀ᶠ x in T.l, DiffAt (P.spin f) x := by
  filter_upwards [h.off, h.spin_zero] with x h₁ h₂
  rcases le_or_gt (P.D x) 0 with h|h
  · exact (h₂ h).differentiableAt
  exact high_diff (h₁ h.ne')

private theorem spin_df (h : T.Flat f) (n : ℕ) :
    df (P.spin f) =ᶠ[T.l] fun x =>
      (P.spin (P.quotient (n+1) (df f)) x).comp (matrix P.D P.S n x) := by
  filter_upwards [h.spin_zero, T.nice, T.tendsto_S.eventually h.reg.cd,
    T.tendsto_S.eventually (h.der.order (n+1)).mul_quotient] with x hz hx hf hq
  rcases le_or_gt (P.D x) 0 with h|h
  · rw [Problem.spin_zero h]
    exact (hz h).fderiv
  have hs := high_diff (hx.cd_S h.ne')
  have hd := ((high_diff hf).hasFDerivAt.comp x hs.hasFDerivAt).congr_of_eventuallyEq
    (hx.spin_pos h)
  refine hd.fderiv.trans ?_
  change (df f (P.S x)).comp _ = _
  rw [Problem.spin_pos h, matrix_eq (high_diff (σ := ∞) hx.cd_D) hs, ← hq]
  refine ContinuousLinearMap.ext fun v => ?_
  exact (map_smul _ _ _).symm

theorem spin_finite (h : T.Flat f) (k : ℕ) :
    ∀ᶠ x in T.l, ContDiffAt ℝ k (P.spin f) x := by
  induction k generalizing E with
  | zero =>
    filter_upwards [T.locally h.diff] with x hd
    exact contDiffAt_zero.mpr
      ⟨_, hd, fun y hy => (show DiffAt _ _ from hy).continuousAt.continuousWithinAt⟩
  | succ k ih =>
    filter_upwards [T.locally h.diff, T.locally (h.spin_df (k+3)),
      ih (h.der.divide (k+3+1)), T.nice] with x hd he hs hx
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨df (P.spin f), ⟨_, hd, fun _ hy => (show DiffAt _ _ from hy).hasFDerivAt⟩,
      (hs.clm_comp (matrix_cd hx.cd_D (hx.cd_S_weight k) ?_)).congr_of_eventuallyEq he⟩
    rw [← Nat.cast_succ]
    exact hx.cd_S_weight (k+1)

theorem spin_cd (h : T.Flat f) {U : Tube P} (hu : U.r < T.r) :
    ∀ᶠ x in U.l, ContDiffAt ℝ ∞ (P.spin f) x := by
  have hc (x) (hx : x ∈ T.core) : ContDiffAt ℝ ∞ (P.spin f) x :=
    contDiffAt_infty.mpr fun k => T.on_core (h.spin_finite k) hx
  filter_upwards [of_core hu hc, mono hu.le h.off] with x h₁ h₂
  exact (em (P.D x = 0)).elim h₁ h₂

end Flat

end Tube

/-- The peeled slow system G is smooth, conjugate to the original system by S,
and agrees with a phase-independent Q on the negative side. -/
structure Peeled (P : Problem M Z) (R G Q : Point M Z → ℝ) : Prop where
  invariant : P.tube.Invariant ∞ G
  slow : P.tube.Invariant ∞ Q
  phase : P.tube.PhaseFree Q
  field_eq : ∀ᶠ x in P.near, P.D x ≤ 0 → P.field G x = P.field Q x
  push : ∀ᶠ x in P.good, P.Push G (P.full R) P.S x

namespace Tube

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

open Problem

theorem Flat.invariant {H : Point M Z → ℝ} (h : T.Flat H)
    (hi : T.Invariant ∞ H) {U : Tube P} (hu : U.r < T.r) :
    U.Invariant ∞ (P.spin H) := by
  filter_upwards [h.spin_cd hu, U.nice, U.tendsto_S.eventually (mono hu.le hi),
    mono hu.le h.spin_zero] with x hc hx hs hz
  rcases le_or_gt (P.D x) 0 with hd|hd
  · refine ⟨hc, fun n b => ?_, fun g _ => ?_, fun J _ => ?_⟩
    · rw [Problem.spin_zero (x := x.deck n b) hd, Problem.spin_zero hd]
    · rw [Problem.spin_zero (x := x.mapZ g) hd, Problem.spin_zero hd]
    refine ((high_diff hc).dx _).congr ?_
    exact DFunLike.congr_fun (hz hd).fderiv _
  refine ⟨hc, fun n b => ?_, fun g hg => ?_, fun J hj => ?_⟩
  · rw [spin_pos (x := x.deck n b) hd, spin_pos hd, Point.deck, S_add]
    exact hs.deck n b
  · rw [spin_pos (x := x.mapZ g) hd, spin_pos hd]
    exact hs.sym g hg
  exact ((hs.conserved J hj).comp (hx.dx_S_J hd.ne' J)).congr_of_eventuallyEq
    (hx.spin_pos hd)

variable {Q R : Point M Z → ℝ}

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z] in
theorem PhaseFree.add {σ} (h : T.PhaseFree Q) (hi : T.Invariant σ Q) :
    ∀ᶠ x in T.l, ∀ a b, Q (x.add a b) = Q x := by
  filter_upwards [h, T.add hi] with x hx hs a b
  have e := (hs a 0).deck 0 b
  rwa [Point.deck, Point.add_add, Int.cast_zero, mul_zero, add_zero, zero_add, hx] at e

theorem peel (hp : 0 < T.r) (h : ∀ n, T.Split ∞ n R Q) :
    ∃ G, Peeled P R G Q := by
  have hq := (h 0).slow.inv
  have hr := (h 0).full.inv
  have ph := (h 0).phase
  let f (x) := R x - Q x
  let G (x) := Q x + P.spin f x
  have hf : T.Flat f := ⟨(hr.sub hq).reg, fun n => (h n).order⟩
  have hs : P.tube.Invariant ∞ Q := T.near_le hq
  have hg : P.tube.Invariant ∞ G := hs.add (hf.invariant (hr.sub hq) hp)
  refine ⟨G,hg,hs,T.near_le ph,?_,?_⟩
  · filter_upwards [hs, T.near_le hf.spin_zero] with x hx hz hd
    have hd' : DiffAt _ _ := (hz hd).differentiableAt
    change P.field (Q + P.spin f) x = _
    rw [P.field_add hx.diff hd', P.field_eq_clm hd']
    rw [show df _ x = _ from (hz hd).fderiv, map_zero, add_zero]
  have hl := P.good_le_near.trans T.near_le
  filter_upwards [P.good_ok, hl T.nice, P.good_le_near hg,
    hl (T.tendsto_S.eventually (T.nice.and hr)), hl (T.locally (ph.add hq))]
    with x hd hx hi hs he
  refine P.push_of_split (fun _ => rfl) (hx.preserves_S hd.pos.ne') (hx.dx_S hd)
    hi.diff (high_diff (σ := ∞) (hs.1.cd_pole hd.pos.ne')) hs.2.diff ?_
  filter_upwards [he, hx.spin_pos (f := f) hd.pos] with y hy hsp
  change Q y + P.spin _ _ = _
  rw [show _ = R (P.S y) - Q (P.S y) from hsp, show Q (P.S y) = Q y from hy _ _,
    add_sub_cancel]

end Tube

end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

/-! ## Shooting -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

variable {M Z : Type}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Problem M Z} {T : Tube P}

namespace Problem

/-- Flow from one cut to the other, keeping the p-index unchanged. -/
def between (P : Problem M Z) (H : Point M Z → ℝ) (a b : ℝ → ℝ)
    (x : Point M Z) : Point M Z :=
  (x.1, ((P.vf 1 H).flow (b x.p - a x.p) (x.atP (a x.p))).2)

def shoot (P : Problem M Z) (H : Point M Z → ℝ) := P.between H (fun _ => 0) id

def traceBack (P : Problem M Z) (H : Point M Z → ℝ) := P.between H id (fun _ => 0)

variable {H : Point M Z → ℝ} {a b : ℝ → ℝ}
variable {x : Point M Z}

theorem between_zero (he : b x.p = a x.p) : P.between H a b x = x := by
  rw [between, he, sub_self, VF.flow_zero]
  rfl

theorem shoot_zero (hp : x.p = 0) : P.shoot H x = x := between_zero hp

theorem shoot_eq (P : Problem M Z) (H : Point M Z → ℝ) (x : Point M Z) :
    P.shoot H x = (x.1, ((P.vf 1 H).flow x.p (x.atP 0)).2) := by
  rw [shoot, between, sub_zero]; rfl

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

theorem flow_params_one {u v t : ℝ} (he : u + t = v)
    (ht : t ∈ (P.vf 1 H).times (x.atP u)) :
    ((P.vf 1 H).flow t (x.atP u)).1 = (x.m, v) := by
  rw [flow_params ht]
  exact Prod.ext
    ((congrArg (x.m + ·) (smul_zero t)).trans (add_zero _))
    ((congrArg (u + ·) (mul_one t)).trans he)

theorem between_between
    (ht : b x.p - a x.p ∈ (P.vf 1 H).times (x.atP (a x.p))) :
    P.between H b a (P.between H a b x) = x := by
  have e : (P.between H a b x).atP (b x.p) =
      (P.vf 1 H).flow (b x.p - a x.p) (x.atP (a x.p)) :=
    Prod.ext (flow_params_one (add_sub_cancel ..) ht).symm rfl
  change (_, ((P.vf 1 H).flow (a x.p - b x.p) ((P.between H a b x).atP (b x.p))).2) = _
  rw [e, ← neg_sub (b x.p), VF.flow_neg _ ht]
  rfl

theorem shoot_solves (hd : DiffAt (P.shoot H) x)
    (ht : x.p ∈ (P.vf 1 H).times (x.atP 0)) :
    Dx x pDir (P.shoot H) (P.susp H (P.shoot H x)) := by
  refine (hd.dx _).congr ?_
  rw [show P.shoot H x = (P.vf 1 H).flow x.p (x.atP 0) by
    rw [shoot_eq]
    exact Prod.ext (flow_params_one (zero_add _) ht).symm rfl]
  exact dx_eq (dx_post (x.dx_atP _) hd)
    (((Dx.const _ _ x.m).prodMk (Dx.id ..)).prodMk (dx_time ht).snd)
    (.of_forall fun _ => P.shoot_eq ..)

end Problem

namespace Tube.Invariant

open Problem

structure Cut (a : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ a
  zero : a 0 = 0

variable {a b : ℝ → ℝ} {H : Point M Z → ℝ}

theorem Cut.id : Cut id := ⟨contDiff_id,rfl⟩
theorem Cut.origin : Cut (fun _ => 0) := ⟨contDiff_const,rfl⟩

private theorem Cut.limit (ha : Cut a) :
    Tendsto (fun x => a x.p) P.near (𝓝 0) :=
  ha.zero ▸ ha.cd.continuous.continuousAt.tendsto.comp P.tendsto_p

private theorem setup (ha : Cut a) (hb : Cut b) :
    Tendsto (fun x => (b x.p - a x.p,x.atP (a x.p))) P.near (𝓝 0 ×ˢ P.near) :=
  (sub_zero (0 : ℝ) ▸ (hb.limit.sub ha.limit)).prodMk
    (P.tendsto_atP tendsto_id ha.limit)

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

private theorem pass (h : P.tube.Invariant ∞ H) (ha : Cut a) (hb : Cut b) :
    ∀ᶠ x in P.near, Transit P ∞ 1 H (b x.p - a x.p) (x.atP (a x.p)) :=
  (setup ha hb).eventually h.small_transit

theorem between (h : P.tube.Invariant ∞ H) (ha : Cut a) (hb : Cut b) :
    Canonical P P.near (P.between H a b) where
  tendsto :=
    let ht := (h.small_tendsto (c := 1)).comp (setup ha hb)
    P.tendsto_near P.tendsto_m P.tendsto_p
      (without_expected_type P.tendsto_L.comp ht) (without_expected_type P.tendsto_z.comp ht)
      (without_expected_type P.tendsto_h.comp ht)
  params _ := rfl
  energy := (h.pass ha hb).mono fun _ hx => hx.energy
  smooth := by
    filter_upwards [h.pass ha hb] with x hx
    have h₁ : ContDiffAt ℝ ∞ (fun y => a y.p) x :=
      ha.cd.contDiffAt.comp _ contDiffAt_fst.snd
    have h₂ : ContDiffAt ℝ ∞ (fun y => b y.p) x :=
      hb.cd.contDiffAt.comp _ contDiffAt_fst.snd
    have t := (hx.cd.comp x
      ((h₂.sub h₁).prodMk (Point.contDiffAt_atP contDiffAt_id h₁))).snd
    exact contDiffAt_fst.prodMk t
  preserves := (h.pass ha hb).mono fun _ hx => without_expected_type preserves_flow hx.time
  periodic := (h.pass ha hb).mono fun _ hx n c =>
    Prod.ext rfl (without_expected_type congrArg Prod.snd (hx.deck n c))
  sym := (h.pass ha hb).mono fun _ hx g hg =>
    Prod.ext rfl (without_expected_type congrArg Prod.snd (hx.sym g hg))
  conserved := (h.pass ha hb).mono fun _ hx _ => hx.J

theorem relabel (h : P.tube.Invariant ∞ H) (hp : P.tube.PhaseFree H)
    (ha : Cut a) (hb : Cut b) :
    Relabeling P (P.between H a b) where
  toCanonical := h.between ha hb
  zero := .of_forall fun _ hx => between_zero (by rw [hx,ha.zero,hb.zero])
  action :=
    ((h.pass ha hb).and ((setup ha hb).eventually (h.small_arcs (c := 1) hp))).mono
      fun _ hx => hx.1.action hx.2
  equivariant :=
    ((h.pass ha hb).and ((setup ha hb).eventually
      (h.small_arcs (c := 1) (P.locally_near (hp.add h))))).mono fun _ hx r s =>
        Prod.ext rfl (without_expected_type congrArg Prod.snd (hx.1.adds hx.2 r s))

theorem shoot (h : P.tube.Invariant ∞ H) :
    Canonical P P.near (P.shoot H) := h.between .origin .id

theorem shoot_inverse (h : P.tube.Invariant ∞ H) :
    Inverse P.near (P.shoot H) (P.traceBack H) :=
  ⟨(h.between .id .origin).tendsto,
    (h.pass .origin .id).mono fun _ hx => between_between hx.time,
    (h.pass .id .origin).mono fun _ hx => between_between hx.time⟩

theorem arc (h : P.tube.Invariant ∞ H) {Q} (hq : ∀ᶠ x in P.near, Q x) :
    ∀ᶠ x in P.near, Arc (P.vf 1 H) Q x.p (x.atP 0) :=
  (P.tendsto_p.prodMk (P.tendsto_atP tendsto_id tendsto_const_nhds)).eventually
    (h.small_arcs hq)

theorem transit (h : P.tube.Invariant ∞ H) :
    ∀ᶠ x in P.near, Transit P ∞ 1 H x.p (x.atP 0) :=
  h.arc h.patch

theorem shoot_dx (h : P.tube.Invariant ∞ H) :
    ∀ᶠ x in P.near, Dx x pDir (P.shoot H) (P.susp H (P.shoot H x)) := by
  filter_upwards [h.shoot.smooth,h.transit] with x hs ht
  exact shoot_solves (high_diff hs) ht.time

end Tube.Invariant

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

namespace Peeled

variable {R G Q : Point M Z → ℝ}

theorem label (h : Peeled P R G Q) : Relabeling P (P.shoot Q) :=
  h.slow.relabel h.phase .origin .id

theorem back (h : Peeled P R G Q) : Relabeling P (P.traceBack Q) :=
  h.slow.relabel h.phase .id .origin

theorem negative (h : Peeled P R G Q) :
    ∀ᶠ x in P.near, P.D x ≤ 0 → P.shoot G x = P.shoot Q x := by
  filter_upwards [h.slow.transit, h.slow.arc h.phase,
    h.slow.arc (h.field_eq.and h.invariant)] with x ht hp he hd
  have ha : Arc (P.vf 1 Q) (fun y => P.D y ≤ 0) x.p (x.atP 0) := by
    refine ⟨ht.time,fun s hs => ?_⟩
    let y := (P.vf 1 Q).flow s (x.atP 0)
    have hu := ht.sub hs
    have hm := Problem.flow_params_one (zero_add _) hu.time
    have h₁ : y.m = x.m := without_expected_type congrArg Prod.fst hm
    have h₂ : y.p = s := congrArg Prod.snd hm
    have h₃ : y.h = x.h := hu.energy
    have h₄ : y.L = x.L := hu.action (hp.during hs)
    have he' : P.gap y = P.gap x := by rw [Pole.gap,h₁,h₃,h₄]; rfl
    have hle : |s| ≤ |x.p| := by
      rcases mem_uIcc.mp hs with ⟨a,b⟩|⟨a,b⟩ <;>
        simpa [abs_nonneg] using abs_le_max_abs_abs a b
    change P.D y ≤ 0
    rw [Pole.D,h₂,he']
    exact (add_le_add_left (div_le_div_of_nonneg_right (sq_le_sq.mpr hle)
      (show (0:ℝ) ≤ 2 by norm_num)) _).trans hd
  have hf := ((ha.and he).map (Y := P.vf 1 G) id fun y hy =>
    ⟨hy.2.2.mem, (Dx.id ..).congr (Prod.ext rfl (hy.2.1 hy.1).symm)⟩).2
  rw [P.shoot_eq,P.shoot_eq]
  exact Prod.ext rfl (without_expected_type congrArg Prod.snd hf)

open Asymptotics in
theorem error (h : Peeled P R G Q) (n : ℕ) :
    (fun x => P.shoot G x - P.shoot Q x) =O[P.near] fun x => P.D x ^ n := by
  have h₁ := h.invariant.shoot
  have h₂ := h.slow.shoot
  have hr : P.tube.Reg ∞ (fun x => P.shoot G x - P.shoot Q x) :=
    ⟨(h₁.smooth.and h₂.smooth).mono fun _ hx => hx.1.sub hx.2,
      Tube.Equivariant.sub (T := P.tube) (a := P.shoot G) (g := P.shoot Q)
        h₁.periodic h₂.periodic⟩
  exact (Tube.order_of_neg hr.cd
    (h.negative.mono fun _ hx hd => sub_eq_zero.mpr (hx hd.le)) n).isBigO hr

end Peeled
end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel
