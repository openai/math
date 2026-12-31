module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fillet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstRadialJointEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Volterra solver for radial shooting

We encode our clipped systems as

    v' x = f v (p, x),

with RHS depending only on the path `v` between initial time `a`
and the current `x`. Our `f` will use integrals involving that
past; we require it is continuous, bounded and Lipschitz in
the path (sup distance), with bounds needed only on compact
sets of time `x` and parameters `p`.

Results:

* `solve`: global solution depending continuously on parameters.
  Picard iteration with exponentially weighted contraction
  on each compact interval.
* `smooth_solve`: regularity bootstrap with continuous parameters.
* Rules for checking the hypotheses via `est`, including for path
  evaluations with smooth saturation (`sat`).

See `Turn` and `Horizon` for applications.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Volterra

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

@[expose] public section

open scoped Est Price

open Filter Set Metric
open MeasureTheory (volume)
open scoped Topology

variable {P P' V W E : Type}
variable [TopologicalSpace P] [TopologicalSpace P']
variable [MetricSpace V] [MetricSpace W] [MetricSpace E]

private lemma bound {B : Type} [NormedAddCommGroup B] {K : Set P} {f : P → B}
    (hK : IsCompact K) (hf : Continuous f) :
    ∃ C > (0 : ℝ), ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, h⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max 1 C, by price, fun x hx => (h x hx).trans (le_max_right ..)⟩

/-- Distance bound uniform on the path, with the metric capped at one. -/
def Close (d : ℝ) (v v' : C(ℝ, V)) : Prop :=
  ∀ x, min 1 (dist (v x) (v' x)) ≤ d

/-- Regular path operator: continuous (compact-open topology on paths),
bounded and Lipschitz in the path (sup distance), uniformly on compacts
in the remaining variable. The capped distance encodes both bounds. -/
@[estimate f]
structure Good (f : C(ℝ, V) → P → W) : Prop where
  cont : Continuous (Function.uncurry f)
  lip (K : Set P) (hK : IsCompact K) :
    ∃ L > (0 : ℝ), ∀ d v v', Close d v v' →
      ∀ x ∈ K, dist (f v x) (f v' x) ≤ L * d

lemma Close.nonneg {d : ℝ} {v v' : C(ℝ, V)} (h : Close d v v') :
    0 ≤ d := (le_min zero_le_one dist_nonneg).trans (h 0)

namespace Good

variable {f : C(ℝ, V) → P → W} {g : C(ℝ, V) → P → E}

lemma continuous {v : P' → C(ℝ, V)} {x : P' → P}
    (hf : Good f) (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun t => f (v t) (x t)) :=
  hf.cont.comp (hv.prodMk hx)

@[est 500] lemma param {f : P → W} (hf : Continuous f) :
    Good (fun (_ : C(ℝ, V)) x => f x) where
  cont := hf.comp continuous_snd
  lip _ _ := ⟨1, one_pos, fun _ _ _ h _ _ => by
    rw [dist_self, one_mul]; exact h.nonneg⟩

@[est low] lemma pre {x : P' → P} (hf : Good f) (hx : Continuous x) :
    Good (fun v t => f v (x t)) where
  cont := hf.continuous continuous_fst (hx.comp continuous_snd)
  lip K hK := by
    obtain ⟨L, hl, h⟩ := hf.lip _ (hK.image hx)
    exact ⟨L, hl, fun d v v' hd t ht => h d v v' hd _ (mem_image_of_mem x ht)⟩

@[est] lemma pair (hf : Good f) (hg : Good g) :
    Good (fun v x => (f v x, g v x)) where
  cont := hf.cont.prodMk hg.cont
  lip K hK := by
    obtain ⟨L, hl, h⟩ := hf.lip _ hK
    obtain ⟨M, hm, h'⟩ := hg.lip _ hK
    refine ⟨L + M, add_pos hl hm, fun d v v' hd x hx => ?_⟩
    rw [Prod.dist_eq]
    dsimp only
    price [hd.nonneg, h _ _ _ hd x hx, h' _ _ _ hd x hx]

section

variable {B D : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [ProperSpace B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {f : C(ℝ, V) → P → B}

/-- Composition with a parameter-dependent C¹ function. -/
lemma post {φ : P → B → D} (hf : Good f) (hφ : ∀ p x, Joint 1 φ p x) :
    Good (fun v p => φ p (f v p)) where
  cont :=
    have hc : Continuous (Function.uncurry φ) :=
      continuous_iff_continuousAt.mpr fun _ => (hφ _ _).continuousAt
    hc.comp (continuous_snd.prodMk hf.cont)
  lip K hK := by
    rcases isEmpty_or_nonempty C(ℝ, V) with h | ⟨⟨v₀⟩⟩
    · exact ⟨1, one_pos, fun _ v => isEmptyElim v⟩
    obtain ⟨L, hL, lip⟩ := hf.lip _ hK
    obtain ⟨R, _, size⟩ := bound hK (hf.continuous (continuous_const (y := v₀)) continuous_id')
    have mem v p (hp : p ∈ K) : f v p ∈ closedBall 0 (L+R) := by
      have h := lip 1 v v₀ (fun _ => min_le_left ..) p hp
      rw [mul_one] at h
      exact (dist_triangle _ (f v₀ p) _).trans (add_le_add h (by
        rw [dist_zero_right]; exact size p hp))
    have hc : Continuous (fun z : P × B => fderiv ℝ (φ z.1) z.2) :=
      continuous_iff_continuousAt.mpr fun _ =>
        ((hφ _ _).fderiv (j := 0) (by simp)).continuousAt
    obtain ⟨M, hM, bd⟩ := bound (hK.prod (isCompact_closedBall 0 (L+R))) hc
    refine ⟨M*L, mul_pos hM hL, fun d v w hd p hp => ?_⟩
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lip d v w hd p hp) hM.le)
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall 0 (L+R)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hφ p x).contDiffAt.differentiableAt (by simp))
      (fun x hx => bd (p, x) ⟨hp, hx⟩)
      (mem _ p hp) (mem _ p hp)

lemma smooth {φ : B → D} (hf : Good f) (hφ : ContDiff ℝ 1 φ) :
    Good (fun v x => φ (f v x)) :=
  hf.post (fun _ _ => joint_const_param (by simpa using hφ.contDiffAt))

end

section

variable {f g : C(ℝ, V) → P → ℝ}

@[est] lemma neg (hf : Good f) :
    Good (fun v x => -f v x) :=
  hf.smooth contDiff_id.neg

@[est] lemma exp (hf : Good f) :
    Good (fun v x => Real.exp (f v x)) :=
  hf.smooth contDiff_id.exp

@[est] lemma pow (hf : Good f) (n : ℕ) :
    Good (fun v x => f v x ^ n) :=
  hf.smooth (contDiff_id.pow n)

@[est] lemma add (hf : Good f) (hg : Good g) :
    Good (fun v x => f v x + g v x) :=
  (hf.pair hg).smooth (contDiff_fst.add contDiff_snd)

@[est] lemma sub (hf : Good f) (hg : Good g) :
    Good (fun v x => f v x - g v x) :=
  (hf.pair hg).smooth (contDiff_fst.sub contDiff_snd)

@[est] lemma mul (hf : Good f) (hg : Good g) :
    Good (fun v x => f v x * g v x) :=
  (hf.pair hg).smooth (contDiff_fst.mul contDiff_snd)

@[est] lemma div_param (hf : Good f) {c : P → ℝ}
    (hc : Continuous c) (hc0 : ∀ x, c x ≠ 0) :
    Good (fun v x => f v x / c x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (param (hc.inv₀ hc0))

end

end Good

section Integral

open intervalIntegral

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma continuous_interval {a b : P → ℝ} {f : P → ℝ → B}
    (ha : Continuous a) (hb : Continuous b)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ t in a x..b x, f x t) := by
  have h := continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) hf
  refine ((h.comp (continuous_id.prodMk hb)).sub
    (h.comp (continuous_id.prodMk ha))).congr ?_
  intro x
  have hi : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id')
  exact integral_interval_sub_left (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)

/-- Interval integration preserves goodness for endpoints
independent of the path. -/
@[est] lemma Good.integral {a b : P → ℝ} {f : C(ℝ, V) → P → ℝ → B}
    (ha : Continuous a) (hb : Continuous b)
    (hf : Good (fun v (p : P × ℝ) => f v p.1 p.2)) :
    Good (fun v x => ∫ t in a x..b x, f v x t) where
  cont := continuous_interval (ha.comp continuous_snd) (hb.comp continuous_snd)
    (hf.continuous continuous_fst.fst (continuous_fst.snd.prodMk continuous_snd))
  lip K hK := by
    obtain ⟨M, hM, size⟩ := bound hK (f := fun x => |a x| + |b x|) (ha.abs.add hb.abs)
    obtain ⟨C, hC, h⟩ := hf.lip _ (hK.prod (isCompact_Icc (a := -M) (b := M)))
    refine ⟨C*M, mul_pos hC hM, fun d v v' hd x hx => ?_⟩
    have cont (v) : Continuous (f v x) :=
      hf.continuous continuous_const (continuous_const.prodMk continuous_id')
    rw [dist_eq_norm, ← integral_sub ((cont v).intervalIntegrable ..)
      ((cont v').intervalIntegrable ..)]
    apply le_trans (b := C*d*|b x - a x|)
    · refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [← dist_eq_norm]
      have incl : uIcc (a x) (b x) ⊆ Icc (-M) M :=
        uIcc_subset_Icc (by price only [size x hx]) (by price only [size x hx])
      exact h d v v' hd (x, t) ⟨hx, incl (uIoc_subset_uIcc ht)⟩
    · price only [size x hx, hC, hd.nonneg]

end Integral

/-! ## Smooth saturation -/

section

open Fillet

/-- For `d ≥ 0`, smoothly saturate outside `[-d,d]`, to within one unit. -/
def sat (d x) := x - ramp 1 (x-(d+1)) + ramp 1 (-x-(d+1))

private lemma sat_spec (d x) :
    (|x| ≤ d → sat d x = x) ∧ |sat d x| ≤ |d|+1 ∧ (|sat d x| < d → |x| < d) := by
  unfold sat
  have a := ramp_bounds zero_lt_one (x-(d+1))
  have b := ramp_bounds zero_lt_one (-x-(d+1))
  exact ⟨fun h => by price, by price, fun h => by price⟩

lemma sat_eq {d x} (h : |x| ≤ d) : sat d x = x := (sat_spec d x).1 h

lemma sat_le (d x) : |sat d x| ≤ |d|+1 := (sat_spec d x).2.1

private lemma sat_dist (d x y) : dist (sat d x) (sat d y) ≤ dist x y := by
  wlog h : x ≤ y
  · rw [dist_comm, dist_comm x]
    exact this d y x (le_of_not_ge h)
  unfold sat
  have a : x-(d+1) ≤ y-(d+1) := by price
  have b : -y-(d+1) ≤ -x-(d+1) := by price
  price only [ramp_inc 1 a, ramp_inc 1 b]

lemma smooth_sat {n : ℕ∞} :
    ContDiff ℝ n (fun z : ℝ × ℝ => sat z.1 z.2) := by
  have := ramp_smooth (n := n) 1
  unfold sat
  fun_prop

@[est] lemma joint_sat
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {d x : P → B → ℝ} {p : P} {y : B} {n : ℕ∞}
    (hd : Joint n d p y) (hx : Joint n x p y) :
    Joint n (fun p y => sat (d p y) (x p y)) p y :=
  (hd.prodMk hx).post' smooth_sat

/-- When the saturated value lies strictly inside, this is the unsaturated derivative. -/
lemma sat_deriv {d x : ℝ → ℝ} {y r} (h : |sat (d y) (x y)| < d y)
    (hd : ContinuousAt d y) (hx : HasDerivAt x r y) :
    HasDerivAt (fun y => sat (d y) (x y)) r y :=
  hx.congr_of_eventuallyEq
    ((hx.continuousAt.abs.eventually_lt hd ((sat_spec ..).2.2 h)).mono
      (fun _ h' => sat_eq h'.le))

/-- Saturated evaluation of a coordinate of the path. -/
lemma Good.eval_sat {d a : P → ℝ} (hd : Continuous d)
    {proj : V → ℝ} (hp : LipschitzWith 1 proj)
    (ha : Continuous a) :
    Good (fun v t => sat (d t) (proj (v (a t)))) where
  cont :=
    (smooth_sat (n := ⊤)).continuous.comp
      ((hd.comp continuous_snd).prodMk
        (hp.continuous.comp (continuous_fst.eval (ha.comp continuous_snd))))
  lip K hK := by
    obtain ⟨R, hR, size⟩ := bound hK hd
    refine ⟨2*(R+1), by positivity, fun δ v w h t ht => ?_⟩
    rcases min_le_iff.mp (h (a t)) with hδ | hδ
    · price only [hδ, hR, size t ht,
        sat_le (d t) (proj (v (a t))), sat_le (d t) (proj (w (a t)))]
    refine (sat_dist ..).trans ?_
    have hproj := hp.dist_le_mul (v (a t)) (w (a t))
    rw [NNReal.coe_one, one_mul] at hproj
    price only [hproj.trans hδ, h.nonneg, hR]

end

/-! ## Picard iteration -/

/-- Dependence only on the past, between the initial time and current time. -/
def Causal (a : ℝ) (f : C(ℝ, V) → P × ℝ → W) : Prop :=
  ∀ p x (v w : C(ℝ, V)), EqOn v w (uIcc a x) → f v (p, x) = f w (p, x)

private lemma lip_past {a : ℝ} {f : C(ℝ, V) → P × ℝ → W}
    (hf : Good f) (past : Causal a f)
    {K : Set (P × ℝ)} (hK : IsCompact K) :
    ∃ L > (0 : ℝ), ∀ p x, (p, x) ∈ K → ∀ d (v w : C(ℝ, V)),
      (∀ y ∈ uIcc a x, min 1 (dist (v y) (w y)) ≤ d) →
      dist (f v (p, x)) (f w (p, x)) ≤ L * d := by
  obtain ⟨L, hL, lip⟩ := hf.lip _ hK
  refine ⟨L, hL, fun p x hx d v w h => ?_⟩
  let proj := projIcc (min a x) (max a x) (inf_le_sup)
  let freeze (v : C(ℝ, V)) : C(ℝ, V) :=
    ⟨fun y => v (proj y), v.continuous.comp continuous_projIcc.subtype_val⟩
  have e u : f (freeze u) (p, x) = f u (p, x) := by
    refine past p x _ _ (fun y hy => ?_)
    show u (proj y) = u y
    unfold proj
    rw [projIcc_of_mem _ hy]
  rw [← e v, ← e w]
  exact lip d (freeze v) (freeze w) (fun y => h (proj y) (proj y).2) _ hx

section
variable {B : Type} [NormedAddCommGroup B]
variable {f : C(ℝ, B) → P × ℝ → B} (a : ℝ)
variable [NormedSpace ℝ B]

/-- Exponential barrier estimate along a segment. -/
private lemma barrier {g g' : ℝ → B} {d K h : ℝ} (hd : 0 ≤ d) (ha : g a = 0)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |h| * ‖g' (a+t*h)‖ ≤ K * (d * Real.exp (K*t))) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖g (a+t*h)‖ ≤ d * Real.exp (K*t) := by
  have dg (t) : HasDerivAt (fun t => g (a+t*h)) (h • g' (a+t*h)) t := by
    have l : HasDerivAt (fun t : ℝ => a+t*h) h t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const h).const_add a)
    exact (hg _).scomp t l
  have db (t) : HasDerivAt (fun t => d * Real.exp (K*t)) (K*(d*Real.exp (K*t))) t := by
    have e : K*(d*Real.exp (K*t)) = d * (Real.exp (K*t) * (K*1)) := by price
    rw [e]
    exact ((hasDerivAt_id' t).const_mul K).exp.const_mul d
  intro t ht
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ => (dg t).continuousAt.continuousWithinAt)
    (fun t _ => (dg t).hasDerivWithinAt) ?_ db ?_ ht
  · simpa only [zero_mul, add_zero, ha, norm_zero, mul_zero, Real.exp_zero, mul_one]
  · intro t ht
    rw [norm_smul, Real.norm_eq_abs]
    exact hb t (Ico_subset_Icc_self ht)

private lemma picard_cauchy (hf : Good f) (past : Causal a f)
    (u : ℕ → C(P × ℝ, B)) (b : P → B)
    (init : ∀ n p, u (n+1) (p, a) = b p)
    (der : ∀ n p x, HasDerivAt (fun x => u (n+1) (p, x)) (f ((u n).curry p) (p, x)) x) :
    CauchySeq u := by
  apply uniformity_basis_dist.compactConvergenceUniformity.cauchySeq_iff.mpr
  rintro ⟨S, ε⟩ ⟨hS : IsCompact S, hε : 0 < ε⟩

  let seg (z : (P × ℝ) × ℝ) := (z.1.1, a+z.2*(z.1.2-a))
  have hK := (hS.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).image
    (show Continuous seg by unfold seg; fun_prop)
  obtain ⟨R, hR, rad⟩ := bound hS (continuous_snd.sub (continuous_const (y := a)))
  obtain ⟨L, hL, lip⟩ := lip_past hf past hK

  -- Rate for exponential weight on [0,1], parametrizing from a to each x.
  let K := 2 * R * L
  have posK : 0 < K := by unfold K; positivity

  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos (lt_min one_pos hε) (Real.exp_pos (K*1))) (show (1/2 : ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (Real.exp_pos _)] at hN
  refine ⟨N, ?_⟩
  rintro i hi j hj ⟨p, x⟩ hx
  change dist (u i (p, x)) (u j (p, x)) < ε
  let h := x-a
  have hr : |h| ≤ R := rad (p, x) hx
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj

  -- Contract the exponentially weighted sup (of capped distance) by 1/2 at each step.
  suffices est : ∀ (n : ℕ) t, t ∈ Icc (0:ℝ) 1 →
      min 1 (dist (u (i+n) (p, a+t*h)) (u (j+n) (p, a+t*h))) ≤ (1/2)^n * Real.exp (K*t) by
    rw [show x = a + 1*h by unfold h; price only]
    rcases min_lt_iff.mp ((est N 1 (right_mem_Icc.mpr zero_le_one)).trans_lt hN) with h' | h'
    · exact absurd h' (not_lt.mpr (min_le_left ..))
    exact lt_of_lt_of_le h' (min_le_right ..)
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [pow_zero, one_mul]
    exact min_le_of_left_le (Real.one_le_exp (mul_nonneg posK.le ht.1))
  | succ n ih =>
    intro τ hτ
    apply min_le_of_right_le
    rw [dist_eq_norm]
    refine barrier a (g := fun y => u (i+n+1) (p, y) - u (j+n+1) (p, y))
      (by positivity) (by rw [init, init, sub_self])
      (fun y => (der (i+n) p y).sub (der (j+n) p y)) ?_ τ hτ
    intro t ht
    have hz : (p, a+t*h) ∈ seg '' (S ×ˢ Icc 0 1) := ⟨((p, x), t), ⟨hx, ht⟩, rfl⟩
    rw [← dist_eq_norm]
    refine le_trans (b := R * (L * ((1/2)^n * Real.exp (K*t)))) ?_ ?_
    · refine mul_le_mul hr (lip _ _ hz _ _ _ ?_) dist_nonneg hR.le
      -- On the past, where the exponential bound from the IH suffices:
      intro y hy
      obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc (a := 0) (b := t)
        (f := fun s => a+s*h) (by fun_prop)
        (show y ∈ uIcc (a+0*h) (a+t*h) by simpa only [zero_mul, add_zero])
      rw [uIcc_of_le ht.1] at hs
      refine (ih s ⟨hs.1, hs.2.trans ht.2⟩).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 posK.le)) (by positivity)
    · rw [pow_succ]
      unfold K
      price only

variable [WeaklyLocallyCompactSpace P] [CompleteSpace B]

/-- Global Volterra solver, continuous parameters. -/
theorem solve (hf : Good f) (past : Causal a f) {b : P → B} (hb : Continuous b) :
    ∃ v : P → C(ℝ, B), Continuous v ∧
      (∀ p, v p a = b p) ∧
      ∀ p x, HasDerivAt (v p) (f (v p) (p, x)) x := by
  let step : C(C(P × ℝ, B), C(P × ℝ, B)) := ContinuousMap.curry {
    toFun := fun z => b z.2.1 + ∫ x in a..z.2.2, f (z.1.curry z.2.1) (z.2.1, x)
    continuous_toFun := by
      refine (hb.comp continuous_snd.fst).add (continuous_interval
        continuous_const continuous_snd.snd
        (hf.continuous ?_ (continuous_fst.snd.fst.prodMk continuous_snd)))
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_fst.fst.fst.eval (continuous_fst.fst.snd.fst.prodMk continuous_snd)
  }
  have init v p : step v (p, a) = b p := by
    change b p + (∫ x in a..a, f (v.curry p) (p, x)) = _
    rw [intervalIntegral.integral_same, add_zero]
  have der v p x : HasDerivAt (fun x => step v (p, x)) (f (v.curry p) (p, x)) x := by
    have h : Continuous (fun x => f (v.curry p) (p, x)) :=
      hf.continuous continuous_const (continuous_const.prodMk continuous_id')
    exact (h.integral_hasStrictDerivAt a x).hasDerivAt.const_add (b p)

  let u : ℕ → C(P × ℝ, B) := Nat.rec (motive := fun _ => C(P × ℝ, B)) 0 (fun _ => step)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (picard_cauchy a hf past u b (fun n => init (u n)) (fun n => der (u n)))
  have also := hv.comp (tendsto_add_atTop_nat 1)
  change Tendsto (step ∘ u) _ _ at also
  have fixed : step v = v := tendsto_nhds_unique ((step.continuous.tendsto v).comp hv) also
  refine ⟨v.curry, v.curry.continuous, ?_, ?_⟩
  · rw [← fixed]
    exact init v
  · intro p x
    have h := der v p x
    rw [fixed] at h
    exact h

/-- Regularity bootstrap: suppose that for each order, plugging in any
jointly regular family of paths at that order yields a family with
the same regularity. Then we get a solution regular to all orders. -/
theorem smooth_solve (hf : Good f) (past : Causal a f)
    (boot : ∀ (n : ℕ∞) (v : P → C(ℝ, B)),
      (∀ p x, Joint n (fun p y => v p y) p x) →
      ∀ p x, Joint n (fun p y => f (v p) (p, y)) p x)
    {b : P → B} (hb : Continuous b) :
    ∃ v : P → C(ℝ, B),
      (∀ p, v p a = b p) ∧
      (∀ p x, HasDerivAt (v p) (f (v p) (p, x)) x) ∧
      (∀ p x, Joint ⊤ (fun p y => v p y) p x) := by
  obtain ⟨v, hv, init, deriv⟩ := solve a hf past hb
  have cont (p x) : Joint 0 (fun p y => v p y) p x := by
    rw [joint_zero_iff]
    exact .of_forall fun _ =>
      ((hv.comp continuous_fst).eval continuous_snd).continuousAt
  have step (n : ℕ) (p x) : Joint n (fun p y => v p y) p x := by
    induction n generalizing p x with
    | zero => simpa only [Nat.cast_zero] using cont p x
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (cont p x).succ_of_deriv (boot _ _ ih p x) (.of_forall fun _ => deriv ..)
  exact ⟨_, init, deriv, fun p x =>
    joint_iff_forall_nat.mpr (fun n _ => step n p x)⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Volterra
