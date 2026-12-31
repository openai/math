module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.PolyAt
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Quantitative smoothness from pure finite differences

For maps between real normed spaces (Banach output), bound pure
(equal-step directional) finite differences on a neighborhood,
through order n+1. We obtain Cⁿ and a dimension-free bound on
the n-th derivative. The proof

* polarizes by lifting to pairs and exploiting the kernel of a mixed difference;
* constructs the first Fréchet derivative by dyadic limits;
* passes mixed bounds to that derivative by subdivision.

See `Pure.mixed`, `Mixed.regular`, `quotient_bound`.

Applications:

* `Scale.polyAt_of_fd` and `Scale.PolyAt.fd` to moderate calculus:
  pure differences at negligible steps on a monad control derivatives
  (one order lost); converse without loss.
* `cat_removable`: along singular sets avoided by generic translates of
  lines, one can pass these pure bounds by continuity. `dense_avoid_level`
  gives avoidance in codimension ≥2.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Price VPrice

open Filter Topology
open scoped FastAdditive
universe u v

namespace FiniteDifference

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

def delta : List E → (E → F) → (E → F)
  | [], f => f
  | h :: w, f => fun x => delta w f (x + h) - delta w f x

theorem delta_nil (f : E → F) : delta [] f = f := rfl

theorem delta_cons (h : E) (w : List E) (f : E → F) (x : E) :
    delta (h :: w) f x = delta w f (x + h) - delta w f x := rfl

/-- Bounds on all pure differences. -/
def Pure (n : ℕ) (f : E → F) (x : E) (M r : ℝ) : Prop :=
  ∀ (k : ℕ), k ≤ n → ∀ (y : E), dist y x < r → ∀ (t : ℝ), 0 < t → t < r →
    ∀ h : E, ‖h‖ ≤ t → ‖delta (List.replicate k h) f y‖ ≤ M * t^k

def Small (w : List E) (t : ℝ) : Prop := ∀ h ∈ w, ‖h‖ ≤ t

/-- Mixed bounds with a small buffer. -/
structure Mixed (n : ℕ) (f : E → F) (x : E) (M r : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound (w : List E) (hw : w.length ≤ n) (y : E) (t : ℝ) (ht : 0 < t)
    (hy : dist y x + (w.length + 1 : ℝ)*t < r) (hs : Small w t) :
    ‖delta w f y‖ ≤ M * t^w.length

variable {x y : E} {f : E → F} {n : ℕ} {M r t : ℝ} {w : List E}

theorem small_cons {h : E} : Small (h :: w) t ↔ ‖h‖ ≤ t ∧ Small w t := by simp [Small]

private theorem delta_comm (h : E) (w : List E) (f : E → F) :
    delta (h :: w) f = delta w (fun x => f (x + h) - f x) := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    funext x
    rw [delta_cons k w (fun _ => _), ← ih]
    simp only [delta_cons]
    rw [add_right_comm x h k]
    abel

private theorem delta_sub (w : List E) (f g : E → F) (x : E) :
    delta w (fun y => f y - g y) x = delta w f x - delta w g x := by
  induction w generalizing x with
  | nil => rfl
  | cons _ _ ih => simp only [delta_cons, ih]; abel

private theorem delta_zero (w : List E) (x : E) :
    delta w (fun _ => 0 : E → F) x = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons _ _ ih => rw [delta_cons, ih, ih, sub_self]

private theorem kill {h : E} (hm : h ∈ w) (hk : ∀ z, f (z + h) = f z) :
    delta w f x = 0 := by
  induction w generalizing x with
  | nil => simp at hm
  | cons k w ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [delta_comm h w, hk, sub_self, delta_zero]
    · rw [delta_cons, ih hm, ih hm, sub_self]

variable [NormedSpace ℝ E]

private theorem delta_bound (hs : Small w t)
    (hb : ∀ z, dist z y ≤ w.length*t → ‖f z‖ ≤ M) :
    ‖delta w f y‖ ≤ 2^w.length * M := by
  induction w generalizing y with
  | nil => simpa [delta_nil] using hb y (by simp)
  | cons h w ih =>
    obtain ⟨hh, hs'⟩ := small_cons.mp hs
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hb
    have aux (z : E) (hz : dist z y ≤ t) : ‖delta w f z‖ ≤ 2^w.length * M :=
      ih hs' (fun u hu => hb _ (by vprice only [hu, hz]))
    rw [delta_cons, List.length_cons, pow_succ]
    calc
      _ ≤ _ := (norm_sub_le ..).trans (add_le_add
        (aux _ (by vprice only [hh])) (aux _ (by vprice only [hh])))
      _ = _ := by ring

/-! ### Polarizing differences

Lift each of the k steps h to a pair (h, −h/j), j running 1 to k.
Mixed differencing in these lifted directions kills f(y + j b) for every j.
So on the k-th pure difference with step b it sees only f(y), up to sign.
-/

private def lift : List E → List (E × E)
  | [] => []
  | h :: w => (h, -((w.length + 1 : ℝ)⁻¹ • h)) :: lift w

private theorem lift_small (hs : Small w t) :
    (lift w).length = w.length ∧ Small (lift w) t := by
  induction w with
  | nil => exact ⟨rfl, by simp [lift, Small]⟩
  | cons h w ih =>
    obtain ⟨hh, hs⟩ := small_cons.mp hs
    rw [lift, small_cons]
    refine ⟨by simp [(ih hs).1], ?_, (ih hs).2⟩
    rw [Prod.norm_def, max_le_iff]
    exact ⟨hh, by vprice only [hh]⟩

private theorem lift_mem (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ w.length) :
    ∃ h ∈ lift w, h.1 + (i : ℝ) • h.2 = 0 := by
  induction w with
  | nil => rw [List.length_nil] at hle; omega
  | cons h w ih =>
    rw [List.length_cons] at hle
    rw [lift]
    rcases lt_or_eq_of_le hle with hlt | rfl
    · obtain ⟨v, hv, e⟩ := ih (by omega)
      exact ⟨v, by simp [hv], e⟩
    · refine ⟨_, List.mem_cons_self, ?_⟩
      simp [smul_smul, show (w.length + 1 : ℝ) ≠ 0 by positivity]

private def row (f : E → F) (k i : ℕ) (p : E × E) : F :=
  delta (List.replicate k p.2) f (p.1 + (i : ℝ) • p.2)

private theorem polar (w : List E) (p : E × E) (k i : ℕ) (h : i + k ≤ w.length) :
    ‖delta (lift w) (row f k i) p‖ =
      if i = 0 then ‖delta w f p.1‖ else 0 := by
  induction k generalizing i with
  | zero =>
    split
    · subst i
      congr 1
      clear h
      induction w generalizing p with
      | nil => simp [lift, delta_nil, row]
      | cons _ _ ih => simp [lift, delta_cons, ih]
    · obtain ⟨v, hv, e⟩ := lift_mem i (by omega) (by omega : i ≤ w.length)
      rw [kill hv, norm_zero]
      intro z
      simp only [row, List.replicate_zero, delta_nil, Prod.fst_add, Prod.snd_add]
      congr 1
      vprice only [e]
  | succ k ih =>
    have e : row f (k+1) i = fun q => row f k (i+1) q - row f k i q := by
      funext q
      simp [row, List.replicate_succ, delta_cons, add_smul, add_assoc]
    have hz : delta (lift w) (row f k (i+1)) p = 0 := by
      simpa using ih (i+1) (by omega)
    rw [e, delta_sub, hz, zero_sub, norm_neg, ih i (by omega)]

theorem Pure.mixed (hp : Pure n f x M r) (hM : 0 ≤ M) :
    Mixed n f x (M * (2 * (n+1 : ℝ))^n) r := by
  refine ⟨by positivity, fun w hw y t ht hy hs => ?_⟩
  obtain ⟨el, hl⟩ := lift_small hs
  calc
    _ = ‖delta (lift w) (row f w.length 0) (y, 0)‖ := by rw [polar _ _ _ _ (by omega), ite_eq_left rfl]
    _ ≤ 2^(lift w).length * (M * ((w.length + 1 : ℝ)*t)^w.length) := by
      refine delta_bound hl (fun z hz => ?_)
      rw [el, Prod.dist_eq, max_le_iff] at hz
      simp only [dist_zero_right] at hz
      simp only [row, Nat.cast_zero, zero_smul, add_zero]
      exact hp _ hw _ (by vprice only [hz.1, hy, ht])
        _ (by positivity) (by price only [hy, dist_nonneg (x := y) (y := x)])
        _ (by price only [hz.2, ht])
    _ = M * (2 * (w.length + 1 : ℝ))^w.length * t^w.length := by rw [el, mul_pow, mul_pow]; ring
    _ ≤ _ := by
      have : (2 * (w.length + 1 : ℝ))^w.length ≤ (2 * (n+1 : ℝ))^n :=
        (pow_le_pow_left₀ (by positivity) (by price only [hw]) _).trans
          (pow_le_pow_right₀ (by price only []) hw)
      gcongr

/-! ### First derivative -/

namespace Mixed

omit [NormedSpace ℝ E] in
theorem first (hp : Mixed n f x M r) (hn : 1 ≤ n)
    (h : E) (hy : dist y x + 2*‖h‖ < r) :
    ‖f (y + h) - f y‖ ≤ M * ‖h‖ := by
  by_cases hh : h = 0
  · simp [hh]
  simpa [delta_cons, delta_nil] using hp.bound [h] hn y _ (norm_pos_iff.mpr hh)
    (by simpa [one_add_one_eq_two] using hy) (by simp [Small])

variable [NormedSpace ℝ F]

-- First difference quotient in direction h at dyadic scale.

private def q (f : E → F) (y h : E) (j : ℕ) : F :=
  let s := (2⁻¹ : ℝ)^j
  s⁻¹ • (f (y + s • h) - f y)

private theorem defect (hp : Mixed n f x M r) (hn : 2 ≤ n)
    (j : ℕ) (h k : E) (ht : 0 < t) (hh : ‖h‖ ≤ t) (hk : ‖k‖ ≤ t)
    (hy : dist y x + 3 * (2⁻¹^j * t) < r) :
    ‖q f y (h+k) j - (q f y h j + q f y k j)‖ ≤ (M * t^2) * 2⁻¹^j := by
  dsimp only [q]
  set s := (2⁻¹ : ℝ)^j
  have hs : 0 < s := by positivity
  rw [← smul_add, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have b := hp.bound [s • h, s • k] hn y (s*t) (by positivity) (by norm_num; exact hy)
    (small_cons.mpr ⟨by vprice only [hh, hs],
      small_cons.mpr ⟨by vprice only [hk, hs], by simp [Small]⟩⟩)
  apply (inv_mul_le_iff₀ hs).mpr
  refine le_trans (le_of_eq ?_) (b.trans (le_of_eq ?_))
  · simp only [smul_add, delta_cons, delta_nil, add_assoc]
    congr 1; abel
  · change M * (s*t)^2 = _
    ring

private theorem step (hp : Mixed n f x M r) (hn : 2 ≤ n)
    (j : ℕ) (h : E) (ht : 0 < t) (hh : ‖h‖ ≤ t)
    (hy : dist y x + 3 * (2⁻¹^j * t) < r) :
    dist (q f y h j) (q f y h (j+1)) ≤ (M * t^2) * 2⁻¹^j := by
  let u := (2⁻¹ : ℝ) • h
  have hu : ‖u‖ ≤ t := by unfold u; vprice only [hh]
  have e : q f y h (j+1) = q f y u j + q f y u j := by
    simp only [q, u, pow_succ, smul_smul, mul_inv, inv_inv]
    rw [mul_two, add_smul]
  have b := hp.defect hn j u u ht hu hu hy
  rw [show u + u = h by unfold u; vprice only []] at b
  rwa [dist_eq_norm, e]

private theorem linearLimit [CompleteSpace F] (hp : Mixed n f x M r) (hn : 2 ≤ n)
    (hy : dist y x < r) :
    ∃ L : E →L[ℝ] F, ∀ h, Tendsto (q f y h) atTop (𝓝 (L h)) := by
  have hs : Summable (fun j : ℕ => (2⁻¹ : ℝ)^j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hlim := hs.tendsto_atTop_zero
  have he (t : ℝ) : ∀ᶠ j : ℕ in atTop, dist y x + 3 * (2⁻¹^j * t) < r :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (hlim.mul_const t))).eventually
      (gt_mem_nhds (by simpa using hy))
  have hex (h : E) : ∃ v, Tendsto (q f y h) atTop (𝓝 v) := by
    let t := ‖h‖ + 1
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
      ((hs.mul_left (M * t^2)).of_norm_bounded_eventually_nat ?_))
    filter_upwards [he t] with j hj
    rw [Real.norm_of_nonneg dist_nonneg]
    exact hp.step hn _ h (by unfold t; positivity) (by unfold t; simp) hj
  choose g hg using hex
  have hadd (h k : E) : g (h+k) = g h + g k := by
    let t := ‖h‖ + ‖k‖ + 1
    have hz : ‖g (h+k) - (g h + g k)‖ ≤ (M * t^2) * 0 :=
      le_of_tendsto_of_tendsto ((hg _).sub ((hg h).add (hg k))).norm
        (hlim.const_mul _) ((he t).mono fun j hj =>
          hp.defect hn j h k (by unfold t; positivity)
            (by unfold t; vprice only []) (by unfold t; vprice only []) hj)
    simpa [sub_eq_zero] using hz
  have hb (h : E) : ‖g h‖ ≤ M * ‖h‖ := by
    refine le_of_tendsto (hg h).norm ?_
    filter_upwards [he ‖h‖] with j hj
    dsimp only [q]
    set s := (2⁻¹ : ℝ)^j
    have hs : 0 < s := by positivity
    have hf := hp.first (by omega) (y := y) (s • h) (by vprice only [hj, hs])
    rw [norm_smul_of_nonneg hs.le] at hf
    vprice only [hf, hs]
  let A : E →+ F := ⟨⟨g, by simpa using hb 0⟩, hadd⟩
  exact ⟨A.toRealLinearMap (AddMonoidHomClass.lipschitz_of_bound A M hb).continuous, hg⟩

theorem differentiable [CompleteSpace F] (hp : Mixed n f x M r) (hn : 2 ≤ n)
    (hy : dist y x < r) : DifferentiableAt ℝ f y := by
  obtain ⟨g, hg⟩ := hp.linearLimit hn hy
  refine ⟨g, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have h0 : Tendsto (fun h : E => ‖h‖) (𝓝 0) (𝓝 0) := by simpa using continuous_norm.tendsto (0 : E)
  have h1 : ∀ᶠ h : E in 𝓝 0, dist y x + 3 * ‖h‖ < r :=
    ((h0.const_mul _).const_add _).eventually (gt_mem_nhds (by simpa using hy))
  have h2 : ∀ᶠ h : E in 𝓝 0, (2*M)*‖h‖ < c :=
    (h0.const_mul _).eventually (gt_mem_nhds (by simpa using hc))
  filter_upwards [h1, h2] with h h1 h2
  by_cases hz : h = 0
  · simp [hz]
  change ‖f (y+h) - f y - g h‖ ≤ _
  rw [← dist_eq_norm, show f (y+h) - f y = q f y h 0 by simp [q]]
  refine (dist_le_of_le_geometric_of_tendsto₀ 2⁻¹ (M * ‖h‖^2) (by norm_num)
    (fun j => hp.step hn j h (by positivity) le_rfl ?_) (hg h)).trans ?_
  · have : (2⁻¹ : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    vprice only [h1, this]
  · vprice only [h2]

end Mixed

/-! ### Passing the bounds to the derivative

Subdivide every step into N smaller steps. If mixed differences
are small on the fine scale, this bounds them on the coarse scale.
-/

private theorem subdivide (N : ℕ) (hN : 0 < N) (hs : Small w t)
    (hb : ∀ z, dist z y ≤ w.length*t →
      ‖delta (w.map ((N : ℝ)⁻¹ • ·)) f z‖ ≤ M) :
    ‖delta w f y‖ ≤ (N : ℝ)^w.length * M := by
  induction w generalizing y f with
  | nil => simpa [delta_nil] using hb y (by simp)
  | cons h w ih =>
    obtain ⟨hh, hs⟩ := small_cons.mp hs
    let k := (N : ℝ)⁻¹ • h
    let p (i : ℕ) := y + (i : ℝ) • k
    simp only [List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one] at hb
    have he (i : ℕ) (hi : i < N) :
        dist (delta w f (p i)) (delta w f (p (i+1))) ≤ (N : ℝ)^w.length * M := by
      have e : p (i+1) = p i + k := by simp [p, add_smul, add_assoc]
      have hpi : dist (p i) y ≤ t := by unfold p k; rw [smul_smul]; vprice only [hi, hh]
      rw [e, dist_comm, dist_eq_norm, ← delta_cons, delta_comm k w]
      apply ih hs
      intro z hz
      rw [← delta_comm]
      exact hb z (by vprice only [hpi, hz])
    have e : p N = y + h := by simp [p, k, smul_smul, show (N : ℝ) ≠ 0 by positivity]
    calc
      _ = dist (delta w f (p 0)) (delta w f (p N)) := by
        rw [e, show p 0 = y by simp [p], dist_comm, dist_eq_norm, delta_cons]
      _ ≤ ∑ _i ∈ Finset.range N, (N : ℝ)^w.length * M :=
        dist_le_range_sum_of_dist_le (f := fun i => delta w f (p i)) N (he _)
      _ = _ := by simp [pow_succ', mul_assoc]

variable [NormedSpace ℝ F]

private theorem delta_hasFDeriv (hs : Small w t)
    (hf : ∀ z, dist z y ≤ w.length*t → DifferentiableAt ℝ f z) :
    HasFDerivAt (delta w f) (delta w (fderiv ℝ f) y) y := by
  induction w generalizing y with
  | nil => exact (hf y (by simp)).hasFDerivAt
  | cons h w ih =>
    obtain ⟨hh, hs⟩ := small_cons.mp hs
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hf
    have h1 := ih (y := y+h) hs (fun z hz => hf z (by vprice only [hh, hz]))
    have h2 := ih (y := y) hs (fun z hz => hf z (by vprice only [hh, hz]))
    exact (h1.comp y ((hasFDerivAt_id y).add_const h)).sub h2

theorem Mixed.deriv [CompleteSpace F] (hp : Mixed (n+1) f x M r) (hn : 1 ≤ n) :
    Mixed n (fderiv ℝ f) x M r := by
  refine ⟨hp.nonneg, fun w hw y t ht hy hs => ?_⟩
  have hd := delta_hasFDeriv (y := y) hs fun z hz =>
    hp.differentiable (by omega) (by vprice only [hz, hy, ht])
  have hm := hp.nonneg
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have hlim : Tendsto (fun N : ℕ => t / N) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat t, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact Set.mem_Ioi.mpr (by positivity)
  refine le_of_tendsto (((hd.hasLineDerivAt v).tendsto_slope_zero_right.comp hlim).norm) ?_
  filter_upwards [eventually_ge_atTop (w.length+2)] with N hN
  have hN0 : 0 < N := by omega
  have ht' : 0 < t / (N : ℝ) := by positivity
  rw [Function.comp_apply, norm_smul_of_nonneg (inv_nonneg.mpr ht'.le),
    inv_mul_le_iff₀ ht', ← delta_cons, delta_comm]
  calc
    _ ≤ (N : ℝ)^w.length * (M * (t / N)^(w.length+1)) := by
      refine subdivide N hN0 hs (fun z hz => ?_)
      rw [← delta_comm]
      let l := (t / (N : ℝ)) • v :: w.map ((N : ℝ)⁻¹ • ·)
      have el : l.length = w.length+1 := by simp [l]
      rw [← el]
      refine hp.bound l (by omega) _ _ ht' ?_ (small_cons.mpr ⟨by vprice only [hv, ht'], ?_⟩)
      · rw [el, Nat.cast_add, Nat.cast_one]
        have : (w.length + 1 + 1 : ℝ) * (t / N) ≤ t := by price only [ht, hN]
        vprice only [this, hz, hy]
      · intro h hh
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hh
        vprice only [hs k hk, hN0]
    _ = _ := by rw [pow_succ, div_pow]; field_simp

private def Result (n : ℕ) (f : E → F) (x : E) (M : ℝ) : Prop :=
  ContDiffAt ℝ n f x ∧ ‖iteratedFDeriv ℝ n f x‖ ≤ M

private theorem zero (hp : Mixed 1 f x M r) (hr : 0 < r) : Result 0 f x M := by
  constructor
  · rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨_, Metric.ball_mem_nhds x hr, fun y hy => ContinuousAt.continuousWithinAt ?_⟩
    have h : Tendsto (fun z => ‖z-y‖) (𝓝 y) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ (mul_zero M ▸ h.const_mul M))
    have he := ((h.const_mul 2).const_add (dist y x)).eventually
      (gt_mem_nhds (by simpa using Metric.mem_ball.mp hy))
    filter_upwards [he] with z hz
    simpa only [add_sub_cancel] using hp.first le_rfl (z-y) hz
  · rw [norm_iteratedFDeriv_zero]
    simpa [delta_nil] using hp.bound [] (by simp) x (r/2) (by positivity)
      (by simpa using half_lt_self hr) (by simp [Small])

private theorem succ [CompleteSpace F] (hp : Mixed (n+2) f x M r) (hr : 0 < r)
    (ih : Mixed (n+1) (fderiv ℝ f) x M r → Result n (fderiv ℝ f) x M) :
    Result (n+1) f x M := by
  obtain ⟨hc, hb⟩ := ih (hp.deriv (by omega))
  constructor
  · rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨_, ⟨_, Metric.ball_mem_nhds x hr,
      fun y hy => (hp.differentiable (by omega) hy).hasFDerivAt⟩, hc⟩
  · rwa [← norm_iteratedFDeriv_fderiv]

private theorem inductionAux {H : Type (max u v)}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {g : E → H}
    (hr : 0 < r) (hp : Mixed (n+1) g x M r) : Result n g x M := by
  induction n generalizing H with
  | zero => exact zero hp hr
  | succ n ih => exact succ hp hr ih

/-- Regularity from mixed differences, losing one order. -/
theorem Mixed.regular [CompleteSpace F] (hp : Mixed (n+1) f x M r) (hr : 0 < r) :
    ContDiffAt ℝ n f x ∧ ‖iteratedFDeriv ℝ n f x‖ ≤ M := by
  cases n with
  | zero => exact zero hp hr
  | succ n => exact succ hp hr (inductionAux.{u, v} hr)

/-- Pure difference quotient iterated. -/
def quotient (m : ℕ) (f : E → F) (y : E) (t : ℝ) (v : E) : F :=
  (fun g : E → F => fun z => t⁻¹ • (g (z + t • v) - g z))^[m] f y

theorem delta_quotient (ht : t ≠ 0) (m : ℕ) (v : E) :
    delta (List.replicate m (t • v)) f y = t^m • quotient m f y t v := by
  induction m generalizing y with
  | zero => simp [quotient, delta_nil]
  | succ m ih =>
    rw [List.replicate_succ, delta_cons, ih, ih, ← smul_sub]
    unfold quotient
    rw [Function.iterate_succ_apply', smul_smul, pow_succ, mul_inv_cancel_right₀ ht]

end FiniteDifference

/-! ### Moderate calculus criterion -/

open FiniteDifference

namespace Scale

variable {K : Scale} {E F : ℋ (Type*)}
  [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
  [∀ [Cur], NormedAddCommGroup F] [∀ [Cur], NormedSpace ℝ F]
  [∀ [Cur], CompleteSpace F]

-- A bound for every negligible radius r (with constant r⁻¹)
-- gives one at some polynomial radius, hence control of the derivative.

private theorem pure_modt {n : ℕ} {f : ℋ (E → F)} {y : ℋ E}
    (hu : ∀ r : ℋ ℝ, K.Negl r → Ev (0 < r) → Ev (Pure (n+1) f y r⁻¹ r)) :
    Ev (ContDiffAt ℝ n f y) ∧ K.Modt (iteratedFDeriv ℝ n f y) := by
  obtain ⟨b, hb⟩ := monad_overspill (K := K) (x := 0)
    (p := fun r : ℝ => 0 < r → Pure (n+1) f y r⁻¹ r)
    (fun r hr => Ev.imp_iff.mpr (hu r (by simpa using hr)))
  let C : ℝ := (2 * ((↑(n+1 : ℕ) : ℝ)+1))^(n+1)
  have he : Ev (ContDiffAt ℝ n f y ∧ ‖iteratedFDeriv ℝ n f y‖ ≤ K.val ^ (-b) * C) := by
    evt [hb]
    have hr := Real.rpow_pos_of_pos K.pos b
    rw [Real.rpow_neg K.pos.le]
    exact ((hb _ (by simp [abs_of_pos hr]) hr).mixed (by positivity)).regular hr
  exact ⟨he.mono And.left, ((K.pow_mag _).1.modt.mul (Modt.of_cv tendsto_const_nhds)).mono_norm
    (he.mono And.right)⟩

/-- Moderate smoothness to order k from pure difference quotients
through order k+1. Test on the monad, at negligible steps. -/
theorem polyAt_of_fd {k : ℕ∞} {f : ℋ (E → F)} {x : ℋ E}
    (h : ∀ m : ℕ, (m : ℕ∞) ≤ k + 1 →
      ∀ y : ℋ E, K.Negl (y - x) →
      ∀ t : ℋ ℝ, K.Negl t → Ev (0 < t) →
      ∀ v : ℋ E, Ev (‖v‖ ≤ 1) →
      K.Modt ((fun g : E → F => fun z => t⁻¹ • (g (z + t • v) - g z))^[m] f y)) :
    K.PolyAt k f x := by
  intro y hy n hn
  refine pure_modt fun r hr hr' => ?_
  refine (Ev.forall_mem_finite (Set.finite_Iic (n+1))).mpr fun m hm => ?_
  simp only [Ev.forall_dep, Ev.imp_iff]
  intro z hz t ht ht' d hd
  let v : ℋ E := t⁻¹ • d
  have ha : (m : ℕ∞) ≤ k+1 :=
    (show (m : ℕ∞) ≤ n+1 by exact_mod_cast Set.mem_Iic.mp hm).trans (by gcongr)
  have hz' : K.Negl (z-y) := hr.mono_norm (hz.mono fun h => by rw [← dist_eq_norm]; exact h.le)
  have ht'' : K.Negl t := hr.mono_norm (by evt [ht, ht']; simpa [abs_of_pos ht] using ht'.le)
  have hv : Ev (‖v‖ ≤ 1) := by evt [ht, hd]; unfold v; vprice only [ht, hd]
  have hb : K.Modt (quotient m f z t v) := h m ha _ (hz'.trans hy) _ ht'' ht _ hv
  have hb' : Ev (‖quotient m f z t v‖ * r ≤ 1) :=
    (hb.norm.mul_negl hr).cv.eventually (ge_mem_nhds zero_lt_one)
  evt [ht, hr', hb']
  rw [show d = t • v from (smul_inv_smul₀ ht.ne' d).symm,
    delta_quotient ht.ne', norm_smul_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (by rwa [← one_div, le_div_iff₀ hr']) (by positivity)

end Scale

/-! ### Converse estimate -/

section

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace FiniteDifference

private def Path (k : ℕ) (y d : E) (P : E → Prop) : Prop :=
  ∀ a ∈ Set.Icc (0 : ℝ) k, P (y + a • d)

variable {f : E → F} {k : ℕ} {y d : E}

private theorem Path.start {P : E → Prop} (h : Path k y d P) : P y := by
  simpa using h 0 ⟨le_rfl, by positivity⟩

private theorem Path.move {P : E → Prop} (h : Path (k+1) y d P)
    {z : E} (hz : z ∈ segment ℝ y (y+d)) : Path k z d P := by
  rw [segment_eq_image', add_sub_cancel_left] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  intro b hb
  rw [add_assoc, ← add_smul]
  exact h _ ⟨add_nonneg ha.1 hb.1, by price only [ha.2, hb.2]⟩

omit [NormedSpace ℝ F] in
private theorem path_continuous (h : Path k y d (ContinuousAt f)) :
    ContinuousAt (delta (List.replicate k d) f) y := by
  induction k generalizing y with
  | zero => exact h.start
  | succ k ih =>
    rw [List.replicate_succ]
    exact ((ih (h.move (right_mem_segment ..))).comp
      (f := fun z => z + d) (x := y) (continuousAt_id.add continuousAt_const)).sub
        (ih (h.move (left_mem_segment ..)))

private theorem path_diff (h : Path k y d (DifferentiableAt ℝ f)) :
    HasFDerivAt (delta (List.replicate k d) f)
      (delta (List.replicate k d) (fderiv ℝ f) y) y := by
  induction k generalizing y with
  | zero => exact h.start.hasFDerivAt
  | succ k ih =>
    rw [List.replicate_succ]
    have d₁ := ih (h.move (right_mem_segment ..))
    have d₂ := ih (h.move (left_mem_segment ..))
    exact (d₁.comp y ((hasFDerivAt_id y).add_const d)).sub d₂

private def Line (k : ℕ) (f : E → F) (d : E) (M : ℝ) : Prop :=
  ∀ y, (Path k y d fun z => ContDiffAt ℝ k f z ∧ ‖iteratedFDeriv ℝ k f z‖ ≤ M) →
    ‖delta (List.replicate k d) f y‖ ≤ M * ‖d‖^k

variable {M : ℝ}

private theorem line_zero : Line 0 f d M :=
  fun _ h => by simpa [delta_nil] using h.start.2

private theorem line_succ (ih : Line k (fderiv ℝ f) d M) : Line (k+1) f d M := by
  intro y h
  have hd (z : E) (hz : z ∈ segment ℝ y (y+d)) : Path k z d (DifferentiableAt ℝ f) :=
    fun a ha => (h.move hz a ha).1.differentiableAt (by simp)
  rw [List.replicate_succ, delta_cons]
  calc
    _ ≤ M * ‖d‖^k * ‖y+d-y‖ := by
      refine (convex_segment ..).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (path_diff (hd z hz)).hasFDerivWithinAt)
        ?_ (left_mem_segment ..) (right_mem_segment ..)
      intro z hz
      apply ih
      intro a ha
      obtain ⟨hc, hb⟩ := h.move hz a ha
      exact ⟨hc.fderiv_right (by simp), by rwa [norm_iteratedFDeriv_fderiv]⟩
    _ = _ := by rw [add_sub_cancel_left, pow_succ, mul_assoc]

private theorem line_aux {H : Type (max u v)} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : E → H} : Line k g d M := by
  induction k generalizing H with
  | zero => exact line_zero
  | succ k ih => exact line_succ ih

private theorem line : Line k f d M := by
  cases k with
  | zero => exact line_zero
  | succ k => exact line_succ (line_aux.{u, v})

/-- Derivative bound on segment controls difference quotient. -/
theorem quotient_bound {t : ℝ} {v : E} (hM : 0 ≤ M)
    (h : ∀ a ∈ Set.Icc (0 : ℝ) k, ContDiffAt ℝ k f (y + a • t • v) ∧
      ‖iteratedFDeriv ℝ k f (y + a • t • v)‖ ≤ M) :
    ‖quotient k f y t v‖ ≤ M * ‖v‖^k := by
  by_cases ht : t = 0
  · subst t
    cases k with
    | zero => simpa [quotient] using (h 0 ⟨le_rfl, by simp⟩).2
    | succ k =>
      unfold quotient
      rw [Function.iterate_succ_apply', inv_zero, zero_smul, norm_zero]
      positivity
  have hb := line y h
  rw [delta_quotient ht, norm_smul, norm_pow, norm_smul, mul_pow, mul_left_comm M] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

end FiniteDifference

end

namespace Scale
open scoped Sat.Tactic

theorem PolyAt.fd {K : Scale} {E F : ℋ (Type*)}
    [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
    [∀ [Cur], NormedAddCommGroup F] [∀ [Cur], NormedSpace ℝ F]
    {k : ℕ∞} {f : ℋ (E → F)} {x y v : ℋ E} {t : ℋ ℝ}
    (hf : K.PolyAt k f x) {m : ℕ} (hm : m ≤ k) (hy : K.Negl (y-x))
    (ht : K.Negl t) (hv : K.Modt v) :
    K.Modt ((fun g : E → F => fun z => t⁻¹ • (g (z + t • v) - g z))^[m] f y) := by
  obtain ⟨b, hb⟩ := Modt.uniform (P := fun z : ℋ E => K.Negl (z-x))
    (f := iteratedFDeriv ℝ m f) (by sati) (fun z hz => (hf z hz m hm).2)
  have hc : Ev (∀ a ∈ Set.Icc (0 : ℝ) m,
      ContDiffAt ℝ m f (y + a • t • v) ∧
      ‖iteratedFDeriv ℝ m f (y + a • t • v)‖ ≤ K.val ^ b) := by
    refine Ev.forall_imp.mpr fun a ha => ?_
    have hz : K.Negl (y + a • t • v - x) := by
      apply Negl.trans _ hy
      have hm' : K.Modt (m : ℋ ℝ) := .of_cv tendsto_const_nhds
      exact (ht.norm.mul_modt (hm'.mul hv.norm)).mono_norm
        (ha.mono fun h => by rw [add_sub_cancel_left, norm_smul, norm_smul]; vprice only [h.1, h.2])
    exact (hf _ hz m hm).1.and (hb _ hz)
  exact ((K.pow_mag b).1.modt.mul (hv.norm.pow m)).mono_norm
    (hc.mono fun h => quotient_bound (Real.rpow_nonneg K.pos.le _) h)

end Scale

/-! ### Removable singularities -/

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace FiniteDifference

variable [Axes E ι] [Fintype ι]

def factor (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] : ℝ :=
  max 1 (∑ i : ι, ‖(Axes.coord i : E →L[ℝ] ℝ)‖)

theorem axis_bound {A : ℝ} (hA : 0 ≤ A) {L : E →L[ℝ] F}
    (hb : ∀ i : ι, ‖L (axis E i)‖ ≤ A) :
    ‖L‖ ≤ factor E * A := by
  unfold factor
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hA)
  rw [← Axes.expansion v, map_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun i _ => ?_)
  rw [map_smul, norm_smul]
  exact mul_le_mul (by vprice only [hv]) (hb i) (norm_nonneg _) (norm_nonneg _)

theorem iter_bound {k : ℕ} {f : E → F} {y : E} {M : ℝ}
    (hc : CAt k f y) (hM : 0 ≤ M)
    (hb : ∀ w : List ι, w.length = k → ‖pds w f y‖ ≤ M) :
    ‖iteratedFDeriv ℝ k f y‖ ≤ (factor E)^k * M := by
  induction k generalizing F M with
  | zero => simpa [pds_nil] using hb [] rfl
  | succ k ih =>
    have hd : CAt k (fderiv ℝ f) y := hc.fderiv_right (by simp)
    rw [← norm_iteratedFDeriv_fderiv, pow_succ, mul_assoc]
    refine ih hd (by unfold factor; positivity) (fun w hw => axis_bound hM (fun i => ?_))
    let A := ContinuousLinearMap.apply ℝ F (axis E i)
    change ‖A (pds _ _ _)‖ ≤ _
    rw [← pds_clm A w (by rwa [hw])]
    have h := hb (w ++ [i]) (by simp [hw])
    rw [pds_append] at h
    exact h

end FiniteDifference

/-- Removable singularity along a set avoided by generic lines. -/
theorem cat_removable [Axes E ι] [Fintype ι] [CompleteSpace F]
    {n : ℕ} {f : E → F} {x : E} {S : Set E}
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (hd : ∀ᶠ y in 𝓝 x, y ∈ S → CAt (n + 1) f y)
    (hb : ∀ w : List ι, w.length ≤ n + 1 → ∃ C : ℝ,
      ∀ᶠ y in 𝓝 x, y ∈ S → ‖pds w f y‖ ≤ C)
    (hs : ∀ v : E, Dense {y | ∀ t : ℝ, y + t • v ∈ S}) :
    CAt n f x := by
  have : Finite {w : List ι // w.length ≤ n + 1} := List.finite_length_le ι (n+1)
  choose C hC using fun w : {w : List ι // w.length ≤ n + 1} => hb w.1 w.2
  obtain ⟨b, hb'⟩ := (Set.finite_range C).bddAbove
  obtain ⟨r, hr, hu⟩ := Metric.eventually_nhds_iff.mp (hc.and (hd.and (eventually_all.mpr hC)))
  have ef : 1 ≤ factor E := le_max_left ..
  let M := (factor E)^(n+1) * |b|
  have hM : 0 ≤ M := by unfold M factor; positivity
  let R := r / ((n : ℝ) + 2)
  have hR : 0 < R := by unfold R; positivity
  suffices hp : Pure (n+1) f x M R by
    exact (hp.mixed hM).regular hR |>.1
  intro k hk y hy t ht ht' d hd'
  have he (z : E) (hz : dist z x < R) : Path k z d fun p => dist p x < r := by
    intro a ha
    have e : R + (n+1 : ℝ)*R = r := by unfold R; field_simp; ring
    vprice only [hz, ha.1, ha.2, hd', ht', hk, e]
  have hct := path_continuous (f := f) (fun a ha => (hu (he y hy a ha)).1)
  apply le_of_tendsto_of_frequently hct.norm
  refine ((mem_closure_iff_frequently.mp (hs d y)).and_eventually
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hy))).mono ?_
  rintro z ⟨hs', hz⟩
  change ‖delta (List.replicate k d) f z‖ ≤ _
  refine le_trans (line (M := M) z ?_) (by gcongr)
  intro a ha
  obtain ⟨_, hc', hb''⟩ := hu (he z hz a ha)
  have hc'' : CAt k f (z+a • d) := (hc' (hs' a)).lower (by exact_mod_cast hk)
  refine ⟨hc'', (iter_bound hc'' (abs_nonneg b) ?_).trans ?_⟩
  · intro w hw
    exact (hb'' ⟨w, hw ▸ hk⟩ (hs' a)).trans ((hb' (Set.mem_range_self _)).trans (le_abs_self b))
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ef hk) (abs_nonneg _)

open Module Submodule in
theorem dense_avoid_level (L : E →ₗ[ℝ] F) (hL : Function.Surjective L)
    (hd : 1 < finrank ℝ F) (a : F) (v : E) :
    Dense {y | ∀ t : ℝ, L (y + t • v) ≠ a} := by
  let S := ℝ ∙ L v
  have hs : S < ⊤ := span_lt_top_of_card_lt_finrank (by simpa)
  have h : Dense (S.comap L : Set E)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
    intro he
    have e := (S.comap L).eq_top_of_nonempty_interior' he
    apply hs.ne
    exact comap_injective_of_surjective hL e
  obtain ⟨b, rfl⟩ := hL a
  refine (h.preimage (isOpenMap_sub_right b)).mono ?_
  intro y hy t ht
  apply hy
  change L (y - b) ∈ S
  rw [map_sub, ← ht, map_add, map_smul, sub_add_cancel_left]
  exact S.neg_mem (S.smul_mem _ (mem_span_singleton_self _))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
