module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session
public import OAI.MathematicalPhysics.NewtonianGravity.Two.FSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Placement
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Foundation.Passages
import OAI.MathematicalPhysics.NewtonianGravity.KickNC
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.AAll
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Root placement (§Column) and epoch passages (§Predict)

* `Passages` (the file) proves `PassageSpec`. In particular the clock and yaw lifts
  for a passage, in the epoch gauge, are exactly the physical time and rotation.
* The present file proves `SourceSpec`. We use a single test and chart for all the
  phases, and implement one atom per edge by the passages of a common
  return iterate, continued to nearby parameters. See `Session` for
  the package obtained.
* Here `stability` derives uniform analytic estimates for
  the session, including the action scale and its renormalized limit,
  from the renewal estimates.

Some differences in organization compared to the paper:

* Working specifically with the apocenter epoch cuts and homogeneous
  primitive simplifies the calculation. The sections are ordinary
  at all atom ends here (the interior of a passage can include
  regularized collisions).
* Algorithmic claims are germs or compact-patch properties, `NCAt`
  etc.; the arbitrary extensions as permutations at the level of
  definitions aren't meant to be effective off those neighborhoods.
  A compact patch can use a finite collection of smaller neighborhoods.
* We take the root phase charts straight from the D output (single
  gate accuracy test for translated phases; dyadic chart already
  included). No need to approximate the placing maps again. Here these charts are
  even constant across the parameter patch. Ports align with access
  boxes by design. The root is installed at a rational spin chosen as
  part of realizing the test within the supplied family of physical
  tokens (`Wet`); no computable selection of those data is claimed.
-/

/-! ## Root placement interface -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Renewal Metric
open scoped Topology

/-- Set up the renewal machine as a valid session with access.
The access test radius is `r`. At the central parameter we get
access from each port for disks close to the axis. `Session.Small`
gives arbitrarily small reproduction errors also throughout some patch. -/
@[expose] public def SourceSpec : Prop :=
  ∀ {T : Setup}, T.Good → T.h = -1 / 2 → T.m.total = 1 → T.Supply →
    ∀ V ∈ 𝓝 (1 : ℝ), (∀ u ∈ V, (T.param u).Valid) →
    ∀ {d} (size : D.Size d) {m : Machine d} {s : Scheme m} {q radix k N η C},
      0 < radix → 3 ≤ k → 1 ≤ N → Request.Valid q →
      s.Ready q ((2 : ℝ) ^ (radix : ℕ)) (1 / 10) k N η C →
    ∀ {r}, 0 < r → r ≤ 1 → 2 * r ≤ q.radius → ∀ {δ}, 0 < δ →
    ∃ u ∈ V, (∃ j : ℚ, T.spin u = j) ∧
    ∃ S : Session m, S.q = q ∧ S.s = s ∧ S.radix = radix ∧ S.N = N ∧ S.p = T.param u ∧
      S.Valid ∧ S.Small δ ∧
    ∃ t : D.Token, t.Valid ∧ t.Wet T u S.cut ∧
      ∀ b (e : Rn d → PC d), D.Aimed r (r / 10) e →
        (∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 e x) →
        t.Access size b (S.root (m.port b) S.p ∘ e) (ball 0 r)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-!
## Stability estimates at all depths

In session notation, the action factor at depth `i` is `s.factor i`,
so the actual scale `s.S i` is this factor times `s.τ i ^ 2`.

Data needed to turn a session into a valid session:
* a ready reproduction scheme;
* a root meeting the placement requirements, with small errors
  and analytic germs.

Then after shrinking the parameter patch, all the depth-uniform
analytic bounds hold, including the limit of the action factor.
We specialize to a constant root action scale.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Foundation
open Renewal Set Metric Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Products in analytic estimates -/

/-- Summing analytic bounds. -/
lemma sum_bound [CompleteSpace F]
    {r : ℝ} {x : E} {f : ℕ → E → F} {g : E → F}
    {w : ℕ → ℝ} {C : ℝ}
    (hw : HasSum w C)
    (hf : ∀ i, ABound r (f i) x (w i))
    (lim : ∀ y ∈ ball x r, Tendsto (fun n => ∑ i ∈ Finset.range n, f i y) atTop (𝓝 (g y))) :
    ABound r g x C := by
  refine (ABound.tsum hw hf).congr ?_
  intro y hy
  have hs : Summable (fun i => f i y) :=
    hw.summable.of_norm_bounded (fun i => (hf i).bound y hy)
  exact tendsto_nhds_unique (lim y hy) hs.hasSum.tendsto_sum_nat

lemma exp_cost (M : ℝ) (hM : 0 ≤ M) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    ∏ i ∈ Finset.range n, (1 + M * q ^ i) ≤ Real.exp (M * (1 - q)⁻¹) := by
  calc
    _ ≤ ∏ i ∈ Finset.range n, Real.exp (M * q ^ i) :=
      Finset.prod_le_prod₀ (fun i _ => by positivity)
        (fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp]
      have hs := (hasSum_geometric_of_lt_one hq hq').mul_left M
      exact (hs.summable.sum_le_tsum _ (fun i _ => by positivity)).trans hs.tsum_eq.le

lemma inverse {S : Set E} {f : ℕ → E → ℝ} (h : AAll S f 1)
    {a : ℝ} (ha : 0 < a) (lo : ∀ i x, x ∈ S → a ≤ f i x) :
    AAll S (fun i x => (f i x)⁻¹) 1 := by
  obtain ⟨r, hr, M, hM, b⟩ := aAll_one.mp h
  let t := a / 2
  have ht : 0 < t := half_pos ha
  let s := min r (t * r / (2 * M))
  have hs : 0 < s := by unfold s; positivity
  have est : 2 * M * s / r ≤ t := by unfold s; est [ht, hr, hM]
  refine aAll_one.mpr ⟨s, hs, t⁻¹, by positivity, fun i x hx => ?_⟩
  have size : t ≤ ‖f i x‖ - t := by unfold t; est [lo i x hx]
  have lip := ((b i x hx).variation (min_le_left _ _)).mono est
  exact (lip.inv (sub_pos.mp (ht.trans_le size))).mono (inv_anti₀ ht size)

section products

variable (a : ℝ) (f : ℕ → E → ℝ)

def partialProduct (n : ℕ) (x : E) := a * ∏ i ∈ Finset.range n, f i x
def fullProduct (x : E) := a * ∏' i, f i x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma product_step (n : ℕ) (x : E) :
    partialProduct a f (n + 1) x = partialProduct a f n x * f n x := by
  rw [partialProduct, Finset.prod_range_succ, ← mul_assoc]
  rfl

variable {a f}

/-- Analytic product estimates including the limit and the tail.
The lower bound hypothesis is just on real values at the patch. -/
lemma products {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {S : Set E}
    (ha : 0 < a)
    (hf : AAll S (fun i x => f i x - 1) (fun i => q ^ i))
    (lo : ∀ i x, x ∈ S → 1 / 4 ≤ f i x) :
    let P := partialProduct a f
    let L := fullProduct a f
    AAll S P 1 ∧
    AAll S (fun i x => (P i x)⁻¹) 1 ∧
    AAll S (fun i x => P i x - L x) (fun i => q ^ i) ∧
    ∀ x ∈ S, 0 < L x ∧ AnalyticAt ℝ L x := by
  intro P L
  obtain ⟨r, hr, M, hM, b⟩ := (aAll_iff (fun _ => pow_nonneg hq _)).mp hf
  let C := a * Real.exp (M * (1 - q)⁻¹)
  have hC : 0 < C := mul_pos ha (Real.exp_pos _)
  have bound (i) (x) (hx : x ∈ S) : ABound r (P i) x C := by
    suffices ABound r (P i) x (a * ∏ j ∈ Finset.range i, (1 + M * q ^ j)) from
      this.mono (mul_le_mul_of_nonneg_left (exp_cost _ hM.le hq hq' i) ha.le)
    induction i with
    | zero =>
      unfold P partialProduct
      simp only [Finset.range_zero, Finset.prod_empty, mul_one]
      exact (ABound.const _).mono (Real.norm_of_nonneg ha.le).le
    | succ i ih =>
      have e : ABound r (f i) x (1 + M * q ^ i) := by
        simpa only [norm_one, add_sub_cancel] using
          (ABound.const 1).add (b i x hx)
      rw [show P (i + 1) = fun y => P i y * f i y from funext (product_step a f i),
        Finset.prod_range_succ, ← mul_assoc]
      exact ih.mul e
  have first := aAll_one.mpr ⟨r, hr, C, hC, bound⟩
  -- Uniform lower bound from positivity.
  let d := a / Real.exp (4 * M * (1 - q)⁻¹)
  have hd : 0 < d := div_pos ha (Real.exp_pos _)
  have lower (i) (x) (hx : x ∈ S) : d ≤ P i x := by
    have fpos j : 0 < f j x := lt_of_lt_of_le (by norm_num) (lo j x hx)
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_cost (4 * M) (by positivity) hq hq' i)
      (mul_nonneg ha.le (Finset.prod_nonneg (fun j _ => (fpos j).le))))
    unfold P partialProduct
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    refine le_mul_of_one_le_right ha.le (Finset.one_le_prod₀ (fun j _ => ?_))
    est [lo j x hx, (b j x hx).norm_le hr]
  -- On real balls, products converge to L.
  have geom := hasSum_geometric_of_lt_one hq hq'
  have lim (x) (hx : x ∈ S) (y) (hy : y ∈ ball x r) :
      Tendsto (fun i => P i y) atTop (𝓝 (L y)) := by
    have hs : Summable (fun i => f i y - 1) :=
      (geom.mul_left M).summable.of_norm_bounded (fun i => (b i x hx).bound _ hy)
    have hm : Multipliable (fun i => f i y) := by
      simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable hs
    exact tendsto_const_nhds.mul hm.tendsto_prod_tprod_nat
  -- Analytic tail via the increments.
  let B := C * M * (1 - q)⁻¹
  have hB : 0 < B := mul_pos (mul_pos hC hM) (inv_pos.mpr (sub_pos.mpr hq'))
  have tail (i) (x) (hx : x ∈ S) :
      ABound r (fun y => P i y - L y) x (B * q ^ i) := by
    let g (n : ℕ) (y) := P (i + n) y - P (i + n + 1) y
    have hs := geom.mul_left (C * M * q ^ i)
    rw [mul_right_comm _ (q ^ i)] at hs
    apply sum_bound (f := g) hs
    · intro n
      rw [mul_assoc (C * M), mul_assoc, ← pow_add]
      apply ((bound (i + n) x hx).mul (b (i + n) x hx)).neg.congr
      intro y _
      dsimp only [g, P]
      rw [product_step, mul_sub, mul_one, neg_sub]
    · intro y hy
      have eq (n : ℕ) : ∑ j ∈ Finset.range n, g j y = P i y - P (i + n) y :=
        Finset.sum_range_sub' (fun j => P (i + j) y) n
      rw [funext eq]
      have add : Tendsto (fun n => i + n) atTop atTop :=
        tendsto_atTop_mono (fun n => Nat.le_add_left _ _) tendsto_id
      exact tendsto_const_nhds.sub ((lim _ hx y hy).comp add)
  refine ⟨first, inverse first hd lower,
    (aAll_iff (fun _ => pow_nonneg hq _)).mpr ⟨r, hr, B, hB, tail⟩, fun x hx => ⟨?_, ?_⟩⟩
  · exact hd.trans_le (ge_of_tendsto (lim x hx x (mem_ball_self hr))
      (Eventually.of_forall fun i => lower i x hx))
  · exact (((bound 0 x hx).sub (tail 0 x hx)).congr
      (fun _ _ => (sub_sub_cancel ..).symm)).analyticAt hr

end products

lemma square {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {S : Set E} {f : ℕ → E → ℝ}
    (h : AAll S (fun i x => f i x - 1) (fun i => q ^ i)) :
    AAll S (fun i x => f i x ^ 2 - 1) (fun i => q ^ i) := by
  obtain ⟨r, hr, M, hM, b⟩ := (aAll_iff (fun _ => pow_nonneg hq _)).mp h
  refine (aAll_iff (fun _ => pow_nonneg hq _)).mpr
    ⟨r, hr, (M + 2) * M, by positivity, fun i x hx => ?_⟩
  have h₁ : ABound r (fun y => (f i y - 1) + 2) x (M + 2) :=
    ((b i x hx).mono (mul_le_of_le_one_right hM.le (pow_le_one₀ hq hq'.le))).add
      ((ABound.const _).mono (Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).le)
  rw [mul_assoc]
  exact (h₁.mul (b i x hx)).congr (fun y _ => by ring)

/-! ### Session scales -/

variable {d : ℕ} {m : Machine d}

lemma valid {s : Session m} (h : s.Stable) {a : ℝ} (ha : 0 < a)
    (sc : ∀ p, s.scale p = a) : s.Valid := by
  let f (i : ℕ) (p : Param) := s.s.factor (s.table i p) ^ 2
  have hm : 1 < s.M := one_lt_pow₀ one_lt_two h.radix.ne'
  have lower (i p) (hp : p ∈ s.patch) : 1 / 4 ≤ f i p := by
    unfold f
    est [(h.safe i p hp).factor.1]
  let q := s.M⁻¹ ^ s.N
  have hq : 0 ≤ q := pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hm).le) _
  have hq' : q < 1 :=
    pow_lt_one₀ (inv_nonneg.mpr (zero_lt_one.trans hm).le)
      (inv_lt_one_of_one_lt₀ hm) (Nat.ne_of_gt h.power)
  have weight (i) : s.τ i ^ s.N = q ^ i := by
    rw [Session.τ, ← inv_pow, pow_right_comm]
  have hf := h.factorRate
  rw [funext weight] at hf
  have prod := products hq hq' ha (square hq hq' hf) lower
  have eq (i p) : s.S i p = s.τ i ^ 2 * partialProduct a f i p := by
    rw [Session.S, sc, partialProduct, Session.τ]
    unfold Scheme.ratio f
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      pow_right_comm, inv_pow, mul_left_comm]
  have pe : s.factor = partialProduct a f := by
    ext i p
    rw [Session.factor, eq, mul_div_cancel_left₀ _ (pow_pos (s.τ_pos _) _).ne']
  have leq : s.χ = fullProduct a f := by ext p; rw [Session.χ, sc]; rfl
  dsimp only at prod
  rw [← pe, ← leq, ← funext weight] at prod
  obtain ⟨factor, inv, rate, limit⟩ := prod
  have sb : AAll s.patch s.S (fun i => s.τ i ^ 2) := by
    obtain ⟨r, hr, M, hM, b⟩ := aAll_one.mp factor
    refine (aAll_iff (fun i => sq_nonneg (s.τ i))).mpr ⟨r, hr, M, hM, fun i p hp => ?_⟩
    rw [funext (eq i), ← pe, mul_comm M]
    exact ((ABound.const _).mono (Real.norm_of_nonneg (sq_nonneg (s.τ i))).le).mul (b i p hp)
  refine ⟨h, ?_, sb, limit, factor, inv, rate⟩
  obtain ⟨r, hr, M, -, b⟩ := (aAll_iff (fun i => sq_nonneg (s.τ i))).mp sb
  intro i p hp
  refine ⟨?_, (b i p hp).analyticAt hr⟩
  rw [eq]
  exact mul_pos (pow_pos (s.τ_pos _) _) (mul_pos ha (Finset.prod_pos (fun j _ =>
    lt_of_lt_of_le (by norm_num) (lower j p hp))))

/-! ### Shrinking the parameter patch -/

open Symp

lemma extend [CompleteSpace F] {f : E → F} {Ω : Bil E} {Ψ : Bil F} {x y : E} {r : ℝ}
    (ana : AnalyticOnNhd ℝ f (ball x r))
    (h : ∀ᶠ z in 𝓝 x, Preserves Ω Ψ (fderiv ℝ f z))
    (hy : y ∈ ball x r) : Preserves Ω Ψ (fderiv ℝ f y) := by
  intro u v
  have hu : AnalyticOnNhd ℝ (fun z => Ψ (fderiv ℝ f z u) (fderiv ℝ f z v)) (ball x r) := by
    intro z hz
    have c (w : E) := (((ContinuousLinearMap.apply ℝ F w).analyticAt _).comp
      (ana z hz).fderiv)
    exact (Ψ.analyticAt_bilinear _).comp ((c u).prod (c v))
  exact hu.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    ((convex_ball ..).isPreconnected)
    (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hy))) (h.mono fun z hz => hz u v) hy

lemma estimates {s : Session m} {f : Table m → Equiv.Perm (PC d)} {K : Set (PC d)}
    {r B : ℝ} (hr : 0 < r) (hB : 0 < B)
    (sub : s.patch ⊆ ball s.p (r / 2))
    (bound : ∀ i x, x ∈ K →
      ABound r (fun y => f (s.table i y.1) y.2) (s.p, x) B)
    (rate : ∀ i x, x ∈ K →
      ABound r (fun y => f (s.table i y.1) y.2 - f nominal y.2) (s.p, x)
        (B * s.τ i ^ s.N)) :
    s.Estimates K f := by
  have near (z) (hz : z ∈ s.patch ×ˢ K) : dist z (s.p, z.2) + r / 2 ≤ r :=
    (add_le_add (max_le (mem_ball.mp (sub hz.1)).le
      ((dist_self z.2).trans_le (half_pos hr).le)) le_rfl).trans (add_halves r).le
  have pos (i) : 0 ≤ s.τ i ^ s.N := pow_nonneg (s.τ_pos i).le _
  exact ⟨aAll_one.mpr ⟨_, half_pos hr, B, hB, fun i z hz =>
      (bound i _ hz.2).move (near _ hz)⟩,
    (aAll_iff pos).mpr ⟨_, half_pos hr, B, hB, fun i z hz =>
      (rate i _ hz.2).move (near _ hz)⟩⟩

lemma compared_mono {s : Scheme m} {q : Request d} {M : ℝ} {T U : Table m}
    {k j : ℕ} {b c : ℝ} (h : s.Compared q M T U k b) (hk : j ≤ k) (hle : b ≤ c) :
    s.Compared q M T U j c where
  table e d x hx := ((h.table e d x hx).mono hle).of_le hk
  emb a x hx := ((h.emb a x hx).mono hle).of_le hk
  link d x hx := ((h.link d x hx).mono hle).of_le hk
  place e u a hu x hx := ((h.place e u a hu x hx).mono hle).of_le hk
  linkPlace d u a hu x hx := ((h.linkPlace d u a hu x hx).mono hle).of_le hk
  factor := h.factor.trans hle

/-- Shrink the patch to ensure validity, uniformly over all remaining
session fields; only the root table has been specified. -/
theorem stability {q : Request d} (hq : q.Valid) {radix k N : ℕ}
    (hr : 0 < radix) (hk : 3 ≤ k) (hN : 1 ≤ N)
    {η C : ℝ} {s : Scheme m} (hs : s.Ready q (2 ^ radix) (1 / 10) k N η C)
    {δ ζ : ℝ} (hζ : 0 < ζ) (he : ζ ≤ η) (hd : C * ζ ≤ δ)
    {T : Param → Table m} {p : Param}
    (family : RootFamily T p k ζ)
    (rt : ∀ᶠ y in 𝓝 p, Root (T y) k ζ) :
    ∃ U ∈ 𝓝 p, ∀ patch, patch ⊆ U →
      ∀ cut (a : ℝ) root atom,
        let D : Session m := ⟨q, s, radix, N, p, patch, cut, fun _ => a, root, atom⟩
        D.rootTable = T → 0 < a → D.RootOK → D.Valid ∧ D.Small δ := by
  -- Uniform analytic estimates give the radius; also insist on the
  -- root hypothesis for all nearby parameters.

  have family' : RootFamily T p k η := { family with small := family.small.mono le_rfl he }
  obtain ⟨r, hr', B, hB, estimates'⟩ := hs.uniform family'
  obtain ⟨U, hu, op, pu⟩ := _root_.mem_nhds_iff.mp (rt.and
    (eventually_mem_set.mpr (ball_mem_nhds p (half_pos hr'))))
  refine ⟨U, op.mem_nhds pu, ?_⟩
  intro patch sub cut a root atom D eq ha ok
  have near : D.patch ⊆ ball D.p (r / 2) := fun _ hy => (hu (sub hy)).2
  have safe0 p' (h : p' ∈ U) : Root (D.rootTable p') k ζ := by
    rw [eq]
    exact (hu h).1
  have safe i p' (h : p' ∈ U) : s.Safe q D.M (1 / 10) (D.table i p') :=
    hs.safe ((safe0 p' h).mono he) i
  have pos (i) : 0 ≤ D.τ i ^ D.N := pow_nonneg (D.τ_pos i).le _
  have value (i) : (D.M⁻¹ ^ i) ^ N = D.τ i ^ D.N := by rw [inv_pow]; rfl
  have small : D.Small δ := by
    intro i p' hp
    apply compared_mono (hs.error (safe0 _ (sub hp)) hζ he i) (by omega)
    change C * ζ * (D.M⁻¹ ^ i) ^ N ≤ _
    rw [value]
    exact mul_le_mul_of_nonneg_right hd (pos i)
  rw [← eq] at estimates'
  have err i : s.AErrors q D.M (D.table i) p r (B * D.τ i ^ D.N) := by
    rw [← value]
    exact (estimates' i).1
  have bd i := (estimates' i).2
  suffices stable : D.Stable from ⟨valid stable ha (fun _ => rfl), small⟩
  refine { req := hq
           planned := hs.toPlanned
           radix := hr
           power := hN
           root := ok
           safe := fun i p' hp => safe i p' (sub hp)
           safe_nominal := hs.safe_nominal
           table := fun e b => estimates hr' hB near
             (fun i => (bd i).table e b) (fun i => (err i).table e b)
           emb := fun a => estimates hr' hB near
             (fun i => (bd i).emb a) (fun i => (err i).emb a)
           link := fun b => estimates hr' hB near
             (fun i => (bd i).link b) (fun i => (err i).link b)
           place := fun e u a hu => estimates hr' hB near
             (fun i => (bd i).place e u a hu) (fun i => (err i).place e u a hu)
           linkPlace := fun b u a hu => estimates hr' hB near
             (fun i => (bd i).linkPlace b u a hu) (fun i => (err i).linkPlace b u a hu)
           germ := ?_
           factorRate := ?_ }
  -- Analytic continuation from pointwise to joint germ of conformality.
  · intro i a x hx
    have tube := (op.prod isOpen_ball).mem_nhds
      (show x ∈ U ×ˢ ball x.2 r from ⟨sub hx.1, mem_ball_self hr'⟩)
    have ana := ((bd i).emb a x.2 hx.2).analytic
    apply (eventually_mem_set.mpr tube).mono
    intro y hy
    have close : y.1 ∈ ball p r := ball_subset_ball (half_le_self hr'.le) (hu hy.1).2
    apply extend _ (((safe i _ hy.1).emb a).preserves _ hx.2) hy.2
    intro z hz
    have mem : (y.1, z) ∈ ball (p, x.2) r := max_lt (mem_ball.mp close) (mem_ball.mp hz)
    exact (ana (y.1, z) mem).comp (analyticAt_const.prod analyticAt_id)
  · exact (aAll_iff pos).mpr ⟨_, half_pos hr', B, hB, fun i p' hp =>
      (err i).factor.move
        ((add_le_add (mem_ball.mp (near hp)).le le_rfl).trans (add_halves r).le)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Foundation

/-!
## Implementing the root

See also `Session`, `Placement`, `D.Spec`. We have the
layout of a machine in a gate test. D produces a wet token, chart,
implementation of the test and the accesses.

* Continue the test passages to near parameters (`continue_test`);
  then import placement and reproduction estimates at all depths.
* For each version we get an atom on a compact core. We conjugate
  its map back to the right-error table to verify the root properties.
  The cover property for the latter lets us conclude NC on the exact
  input compacts for inverse errors as well.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Foundation
namespace Root

open Renewal NC Set Filter Symp
open scoped FastNormed FastBox FastCoord Topology

variable {d : ℕ}

/-! ### Effective coordinates -/

abbrev RP (d : ℕ) := PC d ≃ PC d

structure Easy (R : RP d) : Prop where
  fwd : ∀ x, NCAt R x
  bwd : ∀ x, NCAt R.symm x

structure Coords (R : RP d) (a : ℝ) : Prop extends Easy R where
  pos : 0 < a
  nc : ∀ p : Param, NCAt (fun _ => a) p
  chart : IsChart (std d) (std d) R a

variable {C : RP d}

theorem Easy.trans {R : RP d} (h : Easy C) (g : Easy R) : Easy (C.trans R) :=
  ⟨fun x => (g.fwd (C x)).comp (h.fwd x),
   fun x => (h.bwd (R.symm x)).comp (g.bwd x)⟩

theorem Easy.continuous (h : Easy C) : Continuous C :=
  continuous_iff_continuousAt.mpr fun x => (h.fwd x).continuousAt

theorem coords (h : D.DyadicChart C) : ∃ a, Coords C a := by
  obtain ⟨r, w, hr, rd, wd, eq, ch⟩ := h
  refine ⟨_, ⟨?_, ?_⟩, pow_pos hr _, fun p => (NCAt.const rd.nc).pow 2, ch⟩
  · exact fun x => ((NCAt.const rd.nc).smul (wd.ncAt_act x)).congr
      (Eventually.of_forall fun z => (eq z).symm)
  · intro x
    refine (((NCAt.const rd.nc).inv hr.ne').smul NCAt.id |>.word_act wd.rev).congr ?_
    exact Eventually.of_forall fun z => C.eq_symm_apply.mpr (by
      change C (w.equiv.symm (r⁻¹ • z)) = z
      rw [eq, ← Word.coe_equiv, Equiv.apply_symm_apply, smul_inv_smul₀ hr.ne'])

def into (A : RP d) (x : Loc d) : Loc d := (x.1, A x.2)

theorem Easy.into_nc (h : Easy C) (x : Loc d) : NCAt (into C) x :=
  NCAt.id.fst.pair ((h.fwd x.2).comp (f := Prod.snd) (x := x) NCAt.id.snd)

theorem through {A B : RP d} (ha : Easy A) (hb : Easy B)
    {f : Loc d → PC d} {x : Loc d} (hf : NCAt f (into A x)) :
    NCAt (fun z => B.symm (f (into A z))) x :=
  (hb.bwd _).comp (hf.comp (ha.into_nc x))

/-! ### Continuing test passages and recovering table families -/

def Active (c : EpochCut) (f : Loc d → PC d) (fee : Loc d → Pair) (x : Loc d) : Prop :=
  Branch c c f fee x ∧ 0 < (fee x).1

theorem Active.eventually {c : EpochCut} {f : Loc d → PC d}
    {fee : Loc d → Pair} {x} (h : Active c f fee x) :
    ∀ᶠ z in 𝓝 x, Active c f fee z :=
  h.1.eventually.and (h.1.fee.continuousAt.fst.eventually (lt_mem_nhds h.2))

theorem continue_slab (ep : EpochCut.API d) (dim : d = 2 ∨ d = 3)
    {c : EpochCut} {p : Param} {U : Set (PC d)} (ho : IsOpen U)
    {Y : PC d → PC d} {e : PC d → Pair}
    (h : ∀ x ∈ U, ContinuousAt Y x ∧ ContinuousAt e x ∧
      OnOrbit c c (p, x) (p, Y x) (e x).1 (e x).2 ∧ 0 < (e x).1) :
    ∃ (f : Loc d → PC d) (fee : Loc d → Pair),
      (∀ x, f (p, x) = Y x) ∧ ∀ x ∈ U, Active c f fee (p, x) := by
  classical
  obtain ⟨g, fee, H⟩ := continue_family ep dim c c (fun z => (Y z.2, e z.2))
  have hg (x : PC d) (hx : x ∈ U) :
      g (p, x) = Y x ∧ Active c g fee (p, x) := by
    obtain ⟨cy, ce, hy, pos⟩ := h x hx
    obtain ⟨eq, ef, b⟩ := H (p, x)
      ((cy.prodMk_nhds ce).comp continuousAt_snd) hy
    exact ⟨eq, b, ef.symm ▸ pos⟩
  -- Prescribe on the entire central slice, even outside the good domain.
  refine ⟨fun z => if z.1 = p then Y z.2 else g z, fee,
    fun x => ite_eq_left rfl, fun x hx => ⟨(hg x hx).2.1.congr ?_, (hg x hx).2.2⟩⟩
  filter_upwards [continuousAt_snd.eventually (ho.eventually_mem hx)]
  rintro ⟨v, y⟩ hy
  by_cases eq : v = p
  · subst v; exact (hg y hy).1.trans (ite_eq_left rfl).symm
  · exact (ite_eq_right eq).symm

variable {m : Machine d} {P : Sync.Placement m} {q : Request d}
  {c : EpochCut} {k : ℕ} {p : Param} {f : Loc d → PC d} {fee : Loc d → Pair}
  {a ε : ℝ}

def root (P : Sync.Placement m) (C : RP d) (i : m.Phase) :=
  (P.shift i).trans C

def conj (C : RP d) (f : Loc d → PC d) (p : Param) (x : PC d) :=
  C.symm (f (into C (p, x)))

structure Implements (P : Sync.Placement m) (C : RP d) (k : ℕ) (ε : ℝ)
    (p : Param) (c : EpochCut) (f : Loc d → PC d) (fee : Loc d → Pair) : Prop where
  here : ∀ i x, x ∈ m.disk → c.At (p, root P C i x)
  pass : ∀ i x, x ∈ P.test.K i → Active c f fee (p, C (P.test.g i x))
  accuracy : P.test.Matches (k + 1) ε (conj C f p)

theorem continue_test (he : EpochAPI) (dim : d = 2 ∨ d = 3) (hp : P.Valid q)
    {T : Setup} (hm : T.m.Pos) (hm1 : T.m.total = 1) (hh : T.h = -1 / 2)
    {u} {t : D.Token} (ht : t.Valid) (wet : t.Wet T u c)
    {s : D.Size d} {δ tol n}
    (good : D.Realization t s P.test (k + 1) ε δ P.bound tol C n) :
    ∃ f fee, Implements P C k ε (T.param u) c f fee := by
  obtain ⟨e, goes⟩ := wet.slice_goes he ht hm hm1 hh s n
  let Y := (t.slice s).step^[n]
  have hs := ht.slice s
  obtain ⟨f, fee, eq, b⟩ := continue_slab (he.atDim dim) dim (c := c) (p := T.param u)
    (Y := Y) (e := e) (hs.open_dom n) (fun x hx => by
      obtain ⟨ce, _, pos, hop⟩ := goes x (Y x) ⟨hx, rfl⟩
      have xs := wet.slice_at he (s := s) hx.1
      have ys := wet.slice_at he (hs.maps_iterate n hx)
      refine ⟨(hs.canAt_iterate hx).continuousAt, ce,
        (iff_hop (he.atDim dim) dim xs ys rfl).mpr ?_, pos good.pos⟩
      dsimp only
      rw [show (T.param u).mass = T.m from Param.mass_ofMass _ hm1, ← hh]
      exact hop)
  refine ⟨f, fee, (fun i x hx => wet.slice_at he (good.cut
    (Metric.ball_subset_closedBall (hp.maps i hx)))),
    fun i x hx => b _ (good.dom i hx), ?_⟩
  rw [show conj C f (T.param u) = C.symm ∘ Y ∘ C from
    funext fun x => congrArg C.symm (eq (C x))]
  exact good.approx

theorem root_coords (hp : P.Valid q) (hc : Coords C a) (i : m.Phase) :
    Coords (root P C i) a := by
  have nc := (hp.dyadic i).nc
  have easy : Easy (P.shift i) :=
    ⟨fun _ => NCAt.id.add (NCAt.const nc), fun _ => NCAt.id.sub (NCAt.const nc)⟩
  exact ⟨easy.trans hc.toEasy, hc.pos, hc.nc,
    (IsChart.addRight (std d) _).one_trans hc.chart⟩

variable {T : Param → Table m} {ζ : ℝ}

def From (P : Sync.Placement m) (C : RP d) (f : Loc d → PC d)
    (T : Param → Table m) (v : Param) : Prop :=
  P.From (conj C f v) (T v)

theorem family (ep : EpochCut.API d) (dim : d = 2 ∨ d = 3)
    (hc : Coords C a) (h : Implements P C k ε p c f fee)
    {B : ℝ} (w : P.Works k ζ ε B) :
    ∃ T : Param → Table m, RootFamily T p k ζ ∧
      ∀ᶠ v in 𝓝 p, From P C f T v ∧ Root (T v) k ζ := by
  apply w.family h.accuracy
  · intro i x hx
    exact (through hc.toEasy hc.toEasy (f := f) (x := (p, P.test.g i x))
      (h.pass i x hx).1.nc).analyticAt
  · intro i x hx
    filter_upwards [(hc.into_nc (p, P.test.g i x)).continuousAt.eventually
      (h.pass i x hx).1.eventually] with z b
    have an : AnalyticAt ℝ (fun y => f (z.1, y)) (C z.2) :=
      AnalyticAt.comp (f := Prod.mk z.1) b.nc.analyticAt (analyticAt_const.prod analyticAt_id)
    have ca : D.CanAt (std d) (std d) (fun y => f (z.1, y)) (C z.2) :=
      ⟨an.contDiffAt, b.preserves ep dim⟩
    exact (ca.conjugate hc.chart (isSymp_std d)).preserves

/-! ### Gluing to atoms -/

/-- Start coordinates for a model edge. -/
def start (P : Sync.Placement m) (C : RP d) (i : m.Edge) :=
  root P C i.src

/-- End coordinates include the nominal map itself, since table
entries are right errors. -/
def finish (P : Sync.Placement m) (C : RP d) (i : m.Edge) :=
  i.G.trans (root P C i.tgt)

def transport (A B H : RP d) :=
  A.symm.trans (H.trans B)

theorem back (A B H : RP d) (x : PC d) :
    B.symm (transport A B H (A x)) = H x := by
  rw [transport, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply]

def red (P : Sync.Placement m) (C : RP d) (T : Param → Table m)
    (i : m.Edge) (p : Param) :=
  transport (start P C i) (finish P C i) (T p i)

theorem transport_nc (ep : EpochCut.API d) (dim : d = 2 ∨ d = 3)
    {A B : RP d} {H : Param → RP d} {x : PC d}
    (ha : Easy A) (hb : Easy B)
    (b : Branch c c (fun z => transport A B (H z.1) z.2) fee (p, A x)) :
    NCAt (fun z : Loc d => H z.1 z.2) (p, x) ∧
    NCAt (fun z : Loc d => (H z.1).symm z.2) (p, H p x) := by
  constructor
  · exact (through ha hb (x := (p, x)) b.nc).congr
      (Eventually.of_forall fun z => back A B (H z.1) z.2)
  · have eq := B.symm.eq_symm_apply.mpr (back A B (H p) x)
    have nc : NCAt (fun z : Loc d => (transport A B (H z.1)).symm z.2)
        (p, transport A B (H p) (A x)) :=
      Branch.inv_nc ep dim (r := fun v => transport A B (H v)) b
    rw [eq] at nc
    exact (through hb ha (x := (p, H p x)) nc).congr
      (Eventually.of_forall fun z => back B A (H z.1).symm z.2)

/-- Properties needed pointwise on the final patch. -/
structure Live (P : Sync.Placement m) (C : RP d) (c : EpochCut)
    (fee : Loc d → Pair) (T : Param → Table m) (p : Param) : Prop where
  params : p.Valid
  here : ∀ i x, x ∈ m.disk → c.At (p, root P C i x)
  active : ∀ i x, x ∈ interior (P.wide i) →
    Active c (fun z => red P C T i z.1 z.2) fee (p, start P C i x)
  cover (i : m.Edge) : MapsTo (T p i).symm i.K (interior (P.wide i))

theorem From.eq (h : From P C f T p) (i : m.Edge)
    {x : PC d} (hx : (start P C i).symm x ∈ P.wide i) :
    f (p, x) = red P C T i p x := by
  apply C.symm.injective
  have eq : C.symm (f (p, start P C i ((start P C i).symm x))) = _ :=
    h.act i _ hx
  rw [Equiv.apply_symm_apply] at eq
  rw [eq]
  exact (C.symm_apply_apply _).symm

theorem live (ep : EpochCut.API d) (reg : m.Regular) (hp : P.Valid q)
    (hc : Coords C a) (param : p.Valid) (h : Implements P C k ε p c f fee)
    (fr : ∀ᶠ v in 𝓝 p, From P C f T v) :
    ∀ᶠ v in 𝓝 p, Live P C c fee T v := by
  have := reg.finite
  have := reg.finite_edge
  have here : ∀ᶠ v in 𝓝 p, ∀ i x, x ∈ m.disk → c.At (v, root P C i x) :=
    eventually_all.mpr fun i =>
      (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun x hx =>
        ((root_coords hp hc i).into_nc (p, x)).continuousAt.eventually
          ((ep.open_at c).eventually_mem (h.here i x hx))
  have act : ∀ᶠ v in 𝓝 p, ∀ i x, x ∈ P.wide i → Active c f fee (v, start P C i x) := by
    refine eventually_all.mpr fun i =>
      (P.test.inputs.patch (P.index i)).compact.eventually_forall_of_forall_eventually ?_
    intro x hx
    have b := h.pass (P.index i) x hx
    rw [hp.src i] at b
    exact ((root_coords hp hc i.src).into_nc (p, x)).continuousAt.eventually b.eventually
  filter_upwards [Param.isOpen_valid.eventually_mem param, here, act, fr.eventually_nhds]
    with v pv here act near
  refine ⟨pv, here, fun i x hx => ?_, near.self_of_nhds.cover⟩
  have b := act i x (interior_subset hx)
  refine ⟨b.1.congr ?_, b.2⟩
  have cont : ContinuousAt (start P C i).symm (start P C i x) :=
    ((root_coords hp hc i.src).bwd _).continuousAt
  rw [ContinuousAt, Equiv.symm_apply_apply] at cont
  have snd : Tendsto Prod.snd (𝓝 (v, start P C i x)) (𝓝 (start P C i x)) := continuousAt_snd
  filter_upwards [continuousAt_fst.eventually near,
    (cont.comp snd) (mem_interior_iff_mem_nhds.mp hx)]
    with z hz hy using hz.eq i hy

theorem Live.table_nc (ep : EpochCut.API d) (dim : d = 2 ∨ d = 3)
    (reg : m.Regular) (hp : P.Valid q) (hc : Coords C a) (h : Live P C c fee T p)
    (i : m.Edge) (b : Bool) {x : PC d} (hx : x ∈ i.K) :
    NCAt (fun z : Loc d => orient b (T z.1 i) z.2) (p, x) := by
  have hs : Easy (start P C i) := (root_coords hp hc i.src).toEasy
  have w := (reg.edge i).dyadic
  have hg : Easy i.G := ⟨w.ncAt_act, w.rev.ncAt_act⟩
  have hf : Easy (finish P C i) := hg.trans (root_coords hp hc i.tgt).toEasy
  have nc := fun y hy => transport_nc ep dim (H := fun v => T v i) hs hf
    (h.active i y hy).1
  cases b
  · exact (nc x (hp.wide i hx)).1
  · exact (T p i).apply_symm_apply x ▸ (nc _ (h.cover i hx)).2

/-! ### Building the session -/

variable {δ : ℝ}

def session (q : Request d) (s : Scheme m) (radix N : ℕ) (p : Param)
    (patch : Set Param) (P : Sync.Placement m) (C : RP d) (a : ℝ)
    (c : EpochCut) (fee : Loc d → Pair) (T : Param → Table m) : Session m :=
  ⟨q, s, radix, N, p, patch, c, fun _ => a, fun i _ => root P C i,
    fun i => atom c c (red P C T i) fee (patch ×ˢ (start P C i '' i.K))⟩

variable {s : Scheme m} {radix N : ℕ} {patch : Set Param}

theorem session_table :
    (session q s radix N p patch P C a c fee T).rootTable = T := by
  funext v i
  exact Equiv.ext (back (start P C i) (finish P C i) (T v i))

theorem disjoint (hp : P.Valid q) :
    Pairwise (fun i j => Disjoint (root P C i '' m.disk) (root P C j '' m.disk)) := by
  intro i j h
  have hd := disjoint_image_of_injective C.injective (hp.disjoint h)
  rw [image_image, image_image] at hd
  exact hd

theorem session_ok (ep : EpochCut.API d) (dim : d = 2 ∨ d = 3)
    (reg : m.Regular) (hp : P.Valid q) (hc : Coords C a)
    (cp : IsCompact patch) (center : p ∈ interior patch)
    (h : ∀ v ∈ patch, Live P C c fee T v) :
    (session q s radix N p patch P C a c fee T).RootOK where
  compact := cp
  center := center
  params v hv := (h v hv).params
  scale v _ := ⟨hc.pos, hc.nc v⟩
  nc i x _ := ((root_coords hp hc i).into_nc x).snd
  germ i _ _ := Eventually.of_forall fun y =>
    (root_coords hp hc i).chart.preserves y.2
  here i x hx := (h _ hx.1).here i _ hx.2
  disjoint _ _ := disjoint hp
  legit i := by
    have cs : IsCompact (patch ×ˢ (start P C i '' i.K)) :=
      cp.prod ((reg.edge i).compact.image (root_coords hp hc i.src).continuous)
    refine legit ep dim cs ?_
    rintro ⟨v, y⟩ ⟨hv, x, hx, rfl⟩
    exact (h v hv).active i x (hp.wide i hx)
  src _ := rfl
  dst _ := rfl
  core _ _ hx := ⟨hx.1, _, hx.2, rfl⟩
  tableNC i b x hx := by
    rw [session_table]
    exact (h _ hx.1).table_nc ep dim reg hp hc i b hx.2

theorem install (ep : EpochCut.API d) (dim : d = 2 ∨ d = 3)
    (hq : q.Valid) (hr : 0 < radix) (hk : 3 ≤ k) (hN : 1 ≤ N)
    {η cost : ℝ} (hs : s.Ready q (2 ^ radix) (1 / 10) k N η cost)
    (hζ : 0 < ζ) (he : ζ ≤ η) (hd : cost * ζ ≤ δ)
    (hp : P.Valid q) {B : ℝ} (w : P.Works k ζ ε B)
    (hc : Coords C a) (param : p.Valid) (h : Implements P C k ε p c f fee) :
    ∃ T patch, let S := session q s radix N p patch P C a c fee T
               S.Valid ∧ S.Small δ := by
  obtain ⟨T, fam, rt⟩ := family ep dim hc h w
  have reg := hs.enlarges.toRegular
  have hl := live ep reg hp hc param h (rt.mono fun _ => And.left)
  obtain ⟨U, hn, useU⟩ := stability hq hr hk hN hs hζ he hd fam (rt.mono fun _ => And.right)
  obtain ⟨patch, cp, center, sub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr <| inter_mem hn hl)
  have sub' := sub.trans interior_subset
  have ok : (session q s radix N p patch P C a c fee T).RootOK :=
    session_ok ep dim reg hp hc cp center (fun _ hx => (sub' hx).2)
  exact ⟨T, patch, useU patch (sub'.trans inter_subset_left) c a _ _
    session_table hc.pos ok⟩

theorem box_radius (hp : P.Valid q) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hw : 2 * r ≤ q.radius) : D.BoxRadius P.test r := by
  refine ⟨hr, hr1, fun x hx => ?_⟩
  rw [hp.D, hp.A]
  exact max_le_iff.mp ((show dist x 0 ≤ 2 * r from hx).trans hw)

theorem size_dim (size : D.Size d) : d = 2 ∨ d = 3 := by
  cases size
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem tolerance {cost η δ : ℝ} (hc : 0 < cost) (he : 0 < η) (hd : 0 < δ) :
    ∃ ζ, 0 < ζ ∧ ζ ≤ η ∧ cost * ζ ≤ δ :=
  ⟨min η (δ / cost), lt_min he (div_pos hd hc), min_le_left ..,
    (le_div_iff₀' hc).mp (min_le_right ..)⟩

end Root

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Foundation

/-! ## Conclusion -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

public theorem passageSpec : EpochAPI → PassageSpec :=
  fun ep {_} dim => Foundation.passageAPI (ep.atDim dim) dim

open Foundation Foundation.Root in
public theorem sourceSpec (he : EpochAPI) (place : Sync.CanPlace) (realize : D.Spec) :
    SourceSpec := by
  intro T _ hh hm1 supply V hV params d size m s q radix k N η cost
    hrad hk hN hq hs r hr hr1 hw δ hd
  have dim := size_dim size
  have hd2 : 2 ≤ d := by omega
  -- Compile to one gate test and fix all tolerances.
  obtain ⟨P, hp⟩ := place hd2 hq hs.enlarges
  obtain ⟨ζ, hζ, le, small⟩ := tolerance hs.cost hs.tolerance hd
  obtain ⟨ε, hε, _, _, w⟩ := hp.works k ζ hζ
  -- Implement by n returns of a wet token at a selected spin.
  obtain ⟨t, ⟨u, hu, rat, c, wet⟩, ht, C, n, dy, good⟩ :=
    realize (supply V hV) size P.test (k + 1) ε r P.bound hε (box_radius hp hr hr1 hw)
  obtain ⟨a, hc⟩ := coords dy
  have pv := params u hu
  have hm : T.m.Pos := (show (T.param u).mass = T.m from Param.mass_ofMass _ hm1) ▸ pv.2
  -- Continue; turn into a physical renewal session.
  obtain ⟨f, fee, h⟩ := continue_test he dim hp hm hm1 hh ht wet good
  obtain ⟨tab, patch, valid, err⟩ :=
    install (he.atDim dim) dim hq hrad hk hN hs hζ le small hp w hc pv h
  refine ⟨u, hu, rat, session q s radix N (T.param u) patch P C a c fee tab,
    rfl, rfl, rfl, rfl, rfl, valid, err, t, ht, wet, ?_⟩
  intro b g bg hg
  have access := good.access b g bg hg
  rw [hp.box] at access
  exact access

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
