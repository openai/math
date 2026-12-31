module

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.CycleTrail
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Instrument
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Studio
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SwingAPI

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

open Solve Cyl Set Filter Topology

/-!
# Stationary construction, end (V C8.2)

Tune trial parameters and endpoints. Use `Instrument.perform`
to produce a trail and a Dock. Key freedom: amplitudes can vary
independently of time allocation. Arrange mean base rate k, then
mean amplitude αk, then scores realizing mean pole rates.

* `schedule`: two plateaus with a short transition, as in V C8.2.
* `score_window`: numerical estimates as α→0, k→0 faster.
* `station`: whole parameter choice.
-/

private theorem dialed_more [Cut] {w κ μ v ws P Q n m}
    (h : Dialed w κ μ v ws P n) (pq : Q → P) (le : n ≤ m) :
    Dialed w κ μ v ws Q m := by
  obtain ⟨N, S, a, b⟩ := h.poles
  exact ⟨h.crest, h.bright, h.raised,
    N, S, a, fun q => ⟨(b (pq q)).1, (b (pq q)).2.mono le⟩⟩

section Schedule
open intervalIntegral

/-- A profile from `t` to `b`, with a plateau of length `A`, then transition of
duration `d`, then the second plateau. -/
private theorem hold {A d t b : ℝ} (hA : 0 < A) (hd : 0 < d) (hb : A+d < 1)
    (e : ℝ → ℝ) (he : Continuous e)
    (left : ∀ x, x ≤ 0 → e x = t)
    (right : ∀ x, 1 ≤ x → e x = b) :
    ∃ l : ℝ → ℝ, Continuous l ∧ l 0 = t ∧ ∀ F : ℝ → ℝ, Continuous F →
      HasMean (F ∘ l)
        (A * F t + d * (∫ x in 0..1, F (e x)) + (1-(A+d)) * F b) := by
  let l x := e ((x-A) / d)
  have cl : Continuous l := he.comp ((continuous_id.sub continuous_const).div_const _)
  have left' (x : ℝ) (h : x ≤ A) : l x = t :=
    left _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le)
  refine ⟨l, cl, left' 0 hA.le, fun F hf => ⟨hf.comp cl, ?_⟩⟩
  have hi : ∀ a b, IntervalIntegrable (F ∘ l) MeasureTheory.volume a b :=
    (hf.comp cl).intervalIntegrable
  have h₁ : EqOn (F ∘ l) (fun _ => F t) (uIcc 0 A) := by
    rw [uIcc_of_le hA.le]
    exact fun x hx => congrArg F (left' x hx.2)
  have h₂ : EqOn (F ∘ l) (fun _ => F b) (uIcc (A+d) 1) := by
    rw [uIcc_of_le hb.le]
    exact fun x hx => congrArg F (right ((x-A)/d)
      ((one_le_div hd).mpr (le_sub_iff_add_le'.mpr hx.1)))
  have trans := integral_comp_sub_right (a := A) (b := A+d) (fun x => F (e (x/d))) A
  rw [sub_self, add_sub_cancel_left,
    integral_comp_div (fun x => F (e x)) hd.ne', zero_div, div_self hd.ne'] at trans
  change ∫ x in A..A+d, (F ∘ l) x = _ at trans
  rw [← integral_add_adjacent_intervals (hi 0 (A+d)) (hi _ 1),
    ← integral_add_adjacent_intervals (hi 0 A) (hi _ _),
    integral_congr h₁, trans, integral_congr h₂, integral_const, integral_const, sub_zero]
  rfl

/-- Choose a path through the sphere family (`l` picks the sphere at
each phase) and an amplitude profile. One plateau at the seam setting t,
the other at a sphere of low rate. Given the required mean k, solve for
the time on each plateau. The seam plateau is long enough (for α small
enough depending only on the seam) that the mean of the amplitude ceiling
`R ∘ l` will exceed αk. Thus set the amplitude to a fixed fraction of it. -/
private theorem schedule {κ R : ℝ → ℝ}
    (ck : Continuous κ) (hs : ∀ ε : ℝ, 0 < ε → ∃ y, κ y < ε)
    (hr : ∀ y, 0 < R y) (cr : Continuous R)
    {a k t : ℝ} (pa : 0 < a) (ha : a < R t / (2 * κ t))
    (pk : 0 < k) (hk : k < κ t) :
    ∃ l μ : ℝ → ℝ, Continuous l ∧ l 0 = t ∧ (∀ x, μ x ∈ Ioo 0 (R (l x))) ∧
      HasMean (κ ∘ l) k ∧ HasMean μ (a*k) := by
  obtain ⟨b, hb⟩ := hs (k/2) (half_pos pk)
  have den : 0 < κ t - κ b := sub_pos.mpr (hb.trans ((half_lt_self pk).trans hk))
  let e x := t + Real.smoothTransition x * (b-t)
  let J := ∫ x in 0..1, κ (e x)
  -- Seam fraction solving the mean equation.
  let A d := (k - d * J - (1-d) * κ b) / (κ t - κ b)
  let D d := A d * R t + d * (∫ x in 0..1, R (e x)) + (1-(A d+d)) * R b
  have eq (d : ℝ) : A d * κ t + d * J + (1-(A d+d)) * κ b = k := by
    have : A d * (κ t - κ b) = _ := div_mul_cancel₀ _ den.ne'
    linear_combination this
  -- At zero transition duration the mean margin `D` is large enough.
  have pos : 0 < A 0 := div_pos (by linarith only [pk, hb]) den
  have lt : A 0 < 1 := (div_lt_iff₀ den).mpr (by linarith only [hk])
  have seam : k/2 < A 0 * κ t := by
    linarith only [eq 0, mul_lt_mul_of_pos_left hb (sub_pos.mpr lt), mul_pos pos pk]
  have enough : a*k < D 0 := calc
    _ < a * (2 * (A 0 * κ t)) := mul_lt_mul_of_pos_left (by linarith only [seam]) pa
    _ = A 0 * (a * (2 * κ t)) := by ring
    _ < A 0 * R t := mul_lt_mul_of_pos_left
      ((lt_div_iff₀ (mul_pos zero_lt_two (pk.trans hk))).mp ha) pos
    _ < D 0 := by
      simpa only [D, zero_mul, add_zero] using
        lt_add_of_pos_right (A 0 * R t) (mul_pos (sub_pos.mpr lt) (hr b))
  have cA : Continuous A := by unfold A; fun_prop
  have cD : Continuous D := by unfold D; fun_prop
  have near : ∀ᶠ d in 𝓝 0, 0 < A d ∧ A d + d < 1 ∧ a*k < D d := by
    apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_const cA).inter
        ((isOpen_lt (cA.add continuous_id') continuous_const).inter
          (isOpen_lt continuous_const cD))
    · exact ⟨pos, by simpa using lt, enough⟩
  obtain ⟨d, hd, hA, hB, enough⟩ :=
    ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
      (near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨l, cl, z, means⟩ := hold hA hd hB e (by unfold e; fun_prop)
    (t := t) (b := b)
    (fun x hx => by simp [e, Real.smoothTransition.zero_of_nonpos hx])
    (fun x hx => by simp [e, Real.smoothTransition.one_of_one_le hx])
  let c := a*k / D d
  have ak := mul_pos pa pk
  have pd := ak.trans enough
  refine ⟨l, fun x => c * R (l x), cl, z, fun x => ⟨mul_pos (div_pos ak pd) (hr _),
    mul_lt_of_lt_one_left (hr _) ((div_lt_one pd).mpr enough)⟩,
    (eq d) ▸ means κ ck, ?_⟩
  have cancel : c * D d = a*k := div_mul_cancel₀ _ pd.ne'
  exact cancel ▸ (means R cr).const_mul c

end Schedule

/-! ## Scores -/

/-- The basic splitting per unit amplitude. -/
private def splitRates (α : ℝ) : Rates :=
  ![0, 1 - α ^ 2 / 4, 1 + α ^ 2 / 4, 0]

/-- Rate changes per unit amplitude: north vector and south scalar.
Perturb mean north rates over a cube of radius δ=α⁶k², and set mean
south rate above mean north κ by 0.01 κ². -/
private def score (α k : ℝ) (u : X 4) : Score :=
  let v := splitRates α + (α^5*k) • u
  (v, v.κ + (0.01*k / α) * (1 + α*v.κ)^2)

private theorem hit [Trial] (u) :
    planned (score alpha k u).1 k (alpha*k) = target u := by
  change _ + (alpha*k) • (splitRates alpha + _ • u) = center + _
  rw [smul_add, smul_smul, show alpha*k*(alpha^5*k) = delta by unfold delta; ring, ← add_assoc]
  congr 1
  funext i
  fin_cases i <;> simp [center, splitRates]

private theorem hitS [Trial] (ha : 0 < alpha) (u) :
    southern (score alpha k u).2 k (alpha*k) = target u 0 + 0.01 * target u 0 ^ 2 := by
  rw [← hit]
  let x := (score alpha k u).1.κ
  change k + alpha*k * (x + (0.01*k / alpha) * (1+alpha*x)^2) =
    k + alpha*k*x + 0.01 * (k + alpha*k*x)^2
  field_simp
  ring

private theorem cscore (α) : Continuous (fun p : ℝ × X 4 => score α p.1 p.2) := by
  unfold score Rates.κ; fun_prop

-- The critical order is especially sensitive to the first component:
-- allow an O(k²) error with small constant.

private theorem in_band {α k w x : ℝ} (pa : 0 < α) (ha : α < 0.01)
    (pk : 0 < k) (off : |w| ≤ k) (low : 0.99 * k < x) (e : x = k + α*k*w) :
    |1/2 + 1/x - (k⁻¹ + 1/2)| < 0.1 := by
  have pos := lt_trans (by positivity) low
  have eq : 1/2 + 1/x - (k⁻¹ + 1/2) = -(α*w)/x := by field_simp; rw [e]; ring
  rw [eq, abs_div, abs_neg, abs_mul, abs_of_pos pa, abs_of_pos pos, div_lt_iff₀ pos]
  exact (mul_le_mul_of_nonneg_left off pa.le).trans_lt
    (by linarith only [pk, low, mul_lt_mul_of_pos_right ha pk])

-- At fixed α, as k→0 the per-amplitude scores w converge to splitRates α;
-- so the gap condition holds, and after cancellation all critical ratios
-- satisfy the open tests for the means. Only the critical order itself
-- needs extra accuracy on w.κ.

private theorem stable {α : ℝ} (pa : 0 < α) (ha : α < 0.01)
    {k : ℋ ℝ} (ck : Cv k 0) (pk : Ev (0 < k)) {w : ℋ Rates}
    (cw : Cv w (splitRates α)) (off : Ev (|w.κ| ≤ k)) :
    Ev (Gap w 2 ∧ Accepted α k (planned w k (α*k))) := by
  have b₀ : Cv (w.b 0) (1-α^2/4) := tendsto_pi_nhds.mp cw _
  have b₁ : Cv (w.b 1) (1+α^2/4) := tendsto_pi_nhds.mp cw _
  have g : Ev (Gap w 2) := by
    have c : Cv w.ω 0 := tendsto_pi_nhds.mp cw _
    have sm := pow_lt_pow_left₀ ha pa.le (by decide : 2 ≠ 0)
    have pos := pow_pos pa 2
    evt [b₀.eventually (lt_mem_nhds (a := 0) (by linarith only [sm])),
      b₀.eventually_lt b₁ (by linarith only [pos]),
      b₁.eventually (gt_mem_nhds (a := 2) (by linarith only [sm])),
      c.abs.eventually_lt ((b₁.sub b₀).const_mul 0.001)
        (by rw [abs_zero]; linarith only [pos])] with l s h r
    exact ⟨l, s, h, r⟩
  let v : ℋ Rates := planned w k (α*k)
  let q : ℋ ℝ := 1 + α*w.κ
  have cq : Cv q 1 := by
    have c : Cv w.κ 0 := tendsto_pi_nhds.mp cw _
    simpa using (c.const_mul α).const_add 1
  have ratio : Ev (v.κ = q*k) := by
    evt []
    rw [planned_κ]
    change _ = (1 + α*w.κ)*k
    ring
  -- Cancel the common factor k in each angular ratio.
  have ratio_b {i l} (b : Cv (w.b i) l) : Cv (v.α i) (α*l) := by
    have t := (b.const_mul α).div cq one_ne_zero
    rw [div_one] at t
    refine Cv.congr_ev t ?_
    evt [ratio, pk]
    rw [Rates.α, ratio, planned_b, mul_right_comm α k, mul_div_mul_right _ _ pk.ne']
    rfl
  have z := pow_pos pa 3
  have near : Ev (∀ i, |v.α i - α| < α^3) := by
    have test {i l} (b : Cv (w.b i) l) (h : |α*l - α| < α^3) :
        Ev (|v.α i - α| < α^3) :=
      ((ratio_b b).sub_const α).abs.eventually (gt_mem_nhds h)
    simp only [Fin.forall_fin_two]
    refine Ev.and_iff.mpr ⟨test b₀ ?_, test b₁ ?_⟩
    all_goals rw [abs_lt]; constructor <;> linarith only [z]
  have gap : Ev (α^3/4 < v.α 1 - v.α 0) :=
    ((ratio_b b₁).sub (ratio_b b₀)).eventually (lt_mem_nhds (by linarith only [z]))
  have ratios : Ev (q ∈ Ioo 0.99 1.01) := cq.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have small : Ev (q*k < 0.001) := (cq.mul ck).eventually (gt_mem_nhds (by norm_num))
  evt [pk, off, g, ratio, ratios, small, near, gap]
  have low : 0.99*k < v.κ := ratio.symm ▸ mul_lt_mul_of_pos_right ratios.1 pk
  have good : v.Good α :=
    ⟨lt_trans (by positivity) low, by rwa [ratio], near, gap⟩
  refine ⟨g, good, ?_, ⟨low, ratio.symm ▸ mul_lt_mul_of_pos_right ratios.2 pk⟩,
    in_band pa ha pk off low (planned_κ ..)⟩
  have g' := g.scale k (mul_pos pa pk)
  exact ⟨g'.lo, g'.split, g'.hi.trans (by linarith only [pk, low, mul_lt_mul_of_pos_right ha pk])⟩

/-- Scores fit the performance, giving accepted means even on the doubled cube. -/
private theorem score_window {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ α in 𝓝 0, 0 < α →
    ∀ᶠ k in 𝓝 0, 0 < k → ∀ u, ‖u‖ ≤ 2 →
      dist (score α k u) opening < δ ∧
      Gap (score α k u).1 2 ∧
      Accepted α k (planned (score α k u).1 k (α*k)) := by
  have c : Continuous splitRates := by unfold splitRates; fun_prop
  have near : ∀ᶠ α in 𝓝 0, dist (splitRates α, 0) opening < δ :=
    ((c.prodMk continuous_const).dist continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa [splitRates, opening] using hδ))
  filter_upwards [near, eventually_lt_nhds (show (0:ℝ) < 0.01 by norm_num)] with α near ha pa
  refine eventually_of_follows fun k ck => Ev.imp_iff.mpr fun pk => Ev.forall_imp.mpr fun u hu => ?_
  have ub : Ev (u ∈ Metric.closedBall 0 2) := by simpa using hu
  obtain ⟨u₀, _, cu⟩ := exists_cv_mem (isCompact_closedBall ..) ub
  have cs : Cv (score α k u) (splitRates α, 0) := by
    have z : (splitRates α, (0:ℝ)) = score α 0 u₀ := by simp [score, splitRates, Rates.κ]
    simpa only [← z] using! (cscore α).continuousAt.tendsto.comp (ck.prodMk_nhds cu)
  refine Ev.and_iff.mpr ⟨cs.eventually (Metric.isOpen_ball.mem_nhds near),
    stable pa ha ck pk cs.fst_nhds ?_⟩
  evt [pk, hu]
  change |0 + α^5*k*u 0| ≤ k
  rw [zero_add, mul_right_comm, abs_mul, abs_of_pos pk]
  refine mul_le_of_le_one_left pk.le ?_
  rw [abs_mul, abs_of_pos (pow_pos pa _)]
  exact (mul_le_mul (pow_le_pow_left₀ pa.le ha.le _)
    ((norm_le_pi_norm u 0).trans hu) (abs_nonneg _) (by positivity)).trans (by norm_num)

/-! ## Assembling the trail -/

private theorem usually {P : [Trial] → Prop}
    (h : ∀ᶠ d in atTop, ∀ᶠ c in atTop, ∀ᶠ a in 𝓝 0, 0 < a → ∀ᶠ x in 𝓝 0,
      ∀ [Trial], depth = d → count = c → alpha = a → k = x → P) :
    UsuallyT P := by
  have s := tendsto_add_atTop_nat 1
  have a₀ : Tendsto (fun i => @alpha ⟨0, 0, i, 0, 0, 0⟩) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp s))
  have k₀ : Tendsto (fun i => @k ⟨0, 0, 0, i, 0, 0⟩) atTop (𝓝 0) := by
    have r : Tendsto (fun i : ℝ => max 1 i) atTop atTop := tendsto_atTop.2 fun b =>
      (eventually_ge_atTop b).mono fun i h => h.trans (le_max_right _ _)
    exact tendsto_inv_atTop_zero.comp r
  simp only [UsuallyT, Trial.tails, eventually_bind, eventually_map]
  filter_upwards [s.eventually h] with d hd
  filter_upwards [s.eventually hd] with c hc
  filter_upwards [a₀.eventually hc] with a ha
  filter_upwards [k₀.eventually (ha (by unfold alpha; positivity))] with j hj
  exact Eventually.of_forall fun b => Eventually.of_forall fun p =>
    @hj ⟨d, c, a, j, b, p⟩ rfl rfl rfl rfl

private theorem mean_plan {κ μ : ℝ → ℝ} {k a} (hκ : HasMean κ k) (hμ : HasMean μ a)
    (v : Rates) (i : Fin 4) :
    HasMean (fun y => planned v (κ y) (μ y) i) (planned v k a i) := by
  unfold planned
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine HasMean.add ?_ (hμ.mul_const _)
  fin_cases i
  · exact hκ
  all_goals exact HasMean.zero

/-- Construct stationary solutions and settings for slow cycling.
For the readiness input see `ready` in Prepare. -/
public theorem station [Cut] (ready : ∀ n, Cut.M ≤ n → Nonempty (Instrument n)) :
    UsuallyT (∃ t : Trail (tickets depth), Nonempty (Dock t.f)) := by
  apply usually
  filter_upwards [eventually_ge_atTop Cut.M] with d hd
  obtain ⟨I⟩ := ready (tickets d) (by unfold tickets fee; omega)
  obtain ⟨t, N, δ, R, F, hδ, cR, hR, hF⟩ := I.perform
  filter_upwards [eventually_ge_atTop N] with c hc
  have tiny : (0:ℝ) < 1 / (10^9 * Cut.M) := by have := Cut.hM; positivity
  have maxA := div_pos (hR t) (mul_pos zero_lt_two (I.pos t))
  filter_upwards [score_window hδ, eventually_lt_nhds tiny, eventually_lt_nhds maxA]
    with α win tiny ha pa
  filter_upwards [win pa, eventually_lt_nhds (I.pos t)] with x win hk
  rintro trial rfl rfl rfl rfl
  obtain ⟨l, μ, cl, z₀, pm, mk, mm⟩ := schedule I.cκ I.small hR cR pa ha k_pos hk
  -- Read off the trail of solutions.
  let s := score alpha k
  let p (z : Panel) := (l z.2, μ z.2, s z.1)
  have cp : Continuous p :=
    (cl.comp continuous_snd).prodMk ((mm.cont.comp continuous_snd).prodMk
      ((cscore alpha).comp (continuous_const.prodMk continuous_fst)))
  have ok (z : Panel) (hz : z ∈ panel) :=
    let w := win k_pos z.1 (le_trans hz.1 one_le_two)
    hF (l z.2) _ (pm _) (s z.1) w.1 w.2.1
  let trail : Trail (tickets depth) := ⟨F ∘ p, I.r,
    fun z hz => (ok z hz).1.comp (f := p) cp.continuousAt,
    fun z hz => (ok z hz).2.1⟩
  -- Mean equations follow by linearity.
  exact ⟨trail, ⟨{
    κ := I.κ ∘ l
    μ := μ
    pos := fun x => (pm x).1
    meanκ := mk
    meanμ := mm
    north := fun z => planned (s z.1).1 (I.κ (l z.2)) (μ z.2)
    south := fun z => southern (s z.1).2 (I.κ (l z.2)) (μ z.2)
    meanN := fun u i => hit u ▸ mean_plan mk mm (s u).1 i
    meanS := fun u => hitS pa u ▸ mk.add (mm.mul_const (s u).2)
    geo := fun z hz => dialed_more (ok z hz).2.2 (fun e => by rw [e, z₀]) hc
    accepts := fun u hu => hit u ▸ (win k_pos u hu).2.2
    αpos := pa
    αsmall := tiny
  }⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
