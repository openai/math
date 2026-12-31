module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Test
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Bounds
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.Tits

/-!
# Measured score and reparametrization

At each time we want convergence of expected measured score also with the
base divided by z≥1. This follows because beyond a common threshold, for
almost every stage the expectation is antitone. Indeed distance to the
moving origin is constant, so the other distance is bounded. It is measured
between two rays in the base parameter, hence antitone.

Crucially the calculation doesn't depend further on base (e.g., the
automorphism representatives depend only on stage).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory _root_.Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

namespace Raw

abbrev tempo (z : ℝ) (r : Tick) := (r.1 : ℝ) / z

theorem omega_div (P : Raw I C) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun m : ℕ => (m : ℝ) / z) P.outer.filter.f atTop :=
  (tendsto_natCast_atTop_atTop.atTop_div_const hz).mono_left P.outer.free

theorem review (F : ℕ → ℝ → ℝ) {a z : ℝ} (hz : 1 ≤ z)
    (hmono : ∃ b, ∀ᶠ n in P.U.f, AntitoneOn (F n) (Set.Ici b))
    (h : Tendsto (fun r : Tick => F r.2 r.1) P.V.f (𝓝 a)) :
    Tendsto (fun r => F r.2 (tempo z r)) P.V.f (𝓝 a) := by
  obtain ⟨b, hb⟩ := hmono
  have hz' := omega_div P (lt_of_lt_of_le zero_lt_one hz)
  apply tendsto_order.2
  constructor
  · intro c hc
    refine (h.eventually (lt_mem_nhds hc)).mp ?_
    apply P.outer.filter.eventually_prod.mpr
    filter_upwards [hz'.eventually (eventually_ge_atTop b)] with m hm
    filter_upwards [hb] with n hn
    have le := div_le_self (Nat.cast_nonneg m) hz
    exact fun h' => lt_of_lt_of_le h' (hn hm (hm.trans le) le)
  · intro c hc
    have hm := P.outer.filter.eventually_prod.mp (h.eventually (gt_mem_nhds hc))
    have ht : Tendsto (fun m : ℕ => (m : ℝ)) P.outer.filter.f atTop :=
      tendsto_natCast_atTop_atTop.mono_left P.outer.free
    obtain ⟨m, hm, hm'⟩ := (hm.and (ht.eventually (eventually_ge_atTop b))).exists
    apply P.outer.filter.eventually_prod.mpr
    filter_upwards [hz'.eventually (eventually_ge_atTop (m : ℝ))] with k hk
    filter_upwards [hm, hb] with n hn ha
    exact lt_of_le_of_lt (ha hm' (hm'.trans hk) hk) hn

namespace Moves
variable {X : Type} [MetricSpace X] {f g : ℝ → X} {b a : ℝ}

private theorem ray (hf : Moves f b) (ha : b ≤ a) :
    IsGeoRay (fun t => f (a + t)) := by
  obtain ⟨c, h⟩ := hf
  have d (s t) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      dist (f (a+s)) (f (a+t)) ^ 2 = c * (s-t)^2 := by
    rw [h _ _ (ha.trans (le_add_of_nonneg_right hs)) (ha.trans (le_add_of_nonneg_right ht)),
      add_sub_add_left_eq_sub]
  intro s t hs ht
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [d s t hs ht, mul_pow, sq_abs, d 1 0 zero_le_one le_rfl]
  ring

theorem dist_anti [CAT0 X] [CompleteSpace X] (hf : Moves f b) (hg : Moves g b)
    {D : ℝ} (h : ∀ t, b ≤ t → dist (f t) (g t) ≤ D) :
    AntitoneOn (fun t => dist (f t) (g t)) (Set.Ici b) := by
  intro s hs t _ hst
  let ξ := titsEnd fun u => g (s + u)
  have gξ (u) (hu : 0 ≤ u) : ξ.ray (g (s + 0)) u = g (s + u) :=
    (hg.ray hs).titsEnd_ray hu
  have hp : ∀ᶠ u in atTop, dist (f (s + u)) (ξ.ray (g (s + 0)) u) ≤ D := by
    filter_upwards [eventually_ge_atTop 0] with u hu
    rw [gξ u hu]
    exact h _ (le_trans hs (le_add_of_nonneg_right hu))
  have hu := sub_nonneg.mpr hst
  have fξ := (hf.ray hs).asymptotic_bounded ξ _ D hp hu
  have hd := ξ.ray_dist_le (f (s + 0)) (g (s + 0)) (t-s)
  rwa [gξ _ hu, ← fξ, add_sub_cancel, add_zero] at hd

end Moves
end Raw

namespace Test
variable [Fintype I] {S : Station P L} {q : P.Menu} {A : Row C} {s : P.stack}
variable (T : Test S q A s)

def measured (t : ℝ) (i : I) (n : ℕ) (M : ℝ) : ℝ :=
  P.μ i n (q.score T.x T.G (dilate t T.f) T.y (dilate t T.f) M t i n)

theorem measured_anti {t} (ht : 0 ≤ t) (i : I) :
    ∃ b, ∀ᶠ n in P.U.f, AntitoneOn (T.measured t i n) (Set.Ici b) := by
  obtain ⟨v, -, h⟩ := T.path
  obtain ⟨a, ha⟩ := h t 0 ht le_rfl
  obtain ⟨_, -, h₀⟩ := T.valid.good (T.valid.zero s)
  obtain ⟨b, hb⟩ := h₀ t 0 ht le_rfl
  use max a b
  filter_upwards [ha, hb] with n hx he
  let K := dist (dilate t T.f) 0 ^ 2 + v n * (t - 0)^2
  let d (M : ℝ) (ω : P.Ω i n) := dist (T.w t ω M) (T.v T.y ω M)
  have k (ω : P.Ω i n) M (hM : max a b ≤ M) :
      dist (T.w t ω M) (T.o ω M)^2 = K := by
    obtain ⟨hz, hr, -, hd⟩ := (hx i ω).2 M ((le_max_left ..).trans hM)
    rw [hz] at hd
    rw [w, T.dist_u_o (bound_dilate T.bf _) _ _ _ hr, hd]
  have e M (hM : max a b ≤ M) :
      T.measured t i n M = P.μ i n (fun ω => d M ω ^ 2) - K := by
    rw [← (P.μ i n).const K, ← Mean.sub]
    apply (P.μ i n).congr
    intro ω
    rw [← k ω M hM]
    rfl
  have bd ω M (hM : max a b ≤ M) : d M ω ≤ √K + dist T.y 0 := by
    rw [← k ω M hM, Real.sqrt_sq dist_nonneg, ← T.dist_v_o T.by' ω M,
      dist_comm (T.v ..)]
    exact dist_triangle ..
  have bounded M (hM : max a b ≤ M) : HasBound (fun ω => d M ω ^ 2) :=
    .of_le (fun _ => sq_nonneg _) (fun ω => pow_le_pow_left₀ dist_nonneg (bd ω M hM) 2)
  intro M hM M' hM' hle
  rw [e _ hM, e _ hM']
  apply sub_le_sub_right
  apply Mean.mono _ (bounded _ hM') (bounded _ hM)
  intro ω
  apply pow_le_pow_left₀ dist_nonneg
  refine Moves.dist_anti ?_ ?_ (bd ω) hM hM' hle
  · obtain ⟨c, hc⟩ := (hx i ω).1
    refine ⟨c, fun r s hr hs => ?_⟩
    unfold w u
    rw [LMS.dist_mul_right]
    exact hc r s ((le_max_left ..).trans hr) ((le_max_left ..).trans hs)
  · obtain ⟨c, hc⟩ := (he i ω).1
    refine ⟨c, fun r s hr hs => ?_⟩
    unfold Test.v
    rw [LMS.dist_act, LMS.dist_mul_right]
    exact hc r s ((le_max_right ..).trans hr) ((le_max_right ..).trans hs)

def systemScore (t : ℝ) (i : I) : ℝ :=
  dist (S.solar i (dilate t (T.U i))) (S.solar i (T.V T.y i)) ^ 2 -
    dist (S.solar i (dilate t (T.U i))) 0 ^ 2

theorem measured_tends {t z} (ht : 0 ≤ t) (hz : 1 ≤ z) (i : I) :
    Tendsto (fun r => T.measured t i r.2 (tempo z r)) P.V.f (𝓝 (T.systemScore t i)) := by
  apply review _ hz (T.measured_anti ht i)
  refine (((S.D i).mean (T.link_w i ht) (T.link_y i)).sub
    ((S.D i).mean (T.link_w i ht) (T.link_o i))).congr ?_
  intro r
  exact (Mean.sub ..).symm

def fee (t z : ℝ) (r : Tick) : ℝ :=
  -(1 / (2*t) * ∑ i, T.measured t i r.2 (tempo z r))

def systemFee (t : ℝ) : ℝ :=
  -(1 / (2*t) * ∑ i, T.systemScore t i)

def price : ℝ :=
  ∑ i, (S.solar i).J (T.U i) (S.solar i (T.V T.y i))

theorem fee_tends {t z} (ht : 0 ≤ t) (hz : 1 ≤ z) :
    Tendsto (T.fee t z) P.V.f (𝓝 (T.systemFee t)) :=
  ((tendsto_finsetSum _ (fun i _ => T.measured_tends ht hz i)).const_mul _).neg

theorem systemFee_tends [JTheory.{0}] :
    Tendsto T.systemFee atTop (𝓝 T.price) := by
  refine (tendsto_finsetSum Finset.univ
    (fun i _ => (S.solar i).laws.J_seq (T.U i) (S.solar i (T.V T.y i)))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [systemFee, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [systemScore, Solar.dist_zero, dist_dilate_zero _ ht]
  ring

end Test
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
