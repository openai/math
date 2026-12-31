module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.EN.CostDefs
public import OAI.NumberTheory.Langlands.LMS.Solar.Sun
import OAI.NumberTheory.Langlands.EN.Recession
import OAI.NumberTheory.Langlands.LMS.ArithMix
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarPatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.Degree.Prox
import OAI.NumberTheory.Langlands.ScoreCAT
import Mathlib.Data.EReal.Inv

/-!
# Recession inequality for flags in an arithmetic
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open LMS _root_.Filter _root_.Topology

variable [CompletionTheory.{0}]
  {R : Arith} [Coherent R] {V : Type} {p : V → R.Place}
  (s : ∀ i, Specialization (p i)) [∀ i, (s i).Good]
  {A : Row R.B} (hn : A.bdl.Neutral)

include hn in
/-- Height minus weighted specialization charges is convex.
Compare `MinBridge`; here we need it also without ambient. -/
public theorem budget_convex (hp : Pairwise fun i j => (p i).Coprime (p j)) :
    EN.CostConvex (fun i => (p i).weight) R.rowCost
      (fun i => (s i).solar.sunMap A) := by
  let := jTheory.{0}
  intro S z
  let D := minSetup s
  have ex (i) : ∃ w : ℕ → (p i).Lat A.bdl, Tendsto (fun n => (w n).pt) atTop (𝓝 (z i)) := by
    obtain ⟨y, hy, ht⟩ := mem_closure_iff_seq_limit.mp ((p i).denseRange_pt A (z i))
    choose w hw using hy
    exact ⟨w, by simpa only [hw]⟩
  choose w hw using ex
  apply ArithSetup.eGeoConvex_of_tendsto
    (D.tendsto_base S (r := fun n i => (w i n).pt) hw)
  intro n
  let u := fun i => w i n
  let C := (A.bdl.patch p u S).rep
  have bound : C.BoundedSlopes := hn.boundedSlopes.patch_form p u S
  have scale (x : R.generic A) (a : ℝ) :
      D.base S (fun i => (u i).pt) x ≤ ↑a ↔
        C.degree.cost (A.toScore x) ≤ ↑(A.dim * a) := by
    rw [EReal.coe_mul, ← EReal.div_le_iff_le_mul
        (EReal.coe_pos.mpr A.dim_pos) (EReal.coe_ne_top _),
      div_eq_mul_inv, mul_comm, ← EReal.coe_inv]
    unfold C
    rw [Bundle.cost_patch_solar s A u (hp.set_pairwise _)]
    apply Iff.of_eq
    apply congrArg (· ≤ (a : EReal))
    refine congrArg (fun t : ℝ => R.rowCost x - ↑t) (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg ((p i).weight * ·) (D.sunMap_J_eq (.loc i) x (u i).pt)
  intro x a hx y b hy t ht ht'
  apply (scale _ _).mpr
  rw [Row.toScore_interp]
  exact (C.degree.convex_cost ((C.boundedSlopes_iff_bounded.mp bound).l2)
    ((scale _ _).mp hx) ((scale _ _).mp hy) ht ht').trans_eq (by congr 1; ring)

include hn in
/-- Quantitative recession estimate, in probability units.
Also the height at twice the midpoint is finite here. -/
public theorem recession_bound
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    {x y : R.generic A} {a b : ℝ}
    (hx : R.rowCost x = a) (hy : R.rowCost y = b)
    (S : Finset V) (T : V → ℝ) (hT : ∀ i ∈ S, 0 < T i) :
    let Δ := fun i => dist x y ^ 2 -
      (dist ((s i).app (dilate (T i) x)) ((s i).app (dilate (T i) y)) / T i) ^ 2
    ∃ c : ℝ, R.rowCost (dilate 2 (interp x y (1 / 2))) = c ∧
      ∑ i ∈ S, (p i).weight * T i * Δ i ^ 2 ≤
        32 * (dist x 0 ^ 2 + dist y 0 ^ 2) * (a + b - c) := by
  intro Δ
  have hc : EN.CostConvex (fun i => (p i).weight) R.rowCost
      (fun i => (s i).solar.sunMap A) := budget_convex s hn hp
  let h := R.rowCost (interp x y (1 / 2))
  have nt : h ≠ ⊤ := ((hc.interp_budget hx.le hy.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) ∅ (fun _ => 0)).trans_lt (EReal.coe_lt_top _)).ne
  have e : ↑h.toReal = h := EReal.coe_toReal nt
    (EReal.bot_lt_zero.trans_le (R.rowCost_nonneg hn _)).ne'
  refine ⟨2 * h.toReal, ?_,
    hc.recession_bound hx.le hy.le e.le S (fun i _ => (p i).weight_pos.le) T hT⟩
  rw [R.rowCost_dilate (by norm_num), EReal.coe_mul, e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
