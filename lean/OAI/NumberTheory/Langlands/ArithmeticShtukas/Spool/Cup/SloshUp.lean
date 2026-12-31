module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup.SipRate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup.Taste
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup.Pack

/-! A hot window provides housing. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup

open Filter
open scoped Classical

open ArithmeticIntersections

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

variable {B : Base} [B.Regular] [B.R.GroupingEval]
variable {c : Cup G} {m : PrimeMotion B.P G}

variable {M : Type} {E : GField} {z : M → TimeGroup G} {l : Filter M}
variable {t : Request M (Cell E)} {k : KernelSource B.R G}

private theorem find_hut (horizon : m.Horizon)
    (cont : ∀ p ∈ m.retained, Continuous (m.h p))
    (late : Tendsto (fun a => (z a).1.toAdd) l atTop)
    (hs : c.Sloshes m z t) (flow : c.Flows m k E)
    {e : ℝ} (he : e ≤ 1) (full : c.Full e)
    {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : c.poured.mass ≤ w)
    (cost : n * c.poured.mass ≤ (1 + 4*e) * w)
    (gain : (1 + e) * w ≤ n * ((1-e) * c.poured.mass)) :
    ∃ b : Fin n → M, Hut (posts B) z t l k e w c.poured b := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨b,hb,sep⟩ := pack hs n
  refine ⟨b,hb,hw,cost,?_⟩
  filter_upwards [c.eventually_sip k (c.mass_pos.trans_le hw)] with f sip
  filter_upwards [eventually_all.mpr (fun i => safe hs late (b i)),
    eventually_all.mpr (fun i => supply E horizon cont he full (z (b i)) late)]
    with a win H
  choose F hit mass using H
  let D := Finset.univ.biUnion F
  have lbl : ∀ j ∈ D, ∃ i, c.Hit m (z (b i)) (z a) j := by
    intro j h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact ⟨i, hit i j hi⟩
  choose! id h using lbl
  refine ⟨⟨D, c.due (z a), id⟩, ?_, ?_, ?_⟩
  · intro j hj
    exact (win _ _ (h j hj)).2
  · change _ ≤ ∑ j ∈ D, (posts B j).weight * Arith.width 0 (c.due (z a) j)
    have no : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint F := by
      intro i _ k _ ne
      exact Finset.disjoint_left.mpr fun {j} h1 h2 => ne (sep (hit i j h1) (hit k j h2))
    unfold D
    simp only [Arith.width, sub_zero, max_eq_left (c.due_pos _ _).le]
    rw [Finset.sum_biUnion no]
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => mass i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_left_comm (n : ℝ), mul_comm w, mul_left_comm (1+e)]
    exact mul_le_mul_of_nonneg_left gain (z a).scale_pos.le
  · intro j hj
    exact flow hw sip (win _ _ (h j hj)).1

theorem slosh_housing (horizon : m.Horizon)
    (cont : ∀ p ∈ m.retained, Continuous (m.h p))
    (late : Tendsto (fun a => (z a).1.toAdd) l atTop)
    (get : ∀ (e : ℝ), 0 < e → e ≤ 1 / 10 →
      ∃ c : Cup G, c.Full e ∧ c.Sloshes m z t ∧ c.Flows m k E) :
    Housing (posts B) z t l k := by
  intro e he e10
  obtain ⟨c, full, hs, flow⟩ := get e he e10
  have ep : 0 < 1+4*e := by positivity
  rw [frequently_atTop]
  intro v
  obtain ⟨n,h⟩ := exists_nat_gt
    ((1+4*e) * max c.poured.mass v / c.poured.mass)
  let w : ℝ := (n:ℝ)*c.poured.mass / (1+4*e)
  have le : max c.poured.mass v ≤ w :=
    (le_div_iff₀' ep).mpr ((div_lt_iff₀ c.mass_pos).mp h).le
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp le
  have wp := c.mass_pos.trans_le h₁
  have hn : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (div_nonneg
    (mul_nonneg ep.le (le_max_of_le_left c.mass_pos.le)) c.mass_pos.le) h)
  have cost : (1+4*e)*w = n*c.poured.mass := mul_div_cancel₀ _ ep.ne'
  refine ⟨w,h₂,_,_,find_hut horizon cont late hs flow (by linarith) full hn h₁ cost.ge ?_⟩
  rw [mul_left_comm (n : ℝ), ← cost, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) wp.le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup
