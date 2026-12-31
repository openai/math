module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Sheet.Recovery
public import OAI.NumberTheory.Langlands.BlochKato.Joint.Price
public import OAI.NumberTheory.Langlands.BlochKato.Joint.Lot.Rubric

/-!
# The joint bound on sheets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Sheet

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (W : Sheet L) (d : Bool → Degree L)

/-- Both marginal relaxations. -/
def Matched := ∀ i, (W.lot i).Extension (d i)

def deficit (i a b) := price (d i) (d (!i)) a b - W.H i a b

def target (i a b) :=
  b * (W.A i).A a + a * (W.A (!i)).A b - rk (⊤ : L)*a*b

lemma deficit_flip (i a b) : W.deficit d i a b = W.deficit d (!i) b a := by
  rw [deficit,deficit,W.H_flip,price.flip,Bool.not_not]

namespace Matched

variable [Degree.EnergyAPI.{0}] {W d} {x : ℝ} (m : W.Matched d) (h : W.Sunny x)

omit [Degree.EnergyAPI] in
lemma _root_.OAI.NumberTheory.Langlands.BlochKato.Joint.Sheet.Sunny.match_exists (h : W.Sunny x) : ∃ d, W.Matched d :=
  Classical.axiomOfChoice (fun i => (W.lot i).lift (h.axis i).zero)

include m h

lemma l2 (i) : (d i).hn.L2 := (m i).l2 (h.axis i)

private lemma horizontal (i b) : Monotone (fun a => W.deficit d i a b) := by
  let J a := price (d i) (d (!i)) a b
  have c : Continuous J := price.cont (m.l2 h _) (m.l2 h _) b
  intro u v uv
  have est := mesh (H := fun a => W.H i a b) uv (continuous_const (y := 0))
    (fun a t => J (a+t)) (fun _ => c.comp (continuous_const.add continuous_id')) 0
  simp only [zero_mul,add_zero,mul_zero,zero_add,sub_add_cancel,
    intervalIntegral.integral_zero] at est
  change J u - W.H i u b ≤ J v - W.H i v b
  suffices W.H i v b - W.H i u b ≤ J v - J u by linarith
  exact est fun t p pos _ _ => h.mild.horizontal i t b pos.le
    (fun _ left right => price.secant (m.l2 h _) (m.l2 h _)
      ((m (!i)).le right.good) ((m i).sight left) pos.le)

lemma mono (i) {a b u v} (au : a ≤ u) (bv : b ≤ v) :
    W.deficit d i a b ≤ W.deficit d i u v := by
  refine (m.horizontal h i b au).trans ?_
  dsimp
  rw [W.deficit_flip _ i,W.deficit_flip _ i]
  exact m.horizontal h _ _ bv

lemma nonneg (a b) : 0 ≤ W.deficit d false a b := by
  have e := h.mild.vanish.neg
  rw [neg_zero] at e
  apply le_of_tendsto e
  filter_upwards [eventually_le_atBot a, eventually_le_atBot b] with t u v
  refine le_trans ?_ (m.mono h _ u v)
  exact neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_left (price.nonneg ..))

lemma priced :
    Tendsto (fun p : ℝ × ℝ => price (d false) (d true) p.1 p.2 - W.target false p.1 p.2)
      atTop (𝓝 ((d false).hn.pair (d true).hn)) := by
  simpa only [(m false).call,(m true).call,target,A,Bool.not_false]
    using price.limit (m.l2 h false) (m.l2 h true)

lemma diagonal :
    Tendsto (fun t => W.deficit d false t t) atTop
      (𝓝 ((d false).hn.pair (d true).hn - x)) := by
  have dr : Tendsto (fun t : ℝ => (t,t)) atTop atTop :=
    tendsto_atTop.mpr fun p => (eventually_ge_atTop (max p.1 p.2)).mono
      fun _ k => max_le_iff.mp k
  have v := ((((m.priced h).comp dr).sub h.limit).add (h.axis false).tail_lim).add
    (h.axis true).tail_lim
  rw [add_zero,add_zero] at v
  refine v.congr fun t => ?_
  simp only [Function.comp_apply,deficit,target,diag,R,Call.L,Bool.not_false]
  ring

lemma upper (a b) : W.deficit d false a b ≤ (d false).hn.pair (d true).hn - x := by
  apply ge_of_tendsto (m.diagonal h)
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b] with t u v
  exact m.mono h _ u v

lemma total_le : x ≤ (d false).hn.pair (d true).hn :=
  sub_nonneg.mp ((m.nonneg h 0 0).trans (m.upper h ..))

lemma limit :
    Tendsto (fun p : ℝ × ℝ => W.deficit d false p.1 p.2) atTop
      (𝓝 ((d false).hn.pair (d true).hn - x)) := by
  apply tendsto_order.2
  constructor
  · intro v e
    obtain ⟨t,b⟩ := ((m.diagonal h).eventually (lt_mem_nhds e)).exists
    filter_upwards [eventually_ge_atTop (t,t)] with p g
    exact b.trans_le (m.mono h _ g.1 g.2)
  · exact fun _ e => Eventually.of_forall fun _ => (m.upper h ..).trans_lt e

theorem expansion :
    Tendsto (fun p : ℝ × ℝ => W.H false p.1 p.2 - W.target false p.1 p.2)
      atTop (𝓝 x) := by
  simpa only [deficit,Bool.not_false,sub_sub_sub_cancel_left,sub_sub_cancel]
    using (m.priced h).sub (m.limit h)

theorem equality : x = (d false).hn.pair (d true).hn ↔
    ∀ a b, W.H false a b = price (d false) (d true) a b := by
  constructor
  · intro e a b
    have n := m.upper h a b
    rw [← e,sub_self] at n
    exact (sub_eq_zero.mp (n.antisymm (m.nonneg h a b))).symm
  · intro f
    symm
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique (m.diagonal h)
      (tendsto_const_nhds.congr fun _ => by simp [deficit,f])

end Matched
end Sheet
end OAI.NumberTheory.Langlands.BlochKato.Joint
