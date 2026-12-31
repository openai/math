module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Offer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Secant

/-!
# The two simple cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
variable {L : Label I}

lemma World.rank_cut_many (w : World I C H)
    {A B : Rack I C H} {f} (s : w.Safe A B f)
    {r : I → ℝ} {a b}
    (rank : ∀ᶠ i in w.t.fl, ∃ g : L i → Mor (A.obj i) (B.obj i),
      f i = (∑ᶠ l, g l) ∧ ∀ l, Through w.k (g l) (r i))
    (small : Small w.t L a) (bound : ExpBound w.t r A.energy b)
    {z} (pos : 0 < w.b.call A B f z) :
    0 ≤ a+b := by
  have e := small.bound.mul bound
  rw [zero_add] at e
  refine w.rank_cut s ?_ e pos
  filter_upwards [rank] with i hi
  obtain ⟨_,eq,h⟩ := hi
  rw [eq]
  exact Through.finsum h

namespace Offer

private lemma rate_lower {x y : Offer C H L} (hx : x.Legal w.t w.k) (hy : y.Legal w.t w.k)
    {a z} (s : Small w.t L a) (win : (x.pair y).Win w z) :
    0 ≤ a+x.rate := by
  let f (i) := w.k.rank (x.tgt.obj i)*w.k.rank (y.src.obj i)
  have b : ExpBound w.t f (x.pair y).src.energy x.rate := by
    have e := (hx.tgt.healthy.sized.expBound.by_rate hx.rate).mul hy.src.healthy.sized.expBound
    rwa [zero_add,add_zero] at e
  refine w.rank_cut_many ((hx.pair hy).safe win.balance) ?_ s b win.pos
  exact .of_forall fun i => ⟨_,rfl,fun _ => (through_tgt ..).tensor (through_src ..)⟩

lemma rate_bound {x y : Offer C H L} (hx : x.Legal w.t w.k) (hy : y.Legal w.t w.k)
    {a z} (s : Small w.t L a) (win : (x.pair y).Win w z) :
    |x.rate| ≤ a := by
  have l := rate_lower hx hy s win
  have u := rate_lower hy hx s ((twin_comm hx hy).win (hx.pair hy) (hy.pair hx) win)
  have e : x.rate + y.rate = 0 := (hx.pair hy).toValid.rate_zero win.balance
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Offer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
