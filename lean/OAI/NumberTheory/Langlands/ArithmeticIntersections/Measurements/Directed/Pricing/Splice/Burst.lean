module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Splice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Shut.Little

/-!
# Splicing with low rank error
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Splice

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
variable {U : Rack I C H} {L : Label I} {x y : Offer C H L}

lemma safe_diag (u : w.Valid U) (hx : x.Legal w.t w.k) (hy : y.Legal w.t w.k)
    (b : (x.pair y).Balance) :
    w.Safe (src x y U) (tgt x y U) (join x y (diag _ _)) := by
  let id : Offer C H L := ⟨⟨U,U,0,0⟩,fun _ _ => aid _⟩
  have i : id.Legal w.t w.k := Offer.legal_free
    ⟨u,u,by change Rate w.t (U.energy - U.energy) 0; rw [sub_self]; exact rate_zero _⟩
    (.of_forall fun _ _ => w.k.free_id _)
  have balance : ((x.pair id).pair y).Balance := by
    rw [Tray.balance_iff, Tray.delta_pair, Tray.delta_pair,
      Tray.balance_iff.mp (show id.Balance from rfl), add_zero]
    exact (Tray.delta_pair ..).symm.trans (Tray.balance_iff.mp b)
  exact (((hx.pair i).pair hy).safe balance).congr (.of_forall fun i => (join_diag _ _ _ _).symm)

/-- Decomposition of the identity thread, with low-rank error. -/
structure Covers (t : Timer I) (k : Kit C) (L : Label I) (U : I → C)
    {J : Type} (bin : J → Thread L U) (err : Thread L U) (T : ℝ) : Prop where
  identity : ∀ᶠ i in t.fl, ∀ l a,
    diag L U i l a = (∑ᶠ j, bin j i l a) + err i l a
  rank : ∀ᶠ i in t.fl, ∀ l a,
    Through k (err i l a) (k.rank (U i) * exp (-T*t.N i))

lemma burst (u : w.Valid U) (hx : x.Legal w.t w.k) (hy : y.Legal w.t w.k)
    {z} (win : (x.pair y).Win w z)
    {J : Type} [Finite J] {bin : J → Thread L U.obj} {err T}
    (pack : Covers w.t w.k L U.obj bin err T)
    {a} (small : Small w.t L a) (big : 2*a < T)
    (h : ∀ j, Bill w x y U (bin j) (z-(x.bill+y.bill)) 0) : False := by
  have uerr := u.healthy.sized.expBound.mul (exp_linear w.t (-T))
  rw [add_zero] at uerr
  have bound := small.bound.mul (small.bound.mul ((hx.src.healthy.sized.expBound.mul uerr).mul
    hy.src.healthy.sized.expBound))
  simp only [zero_add, add_zero] at bound
  have shut : Shut w (src x y U) (tgt x y U) (join x y (diag _ _)) (z-(x.bill+y.bill)) := by
    refine Shut.of_sum_error (err := join x y err) (safe_diag u hx hy win.balance)
      ?_ h ?_ bound (by linarith)
    · filter_upwards [pack.identity] with i hi
      rw [← join_finsum, ← join_add]
      exact join_congr x y hi
    · exact pack.rank.mono fun _ hi => Through.finsum fun _ => Through.finsum fun _ =>
        ((through_src ..).tensor (hi _ _)).tensor (through_src ..)
  have k := shut.le
  rw [call_diag x y u ((hx.pair hy).safe win.balance) shut.safe] at k
  exact not_lt_of_ge k (mul_pos u.mass_pos win.pos)

end Splice

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
