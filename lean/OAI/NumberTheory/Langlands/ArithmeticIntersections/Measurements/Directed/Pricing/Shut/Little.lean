module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Secant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Tab

/-!
# Shut via finite linear combination and low-rank error
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}

lemma Shut.of_sum_error {A B : Rack I C H} {f err : Arr A.obj B.obj} {z}
    {J : Type} [Finite J] {g : J → Arr A.obj B.obj}
    (s : w.Safe A B f)
    (e : ∀ᶠ i in w.t.fl, f i = (∑ᶠ j, g j i) + err i)
    (h : ∀ j, Shut w A B (g j) z)
    {r : I → ℝ} {a}
    (rank : ∀ᶠ i in w.t.fl, Through w.k (err i) (r i))
    (b : ExpBound w.t r A.energy a) (neg : a < 0) :
    Shut w A B f z := by
  have sum := Shut.finsum (safe_zero s.src s.tgt s.balance) h
  have u : w.Safe A B err :=
    (sum.safe.neg.add s).congr (e.mono fun i hi => by
      rw [Pi.add_apply, Pi.neg_apply, hi, neg_add_cancel_left])
  have er : Shut w A B err z := ⟨u,(w.zero_of_cut u rank b neg z).le⟩
  exact (sum.add er).eq (e.mono fun _ => Eq.symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
