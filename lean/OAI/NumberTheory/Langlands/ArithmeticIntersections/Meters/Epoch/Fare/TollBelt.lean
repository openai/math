module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.TollRow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Wind

/-!
# Fare repetition
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Measurements Filter
open scoped Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
variable {X : ℕ → Type} [∀ s, Finite (X s)]

namespace Epoch

lemma Fare.echo (I : Type) [Finite I] {x y : r.Clip X} {d}
    (h : Fare x y d) : Fare (echo I x) (echo I y) (Nat.card I * d) := by
  let := Fintype.ofFinite I
  rw [show Nat.card I * d = ∑ _ : I, d by simp [Nat.card_eq_fintype_card]]
  exact fun s => Cuts.Toll.pack (fun _ => h s)

lemma Fare.belt {D : Type} [Finite D] (B : Belt D) (X : Lab finiteKit)
    {x y : D → r.Clip (fun _ => X)} {v : D → ℝ}
    (h : ∀ d, Fare (x d) (y d) (v d)) :
    Adder (belt B X x) (belt B X y) (∑ᶠ d, (B.spool d).rate * v d) := by
  let := Fintype.ofFinite D
  rw [finsum_eq_sum_of_fintype]
  refine ⟨fun s => ∑ d, Nat.card ((B.spool d).index s) * v d, ?_, ?_⟩
  · refine (tendsto_finsetSum _ (fun d _ => (B.spool d).tends.mul_const (v d))).congr fun s => ?_
    simp only [norming, div_mul_eq_mul_div, Finset.sum_div]
  · intro s
    unfold Epoch.belt pull family
    apply Cuts.Toll.pull
    exact .pack (fun d => Fare.echo ((B.spool d).index s) (h d) s)

end Epoch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
