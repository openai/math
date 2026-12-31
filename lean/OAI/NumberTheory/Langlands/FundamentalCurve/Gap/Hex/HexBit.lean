module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Hex.HexWire
import OAI.NumberTheory.Langlands.Recording.WireCost

/-!
# Random commutator masks
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators

namespace Hex

open bipro Recording
open scoped Ac

open scoped BigOperators

variable {I : Type*}

def shift (d : I → Bool) : Equiv.Perm (I → Bool) :=
  have h : Function.Involutive (fun x i => xor (d i) (x i)) := fun _ => funext fun _ => by simp
  h.toPerm

def tilt (x : I → Bool) : Equiv.Perm (I → Z) :=
  have h : Function.Involutive (fun (u : I → Z) i => if x i then -u i else u i) :=
    fun _ => funext fun i => by dsimp; split <;> simp
  h.toPerm

variable [Fintype I] {S : Type*} [Finite S]
  {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {X : S → C} (F : Score (Sb (bipro X)))
  (p : S → Equiv.Perm I) (d : I → Bool)

def linear (u : I → Z) (x : I → Bool) := ∑ i, if x i then u i else 0

theorem diff (u : I → Z) (x : I → Bool) :
    linear u (shift d x) - linear u x = linear (tilt x u) d := by
  rw [linear, linear, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if xor (d i) (x i) then _ else _) - _ =
    if d i then (if x i then -u i else u i) else 0
  cases d i <;> cases x i <;> simp

def routed (u : I → Z) (s : S) := linear u (d ∘ p s)

set_option backward.isDefEq.respectTransparency.types false in
theorem shift_cost (h : F.L2) :
    wireCost F (fun s => shift (d ∘ p s)) ≤ 2 * bitCost F p := by
  have e (s : S) : shift (d ∘ p s) = (bit (p s))⁻¹ * (shift d * bit (p s)) := by
    ext x i
    simp [shift]
  simp_rw [e]
  refine (wireCost_mul F h ..).trans ((add_le_add le_rfl (wireCost_mul F h ..)).trans ?_)
  rw [wireCost_inv, wireCost_const, zero_add, two_mul]
  exact le_rfl

theorem rms_price [DecidableEq I] (h : F.L2) :
    𝔼 u, price F (routed p d u) ^ 2 ≤ (4 * bitCost F p) ^ 2 := by
  calc
    _ = 𝔼 x : I → Bool, 𝔼 u, price F (routed p d u) ^ 2 := by simp
    _ = 𝔼 x, 𝔼 u, price F (routed p d (tilt x u)) ^ 2 :=
      Finset.expect_congr rfl fun x _ => (Fintype.expect_equiv (tilt x) _ _ (fun _ => rfl)).symm
    _ ≤ _ := by
      rw [Finset.expect_comm]
      refine Finset.expect_le Finset.univ_nonempty ?_
      intro u _
      have a := commutator_cost F h (fun s => shift (d ∘ p s)) (fun _ => rfl) (linear u)
      simp_rw [diff] at a
      refine a.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) (wireCost_nonneg ..)) ?_ _)
      linarith [shift_cost F p d h]

omit [Finite S] in
theorem routed_add (u v : I → Z) :
    routed p d (u+v) = routed p d u + routed p d v := by
  funext s
  simp only [Pi.add_apply, routed, linear, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

omit [Finite S] in
@[simp] theorem routed_zero : routed p d 0 = 0 := by
  funext s
  simp [routed,linear]

theorem price_routed (h : F.L2) (u : I → Z) :
    price F (routed p d u) ≤ 8 * bitCost F p := by
  classical
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (wireCost_nonneg ..))
  calc
    _ ≤ 𝔼 v, 2 * (price F (routed p d (u-v)) ^ 2 + price F (routed p d v) ^ 2) := by
      refine Finset.le_expect Finset.univ_nonempty fun v _ => ?_
      have a := price_add F h (routed p d (u-v)) (routed p d v)
      rw [← routed_add, sub_add_cancel] at a
      exact (pow_le_pow_left₀ (price_nonneg ..) a 2).trans
        (by nlinarith [sq_nonneg (price F (routed p d (u-v)) - price F (routed p d v))])
    _ ≤ _ := by
      rw [← Finset.mul_expect, Finset.expect_add_distrib, Fintype.expect_equiv (Equiv.subLeft u)
        (fun v => price F (routed p d (u-v)) ^ 2) (fun v => price F (routed p d v) ^ 2) (fun _ => rfl)]
      linarith [rms_price F p d h]

variable {D : Type*} [Fintype D] (label : D → I → Bool)

def phaseCode (u : D → I → Z) : S → Z := ∑ k, routed p (label k) (u k)

omit [Finite S] in
theorem phaseCode_add (u v : D → I → Z) :
    phaseCode p label (u+v) = phaseCode p label u + phaseCode p label v := by
  simp [phaseCode, routed_add, Finset.sum_add_distrib]

omit [Finite S] in
theorem phaseCode_unit (k : D) (i : I) :
    ∃ u, phaseCode p label u = fun s => if label k (p s i) then 1 else 0 := by
  classical
  refine ⟨fun j => if j=k then (fun t => if t=i then 1 else 0) else 0, ?_⟩
  unfold phaseCode
  rw [Finset.sum_eq_single k]
  · funext s
    simp only [ite_true, routed, linear, Function.comp_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ ne; simp [ne]
    · simp
  · intro j _ ne; simp [ne]
  · simp

theorem price_phaseCode (h : F.L2) (u : D → I → Z) :
    price F (phaseCode p label u) ≤ Fintype.card D * (8 * bitCost F p) := by
  classical
  rw [phaseCode, ← Finset.card_univ]
  induction (Finset.univ : Finset D) using Finset.induction_on with
  | empty => simp
  | @insert _ _ hne ih =>
    rw [Finset.sum_insert hne, Finset.card_insert_of_notMem hne, Nat.cast_add, Nat.cast_one,
      add_comm _ (1:ℝ), add_mul, one_mul]
    exact (price_add F h ..).trans (add_le_add (price_routed F p _ h _) ih)

end Hex
end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
