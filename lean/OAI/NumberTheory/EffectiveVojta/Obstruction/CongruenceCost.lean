module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.CostTransfer
public import OAI.NumberTheory.ABC.Cost.MarkedTensor
import OAI.NumberTheory.ABC.Cost.MarkedTools

/-!
# Local pullback and transfer for marked tensors

A marked tensor of length `m` is a stack, indexed by the marked position, of
tensor products with `m - 1` copies of `U` and one copy of `C`. Local pullback
bounds its price even when `U` vanishes. Congruence transfer lets us vary `C`,
provided the total height of the copies of `U` is small. This last requirement
is important because `m` can grow exponentially in the governing parameter.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Real (exp log)

variable {K X : Type} [Field K] [Finite X]
variable {L : Layout Plane X} {M : Plane}

/-- If the distinguished factor can optionally be pulled from `U`,
controlled locally at `M`, pay for just `m` copies of `U`. -/
public lemma markedTensor_pull
    (H : ColdPrice K) (m : ℕ) (U C : X → K) (f : Bool × X → X)
    (hf : ((Layout.atom M Bool).prod L).Local L f)
    (hU : ∀ x, U x = U (f (false, x)))
    (hC : ∀ x, C x = U (f (true, x))) :
    H.val (wave L M m) (markedTensor m U C) ≤ m • H.val L U := by
  by_cases hu : U = 0
  · have : markedTensor m U C = 0 := by
      funext ⟨k, x⟩
      rw [markedTensor_eq_mul_prod_erase, hC, hu, Pi.zero_apply, zero_mul, Pi.zero_apply]
    rw [this, H.val_zero]
    exact bot_le
  rw [H.val_eq_real _ hu, ← WithBot.coe_nsmul, nsmul_eq_mul]
  exact markedTensor_price_le H m L M U U C f hf hU hC

variable [NumberField K]

local notation "up" => Int.castRingHom K

/-- Transfer for marked tensors, varying the distinguished factor. -/
public theorem transfer_markedTensor {H : ColdPrice K} (menu : HeightPrice.Menu H)
    {s : Finset Plane} (hL : L.supp ⊆ s) (hM : M ∈ s)
    {ζ h : ℝ} (hζ : 0 < ζ) (hζ' : 2 * ζ ≤ 1) (hh : 0 ≤ h)
    {m : ℕ} (hsize : 16 + 8 * log (Nat.card (Fin m × (Fin m → X))) ≤ ζ * h)
    (U : X → ℤ)
    {e : ℝ} (he : 0 ≤ e) (hU : ∀ x, |(U x : ℝ)| ≤ exp e) (hme : m * e ≤ ζ * h / 4)
    {I : Type} [Fintype I] [Nonempty I]
    (d : I → ℤ) (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (C : X → ℤ) (V : I → X → ℤ)
    (habv : ∀ x, |(C x : ℝ)| ≤ exp (4 * h))
    (hgain : ∀ x, |(C x : ℝ)| ≤ exp (log |(↑(∏ i, d i) : ℝ)| - 3 * ζ * h / 4))
    (hcongr : ∀ i x, d i ∣ C x - V i x)
    {cost : WithBot ℝ}
    (hcost : ∀ i, H.val (wave L M m) (markedTensor m (up ∘ U) (up ∘ V i)) ≤ cost) :
    H.val (wave L M m) (markedTensor m (up ∘ U) (up ∘ C)) ≤
      cost + ↑((Flat.width s + 1) * 300 / (2 * ζ)) := by
  have size {c : ℝ} (hC : ∀ x, |(C x : ℝ)| ≤ exp c) (z) :
      |(↑(markedTensor m U C z) : ℝ)| ≤ exp (c + m * e) := by
    change AbsoluteValue.abs ((Int.castRingHom ℝ ∘ markedTensor m U C) z) ≤ _
    rw [markedTensor_map]
    exact markedTensor_abv m he hU hC z
  rw [← markedTensor_map]
  refine transfer menu ⟨_, hM⟩ (wave_supp m hL hM) hζ hζ' hsize d hd
    (markedTensor m U C) (fun i => markedTensor m U (V i)) ?_ ?_ ?_ ?_
  · intro z
    refine (size habv z).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hme, mul_le_mul_of_nonneg_right hζ' hh, hh]
  · intro z
    exact (size hgain z).trans (Real.exp_le_exp.mpr (by linarith only [hme]))
  · rintro i ⟨k, x⟩
    rw [markedTensor_eq_mul_prod_erase, markedTensor_eq_mul_prod_erase, ← sub_mul]
    exact dvd_mul_of_dvd_left (hcongr i _) _
  · intro i
    rw [markedTensor_map]
    exact hcost i

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
