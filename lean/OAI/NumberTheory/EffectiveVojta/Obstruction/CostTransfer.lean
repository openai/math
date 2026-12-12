module

public import OAI.NumberTheory.ABC.HeightPrice.Spec
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-!
# Transferring price bounds along congruences

Apply the height-price menu directly to the prescribed tensor. Pairwise
coprimality ensures that at each finite place, at most one modulus contributes
to the valuation of their product. The upper bound may be `⊥`, so that
vanishing of every comparison tensor implies vanishing of the given tensor.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)

variable {K I X : Type} [Field K] [NumberField K] [Finite X] [Fintype I] [Nonempty I]

/-- At most one nonunit factor per finite place. -/
private lemma abv_prod {d : I → ℤ} (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (w : FinPlace K) :
    ∃ i, w.abv (↑(∏ j, d j)) = w.abv (d i) := by
  -- Choose a nonunit if available, arbitrary index otherwise.
  let p (j : I) := (d j : 𝓞 K) ∈ w.asIdeal
  let i := Classical.epsilon p
  rw [Int.cast_prod, map_prod]
  refine ⟨i, Fintype.prod_eq_single i (fun j hj => ?_)⟩
  rw [← map_intCast (algebraMap (𝓞 K) K)]
  refine (w.abv_eq_one_iff _).mpr (fun h => ?_)
  have hi : p i := Classical.epsilon_spec (p := p) ⟨j, h⟩
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem (hd hj).intCast h hi

/-- Transfer from `V` to `U` at fixed toll, using the coprime family `d`.

Use `ζ` so the saving hypothesis asks for `ζ * h / 2`, while charging
a toll with denominator *twice* `ζ`. This uses the menu at height `h / 2`,
allowing entries up to `exp (5 * h)`. -/
public theorem transfer {H : ColdPrice K} (menu : HeightPrice.Menu H)
    {s : Finset Plane} {L : Layout Plane X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {ζ h : ℝ} (hζ : 0 < ζ) (hζ' : 2 * ζ ≤ 1)
    (hsize : 16 + 8 * log (Nat.card X) ≤ ζ * h)
    (d : I → ℤ) (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (U : X → ℤ) (V : I → X → ℤ)
    (habv : ∀ x, |(U x : ℝ)| ≤ exp (5 * h))
    (hgain : ∀ x, |(U x : ℝ)| ≤ exp (log |(↑(∏ i, d i) : ℝ)| - ζ * h / 2))
    (hcongr : ∀ i x, d i ∣ U x - V i x)
    {cost : WithBot ℝ} (hcost : ∀ i, H.val L (Int.castRingHom K ∘ V i) ≤ cost) :
    H.val L (Int.castRingHom K ∘ U) ≤ cost + ↑((Flat.width s + 1) * 300 / (2 * ζ)) := by
  let fee := (Flat.width s + 1) * 300 / (2 * ζ)
  apply WithBot.forall_le_coe_iff_le.mp
  intro a
  rw [← sub_add_cancel a fee]
  intro hstep
  rw [WithBot.coe_add, WithBot.add_le_add_iff_right WithBot.coe_ne_bot] at hstep

  let M := ∏ i, d i
  -- Menu allowance: log|M|_v, minus the guaranteed saving at infinity.
  refine menu (h := h / 2) hs hL (by positivity) hζ' ?_ ?_
    ((Gauge.light_log (M : K)).add (Gauge.light_arch (-(ζ * h / 2)))) ?_ ?_ ?_
  · linarith only [hsize, Real.log_natCast_nonneg (Nat.card X)]
  · linarith only [hsize]
  · rw [Gauge.mean_add (Gauge.light_log _) (Gauge.light_arch _),
      Gauge.product_formula, Gauge.mean_arch]
    exact le_of_eq (by ring)
  · intro v x
    change v.abv (U x) ≤ _
    cases v with
    | inf w =>
      rw [Gauge.arch_eq (by simp)]
      change w (U x) ≤ _
      rw [w.map_intCast, Int.norm_eq_abs, show 10 * (h / 2) = 5 * h by ring]
      exact habv x
    | fin w =>
      rw [Gauge.arch_eq_zero (by simp), Real.exp_zero]
      exact (Place.isNonarchimedean _ (by simp)).apply_intCast_le_one (by simp) (by simp) (by simp)
  · intro v
    cases v with
    | inf w =>
      refine ⟨0, by simp, fun x => ?_⟩
      rw [sub_zero, Gauge.arch_eq (by simp)]
      change w (U x) ≤ exp (log (w M) - ζ * h / 2)
      simp only [w.map_intCast, Int.norm_eq_abs]
      exact hgain x
    | fin w =>
      obtain ⟨i, hi⟩ := abv_prod hd w
      refine ⟨_, (hcost i).trans hstep, fun x => ?_⟩
      rw [Gauge.arch_eq_zero (by simp), add_zero]
      obtain ⟨z, hz⟩ := hcongr i x
      refine le_trans ?_ (Real.le_exp_log _)
      change (Place.fin w).abv ((U x : K) - V i x) ≤ w.abv M
      rw [← Int.cast_sub, hz, Int.cast_mul, map_mul, hi]
      exact mul_le_of_le_one_right ((Place.fin w).abv.nonneg _)
        ((Place.isNonarchimedean _ (by simp)).apply_intCast_le_one (by simp) (by simp) (by simp))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
