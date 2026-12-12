module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Polynomial
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.BaseChange

/-!
# Polynomial degeneration after extension of scalars
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw Obj)

variable {S K : Type} [Field K] {W : Finset S → ℝ}

/-- Specialization inequality. If over an infinite extension a
polynomial family of restrictions of `T` specializes to `U`
(restriction relation not assumed to hold at the limit), then
the price of `U` is at most the price of `T`. -/
public theorem val_specialize (p : Price W (trivAV K))
    {E : Type} [Field E] [Infinite E] (σ : K →+* E)
    {X Y : Type} [Finite X] [Finite Y]
    (L : Layout S X) (T : X → K)
    (M : Layout S Y) (U : Y → K)
    (f : Y → Polynomial E)
    (hf : ∀ t : E, t ≠ 0 → L.Res (σ ∘ T) M (fun y => (f y).eval t))
    (hz : ∀ y, (f y).eval 0 = σ (U y)) :
    p.val M U ≤ p.val L T := by
  by_cases hU : U = 0
  · rw [p.val_eq_bot.mpr hU]
    exact bot_le

  obtain ⟨F, _, τ, hn, _⟩ := exists_big E
  let ι := τ.comp σ
  let t := Obj.base ι (Raw.of L T).obj
  let u := Obj.base ι (Raw.of M U).obj
  obtain ⟨q, hq⟩ := p.toRates.2.lift ι hn
  have hu : u ≠ 0 := (Obj.base_eq_zero ..).not.mpr (Raw.obj_ne.mpr hU)
  have hz' : (fun y => ((f y).map τ).eval 0) = ι ∘ U := by
    rw [← map_zero τ]
    funext y
    rw [Polynomial.eval_map_apply, hz]
    rfl
  have h : t ≠ 0 ∧ q u ≤ q t := by
    have step : {z : F | t.Res (Raw.of M (fun y => ((f y).map τ).eval z)).obj}.Infinite := by
      apply ((Set.finite_singleton 0).infinite_compl.image τ.injective.injOn).mono
      rintro _ ⟨z, hz, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.eval_map_apply]
      exact (hf z hz).hom τ
    have hpoly := SpectralPrice.polynomial_curve q t M (fun y => (f y).map τ) step
    rw [hz'] at hpoly
    exact hpoly hu
  have hT : T ≠ 0 := Raw.obj_ne.mp ((Obj.base_eq_zero ..).not.mp h.1)
  have h' := h.2
  unfold u t at h'
  rw [hq, hq, toRates_apply, toRates_apply,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at h'
  rw [p.val_eq_real _ hU, p.val_eq_real _ hT,
    WithBot.coe_le_coe]
  exact h'

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
