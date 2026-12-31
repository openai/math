module

public import OAI.NumberTheory.Langlands.NeutralSeed
public import OAI.NumberTheory.Langlands.SeedBounded
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.API
import OAI.NumberTheory.Langlands.NeutralSeed.NeutralSeedBound

/-!
# Separation in the form of Paper 4 from scalar seed (Paper 1)
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.UniformSeed

open Real Separation Filter

universe u
variable {H : ClassPred.{u}}

theorem neutralSeed (h : UniformSeed H) :
    ∃ c > 0, ∃ d₀ : ℕ,
      ∀ (C : Ac.{u}) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
        H C → NeutralSeed C c d₀ := by
  obtain ⟨b,bp,hb⟩ := h
  let r := min b 1
  have rp : 0 < r := lt_min bp one_pos
  have hr : r ≤ 1 := min_le_right ..
  have t : Tendsto (fun D : ℕ => r * √(log D)) atTop atTop :=
    ((tendsto_sqrt_atTop.comp tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop rp
  obtain ⟨d₀, hd⟩ := eventually_atTop.1 (hb.and (t.eventually (eventually_ge_atTop 2)))
  let c := r / 200
  have cp : 0 < c := by unfold c; positivity
  have co : 1 ≤ c⁻¹ := (one_le_inv₀ cp).mpr (by unfold c; linarith)
  refine ⟨c,cp,d₀,?_⟩
  intro C _ _ _ _ hc I _ hi Γ _ g _ a ha hs
  let s := √(log (Fintype.card I))
  have sp : 0 ≤ s := sqrt_nonneg _
  obtain ⟨hsu, h2 : 2 ≤ r*s⟩ := hd _ hi
  have fm := Nat.floor_le (show 0 ≤ r*s by linarith)
  have support := hsu ⌊r*s⌋₊ (Nat.floor_pos.mpr (by linarith))
    (fm.trans (mul_le_mul_of_nonneg_right (min_le_left ..) sp)) C hc
  obtain ⟨P,F,fg⟩ := support I Nat.card_eq_fintype_card Γ _ (sparse_floor ha hs)
    (fun j => (g j).mat)
  refine ⟨P,fg.pos,_,F,fun i => i, fun i j h => Nat.cast_le.mpr h, ?_, ?_, ?_⟩
  · intro i hi
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr hi).trans
      (fm.trans (mul_le_mul_of_nonneg_right (hr.trans co) sp))
  · intro j
    have h0 : 0 ≤ a j := zero_le_one.trans (ha j)
    exact NFlag.realLoss_cast (fg.loss j)
      ((Nat.floor_le h0).trans (le_mul_of_one_le_left h0 co))
  · rw [NFlag.realSwitch_cast]
    apply le_trans _ fg.rms
    change r / 200 * s ≤ _
    linarith [Nat.lt_floor_add_one (r*s)]

theorem seedBounded (h : UniformSeed H) :
    ∃ B : ℕ, ∀ (C : Ac.{u}) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      H C → SeedBounded C B := by
  obtain ⟨c,hc,d₀,h⟩ := h.neutralSeed
  obtain ⟨B,hB⟩ := NeutralSeed.toSeedBounded.{u} c hc d₀
  exact ⟨B, fun C _ _ _ _ hs => hB C (h C hs)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.UniformSeed
