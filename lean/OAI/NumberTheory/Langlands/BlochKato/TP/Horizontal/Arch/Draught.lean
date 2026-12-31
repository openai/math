module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Arch.Portico
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Pages
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Nano

/-!
# Draught for the REC reader at a finite place
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Arch

open Studio Aura Scale CX REC _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {S : Finset (Place ℚ)}

abbrev step (I : Batch) (n : ℕ) : HB I := HB.natScale ^ (n+1)

lemma step_mono : Monotone (step I) :=
  fun _ _ h => pow_le_pow_right₀ HB.natScale_ge_one (Nat.succ_le_succ h)

lemma tall (n : ℕ) (δ : ℝ) : HB.const I δ ≤ step I n := by
  refine le_trans ?_ (step_mono (Nat.zero_le n))
  rw [step, pow_one]
  apply ((HB.draw_const δ).le HB.draw_natScale).mpr
  exact uf_le ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop δ)).mono fun _ h _ => h)

lemma tall_one (n : ℕ) : 1 ≤ step I n := by
  simpa only [map_one] using tall (I := I) n 1

lemma tall_pico (n : ℕ) : 1 ≪ₚ step I n :=
  ⟨fun m => by simpa [nsmul_eq_mul] using tall (I := I) n m⟩

open scoped Classical

lemma level (other : ∃ v ∈ S, v ≠ Arc.archPin) :
    Draught I K S (glimpse S 0) (step I 6) where
  tall := tall 6
  level := seen S 0
  retained := by
    obtain ⟨v, hv, ne⟩ := other
    refine ⟨v, hv, fun x δ D hD h => le_trans (glimpse_anti S 0 x h) ?_⟩
    have nn : 0 ≤ HB.const I D :=
      (draw_zero.le (HB.draw_const _)).mpr
        (Eventually.of_forall fun _ _ => zero_le_one.trans hD)
    exact le_trans
      (sub_le_self _ (badge_nonneg (by rw [map_zero])))
      (neg_le_neg (pun_le nn (Finset.mem_erase.mpr ⟨ne, hv⟩)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Arch
