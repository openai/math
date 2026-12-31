module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Flee

/-!
# Setting a ghost lot
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Light Lot
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K]
variable {A : Chart (Pole K)} {w : Widths}
variable {x y : ℕ}
variable {v : Place ℚ}
variable {a b : ℝ}
variable {d : Cost (Pole K)}

lemma matinee (hw : A.width = Pole.width) (hne : x ≠ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (wx : a ≤ A.wide w (.inl x) d) (wy : b ≤ A.wide w (.inl y) d) :
    ∃ L : Lot (Pole K), L.x = x ∧ L.y = y ∧ L.p = coin K v (4 * a) ∧
      L.Double A w (flee x y v L.d) (coin K v (4 * b)) ∧
      L.d ∈ flee x y v L.cutback ∧ d ∈ flee x y v L.cutback := by
  obtain ⟨u, hu⟩ := fresh_room hw _ (nib_nonneg K v)
  have wx' : A.width (coin K v a) ≤ A.wide w (.inl x) d := by rwa [hw, coin_width]
  have wy' : A.width (coin K v b) ≤ A.wide w (.inl y) d := by rwa [hw, coin_width]
  obtain ⟨c, hc, cx, cy⟩ := shorten hne hu hu wx' wy'
  obtain ⟨L, rfl, rfl, pin, rfl, path, prop, apart, matchY⟩ :=
    runway hne hu hu (coin_apart ha) (coin_apart hb) cx cy
  rw [four, smul_coin] at pin apart matchY
  refine ⟨L, rfl, rfl, pin,
    ⟨prop, apart, matchY, flee_self .., flee_dir _ _ _ _, ?_⟩, path, hc⟩
  intro e he
  rw [pin, coin_eq, coin_eq]
  exact Passage.scale he (by positivity) (by positivity)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
