module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Cloth

/-!
# Depth budgets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Filter Real

/-- A sufficient test for depth transport across a root change. We phrase
this using *only* the new arm back toward the old root, and need uniformity
with respect to bounds on its support and height. `high`, `low` are
continuity; `late` is depth amplification by a late root change. -/
structure Budget (G : Type) where
  /-- `cross d e w` is sufficient to carry input depth d to output depth e
  if the new window toward the old root is w. -/
  cross : ℝ → ℝ → (G → Window) → Prop
  mono : ∀ {d e d' e' w}, cross d e w → d ≤ d' → e' ≤ e → cross d' e' w
  /-- Depth after a root change. Arbitrary signed depths; one cost
  independent of support bounds, other windows and input depth. -/
  cost (w : G → Window) : ∃ C : ℝ, ∀ s t : ℝ,
    (∀ g x, 0 < w g x → x ∈ Set.Icc s t) →
    ∀ d, cross d (min (exp s * d) (exp t * d) - C) w
  /-- Uniform estimate for a translated bounded patch. -/
  uniform (U B : ℝ) : ∃ C : ℝ, ∀ x (w : G → Window), (∀ g, Fits x U B (w g)) →
    ∀ d, cross d (min (exp (x+(-U-1)) * d) (exp (x+(U+1)) * d) - exp x * C) w

variable {ι G : Type}

/-- Sufficient for depth transport along a restriction. -/
structure Budget.Covers (R : Budget G) (a b : Aster ι G) (d e : ℝ) : Prop where
  same : a.root = b.root → e ≤ d
  diff : a.root ≠ b.root → R.cross d e (b.wind a.root)

def Budget.Safe [Group G] {J : Finset ι} (R : Budget G) (M : Mesh J G) (d : FaceIx J → ℝ) : Prop :=
  ∀ s t, s ≤ t → R.Covers (M.star s) (M.star t) (d s) (d t)

namespace Budget

variable (R : Budget G) (U B : ℝ)

lemma low (d : ℝ) : ∃ e, ∀ w, (∀ g, Fits 0 U B (w g)) → R.cross d e w :=
  let ⟨_,h⟩ := R.uniform U B
  ⟨_, fun w p => h _ w p d⟩

lemma rising (e : ℝ) : ∃ d, ∀ x w, (∀ g, Fits x U B (w g)) → R.cross d (exp x * e) w := by
  obtain ⟨C,h⟩ := R.uniform U B
  refine ⟨max ((e+C)/exp (-U-1)) ((e+C)/exp (U+1)), fun x w p => R.mono (h _ w p _) le_rfl ?_⟩
  rw [le_sub_iff_add_le, ← mul_add, exp_add, exp_add x, mul_assoc, mul_assoc,
      ← mul_min_of_nonneg _ _ (exp_pos _).le]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (exp_pos _).le
  · exact (div_le_iff₀' (exp_pos _)).mp (le_max_left ..)
  · exact (div_le_iff₀' (exp_pos _)).mp (le_max_right ..)

lemma high (e : ℝ) : ∃ d, ∀ w, (∀ g, Fits 0 U B (w g)) → R.cross d e w := by
  obtain ⟨d,h⟩ := R.rising U B e
  exact ⟨d, by simpa using h 0⟩

def fee : ℝ := (R.rising U B 1).choose

lemma late (e : ℝ) :
    ∀ᶠ x in atTop, ∀ w, (∀ g, Fits x U B (w g)) → R.cross (R.fee U B) e w := by
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop e)] with x hx w p
  exact R.mono ((R.rising U B 1).choose_spec x w p) le_rfl (by simpa using hx)

end Budget
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
