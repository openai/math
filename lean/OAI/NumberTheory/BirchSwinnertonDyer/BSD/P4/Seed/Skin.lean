module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SurfMist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Freq

/-!
# Sector masks as indicators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open P3 _root_.MeasureTheory MeasureTheory Common.Hodge

variable {p : Nat.Primes}

abbrev Skin (p : Nat.Primes) := {s : Set (Phase p) // MeasurableSet s}

/-- The zero-one indicator. -/
def coin (s : Skin p) : Mist p :=
  SimpleFunc.piecewise _ s.2 1 0

variable (s t : Skin p)

open Classical in
lemma coin_apply (θ : Phase p) : coin s θ = if θ ∈ s.1 then 1 else 0 :=
  SimpleFunc.piecewise_apply ..

lemma coin_mul {a b : Mist p} (h : ∀ θ ∈ s.1, a θ = b θ) :
    coin s * a = coin s * b := by
  ext θ
  simp only [SimpleFunc.mul_apply, coin_apply]
  split
  · rw [h θ (by assumption)]
  · simp

lemma coin_top : coin (⊤ : Skin p) = 1 := by
  ext θ; rw [coin_apply, _root_.ite_eq_left (show θ ∈ (⊤ : Skin p).1 from trivial)]; rfl

lemma coin_bot : coin (⊥ : Skin p) = 0 := by
  ext θ; rw [coin_apply, _root_.ite_eq_right (show θ ∉ (⊥ : Skin p).1 from Set.notMem_empty _)]; rfl

lemma coin_inf : coin (s ⊓ t) = coin s * coin t := by
  ext θ
  simp only [SimpleFunc.mul_apply, coin_apply]
  split
  · rename_i h
    have : θ ∈ s.1 ∧ θ ∈ t.1 := h
    rw [_root_.ite_eq_left this.1, _root_.ite_eq_left this.2, one_mul]
  · rename_i h
    change ¬(θ ∈ s.1 ∧ θ ∈ t.1) at h
    split_ifs <;> simp_all

lemma coin_compl : coin sᶜ = 1 - coin s := by
  ext θ
  simp only [SimpleFunc.sub_apply, show (1 : Mist p) θ = 1 from rfl, coin_apply]
  split
  · rename_i h; rw [_root_.ite_eq_right (show θ ∉ s.1 from h), sub_zero]
  · rename_i h; rw [_root_.ite_eq_left (show θ ∈ s.1 from of_not_not h), sub_self]

lemma coin_sup : coin (s ⊔ t) = 1 - (1 - coin s) * (1 - coin t) := by
  rw [← coin_compl, ← coin_compl, ← coin_inf, ← coin_compl, ← compl_sup, compl_compl]


def cap (p : Nat.Primes) (t : ℝ) : Skin p :=
  ⟨Phase.time ⁻¹' Set.Iic t, measurableSet_Iic.preimage Phase.measurable_time⟩

lemma cap_mono (p : Nat.Primes) : Monotone (cap p) :=
  fun _ _ h _ hm => le_trans hm h

lemma mem_cap {θ : Phase p} {x} : θ ∈ (cap p x).1 ↔ θ.time ≤ x := .rfl

/-- Metric ball in time. -/
def pool (p : Nat.Primes) (c δ : ℝ) : Skin p :=
  ⟨{θ | |θ.time-c| ≤ δ}, measurableSet_le
    (continuous_abs.measurable.comp (Phase.measurable_time.sub measurable_const)) measurable_const⟩

lemma mem_pool {θ : Phase p} {c δ} : θ ∈ (pool p c δ).1 ↔ |θ.time-c| ≤ δ := .rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
