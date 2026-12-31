module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Space
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Grid

/-!
# Slot index and exponent grid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Combinatorics.Langlands

open Filter MPoly
open ArithmeticIntersections Toric Toric.Axis
variable {μ : Type} [Finite μ] {g : ℕ}

def slotIx (e : μ ≃ Fin g) (a : Vec g) (n : ℕ) (s : Slot a n) : μ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (s (e i)).1

lemma slotIx_apply (e : μ ≃ Fin g) (a : Vec g) (n : ℕ) (s : Slot a n) (i) :
    slotIx e a n s i = (s (e i)).1 := rfl

lemma slotIx_inj (e : μ ≃ Fin g) (a : Vec g) (n : ℕ) : Function.Injective (slotIx e a n) := by
  intro s t h
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  exact Fin.ext (congrArg (· i) h)

lemma slotIx_range {e : μ ≃ Fin g} {a : Vec g} {n : ℕ} {z} :
    z ∈ Set.range (slotIx e a n) ↔ ∀ i, z i < deg n (a (e i)) + 1 := by
  constructor
  · rintro ⟨s, rfl⟩; exact fun i => (s (e i)).2
  · intro h
    refine ⟨fun j => ⟨z (e.symm j), by simpa using h (e.symm j)⟩, ?_⟩
    ext i
    simp only [slotIx_apply, Equiv.symm_apply_apply]

lemma tick_rat {x : ℝ} (hx : 0 ≤ x) (hr : ∃ q : ℚ, (q : ℝ) = x) :
    ∀ᶠ n in U.f, (tick n x : ℝ) = n.factorial * x := by
  obtain ⟨q, rfl⟩ := hr
  refine Eventually.filter_mono UFrame.omega_le_atTop ?_
  filter_upwards [eventually_scaledNat_eq hx, eventually_scaledInt_eq (q : ℝ)] with n hn he
  rw [← hn, Int.cast_natCast, ratApprox_ratCast] at he
  rw [tick, max_eq_left hx]
  exact_mod_cast he

lemma slotIx_grid (e : μ ≃ Fin g) {a : Vec g} (ha : Pos a)
    (hr : ∀ i, ∃ q : ℚ, (q : ℝ) = a i) :
    ∀ᶠ n in U.f, Set.range (slotIx e a n) = ↑(grid 0 (a ∘ e) n) := by
  filter_upwards [eventually_all.2 (fun i => (deg_eq (ha i)).and
    (tick_rat (ha i).le (hr i)))] with n hn
  ext z
  rw [slotIx_range, Finset.mem_coe, mem_grid]
  refine forall_congr' fun i => ?_
  rw [Pi.zero_apply, mul_zero, and_iff_right (Nat.cast_nonneg (α := ℝ) _),
    Function.comp_apply, (hn _).1, ← (hn _).2, Nat.cast_lt]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
