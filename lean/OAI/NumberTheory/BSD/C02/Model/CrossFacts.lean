module
public import OAI.NumberTheory.BSD.C02.Model.Local
public import OAI.NumberTheory.BSD.C02.Tape.Tint

/-!
# Slot crossings and unramified splitting

Crossings under a shift of log frequency by i log p, on all colors
or on a tint (with Frobenius adjustment). Duration endpoints are
included; the undershoot property of the lattice shift rounding
covers them.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open RankCircuits

class CrossFacts : Prop where
  slot_cross {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) {s} (X : Coord s) (k : ℕ)
      (B C : Box) (D : ℝ) (i : ℤ)
      (hb : C.band = B.band.shift (i * Real.log v.1.val))
      (hd : D ≤ (C.h - B.h) * Real.log v.1.val * min B.band.lower C.band.lower) :
    T.slot leF X k C .univ D ≤ T.slot leF X k B .univ D

  slot_cross_tint {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) (hu : Unram F v.1)
      {s} (X : Coord s) (k : ℕ) (σ : F.Gal)
      (B C : Box) (D : ℝ) (i : ℤ)
      (hb : C.band = B.band.shift (i * Real.log v.1.val))
      (hd : D ≤ (C.h - B.h) * Real.log v.1.val * min B.band.lower C.band.lower) :
    T.slot le_rfl X k C
        ((Tint.mk F (frobeniusAt (v.restrict leF).2 ^ (-i) * σ)).colors leF) D ≤
      T.slot le_rfl X k B ((Tint.mk F σ).colors leF) D

  slot_split {K F : NF} {v : K.Pl} (T : Tower v)
      (leF : F ≤ K) (hu : Unram F v.1)
      {s} (X : Coord s) (k : ℕ)
      (B : Box) (D : ℝ) (A : Finset K.Gal)
      {ι : Type} (s₀ : Finset ι) (a : ι → Finset K.Gal)
      (union : ∀ σ, σ ∈ A ↔ ∃ i ∈ s₀, σ ∈ a i)
      (apart : ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → ∀ σ ∈ a i, ∀ τ ∈ a j,
        NF.res leF σ ≠ NF.res leF τ) :
    T.slot le_rfl X k B A D =
      s₀.inf (fun i => T.slot le_rfl X k B (a i) D)

namespace Tower

export CrossFacts (slot_cross slot_cross_tint slot_split)

lemma slot_split_tint [CrossFacts] {K F : NF} {v : K.Pl} (T : Tower v)
    (leF : F ≤ K) (hu : Unram F v.1)
    {s} (X : Coord s) (k : ℕ) (B : Box) (D : ℝ) :
    T.slot le_rfl X k B .univ D =
      Finset.univ.inf (fun σ => T.slot le_rfl X k B ((Tint.mk F σ).colors leF) D) := by
  apply T.slot_split leF hu
  · simp
    exact fun _ => ⟨_, rfl⟩
  intro i _ j _ ne σ hσ τ hτ
  rw [Tint.mem_colors] at hσ hτ
  rw [hσ, hτ]
  exact ne

end Tower
end OAI.NumberTheory.BSD.C02
