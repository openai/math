module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Orbit.Depth
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-!
# Arithmetic orbit column specification
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise

namespace Orbit
open OrderBound Availability
local notation "O" => ℤ_[2]

def Peak {W Q P : Type} [Fintype W] [Fintype Q] [DecidableEq Q]
    (D : ℝ) (A : Matrix W Q O) (p : W → ℤ) (pin : Q → P) (i : P) (m : ℕ) : Prop :=
  (∃ cut : Matrix Q W ℤ, (∀ a b, cut a b = 0 ∨ cut a b = 1) ∧
    1 ≤ D * ‖(cut.map Int.cast * A).det‖) ∧
  ∀ j, i = pin j → ∃ t, A *ᵥ t = Int.cast ∘ p ∧
    ∀ a, PadicInt.toZModPow m (t a) =
      PadicInt.toZModPow m (if a = j then 1 else 0)

theorem hit : ∀ᵂ M, ∀ [BandRules M] {W Q P : Ix}
    [Finite W.E] [Finite Q.E] {D k : ★ ℝ} {J K : Band},
    Huge k → K.len ≤ J.len → D ≤ 2 ^ (J.len - K.len) →
    ∀ (m : ★ ℕ) (A : iMat O W.E Q.E) (p : iVec ℤ W.E)
      (pin : ★(Q.α → P.α)) (i : P.E),
    ☆(Peak D A p pin i m) →
    ∀ f : Q.E → P.E, (∀ j, ☆(⬡(f j) = pin j)) →
    Hit k m J K (asMat O W.E Q.E A) (column p) f i := by
  eventually M =>
  intro _ W Q P _ _ D k J K g l d m A p pin i h f hf
  have : Giant k := ⟨g⟩
  constructor
  · obtain ⟨cut,b,r⟩ : ∃ cut : Matrix Q.E W.E (★ ℤ),
        (∀ a i, cut a i = 0 ∨ cut a i = 1) ∧
        1 ≤ D * ztNorm (cut.map stone * asMat O W.E Q.E A).det := by
      lin_transfer [h]
      exact And.left
    refine ⟨cut,?_,?_⟩
    · intro a i
      rcases b a i with z|z
      · rw [map_apply, z, map_zero]; exact Holds.zero
      rw [map_apply, z, map_one]; exact Holds.one
    obtain ⟨B,-,eq⟩ := ‡Band.pMap_cover l
      (r.trans (mul_le_mul_of_nonneg_right d (by rw [TwoAdic.coer]; exact TwoAdic.nonneg _)))
    rw [Band.pMap_mul] at eq
    exact ⟨_,eq⟩
  · intro j e
    obtain ⟨t,v,w⟩ : ∃ t, asMat O W.E Q.E A *ᵥ t =
          stone ∘ asVec ℤ W.E p ∧
        ∀ a, Band.redEq m (t a) ((Pi.single j 1 : Q.E → ★ O) a) := by
      have e' : ☆(i = pin j) := e.symm ▸ hf j
      lin_hyps [h,e']
      lin_simp
      rw [toIx_self_apply]
      transfer
      intro h e
      simpa only [Pi.single_apply] using! h.2 j e
    refine ⟨Matrix.replicateCol Unit t,Matrix.ext fun a _ => congrFun v a,fun B l => ?_⟩
    rw [Band.send_pMap]
    refine ‡Band.pMap_eq (NumFacts.monoNZ.le_iff_le.mp (B.len_int.trans_le l)) (fun a i => ?_)
    rw [pin_apply]
    simpa [Pi.single_apply] using w a

end Orbit
end OAI.AlgebraicGeometry.ZilberPink.Jet
