module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.External
import OAI.NumberTheory.Transcendence.Arith.Local.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Matrices
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix

/-!
# pMap reduction and exact shift

Credit throughout. Transferring matrix wire facts (e.g. Tines).

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Band

open OAI.NumberTheory.Transcendence Groups PeriodBounds
open Grid
open Nonstandard Matrix
open scoped Matrix.Norms.Elementwise

local notation "O" => ℤ_[2]

@[implicit_reducible] def redEq [M : World] (m : ★ ℕ) (x y : ★ O) : Prop :=
  ☆(PadicInt.toZModPow m x = PadicInt.toZModPow m y)

theorem pMap_eq : ∀ᵂ M, ∀ [ExternalKit M]
    {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J]
    {A B : Matrix I J (★ O)} {K : Band} {m : ★ ℕ},
    K.len ≤ m → (∀ i j, redEq m (A i j) (B i j)) → K.pMap A = K.pMap B := by
  eventually M =>
  intro _ I J _ _ _ _ A B K m
  obtain ⟨a,rfl⟩ := ‡(asMat_surjective O) I J A
  obtain ⟨b,rfl⟩ := ‡(asMat_surjective O) I J B
  rw [pMap_asMat, pMap_asMat, (toIx I).symm.surjective.forall]
  simp only [(toIx J).symm.surjective.forall]
  lin_transfer

  intro l h
  rw [rawP, rawP, DigitWindows.copP_eq, DigitWindows.copP_eq]
  congr 1
  ext i j
  exact (PadicInt.cast_toZModPow _ _ l (a i j)).symm.trans
    ((congrArg ZMod.cast (h i j)).trans (PadicInt.cast_toZModPow _ _ l (b i j)))

theorem pMap_twoPow : ∀ᵂ M, ∀ [ExternalKit M]
    (I : Type) [FrameIx I] [Finite I] [DecidableEq I] {J K : Band}, K.len ≤ J.len →
    J.pMap ((2 : ★ O) ^ (J.len - K.len) • (1 : Matrix I I (★ O))) =
      (rise (ixOf I) K J).comp (fall _ J K) := by
  eventually M =>
  intro _ I _ _ _ J K
  lin_simp
  rw [pMap_asMat]
  transfer
  rename_i i
  intro h
  simpa only [DigitWindows.copP_one,AddMonoidHom.comp_id] using!
    DigitWindows.copP_through J K h (1 : Matrix i.α i.α O)

theorem divides_twoPow : ∀ᵂ M, ∀ [TwoAdic M] {x : ★ O} {n : ★ ℕ},
    1 ≤ 2 ^ n * ztNorm x → ∃ y, 2 ^ n = x * y := by
  eventually M =>
  intro _
  transfer
  intro x n l
  have h : x ∣ 2 ^ n ↔ ‖(2 : O) ^ n‖ ≤ ‖x‖ :=
    Arith.Local.dvd_iff_norm_le (K := ℚ_[2])
  apply h.mpr
  rw [norm_pow,show ‖(2 : O)‖ = _ from PadicInt.norm_p,inv_pow, ← one_div]
  exact (div_le_iff₀' (by positivity)).mpr l

theorem pMap_cover : ∀ᵂ M, ∀ [ExternalKit M]
    {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {J K : Band}, K.len ≤ J.len →
    ∀ {A : Matrix I I (★ O)}, 1 ≤ 2 ^ (J.len - K.len) * ztNorm A.det →
      ∃ B, A * B = B * A ∧
        J.pMap (A * B) = (rise (ixOf I) K J).comp (fall _ J K) := by
  eventually M =>
  intro _ I _ _ _ J K l A h
  obtain ⟨y,e⟩ := ‡divides_twoPow h
  refine ⟨y • A.adjugate, ?_, ?_⟩
  · rw [Matrix.mul_smul,Matrix.smul_mul,mul_adjugate,adjugate_mul]
  · have p := ‡pMap_twoPow I l
    rw [Matrix.mul_smul,mul_adjugate,smul_comm y, ← mul_smul, ← e]
    exact p

end OAI.AlgebraicGeometry.ZilberPink.Grid.Band
