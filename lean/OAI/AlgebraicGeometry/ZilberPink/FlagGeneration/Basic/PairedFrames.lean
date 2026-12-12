module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Pairing
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Horizontal
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PolarizationTwist
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames
import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum
import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual

/-!
Frames for operations on polarization pairings;
positivity and compatibility with real conjugation.

Adapting and reusing in particular from IteratedPeriods.PolarizedTensorFrames.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing

open Matrix Groups OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open PeriodBounds.MarkedSystems.FormalFlags
open scoped Kronecker
open OAI.NumberTheory.Transcendence.IteratedPeriods
export OAI.NumberTheory.Transcendence.IteratedPeriods (Antipodal PolarizedFlagFrame)

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {A : Pairing n} {B : Pairing m} {F : ModuleFlag ℂ n} {G : ModuleFlag ℂ m}
variable {p : n → ℤ} {q : m → ℤ} {S : Mat n} {T : Mat m} {w w' : ℤ}

lemma Positive.tensor (h : A.Positive F) (k : B.Positive G) :
    (A.tensor B).Positive (F.tensor G) :=
  OAI.NumberTheory.Transcendence.IteratedPeriods.tensorPairing_positive h k

lemma _root_.OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal.tensor (h : A.Antipodal w F) (k : B.Antipodal w' G) :
    (A.tensor B).Antipodal (w+w') (F.tensor G) :=
  OAI.NumberTheory.Transcendence.IteratedPeriods.tensorPairing_antipodal h k

omit [DecidableEq n] in
lemma push_eq_framed (S : Mat n) (p : n → ℤ) :
    push S (standardFiltration p) = framed S p := rfl

lemma _root_.OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.framed_eq (h : A.PolarizedFlagFrame F p S) : framed S p = F := by
  rw [← push_eq_framed, h.push]

lemma Positive.exists_frame (h : A.Positive F) (s : IsUnit S) (e : framed S p = F) :
    ∃ T, A.PolarizedFlagFrame F p T :=
  OAI.NumberTheory.Transcendence.IteratedPeriods.exists_polarizedFlagFrame_of_push h s ((push_eq_framed ..).trans e)

lemma _root_.OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.antipodal_iff (h : A.PolarizedFlagFrame F p S) :
    A.Antipodal w F ↔ framed S (fun i => w - p i) = fun r => conjSub (F r) := by
  rw [← push_eq_framed]
  exact OAI.NumberTheory.Transcendence.IteratedPeriods.antipodal_iff_conjugateFiltration_eq h

private lemma framed_dual (s : IsUnit S) (p : n → ℤ) :
    dualF (framed S p) = framed S⁻¹ᵀ (-p) := by
  have h := dual_framed s.unit p
  rw [glDual_val, GeneralLinearGroup.coe_inv] at h
  exact h

private lemma framed_sum (s : IsUnit S) (t : IsUnit T) (p : n → ℤ) (q : m → ℤ) :
    (framed S p).plus (framed T q) = framed (fromBlocks S 0 0 T) (Sum.elim p q) :=
  plus_framed s.unit t.unit p q

private lemma framed_zero :
    framed (1 : Mat n) 0 = ModuleFlag.jump 0 :=
  (jump_framed 0).symm

lemma _root_.OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.step_bounds (h : A.PolarizedFlagFrame F p S) (i : n) :
    -(A.L : ℤ) ≤ p i ∧ p i ≤ A.L :=
  Finset.mem_Icc.mp (h.step i)

lemma _root_.OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.dual (h : A.PolarizedFlagFrame F p S) :
    A.dual.PolarizedFlagFrame (dualF F) (-p) S⁻¹ᵀ where
  isUnit := (isUnit_transpose _).mpr (mat_inv_unit h.isUnit)
  step i := by
    have := h.step_bounds i
    apply Finset.mem_Icc.mpr
    change -(A.L : ℤ) ≤ - p i ∧ - p i ≤ A.L
    omega
  push := by rw [push_eq_framed, ← framed_dual h.isUnit, h.framed_eq]
  diag := by
    rw [dual_transform, h.diag]
    apply transpose_injective
    rw [transpose_transpose, standardPairingMatrix, standardPairingMatrix, diagonal_transpose]
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    simp [zpow_ne_zero]

lemma _root_.OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.glDual {g : GL n ℂ} (h : A.PolarizedFlagFrame F p g.val) :
    A.dual.PolarizedFlagFrame (dualF F) (-p) (glDual g).val := by
  rw [glDual_val, GeneralLinearGroup.coe_inv]
  exact h.dual

lemma Positive.dual (h : A.Positive F) : A.dual.Positive (dualF F) := by
  obtain ⟨_,_,f⟩ := PolarizedFlagFrame.of_positive h
  exact f.dual.positive

lemma _root_.OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal.dual (h : A.Antipodal w F) :
    A.dual.Antipodal (-w) (dualF F) := by
  obtain ⟨p,S,f⟩ := PolarizedFlagFrame.of_positive h.1
  have e : (fun i => -w - (-p) i) = -(fun i => w - p i) := by
    ext i; simp only [Pi.neg_apply]; omega
  rw [f.dual.antipodal_iff, e, ← framed_dual f.isUnit, f.antipodal_iff.mp h]
  exact funext fun _ => (conjSub_dotPerp _).symm

lemma _root_.OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.sum (h : A.PolarizedFlagFrame F p S) (k : B.PolarizedFlagFrame G q T) :
    (A.sum B).PolarizedFlagFrame (F.plus G) (Sum.elim p q) (fromBlocks S 0 0 T) where
  isUnit := (glSum (h.isUnit.unit,k.isUnit.unit)).isUnit
  step i := by
    apply Finset.mem_Icc.mpr
    change -((max A.L B.L : ℕ) : ℤ) ≤ _ ∧ _ ≤ ((max A.L B.L : ℕ) : ℤ)
    cases i with
    | inl i => rw [Sum.elim_inl]; have := h.step_bounds i; omega
    | inr i => rw [Sum.elim_inr]; have := k.step_bounds i; omega
  push := by rw [push_eq_framed, ← framed_sum h.isUnit k.isUnit, h.framed_eq, k.framed_eq]
  diag := by
    rw [sum_transform, h.diag, k.diag]
    ext (i|i) (j|j) <;> simp [standardPairingMatrix, diagonal_apply]

lemma Positive.sum (h : A.Positive F) (k : B.Positive G) :
    (A.sum B).Positive (F.plus G) := by
  obtain ⟨_,_,f⟩ := PolarizedFlagFrame.of_positive h
  obtain ⟨_,_,g⟩ := PolarizedFlagFrame.of_positive k
  exact (f.sum g).positive

lemma _root_.OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal.sum (h : A.Antipodal w F) (k : B.Antipodal w G) :
    (A.sum B).Antipodal w (F.plus G) := by
  obtain ⟨p,S,f⟩ := PolarizedFlagFrame.of_positive h.1
  obtain ⟨q,T,g⟩ := PolarizedFlagFrame.of_positive k.1
  have e : (fun i => w - Sum.elim p q i) =
      Sum.elim (fun i => w - p i) (fun j => w - q j) := by ext (i|i) <;> rfl
  rw [(f.sum g).antipodal_iff, e, ← framed_sum f.isUnit g.isUnit,
    f.antipodal_iff.mp h, g.antipodal_iff.mp k]
  exact funext fun _ => (conjSub_sumSub ..).symm

variable (n)

lemma _root_.OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.unit : (unit n).PolarizedFlagFrame (ModuleFlag.jump 0) 0 1 where
  isUnit := isUnit_one
  step i := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
  push := framed_zero
  diag := by simp [Pairing.unit, standardPairingMatrix]

lemma _root_.OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal.unit : (unit n).Antipodal 0 (ModuleFlag.jump 0) := by
  rw [(PolarizedFlagFrame.unit n).antipodal_iff]
  change framed (1 : Mat n) 0 = _
  rw [framed_zero]
  funext r
  unfold ModuleFlag.jump
  split <;> simp

namespace Antipodal
export OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal (unit sum dual tensor)
end Antipodal

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing
