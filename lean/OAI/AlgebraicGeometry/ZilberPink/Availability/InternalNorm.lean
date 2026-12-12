module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.MatrixCost
public import OAI.AlgebraicGeometry.ZilberPink.Availability.AsymptoticCost
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound

/-! Bridge to the internal max-entry norm. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Nonstandard Matrix
open scoped Matrix.Norms.Elementwise

variable (K : Type) [NormedCommRing K]

abbrev ReadsNorm [M : World] [Arith M] [HasCommRing M K] [Readout (★ℝ) (★K)] : Prop :=
  ∀ x : ★K, abv (★ℝ) x = ☆‖x‖

lemma readsReal : ∀ᵂ M, ReadsNorm ℝ := by
  eventually M =>
  intro x
  change |x| = _
  transfer
  rw [← abs_eq_max_neg,Real.norm_eq_abs]

lemma readsComplex [M : World] [Arith M] : ReadsNorm ℂ := fun _ => rfl
lemma readsQT [M : World] [Arith M] [TwoAdic M] : ReadsNorm ℚ_[2] := fun _ => rfl

lemma asMat_norm_le : ∀ᵂ M, ∀ [HasCommRing M K] [Readout (★ℝ) (★K)], ReadsNorm K →
    ∀ (I J : Type) [FrameIx I] [FrameIx J] (A : iMat K I J) {r : ★ℝ}, 0 ≤ r →
    (☆‖A‖ ≤ r ↔ ∀ i j, abv (★ℝ) (asMat K I J A i j) ≤ r) := by
  eventually M =>
  intro _ _ h I J _ _ A r b
  simp only [h]
  rw [(toIx I).symm.surjective.forall]
  simp only [(toIx J).symm.surjective.forall,asMat_apply,Equiv.apply_symm_apply]
  transfer [b]
  exact Matrix.norm_le_iff b

lemma asMat_max : ∀ᵂ M, ∀ [HasCommRing M K] [Readout (★ℝ) (★K)], ReadsNorm K →
    ∀ (I J : Type) [FrameIx I] [FrameIx J] (A : iMat K I J)
      (p : ★ℝ → Prop) [AddCut p],
    MaxEntry p (asMat K I J A) ↔ p ☆‖A‖ := by
  eventually M =>
  intro _ _ h I J _ _ A p _
  have b : 0 ≤ ☆‖A‖ := by transfer; exact norm_nonneg _
  refine ⟨fun a => ?_,fun t i j => Holds.of_le t ((‡(asMat_norm_le K) h I J A b).mp le_rfl i j)⟩
  rcases b.eq_or_lt with e|b
  · rw [← e]; exact AddCut.zero
  obtain ⟨i,j,t⟩ : ∃ i j, ☆‖A‖ ≤ abv (★ℝ) (asMat K I J A i j) := by
    simp only [h,(toIx I).symm.surjective.exists,(toIx J).symm.surjective.exists,
      asMat_apply,Equiv.apply_symm_apply]
    transfer [b]
    by_contra! n
    exact lt_irrefl _ ((Matrix.norm_lt_iff b).mpr n)
  exact AddCut.mono b.le t (a i j)

lemma asGL_both : ∀ᵂ M, ∀ [HasCommRing M K] [Readout (★ℝ) (★K)], ReadsNorm K →
    ∀ (I : Type) [FrameIx I] [DecidableEq I] [Fintype I] (g : iGL K I)
      (p : ★ℝ → Prop) [AddCut p],
    Both p (asGL K I g) ↔ p ☆(HodgeMetric.both g) := by
  eventually M =>
  intro _ _ h I _ _ _ g p _
  have both (x : GL I (★K)) : Both p x ↔ MaxEntry p x.val ∧ MaxEntry p x⁻¹.val :=
    ⟨fun a => ⟨a.val,a.back⟩,fun a => ⟨a.1,a.2⟩⟩
  rw [both,‡(asGL_val K),‡(asGL_inv K),‡(asGL_val K),
    ‡(asMat_max K) h,‡(asMat_max K) h]
  have t {x y z : ★ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (e : z = max x y) : p x ∧ p y ↔ p z := by
    subst z
    exact ⟨fun ⟨a,b⟩ => (max_choice x y).elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b),
      fun c => ⟨AddCut.mono hx (le_max_left ..) c,AddCut.mono hy (le_max_right ..) c⟩⟩
  exact t (by transfer; exact norm_nonneg _) (by transfer; exact norm_nonneg _) (by transfer; rfl)

lemma asMat_bound : ∀ᵂ M, ∀ [HasCommRing M K] [Readout (★ℝ) (★K)], ReadsNorm K →
    ∀ {p : ★ℝ → Prop} [AddCut p] {x}, p x →
    ∀ {I J : Type} [FrameIx I] [FrameIx J] {A : iMat K I J},
    ☆‖A‖ ≤ x → MaxEntry p (asMat K I J A) := by
  eventually M =>
  intro _ _ h p _ x a I J _ _ A b
  exact (‡(asMat_max K) h I J A p).mpr (AddCut.mono (by transfer; positivity) b a)

lemma asGL_bound : ∀ᵂ M, ∀ [HasCommRing M K] [Readout (★ℝ) (★K)], ReadsNorm K →
    ∀ {p : ★ℝ → Prop} [AddCut p] {x}, p x →
    ∀ {I : Type} [FrameIx I] [DecidableEq I] [Fintype I] {g : iGL K I},
    ☆(HodgeMetric.both g) ≤ x → Both p (asGL K I g) := by
  eventually M =>
  intro _ _ h p _ x a I _ _ _ g b
  exact (‡(asGL_both K) h I g p).mpr
    (AddCut.mono (by transfer; unfold HodgeMetric.both; positivity) b a)

end OAI.AlgebraicGeometry.ZilberPink.Availability
