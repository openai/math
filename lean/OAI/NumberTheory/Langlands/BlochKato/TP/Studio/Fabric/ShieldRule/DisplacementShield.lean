module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.DisplacementFee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamProfile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Money
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Apportion

/-!
# Derive displacement guards from the shield rule
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open scoped NNReal
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [Stabilizers K] {R : Type} [Ring R]

variable [HasContact K]

def ShieldRule (A : Fabric R (Paint K)) : Prop :=
  ∀ {i j : ℕ} (_ : i ≠ j) {α β : ℝ≥0}, α + β = 1 →
    ∀ {e f : Seam K} (he : 0 ≤ e) (hf : 0 ≤ f)
      (ce : HasCompactSupport e) (cf : HasCompactSupport f),
      (∀ z, e z = 0 ∨ f z = 0) →
      ∀ {y : Pin}, 0 ≤ y →
      Shield (e.profile he (Seam.exists_box ce)) (f.profile hf (Seam.exists_box cf)) y →
      A.Guard {seam i j ((α:ℝ) • e), seam i j ((β:ℝ) • f)} (tack K j y)

theorem ShieldRule.displacementGuard [ArtinContact K]
    {A : Fabric R (Paint K)} (hr : A.ShieldRule) :
    DisplacementGuard A := by
  constructor
  intro i j ne e f l h a b he hf F s hs g hg
  obtain ⟨α, β, eqn, hα, hβ⟩ := apportion he.thick hf.thick
  have hn := add_nonneg he.thick hf.thick
  have e' := (he.boost hn).flip
  have f' := (hf.boost hn).flip
  rw [map_smul] at e' f'
  rw [← he.apportion hα, ← hf.apportion hβ,
    ← Seam.seam_flip j i (_ • _ • e), ← Seam.seam_flip j i (_ • _ • f)]
  simp only [map_smul Seam.flip]
  refine hr ne.symm eqn e'.nonneg f'.nonneg e'.compact f'.compact ?_ hg.nonneg ?_
  · intro z
    rw [Seam.smul_apply, Seam.smul_apply, Seam.flip_apply, Seam.flip_apply]
    by_contra! h
    have := hs.mem (right_ne_zero_of_mul (right_ne_zero_of_mul h.1))
      (right_ne_zero_of_mul (right_ne_zero_of_mul h.2))
    rw [mul_inv_cancel] at this
    exact hs.avoids this
  · obtain ⟨U,fee,-,val⟩ := hs.profile he hf hg
    exact fun x => ⟨U, fee x _ (x.pinPoint_place _), fun y z _ hy hz =>
      val y z (right_ne_zero_of_mul hy.ne') (right_ne_zero_of_mul hz.ne')⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
