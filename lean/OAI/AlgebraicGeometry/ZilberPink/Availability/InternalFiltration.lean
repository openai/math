module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.HodgeCocharacter
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Flags
import OAI.AlgebraicGeometry.ZilberPink.Availability.StandardRange

/-! The dormant flag and internal Hodge filtration. -/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix Nonstandard
open PeriodBounds FlagInterpolation MarkedSystems.FormalFlags

lemma asGL_weightDiag (K : Type) [Field K] :
    ∀ᵂ M, ∀ [HasField M K] (I : Type) [FrameIx I] [Fintype I] [DecidableEq I]
      (w : iVec ℤ I) (d : I → ℤ) (z : ★(Kˣ)) (x : (★K)ˣ),
      (fun i => (d i : ★ℤ)) = asVec ℤ I w → x.val = ☆z.val →
      weightDiag d x = asGL K I ✧(weightDiag w z) := by
  eventually M =>
  intro _ I _ _ _ w d z x e t
  apply Units.ext
  rw [weightDiag_val]
  simp only [Units.val_zpow_eq_zpow_val]
  have h : (fun i => x.val ^ d i) = asVec K I ✧(fun i => z.val ^ (w i)) := by
    funext i
    rw [t]
    lin_transfer [congrFun e i]
    intro hx
    dsimp only
    rw [← hx,Int.cast_id]
  rw [h]
  lin_transfer
  simp only [weightDiag_val,Units.val_zpow_eq_zpow_val]

lemma casts_mhs : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Fintype I] [DecidableEq I]
    (Y : ★(MHS (⬡(ixOf I)).α)) (n : ℕ),
    ☆(Fits ⬡((n : ★ℕ)) Y.F) →
    Casts (asGL ℂ I ✧(Y.mu twoU)) n ∧
    quiescent (asGL ℂ I ✧(Y.mu twoU)) = asFlt ℂ I ✧Y.F := by
  eventually M =>
  intro I _ _ _ Y n a
  obtain ⟨g,w,b,c,f⟩ : ∃ (g : iGL ℂ I) (w : iVec ℤ I),
      ☆(DiagonalGrading (Y.mu twoU) g w) ∧ ☆(Y.F = framed g.val w) ∧
      ☆(InScale ⬡((n : ★ℕ)) w) := by
    transfer [a]
    obtain ⟨g,w,b,c⟩ := exists_hue_mu Y
    exact ⟨g,w,b,c,(shows_framed ..).fits_iff.mp (c ▸ a)⟩
  obtain ⟨d,e⟩ := ‡exists_dots I w (standard_natCast n) f
  have x : DiagonalGrading (asGL ℂ I ✧(Y.mu twoU)) (asGL ℂ I g) d := by
    rw [DiagonalGrading,weightedBasisHom_apply,
      ‡(asGL_weightDiag ℂ) I w d ☆twoU twoU e (by rw [twoU_val]; transfer; rfl)]
    lin_transfer [b]
    rw [DiagonalGrading,weightedBasisHom_apply]
    exact id
  refine ⟨⟨_,_,x,(‡scale_iff I d w n e).mpr f⟩,?_⟩
  rw [x.read]
  change push _ (std d) = _
  rw [‡(asFlt_std ℂ) I d w e, ‡(asGL_val ℂ), ‡(asFlt_push ℂ)]
  congr 1
  transfer [c]
  exact c.symm

end OAI.AlgebraicGeometry.ZilberPink.Availability
