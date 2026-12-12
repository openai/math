module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ApproximateOrbit
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Reading a polar witness as equations
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

@[expose] def loom (A : GL n ℂ) (d : n → ℤ) := FlagInterpolation.push A.val (FlagInterpolation.std d)

lemma loom_mem (A : GL n ℂ) (d) (j : ℤ) (x) :
    x ∈ loom A d j ↔ ∀ i, d i < j → (A⁻¹.val *ᵥ x) i = 0 := by
  refine (mem_push_iff A.isUnit).trans ?_
  rw [FlagInterpolation.mem_std]
  simp

lemma loom_conj (A : GL n ℂ) (d) :
    (fun j => Groups.conjSub (loom A d j)) = loom (GeneralLinearGroup.map (starRingEnd ℂ) A) d := by
  ext j x
  rw [Groups.mem_conjSub, loom_mem, loom_mem, ← map_inv]
  have e : (GeneralLinearGroup.map (starRingEnd ℂ) A⁻¹).val *ᵥ x =
      star (A⁻¹.val *ᵥ star x) := by
    ext i; simp [mulVec,dotProduct,GeneralLinearGroup.map]
  rw [e]
  simp

@[expose] def slideTest (d e : n → ℤ) (M : Mat n) :=
  ∀ i j, d i < e j → M i j = 0

private lemma loom_maps (A B : GL n ℂ) (d e) (M : Mat n) :
    FlagInterpolation.Maps (loom A d) (loom B e) M ↔ slideTest e d (B⁻¹.val * M * A.val) := by
  rw [loom,loom,FlagInterpolation.Shows.maps_iff ⟨A.isUnit,rfl⟩ ⟨B.isUnit,rfl⟩]
  rw [show B.val⁻¹ = B⁻¹.val by simp]
  exact forall_congr' fun _ => forall_congr' fun _ => imp_congr sub_neg Iff.rfl

lemma loom_le (A B : GL n ℂ) (d e) :
    loom A d ≤ loom B e ↔ slideTest e d (B⁻¹ * A).val := by
  rw [← FlagInterpolation.maps_one_iff,loom_maps,mul_one,Units.val_mul]

lemma loom_lowers (A : GL n ℂ) (d) (M : Mat n) :
    Lowers M (loom A d) ↔ slideTest (fun i => d i + 1) d (A⁻¹.val * M * A.val) := by
  rw [← loom_maps]
  have e : loom A (fun i => d i + 1) = fun p => loom A d (p - 1) := by
    ext j x
    rw [loom_mem,loom_mem]
    exact forall_congr' fun _ => imp_congr (by omega) Iff.rfl
  rw [e]
  rfl

lemma loom_frame (S : GL n ℂ) (P : Pairing n) (w) (F) (d) :
    OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame P F d S.val ∧ OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal P w F ↔
      (∀ i, d i ∈ P.steps) ∧
      S.valᴴ * P.Q * S.val = OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix d ∧
      loom S d = F ∧
      loom S (fun i => w - d i) = loom (GeneralLinearGroup.map (starRingEnd ℂ) S) d := by
  have e (f : n → ℤ) : push S.val (OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration f) = loom S f := by
    rw [show OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration f = FlagInterpolation.std f by ext; exact FlagInterpolation.mem_std.symm]; rfl
  rw [← loom_conj, ← e (fun i => w - d i)]
  constructor
  · rintro ⟨f,a⟩
    have h := (e d).symm.trans f.push
    refine ⟨f.step,f.diag,h,?_⟩
    rw [h]; exact (OAI.NumberTheory.Transcendence.IteratedPeriods.antipodal_iff_conjugateFiltration_eq f).mp a
  · rintro ⟨s,g,rfl,t⟩
    have f : OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame P _ _ _ := ⟨S.isUnit,s,e d,g⟩
    exact ⟨f,(OAI.NumberTheory.Transcendence.IteratedPeriods.antipodal_iff_conjugateFiltration_eq f).mpr t⟩

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
