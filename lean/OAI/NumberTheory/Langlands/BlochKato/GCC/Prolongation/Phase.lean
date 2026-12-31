module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongDefs
import OAI.NumberTheory.Langlands.TimeBound
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import OAI.NumberTheory.Langlands.BridgeFactors
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.Param.Parts
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.ComplexOps
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-!
# Angles from Weil–Deligne
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

open WeilDegree _root_.NumberField

open Function

/-- Project a nonzero complex number to the unit circle. -/
@[expose] def phase (z : ℂ) : ℂ := z / ‖z‖

lemma phase_mul {r : ℝ} (hr : 0 < r) (z : ℂ) : phase (r * z) = phase z := by
  simp [phase, abs_of_pos hr, mul_div_mul_left, hr.ne']

section Param
open Param
variable {B : Type} [Group B] [TopologicalSpace B] [WeilDegree B]

private lemma phase_twist (A : Param B) (g : B) (s : ℝ) :
    ((A.twist s).roots g).map phase = (A.roots g).map phase := by
  rw [roots_twist, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simpa [Function.comp] using phase_mul (Real.exp_pos (s * HasTime.time g)) z


private lemma phase_weil (P : Param (B × SU2)) (g : B) :
    (P.weilPart.roots g).map phase = (P.roots (g, 1)).map phase := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp A n _ =>
    change _ = ((A.sp n).roots (ContinuousMonoidHom.inl B SU2 g)).map phase
    rw [weilPart_sp, roots_sum, ← roots_comp, comp_sp_inl, roots_nsmul, Multiset.map_nsmul]
    generalize n + 1 = m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Multiset.map_add, ih, succ_nsmul]
      congr 1
      simpa using phase_twist A g (-(n : ℝ) / 2 + m)

private lemma phase_wd (D : WD ℂ B) (g : B) (s : ℝ) :
    (D.r.roots g).map phase = ((D.twist s).toParam.roots (g, 1)).map phase := by
  rw [← phase_weil, WD.weilPart_toParam, FRep.roots_toParam, WD.r_twist, FRep.roots_normTwist,
      Multiset.map_map]
  refine (Multiset.map_congr rfl fun z _ => ?_).symm
  have hq : (0 : ℝ) < q B := by exact_mod_cast q_pos B
  simpa [Complex.ofReal_cpow hq.le] using
    phase_mul (Real.rpow_pos_of_pos hq ((deg g : ℝ) * s)) z

end Param


variable {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
    {G : Type} [Group G] [TopologicalSpace G] {r : W →ₜ* G}
    [PeriodRings] [LocalWDData]
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {X : FRep (QpBar p) (AbsGal F)} {u : FinPlace F}

theorem Plays.roots
    {L : Source u →ₜ* G} {Y : FRep ℂ (KF W e)}
    (h : Plays r L Y (localType ι X u).rep) (hc : Y.IsContinuous)
    {g} {z : KF W e} (hz : r z = L (g, 1)) :
    (((X.wd u).map ι.toRingHom).r.roots g).map phase = Y.roots z := by
  have he : (localType ι X u).roots (g, 1) = Y.roots z := by
    obtain ⟨E, hE⟩ := h
    have he : E.conj (Y.ρ z) = (localType ι X u).rep.ρ (g, 1) := by
      ext b
      change E (Y.ρ z (E.symm b)) = _
      rw [hE (g, 1) z hz, E.apply_symm_apply]
    unfold Param.roots FRep.roots FRep.charpoly
    rw [← he, LinearEquiv.charpoly_conj]
  rw [phase_wd _ _ ((geometricWeight X : ℝ) / 2)]
  push_cast
  change ((localType ι X u).roots _).map phase = _
  rw [he]
  refine (Multiset.map_congr rfl (g := id) ?_).trans (Multiset.map_id _)
  intro a ha
  simp [phase, FRep.norm_eq_one_of_bounded hc.unitary.bounded ha]


theorem act_semisimple
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K]
    (h : Actuation K ι) (e : ClosureHom ℚ F)
    (hX : X.Geometric) (hS : X.Simple)
    (g : LocalWeil u.Comp) :
    Module.End.IsSemisimple (((X.wd u).map ι.toRingHom).r.ρ g) := by
  apply WD.Fss.ρ
  suffices hff : (localWd ι X u).Fss from (WD.fss_twist_iff ..).mp hff
  rw [← WD.Fss_cl, (h e hX hS).wd]
  exact Param.Fss_wd _

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation
