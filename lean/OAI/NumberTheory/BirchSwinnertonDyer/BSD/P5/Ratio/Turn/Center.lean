module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import Mathlib.FieldTheory.AlgebraicClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Inclusion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Scalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.Tuning.Teeth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geometric

/-!
# Restoring the original period determinant
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio
open Common Module

namespace Turn
open Plate P6.Higher Ell Ell.Tuning CategoryTheory

section

variable (A : AV ℚ)

private theorem motion (c : ℂ) {z}
    (h : (page A (algebraMap ℚ Qbar)).Period z) :
    (scalar c).Travel z (c * z) :=
  scalar_travel c (page_weight A _) (A.qp.realizeN_eligible ..) h

private theorem restore (c : ℂ) :
    (scalar c).Travel A.period (c^A.dim * A.period) := by
  obtain ⟨M, q, e, hM⟩ := period_det A
  have h : (scalar c).Travel M.det (c • M).det :=
    .det (fun i j => motion A c (hM i j))
  rw [Matrix.det_smul, Fintype.card_fin] at h
  rw [e, mul_left_comm]
  exact (Journey.Travel.rat q).mul h

private theorem ratio (c : ℂ) (hc : c ≠ 0)
    (x : A.LieOver ℂ) (z : ℂ) (ne : x ≠ 0)
    (h : x ∈ A.betti) (k : z • x ∈ A.betti) : z ∈ (scalar c).stationary := by
  let e := A.neronBasis
  let b := A.lieBasisOver ℂ e
  obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra! ht
    exact ne (b.repr.injective (by rw [map_zero]; exact Finsupp.ext ht))
  have t := (motion A c (period_coord A e ⟨_, k⟩ i)).div
    (motion A c (period_coord A e ⟨_, h⟩ i)) (mul_ne_zero hc hi)
  rw [mul_div_mul_left _ _ hc] at t
  unfold b at hi
  change (scalar c).Travel z z
  simpa [hi] using t

end

public theorem restored {K : Type} [Field K] [NumberField K] [Places K]
    (A : AV K) (hA : 0 < A.dim) :
    ∃ k : IntermediateField ℚ ℂ, algebraicClosure ℚ ℂ ≤ k ∧
      (∀ (σ : K →+* ℂ) (x) (z : ℂ), x ≠ 0 → x ∈ (A.bc σ).lattice →
        z • x ∈ (A.bc σ).lattice → z ∈ k) ∧
      Transcendental k (A.period : ℂ) := by
  let B := A.res ℚ
  have hd : 0 < B.dim := by
    rw [← GS.finrank_lie, finrank_pos_iff] at hA ⊢
    exact (A.resLie ℚ).toEquiv.nontrivial
  rw [← A.period_res]
  refine ⟨⨅ c : {z : ℂ // z ≠ 0}, (scalar c).stationary,
    le_iInf (fun _ => Journey.alg_le_stationary _),
    ?_, scalar_transcendental hd (by exact_mod_cast B.period_ne_zero) (fun c hc =>
      ⟨iInf_le (fun x : {z : ℂ // z ≠ 0} => (scalar x).stationary) ⟨c, hc⟩, restore B c⟩)⟩
  intro σ x z hx h k
  have e : σ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := Subsingleton.elim ..
  have := Algebra.FormallyUnramified.of_isSeparable ℚ K
  let u := A.resIns _ _ e
  have r := A.resIns_resCoord e
  rw [← SetLike.mem_coe, IntermediateField.coe_iInf, Set.mem_iInter]
  intro c
  refine ratio B c c.prop (u.lie x) z ?_ (u.onLattice ⟨_, h⟩).prop ?_
  · intro hn
    apply hx
    have : (u ≫ A.resCoord _ _ e).lie x = 0 := by
      change (A.resCoord _ _ e).lie (u.lie x) = _
      rw [hn, map_zero]
    rw [r] at this
    exact this
  · erw [← map_smul u.lie z x]
    exact (u.onLattice ⟨_, k⟩).prop

end Turn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio
