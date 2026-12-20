module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Vanishing
public import OAI.NumberTheory.BSD.RADCOM.Selector.Sheet
public import Mathlib.LinearAlgebra.Dimension.Finrank
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Align

/-! Coordinate description of evaluated codes. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SectCode
open Sheet

variable {C : Sheet} {T : Type} {V : C.Ob} (s : SectCode V T)

open Ob Hom Module

variable {K W : Type} [Field K] [C.Linear K]
  {B : (W → K) →ₐ[K] V.End}
  {ρ : T → V.End}
  {D : W → Submodule K (T → K)}

variable {s} {J : Type} [Fintype J]

/-- j-th slot supported at parameters w for which j ∈ S w. -/
def masks (B : (W → K) →ₐ[K] V.End) (S : W → Finset J) : C.Cut :=
  (V.colsStack J).box fun j ↦ (Selector.ofPi B).cut {w | j ∈ S w}

namespace IsModel
variable (h : s.IsModel B ρ D) {e : J → T} (S : W → Finset J)
include h

private theorem in_mask (M : Matrix J J (W → K))
    (hi : ∀ w, ∀ j ∈ S w, ∃ v ∈ D w, ∀ k, v (e k) = M k j w) :
    (V.opM (M.map B)).arr.map (masks B S) ≤ (s.raws ρ e).arr.im := by
  apply (Stack.map_box_le_iff _ _).mpr
  intro j
  let a := ({w | j ∈ S w} : Set W).indicator (1 : W → K)
  have hex (w) : ∃ v ∈ D w, ∀ k, v (e k) = M k j w * a w := by
    by_cases hw : j ∈ S w
    · simpa [a, hw] using hi w j hw
    · exact ⟨0, (D w).zero_mem, fun _ ↦ by simp [a, hw]⟩
  choose v hv bv using hex
  obtain ⟨g, hg⟩ := h.generate v hv
  have eq : (V.opM (M.map B) ⊚ₜ V.cinc j) ⊚ₜ B a = s.raws ρ e ⊚ₜ g := by
    apply cproj_ext; intro k
    rw [h.raws_gen e hg, cproj_col, ← comp_assoc, cproj_opM_cinc, Matrix.map_apply,
      ← mul_def, ← map_mul]
    exact congrArg B (funext fun w ↦ (bv w k).symm)
  change ((V.opM (M.map B) ⊚ₜ V.cinc j).arr.map (B a).arr.im) ≤ _
  rw [← Arr.im_comp, ← arr_comp, eq, arr_comp, Arr.im_comp]
  exact Arr.map_le_im ..

private theorem out_mask (N : Matrix J J (W → K))
    (ho : ∀ w, ∀ v ∈ D w, ∀ j ∉ S w, ∑ k, N j k w * v (e k) = 0) :
    (V.opM (N.map B) ⊚ₜ s.raws ρ e).arr.im ≤ masks B S := by
  apply h.im_le
  intro v hv g hg
  rw [comp_assoc, h.raws_gen e hg]
  let b := V.opM (N.map B) ⊚ₜ col B e v
  have typed : b.arr.im ≤ (V.colsStack J).total.full := by
    simpa using b.arr.im_le_full
  apply ((V.colsStack J).le_box_iff typed).mpr
  intro j
  change (V.cproj j).arr.map b.arr.im ≤ _
  have eq : V.cproj j ⊚ₜ b = B (∑ k, N j k * fun w ↦ v w (e k)) := by
    rw [← comp_assoc, cproj_opM, col, cdesc_clift, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (map_mul B _ _).symm
  rw [← Arr.im_comp, ← arr_comp, eq]
  let a := ({w | j ∈ S w} : Set W).indicator (1 : W → K)
  let z := ∑ k, N j k * fun w ↦ v w (e k)
  have za : z = a * z := by
    funext w
    rw [Pi.mul_apply]
    by_cases hm : j ∈ S w
    · simp [a, hm]
    · have hz : z w = 0 := by unfold z; rw [Finset.sum_apply]; exact ho w _ (hv w) j hm
      rw [hz, mul_zero]
  change (B z).arr.im ≤ (B a).arr.im
  rw [za, map_mul, arr_mul, Arr.im_comp]
  exact Arr.map_le_im ..

/-- A detecting evaluation image is a masked box, changed by an invertible
matrix of coefficient functions, then by diagonal returns. -/
theorem im_evs [DecidableEq J] (hd : Separates D (Set.range e))
    (hs : ∀ w, finrank K (D w) = (S w).card) :
    ∃ M : Matrix J J (W → K), IsUnit M ∧
      (s.evs e).im = ((returns ρ e).arr ⊚ V.opMat (M.map B)).map (masks B S) := by
  obtain ⟨M, N, hm, hn, hi, ho⟩ := hd.align S hs
  refine ⟨M, isUnit_iff_exists.mpr ⟨N, hm, hn⟩, ?_⟩
  rw [h.evs_eq, Arr.im_comp, Arr.map_comp, ← arr_opM]
  congr 1
  apply le_antisymm _ (h.in_mask S M hi)
  have hz := (V.opM (M.map B)).arr.map_mono (h.out_mask S N ho)
  rwa [← Arr.im_comp, ← arr_comp, ← comp_assoc, ← opM_mul, ← Matrix.map_mul, hm,
    Matrix.map_one _ (map_zero B) (map_one B), opM_one, one_comp] at hz

end IsModel
end OAI.NumberTheory.BSD.RADCOM.C11.SectCode
