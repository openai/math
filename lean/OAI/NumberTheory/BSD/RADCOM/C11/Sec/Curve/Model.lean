module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Exists
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Vanishing
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Length

/-! Realization, detection and rank of curve codes. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Sheet SectCode AG AG.Space

/-- A set larger than a finite list of numbers. -/
lemma exists_finset_large {α ι : Type*} [Finite ι] {U : Set α} (hU : U.Infinite) (d : ι → ℤ) :
    ∃ S : Finset α, ↑S ⊆ U ∧ ∀ i, d i < S.card := by
  obtain ⟨b,hb⟩ := (Set.finite_range d).bddAbove
  obtain ⟨S,hS,c⟩ := hU.exists_subset_card_eq (b.toNat + 1)
  exact ⟨S,hS,fun i ↦ lt_of_le_of_lt (hb (Set.mem_range_self i)) (by omega)⟩

lemma exists_superset_large {α ι : Type*} [Infinite α] [Finite ι] (S : Finset α) (d : ι → ℤ) :
    ∃ T : Finset α, S ⊆ T ∧ ∀ i, d i < T.card := by
  classical
  obtain ⟨T,-,hT⟩ := exists_finset_large (α := α) Set.infinite_univ d
  refine ⟨S ∪ T, Finset.subset_union_left, fun i ↦ lt_of_lt_of_le (hT i) ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.subset_union_right (s₁ := S) (s₂ := T))

variable {C : Sheet} [C.Linear KB] {V : C.Ob} {I Λ : Type}
  (g : Grid V I Λ)

lemma Grid.lane_eq_mask (S : Set Λ) :
    g.lane S = g.mask (Prod.fst ⁻¹' S) := rfl

variable [Fintype I] (A : Atlas I Λ) (x : I → ℤ) (a : I → Γ)
  {H : Line M} {h : ℤ} [CodeFacts]

namespace Atlas

theorem curve_separates (hH : IsTwist H h) {S : Finset Γ} (hS : ∀ i, h + A.width i x < S.card) :
    Separates (A.curveCode x a H) S :=
  fun w _ hu ↦ CodeFacts.code_detect (A.curveLine_twist x a hH w) hu (hS w.1)

theorem curve_separable [Finite Λ] (hH : IsTwist H h) :
    ∃ S, S.Finite ∧ Separates (A.curveCode x a H) S := by
  obtain ⟨S, -, hs⟩ := exists_finset_large (α := Γ) Set.infinite_univ (fun i ↦ h + A.width i x)
  exact ⟨S, S.finite_toSet, A.curve_separates x a hH hs⟩

theorem curve_finrank (hH : IsTwist H h) (hp : ∀ i, 0 < h + A.width i x) (w) :
    (Module.finrank KB (A.curveCode x a H w) : ℝ) = h + (A.width w.1 x : ℝ) := by
  rw [curveCode, CodeFacts.code_finrank (A.curveLine_twist x a hH w) (hp w.1)]
  exact_mod_cast Int.toNat_of_nonneg (hp w.1).le

end Atlas

namespace Grid

variable [C.Reg]

section
variable [Finite Λ]

theorem curve_model (hH : IsTwist H h) :
    (g.curve A x a H).IsModel g.B (g.curveReturn x a) (A.curveCode x a H) := by
  obtain ⟨S, hS, hd⟩ := A.curve_separable x a hH
  exact isModel _ (fun _ ↦ g.σ_unit _) hS hd

theorem curve_detects (hH : IsTwist H h) {S : Finset Γ} (hS : ∀ i, h + A.width i x < S.card) :
    (g.curve A x a H).Detects S :=
  (g.curve_model A x a hH).detects_of_finite S.finite_toSet (A.curve_separates x a hH hS)

theorem curve_detects_of_infinite (hH : IsTwist H h) {S : Set Γ} (hS : S.Infinite) :
    (g.curve A x a H).Detects S := by
  obtain ⟨T, hT, ht⟩ := exists_finset_large hS (fun i ↦ h + A.width i x)
  exact fun _ hy hy' ↦ g.curve_detects A x a hH ht hy (fun t h ↦ hy' t (hT h))

end

open OAI.NumberTheory.HeckeWeil.AR

variable [Fintype Λ] [C.Length] [C.Complete]

theorem curve_rk (hH : IsTwist H h) (hp : ∀ i, 0 < h + A.width i x) :
    (g.curve A x a H).obj.rk = ∑ i, (h + (A.width i x : ℝ)) * len (g.lane.cut {i}) := by
  obtain ⟨S, hS, hd⟩ := A.curve_separable x a hH
  exact (g.curve_model A x a hH).rk_obj hS hd _ _ Prod.fst_surjective g.lane_eq_mask
    (fun i ↦ _) (A.curve_finrank x a hH hp)

theorem curve_rk_const (hH : IsTwist H h) {n : ℤ} (hn : 0 < n)
    (he : ∀ i, h + A.width i x = n) :
    (g.curve A x a H).obj.rk = n * V.rk := by
  rw [g.curve_rk A x a hH (fun i ↦ (he i).symm ▸ hn), ← g.lane.sum_len_cut, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_add, he]

theorem curve_through_im (hH : IsTwist H h) (hp : ∀ i, 0 < h + A.width i x)
    {p : V.End} (hc : g.Commutes p) (he : p * p = p) :
    len ((g.curve A x a H).through p.arr.im) =
      ∑ i, (h + (A.width i x : ℝ)) * len (p.arr.im ⊓ g.lane.cut {i}) := by
  obtain ⟨S, hS, hd⟩ := A.curve_separable x a hH
  exact (g.curve_model A x a hH).len_through_im hS hd _ _ Prod.fst_surjective g.lane_eq_mask
    (fun i ↦ _) (A.curve_finrank x a hH hp) hc.B (fun _ ↦ hc.σ _) he

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
