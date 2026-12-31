module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt

/-! Freedom of sector scores in a Shirt. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Function

variable {B : Base} {L : ℝ} {Y : Yard B L} {G : Type} [Fintype G]

theorem SectorRay.scores (G : Type) [Fintype G] [Nonempty G] :
    ∃ f : G → ℝ, Injective f ∧ ∑ i, f i = 0 := by
  let e := Fintype.equivFin G
  let g := fun i => ((e i).val : ℝ)
  refine ⟨fun i => g i - (∑ j, g j) / Fintype.card G, fun i j h => ?_,?_⟩
  · exact e.injective (Fin.ext (Nat.cast_injective (sub_left_inj.mp h)))
  · rw [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity),sub_self]

lemma SectorRay.good_mk (S : SectorRay B G)
    (h : (B.prime S.r).Groups S.v) (w : ∀ i, (S.v i).weight = 1 / Nat.card G)
    (i : Injective S.δ) (e : ∑ j, S.δ j = 0) : S.Good := by
  rename_i t
  refine ⟨h,w,i,?_⟩
  intro u
  obtain rfl : u = t := Subsingleton.elim ..
  exact e

namespace Shirt

def rescore (s : Shirt Y G) (f : G → ℝ) : Shirt Y G :=
  { s with ray := { s.ray with δ := f } }

theorem Valid.rescore [B.R.Coherent] {s : Shirt Y G} (h : s.Valid) {f : G → ℝ}
    (i : Injective f) (e : ∑ j, f j = 0) : (s.rescore f).Valid where
  __ := h
  ray := SectorRay.good_mk _ h.ray.groups h.ray.weight i e
  clearance a b := by
    obtain ⟨H,k⟩ := h.clearance a b
    exact ⟨H,{ k with }⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt
