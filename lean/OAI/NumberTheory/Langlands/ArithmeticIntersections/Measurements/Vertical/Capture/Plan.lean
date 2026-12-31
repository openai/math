module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Model
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stripe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellFacets
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
# Plan to capture a cell
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Capture

open Assembly

/-- A finite facet presentation usable by `Assembly`. -/
structure Facets (C : Cell Plane) where
  s : Finset Price
  ne : ∀ f ∈ s, f.1 ≠ 0
  eq : (C : Set Plane) = region s
  gap : C.IsCentral ∨ ∃ f ∈ s, 0 < f.2

lemma facets_exist (C : Cell Plane) : Nonempty (Facets C) := by
  classical
  obtain ⟨s,he,hn,hg⟩ := C.exists_facets
  refine ⟨⟨s.image fun f => (f.1,-f.2),?_,?_,?_⟩⟩
  · rw [Finset.forall_mem_image]; exact hn
  · ext z
    simp only [SetLike.mem_coe,region, Set.mem_ofPred,eval,he,Finset.forall_mem_image, ← sub_eq_add_neg,sub_neg]
  · refine or_iff_not_imp_left.mpr (fun hc => ?_)
    obtain ⟨f,hf,h⟩ := hg hc
    exact ⟨_,Finset.mem_image_of_mem _ hf,neg_pos.mpr h⟩

/-- One chunk in a capture decomposition. -/
inductive Slice
  | low (c : ℝ) (hc : c ≠ 0)
  | high (c : ℝ) (hc : c ≠ 0)
  | mid (C : Cell Plane) (c d : ℝ) (hle : c ≤ d) (hc : c ≠ 0) (hd : d ≠ 0)
      (h : C ≤ stripe hc hd) (s : Facets C)

namespace Slice

def cell : Slice → Cell Plane
  | .low _ hc => below hc
  | .high _ hc => above hc
  | .mid C .. => C

def right : Slice → Finset ℝ
  | .low c _ => {c}
  | .high .. => ∅
  | .mid _ _ d .. => {d}

def left : Slice → Finset ℝ
  | .low .. => ∅
  | .high c _ => {c}
  | .mid _ c .. => {c}

/-- Additional rays (besides vertical rails). -/
def rays : Slice → Finset Price
  | .low .. | .high .. => ∅
  | .mid _ _ _ _ _ _ _ s => s.s

end Slice

structure Plan (C : Cell Plane) where
  I : Type
  [fintype : Fintype I]
  piece : I → Slice
  target : I
  eq : (piece target).cell = C
  disjoint : ∀ i, i ≠ target → Disjoint (piece i).cell C
  sum {A : Type 1} [CommRing A] (P : CellCuts Plane A) (x : A) :
    ∑ i, P.proj (piece i).cell x = x

attribute [instance] Plan.fintype


lemma Plan.identify {A : Type*} [CommRing A] {P : CellCuts Plane A}
    {C} (F : Plan C) {x : F.I → A} (h : ∀ i, P.On (F.piece i).cell (x i)) :
    P.proj C (∑ i, x i) = x F.target := by
  rw [map_sum,Finset.sum_eq_single_of_mem F.target (Finset.mem_univ _)
    (fun i _ hi => (h i).disjoint (F.disjoint i hi))]
  simpa [F.eq] using (h F.target).proj_eq

lemma Plan.exists {C : Cell Plane} (hc : C.CompactVert) : Nonempty (Plan C) := by
  obtain ⟨d,hd,h⟩ := exists_stripe hc
  obtain ⟨s,k,hC⟩ := Cell.exists_isSubdivision_mem h
  have hd' : -d ≠ 0 := neg_ne_zero.mpr hd.ne'
  have hle : -d ≤ d := by linarith
  let f : Bool ⊕ s → Slice := Sum.elim (fun b => Bool.rec (.high _ hd.ne') (.low _ hd') b)
    (fun i => .mid i _ _ hle hd' hd.ne' (k.le _ i.property) (facets_exist i).some)
  refine ⟨⟨_,f,.inr ⟨C,hC⟩,rfl,?_,?_⟩⟩
  · rintro ((_ | _) | i) hi
    · exact (disjoint_below_above (hd := hd.ne') le_rfl).symm.mono_right (h.trans inf_le_right)
    · exact (disjoint_below_above (hc := hd') le_rfl).mono_right (h.trans inf_le_left)
    · exact k.disjoint i.property hC fun e => hi (congrArg _ (Subtype.ext e))
  · intro A _ P x
    rw [Fintype.sum_sum_type,Fintype.sum_bool]
    have e := (Finset.sum_coe_sort s (fun i => P.proj (id i) x)).trans (P.sum_proj k x)
    exact (congrArg (_ + ·) e).trans (proj_three P hd' hd.ne' hle x)

end Capture

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
