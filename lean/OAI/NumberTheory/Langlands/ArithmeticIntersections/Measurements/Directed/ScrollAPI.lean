module

public import OAI.CategoryTheory.Langlands.SingularAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.SingularScroll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ArithKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Laws of the arithmetic scrolls

Also compatibility with Junction sources.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Arith
open scoped Ac

class GenScrollAPI (R : Arith) [Compatible R] [BandAPI R] : Prop where
  genScroll_law (W : Set R.Place) : (genScroll W).Law (genKit W)

class LocScrollAPI (R : Arith) [SlopeTensor R] [BandAPI R] : Prop where
  locScroll_law (v : R.Place) [v.Central] (e) : (locScroll v e).Law (localKit v)

export GenScrollAPI (genScroll_law)
export LocScrollAPI (locScroll_law)

namespace Junction

open CategoryTheory.Langlands

open MeasureTheory

variable {R : Arith} [BandAPI R]

section
variable (W : Set R.Place)

private def genAnchor : Anchor R (Tensor.onStamp (R.boundCat W)) (genKit W) where
  map := (R.bound W).incl.map
  map_id := (R.bound W).incl.map_aid
  map_add := (R.bound W).incl.map_add
  map_seq := (R.bound W).incl.map_seq
  map_tensor {X Y Z U} f g := Subtype.ext (Bundle.map_tensor X Z Y U f g)
  map_assoc X Y Z := Subtype.ext (Bundle.map_tAssoc_hom X Y Z)
  map_braid X Y := Subtype.ext (Bundle.map_tBraid_hom X Y)
  rank _ := rfl
  fits _ _ hs := and_iff_right hs
  free f := ⟨f, rfl⟩

lemma genScroll_source [Coherent R] [SingAPI R.G] {I : Type}
    (o : Observation I (R.boundCat W)) (h : ∀ j, o.read j = genScroll W) :
    Source R (Tensor.onStamp (R.boundCat W)) (genKit W) o := by
  refine ⟨genAnchor W, fun j => ?_⟩
  rw [h]
  intro A J B p i hs c
  have e : singLaw A.hn B.hn (A.map B (p ≫ₐ i)) = singLaw J.hn J.hn (aid _) := by
    have hp := A.epic_map J hs.epic
    have hi := (J.monic_map_iff B i).mpr hs.satMono.monic
    have ef : hp.pushScore A.hn = J.hn := by ext t : 2; exact hs.push t
    have eg : hi.pullScore B.hn = J.hn := by ext t : 2; exact hs.pull t
    unfold singLaw
    rw [A.map_seq J, pairSingLaw_factor _ _ hp hi, ef, eg, pairSingLaw_aid]
  change J.rank ≤ (singLaw (A.hn.scale c) (B.hn.scale c) (A.map B (p ≫ₐ i))).real {0}
  rw [singLaw_scale _ _ _ (show 0 ≤ (c : ℝ) from c.property), e,
    ← singLaw_scale _ _ _ (show 0 ≤ (c : ℝ) from c.property), singLaw_aid]
  change J.rank ≤ (ENNReal.ofReal J.rank • Measure.dirac (0 : ℝ)).real {0}
  simp [measureReal_def]
  exact (ENNReal.toReal_ofReal (R.rank_nonneg J.gen)).ge

end

variable [SlopeTensor R] (v : R.Place) [v.Central]

private def locAnchor : Anchor R (Tensor.onStamp v.L) (localKit v) where
  map := v.atL.map
  map_id := v.atL.map_aid
  map_add := v.atL.map_add
  map_seq := v.atL.map_seq
  map_tensor _ _ := v.atL_tensor_map _ _
  map_assoc _ _ _ := rfl
  map_braid _ _ := rfl
  rank _ := rfl
  fits _ _ hs := and_iff_right hs
  free f := ⟨f, rfl⟩

lemma locScroll_source [Coherent R] [LocalSingAPI R] {I : Type}
    (o : Observation I v.L) (h : ∀ j, ∃ e, o.read j = locScroll v e) :
    Source R (Tensor.onStamp v.L) (localKit v) o := by
  refine ⟨locAnchor v, fun j => ?_⟩
  obtain ⟨e, he⟩ := h j
  rw [he]
  intro A J B p i hs c
  have h := v.singLaw_strict e (show Mor A.inB J.inB from p)
    (show Mor J.inB B.inB from i) hs.epic hs.satMono
  change J.rank ≤ (v.singLaw e (v.atL.map (show Mor A.inB B.inB from p ≫ₐ i))).real {0}
  rw [h]
  simp [measureReal_def]
  exact (ENNReal.toReal_ofReal (R.rank_nonneg J.gen)).ge

end Junction

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
