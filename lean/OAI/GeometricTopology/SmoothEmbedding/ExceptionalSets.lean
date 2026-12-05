module

public import OAI.GeometricTopology.SmoothEmbedding.ClosedSets
public import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace OAI

@[expose] public section

namespace GeometricTopology.SmoothEmbedding
open Set Metric Filter Topology TopologicalSpace Function Module
open scoped NNReal ContDiff
set_option autoImplicit false
noncomputable section
variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def HasLowerHausdorffDimension (U : Set X) := dimH U < finrank ℝ X
namespace HasLowerHausdorffDimension
variable {U V : Set X}
omit [FiniteDimensional ℝ X] in
lemma mono (h : HasLowerHausdorffDimension V) (u : U ⊆ V) : HasLowerHausdorffDimension U :=
    lt_of_le_of_lt (dimH_mono u) h
omit [FiniteDimensional ℝ X] in
lemma union (h : HasLowerHausdorffDimension V) (u : HasLowerHausdorffDimension U) :
    HasLowerHausdorffDimension (V ∪ U) := by rw [HasLowerHausdorffDimension, dimH_union]; exact max_lt h u
omit [FiniteDimensional ℝ X] in
lemma dense (h : HasLowerHausdorffDimension U) : Dense Uᶜ := dense_compl_of_dimH_lt_finrank h
omit [FiniteDimensional ℝ Y] in
lemma image {f : X → Y} (p : ∀ x ∈ U, ContDiffAt ℝ 1 f x) (n : finrank ℝ X < finrank ℝ Y) :
    HasLowerHausdorffDimension (f '' U) := by
 have v : dimH (f '' U) ≤ _ := dimH_image_le_of_locally_lipschitzOn (fun x d => by
   obtain ⟨b,r,c,k⟩:=(p x d).exists_lipschitzOnWith; exact ⟨_,_,nhdsWithin_le_nhds c,k⟩ ) -- `_`
 apply lt_of_le_of_lt v; exact (le_trans (dimH_mono (subset_univ _)) (le_of_eq (Real.dimH_univ_eq_finrank X))).trans_lt (Nat.cast_lt.mpr n)
end HasLowerHausdorffDimension

/-- An exceptional locus, when perturbing by two adjustable vector parameters. `U` can cut
out any corners, doesn't have to be open. -/
lemma exceptionalPairs {U : Set X} {f : X → E} {a b : X → ℝ} (p : ∀ x ∈ U, ContDiffAt ℝ 1 f x)
  (q : ∀ x ∈ U, ContDiffAt ℝ 1 a x) (r : ∀ x ∈ U, ContDiffAt ℝ 1 b x) (h : ∀ x ∈ U, a x ≠ 0 ∨ b x ≠ 0)
    (u : finrank ℝ X < finrank ℝ E) : HasLowerHausdorffDimension {y : E × E | ∃ x ∈ U, f x = a x • y.1 + b x • y.2} := by
 let A := U \ a⁻¹' {0}; let B := U \ b⁻¹' {0}
 let F (z : X × E) := ( (a z.1)⁻¹ • (f z.1 - b z.1 • z.2), z.2)
 let G (z : X × E) := (z.2, (b z.1)⁻¹ • (f z.1-a z.1 • z.2))
 have t {x} (d : x ∈ A ×ˢ (univ : Set E)) : ContDiffAt ℝ 1 F x :=
   ((((q _ d.1.1).inv (show a x.1 ≠ 0 from d.1.2)).comp x contDiffAt_fst).smul (((p _ d.1.1).comp x contDiffAt_fst).sub
     (((r _ d.1.1).comp x contDiffAt_fst).smul contDiffAt_snd))).prodMk contDiffAt_snd
 have v {x} (d : x ∈ B ×ˢ (univ : Set E)) : ContDiffAt ℝ 1 G x := contDiffAt_snd.prodMk
   ((((r _ d.1.1).inv (show b x.1 ≠ 0 from d.1.2)).comp x contDiffAt_fst).smul (((p _ d.1.1).comp x contDiffAt_fst).sub
     (((q _ d.1.1).comp x contDiffAt_fst).smul contDiffAt_snd)))
 have a' : finrank ℝ (X×E) < finrank ℝ (E×E) := by simpa
 refine ((HasLowerHausdorffDimension.image (@t) a').union (HasLowerHausdorffDimension.image (@v) a')).mono (fun y h' =>?_); obtain ⟨x, k, t⟩ := h'
 rcases h _ k with w|w
 · exact Or.inl ⟨(x, y.2), ⟨⟨k, w⟩, mem_univ _⟩, by simp [F, t, inv_smul_smul₀ w]⟩
 exact Or.inr ⟨(x, y.1), ⟨⟨k, w⟩, mem_univ _⟩, by simp [G, t, inv_smul_smul₀ w]⟩

/-- Schematic marker for finite smooth obstacles, on compacts. -/
inductive CurveUnion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set E → Prop
| none : CurveUnion E ∅
| one (f : ℝ → E) (K : Set ℝ) (k : IsCompact K) (w : ∀ x ∈ K, SmoothNear f x) : CurveUnion E (f '' K)
| join {u v : Set E} : CurveUnion E u → CurveUnion E v → CurveUnion E (u ∪ v)

namespace CurveUnion
variable {U : Set X} (h : CurveUnion X U)
omit [FiniteDimensional ℝ X] in
lemma singleton (x : X) : CurveUnion X {x} := by
 have a : {x} = (fun y : ℝ => x) '' {0} := by simp
 rw [a]; exact one _ _ isCompact_singleton fun _ _ => SmoothNear.of contDiff_const
include h
omit [FiniteDimensional ℝ X] in
lemma compact : IsCompact U := by induction h with
 | none => exact isCompact_empty
 | one f u a v => exact a.image_of_continuousOn (fun x t => (v x t).cont.continuousWithinAt)
 | join x y a b => exact a.union b
omit [FiniteDimensional ℝ X] in
lemma shift (v : SmoothHomeomorph X) : CurveUnion X (v '' U) := by
 induction h with
 | none => rw [image_empty]; exact none
 | one f u a c => rw [← image_comp]; exact one _ _ a (fun x p => (c x p).comp (v.regularAt _).smoothNear)
 | join f g a b=> rw [image_union]; exact a.join b -- dot notation takes implicit?
end CurveUnion
end
end GeometricTopology.SmoothEmbedding

end

end OAI
