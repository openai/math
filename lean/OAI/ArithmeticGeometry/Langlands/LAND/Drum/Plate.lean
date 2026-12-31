module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Routes
import OAI.NumberTheory.Langlands.Tensor.Move

/-! # A width budget for routed prices -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {F S R D I : Type} [Field F]

def Plate (g : Price S F) (z : S) (Y : Format S R) (d : Format S D) (b : ℝ) : Prop :=
  ∃ s : Finset S, z ∈ s ∧ Y.On s ∧ d.On s ∧ g.width .trivial s ≤ b

variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] [Fintype I]

def radius (y : I → S) : ℝ := ∑ i, ‖y i‖

omit [InnerProductSpace ℝ S] in
lemma radius_nn (y : I → S) : 0 ≤ radius y := by unfold radius; positivity

lemma layer_plate {a : S} {g : Price S F} (geo : Geo a g) {y : I → S} {d : Format S D}
    (hd : ↑d.support ⊆ Set.range y) (l : ℝ) (hl : 0 ≤ l) (b : ℝ)
    (hb : l + 2*radius y ≤ b) (A : Type) :
    Plate g 0 (slots A (layer a l y)) d b := by
  let z := l • a
  let x (i : Option I) : S := i.elim 0 y
  let f := Sum.elim x (fun i ↦ z + x i)
  let base : Option I ⊕ Option I → S := Sum.elim (fun _ ↦ 0) (fun _ ↦ z)
  have h : Finset.univ.image base = {0,z} := by
    ext
    simp [Sum.exists, base, eq_comm]
  refine ⟨Finset.univ.image f, Finset.mem_image.mpr ⟨.inl none,Finset.mem_univ _,rfl⟩,
    slots_on ?_, Format.on_iff.mpr ?_, ?_⟩
  · exact fun i ↦ Finset.mem_image.mpr ⟨.inr i,Finset.mem_univ _,rfl⟩
  · intro s hs
    obtain ⟨i,rfl⟩ := hd hs
    exact Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,rfl⟩
  · refine (geo.law.width_image_le _ base f).trans (le_trans ?_ hb)
    rw [h, ← Price.gap_def]
    simp [Fintype.sum_sum_type, geo.law.gap_eq, base,f,z,x,radius, norm_smul,
      geo.unit, abs_of_nonneg hl, Fintype.sum_option, two_mul]

lemma range_cover (a : S) (y : I → S) :
    (runway a).Cover (Set.range y) (radius y) := by
  refine ⟨radius_nn _, ?_⟩
  intro _ _ g τ law side t ht
  let x (i : Option I) := i.elim 0 y
  have sub : insert (runway a).center t ⊆ Finset.univ.image x := by
    rw [Finset.insert_subset_iff, center]
    refine ⟨Finset.mem_image.mpr ⟨none,Finset.mem_univ _,rfl⟩,?_⟩
    intro s hs
    obtain ⟨i,rfl⟩ := ht hs
    exact Finset.mem_image.mpr ⟨some i,Finset.mem_univ _,rfl⟩
  refine (law.width_mono side sub).trans
    ((law.width_image_le _ (fun _ ↦ 0) x).trans ?_)
  rw [show Finset.univ.image (fun _ : Option I ↦ (0:S)) = {0} by ext; simp [eq_comm]]
  simp [law.width_singleton, law.gap_eq, x, Fintype.sum_option, radius]

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
