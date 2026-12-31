module

public import OAI.NumberTheory.Langlands.AG.ChowCut
public import OAI.NumberTheory.Langlands.AG.ProjLine

/-!
# Rational equivalence via P¹-families
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space ProjLine

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

namespace Cy

/-- Points not on either face. -/
def interior (X : Space k) : Set (ProjLine X).Pt :=
  {p | ∀ i, p ∉ Set.range (ptMap (face X i))}

/-- Admissible P¹-families: no component contained in either face.
Suffices for the single cut defining each restriction. -/
def admissible (X : Space k) : Submodule ℚ (Cy (ProjLine X)) :=
  supported (interior X)

/-- Restrict to a face. -/
def faceCut (X : Space k) (i : Fin 2) : Cy (ProjLine X) →ₗ[ℚ] Cy X :=
  cut (faceOp X i)

/-- Boundary. -/
def boundary (X : Space k) : Cy (ProjLine X) →ₗ[ℚ] Cy X :=
  faceCut X 0 - faceCut X 1

variable {X : Space k}

lemma boundary_apply (z : Cy (ProjLine X)) :
    boundary X z = faceCut X 0 z - faceCut X 1 z := rfl

/-- Boundaries in dimension d. -/
def rational (X : Space k) (d : ℤ) : Submodule ℚ (Cy X) :=
  (admissible X ⊓ graded _ (d+1)).map (boundary X)

lemma mem_rational {d : ℤ} {z : Cy X} :
    z ∈ rational X d ↔ ∃ w ∈ admissible X, w ∈ graded _ (d+1) ∧ boundary X w = z := by
  change (∃ w, (_ ∧ _) ∧ _) ↔ _
  simp only [and_assoc]
  rfl

end Cy

variable (k) in
/-- Presentation: Chow relations come from P¹-families. -/
class CycleRelAPI : Prop where
  rational {X : Space k} [Good X] {d : ℤ} {z : Cy X}
    (hd : z ∈ Cy.graded X d) (hz : Cy.classMap X z = 0) : z ∈ Cy.rational X d

namespace Cy

variable [CycleAPI k] [ProjLineAPI k]
variable {X : Space k} [Good X] {d : ℤ} {z : Cy X} {w : Cy (ProjLine X)}

lemma classMap_faceCut (w : Cy (ProjLine X)) (i : Fin 2) :
    classMap X (faceCut X i w) = (faceOp X i).eval (classMap _ w) :=
  classMap_cut _ _

lemma classMap_boundary (w : Cy (ProjLine X)) : classMap X (boundary X w) = 0 := by
  rw [boundary_apply, map_sub, classMap_faceCut, classMap_faceCut, faceOp_eval,
    faceOp_eval, sub_self]

lemma classMap_rational (hz : z ∈ rational X d) : classMap X z = 0 := by
  obtain ⟨_,_,_,rfl⟩ := mem_rational.mp hz
  exact classMap_boundary _

lemma iDim_face (x : X.Pt) (i : Fin 2) : iDim (ptMap (face X i) x) = iDim x := by
  refine le_antisymm (CycleAPI.ptMap_le _ _) ?_
  have h := CycleAPI.ptMap_le (π X) (ptMap (face X i) x)
  rwa [← ptMap_comp, face_π, ptMap_id] at h

/-- The expected dimension condition for both face cuts. -/
lemma mem_admissible_iff (hd : w ∈ graded _ d) :
    w ∈ admissible X ↔ ∀ i, ptMap (face X i) ⁻¹' carrier w ⊆ dimLE X (d-1) := by
  constructor
  · intro hw i x hx
    rw [mem_dimLE, ← iDim_face x i]
    obtain ⟨p,hp,he⟩ := Set.mem_iUnion₂.mp hx
    have ne : p ≠ ptMap (face X i) x := fun e => hw hp i ⟨x,e.symm⟩
    have := CycleAPI.t0 (ProjLine X)
    have h := iDim_lt (CycleAPI.dim_finite _) ((pt_le_iff.mpr he).lt_of_ne ne)
    rw [mem_graded.mp hd p hp] at h
    omega
  · rintro h _ hp i ⟨x,rfl⟩
    have he := mem_graded.mp hd _ hp
    rw [iDim_face] at he
    have : iDim x ≤ d-1 := h i (supported_carrier w hp)
    omega

variable [FlatAPI k]

lemma faceCut_graded (hd : w ∈ graded _ d) (i : Fin 2) : faceCut X i w ∈ graded X (d-1) :=
  cut_graded (faceOp_degree X i) hd

lemma boundary_graded (hd : w ∈ graded _ d) : boundary X w ∈ graded X (d-1) :=
  (graded _ _).sub_mem (faceCut_graded hd _) (faceCut_graded hd _)

lemma graded_rational (hz : z ∈ rational X d) : z ∈ graded X d := by
  obtain ⟨_,_,hw,rfl⟩ := mem_rational.mp hz
  simpa using boundary_graded hw

/-- Chow relations in dimension d. -/
lemma rational_iff [CycleRelAPI k] :
    z ∈ rational X d ↔ z ∈ graded X d ∧ classMap X z = 0 :=
  ⟨fun h => ⟨graded_rational h, classMap_rational h⟩, fun h => CycleRelAPI.rational h.1 h.2⟩

end Cy
end OAI.NumberTheory.Langlands.AG
