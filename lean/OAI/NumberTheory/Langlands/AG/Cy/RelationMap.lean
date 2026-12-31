module

public import OAI.NumberTheory.Langlands.AG.Relations
public import OAI.NumberTheory.Langlands.AG.ChowSquare
public import OAI.NumberTheory.Langlands.AG.FlatCycles

/-!
# Transport of rational relations
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space ProjLine
namespace Cy

open Langlands

variable {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y}

lemma preimage_interior (f : X ⟶ Y) :
    ptMap (ProjLine.map f) ⁻¹' interior Y = interior X := by
  ext x
  change (∀ i, x ∉ ptMap (ProjLine.map f) ⁻¹' Set.range (ptMap (face Y i))) ↔ _
  simp_rw [← (face_pb f _).flip.range_ptMap]
  rfl

variable [ChowBM k] [Biv (Space k)] [Orientation k]

omit [Biv (Space k)] [Orientation k] in
lemma push_admissible (f : X ⟶ Y) {w : Cy (ProjLine X)} (hw : w ∈ admissible X) :
    push (ProjLine.map f) w ∈ admissible Y := by
  apply push_supported _ hw
  change interior X ⊆ ptMap (ProjLine.map f) ⁻¹' interior Y
  exact (preimage_interior f).ge

variable [Good X] [Good Y] [ProjLineAPI k] {d : ℤ}

section

variable [CycleAPI k] [FlatAPI k] {w : Cy (ProjLine X)}

lemma faceCut_push (hf : BProper f) (hw : w ∈ admissible X)
    (hd : w ∈ graded _ d) (i : Fin 2) :
    faceCut Y i (push (ProjLine.map f) w) = push f (faceCut X i w) := by
  rw [faceCut, faceCut, cut_push' (face_pb f i) (faceOp_degree Y i)
    (hf.base (ProjLine.pb f).flip) hd ((mem_admissible_iff hd).mp hw i),
    faceOp_base]

lemma boundary_push (hf : BProper f) (hw : w ∈ admissible X) (hd : w ∈ graded _ d) :
    boundary Y (push (ProjLine.map f) w) = push f (boundary X w) := by
  rw [boundary_apply, boundary_apply, faceCut_push hf hw hd, faceCut_push hf hw hd, map_sub]

lemma push_rational (hf : BProper f) {z : Cy X} (hz : z ∈ rational X d) :
    push f z ∈ rational Y d := by
  obtain ⟨w, hw, hd, rfl⟩ := mem_rational.mp hz
  exact mem_rational.mpr ⟨_, push_admissible f hw,
    push_graded (hf.base (ProjLine.pb f).flip) hd, boundary_push hf hw hd⟩

end

variable [FlatCyclesAPI k] {w : Cy (ProjLine Y)} {e : ℕ}

lemma pull_admissible (hf : BFlat f e) (hw : w ∈ admissible Y) :
    pull (ProjLine.map f) w ∈ admissible X := by
  rw [admissible, ← preimage_interior f]
  exact pull_supported (hf.base (ProjLine.pb f).flip) hw

variable [FlatAPI k]

lemma faceCut_pull (hf : BFlat f e) (hw : w ∈ admissible Y)
    (hd : w ∈ graded _ d) (i : Fin 2) :
    faceCut X i (pull (ProjLine.map f) w) = pull f (faceCut Y i w) := by
  have hg := hf.base (ProjLine.pb f).flip
  have h := cut_interchange (face_pb f i) (faceOp_degree Y i) hg.degree hd
    (hf.dimLE_pre ((mem_admissible_iff hd).mp hw i))
  rw [faceOp_base, flatOp_base hg] at h
  exact h

lemma boundary_pull (hf : BFlat f e) (hw : w ∈ admissible Y) (hd : w ∈ graded _ d) :
    boundary X (pull (ProjLine.map f) w) = pull f (boundary Y w) := by
  rw [boundary_apply, boundary_apply, faceCut_pull hf hw hd, faceCut_pull hf hw hd, map_sub]

lemma pull_rational (hf : BFlat f e) {z : Cy Y} (hz : z ∈ rational Y d) :
    pull f z ∈ rational X (d+e) := by
  obtain ⟨w,hw,hd,rfl⟩ := mem_rational.mp hz
  exact mem_rational.mpr ⟨_,pull_admissible hf hw, by
    rw [add_right_comm]; exact pull_graded (hf.base (ProjLine.pb f).flip) hd,
    boundary_pull hf hw hd⟩

end Cy
end OAI.NumberTheory.Langlands.AG
