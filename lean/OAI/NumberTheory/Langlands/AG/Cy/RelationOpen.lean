module

public import OAI.NumberTheory.Langlands.AG.Relations
public import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding

/-!
# Rational presentation via an open neighborhood of both faces
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable [FlatAPI k] [FlatCyclesAPI k] [ProjLineAPI k]
variable {X T : Space k} [Good X] [Good T] {d : ℤ}

namespace Cy

open ProjLine

variable {j : T ⟶ ProjLine X} {f : T ⟶ X} {u : X ⟶ T} {i : Fin 2}

lemma face_cut_open (hj : BFlat j 0) (ef : j ≫ π X = f) (eu : u ≫ j = face X i)
    {δ : Op u} (hd : δ.HasDegree 1) (e : u ≫ f = 𝟙 X)
    (hδ : (flatOp f).thenAs δ e = Op.unit X)
    {w : Cy (ProjLine X)} (hw : w ∈ admissible X) (h : w ∈ graded _ d) :
    cut δ (pull j w) = faceCut X i w := by
  have hπ := projLine_smooth X
  have o : (flatOp j).thenAs δ eu = faceOp X i := by
    apply hπ.strong.cancel (face_rep X i) (face_π X i)
    rw [← Op.assoc _ _ _ hπ.rep hj.rep (.of_good _) ef e,
      flatOp_thenAs hπ.flat hj, hδ, then_faceOp]
  rw [pull, cut_cut eu hj.degree hd h, o]
  · rfl
  · simpa using (mem_admissible_iff h).mp hw i

/-- Rational relations using any open between ProjLine and its faces;
cut operations can be identified by the usual orientation property. -/
lemma rational_open (hj : BFlat j 0) [Mono j] (ef : j ≫ π X = f)
    (v : Fin 2 → (X ⟶ T)) (ev : ∀ i, v i ≫ j = face X i)
    (δ : ∀ i, Op (v i)) (hd : ∀ i, (δ i).HasDegree 1)
    (e : ∀ i, v i ≫ f = 𝟙 X)
    (hδ : ∀ i, (flatOp f).thenAs (δ i) (e i) = Op.unit X)
    (z : Cy X) :
    z ∈ rational X d ↔ ∃ w ∈ graded T (d+1),
      (∀ i, ptMap (v i) ⁻¹' carrier w ⊆ dimLE X d) ∧
      cut (δ 0) w - cut (δ 1) w = z := by
  have comm (w : Cy (ProjLine X)) (hw : w ∈ admissible X) (h : w ∈ graded _ (d+1)) :
      cut (δ 0) (pull j w) - cut (δ 1) (pull j w) = boundary X w := by
    rw [boundary_apply, face_cut_open hj ef (ev 0) (hd 0) (e 0) (hδ 0) hw h,
      face_cut_open hj ef (ev 1) (hd 1) (e 1) (hδ 1) hw h]
  have adm (w : Cy (ProjLine X)) (h : w ∈ graded _ (d+1)) :
      w ∈ admissible X ↔
      ∀ i, ptMap (v i) ⁻¹' carrier (pull j w) ⊆ dimLE X d := by
    rw [mem_admissible_iff h, carrier_pull hj]
    have hh (i) : ptMap (v i) ⁻¹' ptMap j ⁻¹' carrier w =
        ptMap (face X i) ⁻¹' carrier w := by
      ext; simp [← ev]
    simp only [hh, add_sub_cancel_right]
  rw [mem_rational]
  constructor
  · rintro ⟨w,hw,h,rfl⟩
    exact ⟨pull j w, by simpa using pull_graded hj h, (adm w h).mp hw, comm w hw h⟩
  · rintro ⟨w,hw,a,rfl⟩
    obtain ⟨w,_,h,rfl⟩ := exists_pull hj (mono_pt_injective j) (t := Set.univ) supported_univ hw
    exact ⟨w,(adm w h).mpr a,h,(comm w ((adm w h).mpr a) h).symm⟩

end Cy
end OAI.NumberTheory.Langlands.AG
