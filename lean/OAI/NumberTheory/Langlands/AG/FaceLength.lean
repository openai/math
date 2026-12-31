module

public import OAI.NumberTheory.Langlands.AG.Relations
public import OAI.NumberTheory.Langlands.AG.LineCycle

/-!
# Face cuts: calibration
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space ProjLine

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

namespace ProjLine

variable (X : Space k) (i : Fin 2)

omit [ChowBM k] [Biv (Space k)] [Orientation k] in
lemma face_sq : IsPullback (faceZeros X i).hom (face X i) (coord X i).zeros.ι (𝟙 _) :=
  IsPullback.of_horiz_isIso (by constructor; rw [faceZeros_hom,Category.comp_id])

variable [ProjLineAPI k] [CycleAPI k] [FlatAPI k]

lemma post_face_injective (u v : Op (face X i))
    (h : u.post (face X i) (Category.comp_id _) = v.post (face X i) (Category.comp_id _)) :
    u = v := by
  have hr := (projLine_smooth X).rep
  apply (projLine_smooth X).strong.cancel (face_rep X i) (face_π X i)
  have fac (w : Op (face X i)) :
      ((flatOp (π X)).thenAs (w.post (face X i) (Category.comp_id _))
          (Category.id_comp _)).post (π X) (Category.comp_id _) =
      (flatOp (π X)).thenAs w (face_π X i) := by
    rw [Op.thenAs_post _ _ hr (face_proper X i) (.id _) _ _ (face_π X i) (face_π X i),
      Op.post_post _ (face_proper X i) (projLine_proper X) (.id _) _ _ ((Category.comp_id _).trans
        (face_π X i))]
    exact Op.post_id _ (.id _)
  rw [← fac u, ← fac v, h]

variable [EulerAPI k]

lemma euler_face :
    (euler (coord X i)).base (face_sq X i) = faceOp X i := by
  apply post_face_injective
  rw [faceOp_c1,c1,← EulerAPI.top (O1 X).isLine (coord X i)]
  have p := (coord X i).zeros_proper (O1 X).isLine
  rw [← Op.post_base _ p (.id _) (.id_horiz _) (face_sq X i) (Category.comp_id _) (face_sq X i)
    (e := Category.comp_id _),Op.base_id]

end ProjLine

namespace Cy

variable [ProjLineAPI k] [CycleAPI k] [FlatAPI k] [EulerAPI k]

lemma faceCut_eCut {X : Space k} [Good X] {w : Cy (ProjLine X)} {d : ℤ}
    (hw : w ∈ graded _ d) (ha : w ∈ admissible X) (i : Fin 2) :
    push (face X i) (faceCut X i w) = eCut (coord X i) w := by
  have p := (coord X i).zeros_proper (O1 X).isLine
  have := p.rep.source
  have e := cut_push' (face_sq X i) (euler_degree (O1 X).isLine (coord X i)) (.id _) hw
    ((mem_admissible_iff hw).mp ha i)
  rw [push_id,euler_face] at e
  rw [eCut,LinearMap.comp_apply,e,← push_comp (.iso (faceZeros X i).hom) p,faceZeros_hom]
  rfl

end Cy
end OAI.NumberTheory.Langlands.AG
