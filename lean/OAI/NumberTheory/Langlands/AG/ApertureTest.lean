module

public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.AG.LocalEtale

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
  [LocalDegreeAPI k] [CycleAPI k] [ChowPointAPI k]

lemma point_eval {α : Op (𝟙 (pt k))} (h : α.localDegree (𝟙 _) = 1) (c : CH (pt k)) :
    α.eval c = c := by
  obtain ⟨q,hq⟩ := ptClass_span.2 (α.eval (ptClass _))
  change q • ptClass k = _ at hq
  have d := pt_duality k
  rw [← localDegree_eval d,← localDegree_lin_apply _ _ d,← hq,map_smul,
    localDegree_lin_apply,localDegree_id _ d,smul_eq_mul,mul_one] at h
  rw [h,one_smul] at hq
  rw [← ptDeg_spec c,map_smul,← hq]

variable {X Y : Space k} [Good X] [Good Y]

public lemma aperture_test {g : X ⟶ Y} {o : pt k ⟶ X} {x : pt k ⟶ Y}
    (s : IsPullback (𝟙 _) o x g) {α : Op g} (d : α.localDegree o = 1)
    (c : CH Y) (β : Op x) : β.eval c = β.act s (α.eval c) := by
  have h : IsolatedAt (𝟙 (pt k)) (𝟙 _) := ⟨_,isOpen_univ,trivial,fun _ _ e => by simpa using e⟩
  have dl : (α.base s.flip).localDegree (𝟙 _) = 1 := by
    rwa [LocalDegreeAPI.degree_base _ _ h,Category.id_comp]
  have e := α.interchange β (.of_good _) (.of_good _) s.flip s.w.symm rfl
  have ec := congrArg (fun ξ => ξ.eval c) e
  rw [Op.thenAs_eval _ _ _ (.of_good _),Op.thenAs_eval _ _ _ (.of_good _),
    point_eval dl, Op.base_eval] at ec
  exact ec

end OAI.NumberTheory.Langlands.AG
