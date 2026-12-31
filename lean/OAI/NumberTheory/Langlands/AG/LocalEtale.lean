module

public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.UnramDiag

/-! Local degree after étale pullback. -/

public section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

section Linear
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [Good (pt k)] {X Y : Space k} [Good X] [Good Y]

@[expose] noncomputable def localDegree_lin (f : X ⟶ Y) (x : pt k ⟶ X)
    {b : CH Y} {n} (hb : Duality b n) : CH X →ₗ[ℚ] ℚ where
  toFun a := localDegree f x a b
  map_add' a a' := by simp [localDegree_act hb]
  map_smul' t a := by simp [localDegree_act hb]

lemma localDegree_lin_apply (f : X ⟶ Y) (x : pt k ⟶ X)
    {b : CH Y} {n} (hb : Duality b n) (a : CH X) :
    localDegree_lin f x hb a = localDegree f x a b := rfl

end Linear

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [Good (pt k)] [LocalDegreeAPI k]
  {X Y Z : Space k} [Good X] [Good Y] [Good Z]
  {f : X ⟶ Y}

lemma isolatedAt_etale (hf : Etale f) (x : pt k ⟶ X) : IsolatedAt f x := by
  have s := pb.isPullback f f
  have : Good (pb f f) := (BRep.of_good f) s
  have e : (x ≫ diagonal f) ≫ pb.fst f f = x := rfl
  rw [← e]
  apply (LocalDegreeAPI.isolated_base s _).mp
  have h := (Locally.etale_diag hf).pt
  refine ⟨_, h.isOpen_range, ?_, ?_⟩
  · rw [bpt_comp]
    exact Set.mem_range_self _
  rintro _ ⟨a,rfl⟩
  rw [bpt_comp]
  rw [← ptMap_comp, ← ptMap_comp,show diagonal f ≫ pb.snd f f = 𝟙 _ from rfl, ptMap_id, ptMap_id]
  exact fun (h : a = bpt x) => congrArg _ h

variable [FlatBasic k]

lemma localDegree_etale_one (hf : Etale f) (h : BFlat f 0) (x : pt k ⟶ X) :
    (flatOp f).localDegree x = 1 := by
  have s := pb.isPullback f f
  have : Good (pb f f) := (BRep.of_good f) s
  have hg : IsolatedAt (pb.snd f f) (x ≫ diagonal f) :=
    (LocalDegreeAPI.isolated_base s _).mpr (isolatedAt_etale hf _)
  have d := Locally.etale_diag hf
  have i : IsolatedAt (diagonal f) x :=
    ⟨_, isOpen_univ, trivial, fun _ _ h => d.pt.injective h⟩
  have e : (x ≫ diagonal f) ≫ pb.fst f f = x := rfl
  rw [← e,← LocalDegreeAPI.degree_base s _ hg,flatOp_base h]
  have v : ((flatOp (pb.snd f f)).thenOp (flatOp (diagonal f))).localDegree x = 1 := by
    change ((flatOp _).thenAs (flatOp _) rfl).localDegree x = _
    rw [flatOp_thenAs (h.base s) d.bsmooth.flat,
      show diagonal f ≫ pb.snd f f = 𝟙 _ from rfl, flatOp_id, LocalDegreeAPI.degree_unit]
  rwa [LocalDegreeAPI.degree_comp _ _ i hg, LocalDegreeAPI.degree_open d, one_mul] at v

lemma localDegree_etale (hf : Etale f) (h : BFlat f 0) {g : Y ⟶ Z} {x : pt k ⟶ X}
    (hi : IsolatedAt g (x ≫ f)) (a : CH Y) {b : CH Z} {n} (hb : Duality b n) :
    localDegree (f ≫ g) x ((flatOp f).eval a) b = localDegree g (x ≫ f) a b := by
  obtain ⟨α,rfl⟩ := hb.surj g a
  rw [localDegree_eval hb, ← Op.thenAs_eval α (flatOp f) rfl (.of_good _), localDegree_eval hb]
  exact (LocalDegreeAPI.degree_comp _ _ (isolatedAt_etale hf x) hi).trans (by
    rw [localDegree_etale_one hf h, one_mul])

end OAI.NumberTheory.Langlands.AG
