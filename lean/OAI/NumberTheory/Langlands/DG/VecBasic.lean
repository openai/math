module

public import OAI.NumberTheory.Langlands.DG.Cat
public import OAI.NumberTheory.Langlands.DG.Hom

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open CategoryTheory Limits



open Gr (app)

variable {X Y Z : Ch}

def one (X : Ch) : X.hom X :=
  Gr.mkHom LinearMap.id 0 (by intro i _ h; rw [zero_add]; exact h)

theorem app_one (x : X) : app (one X) x = x := rfl

def after (g : Y.hom Z) (f : X.hom Y) := app g ∘ₗ app f

theorem after_mem (g : Y.hom Z) (f : X.hom Y) :
    after g f ∈ Gr.semisimple (Gr.homWt X Z) := by
  unfold after
  induction g using Gr.induction with
  | add _ _ u v => rw [map_add,LinearMap.add_comp]; exact add_mem u v
  | pure i _ dg =>
    induction f using Gr.induction with
    | add _ _ u v => rw [map_add,LinearMap.comp_add]; exact add_mem u v
    | pure j _ df =>
      apply Gr.semisimple_mem (i+j)
      rw [Gr.homWt_eq_iff]
      intro n x d
      rw [add_assoc]
      exact dg.app (df.app d)

def seqPair : Y.hom Z →ₗ[ℚ] X.hom Y →ₗ[ℚ] X.hom Z :=
  LinearMap.mk₂ ℚ (fun g f => ⟨after g f,after_mem g f⟩)
    (fun g h f => Subtype.ext (show after (g+h) f = _ by
      rw [after,map_add,LinearMap.add_comp]; rfl))
    (fun r g f => Subtype.ext (show after (r • g) f = _ by
      rw [after,map_smul,LinearMap.smul_comp]; rfl))
    (fun g f f' => Subtype.ext (show after g (f+f') = _ by
      rw [after,map_add,LinearMap.comp_add]; rfl))
    (fun r g f => Subtype.ext (show after g (r • f) = _ by
      rw [after,map_smul,LinearMap.comp_smul]; rfl))

theorem app_seq (g : Y.hom Z) (f : X.hom Y) (x) :
    app (seqPair g f) x = app g (app f x) := rfl

theorem seq_deg {g : Y.hom Z} {f : X.hom Y} {i j} (dg : Deg i g) (df : Deg j f) :
    Deg (i+j) (seqPair g f) := by
  refine Gr.deg_hom_iff.mpr ?_
  intro n x d
  rw [add_assoc]
  exact dg.app (df.app d)

theorem seq_d {g : Y.hom Z} {i} (f : X.hom Y) (dg : Deg i g) :
    (X.hom Z).d (seqPair g f) =
      seqPair ((Y.hom Z).d g) f + sign i • seqPair g ((X.hom Y).d f) := by
  induction f using Gr.induction with
  | add _ _ p q =>
    rw [map_add,map_add,p,q,map_add,map_add,map_add,smul_add,add_add_add_comm]
  | pure j f df =>
    apply Gr.hom_ext
    intro x
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        Ch.app_d _ _ (seq_deg dg df)]

    rw [app_seq,app_seq,app_seq,app_seq,Ch.app_d _ _ dg,Ch.app_d _ _ df,
        map_sub,map_smul,smul_sub,smul_smul,sign_add]
    abel

theorem one_deg (X : Ch) : Deg 0 (one X) := Gr.deg_mkHom ..

theorem one_d (X : Ch) : (X.hom X).d (one X) = 0 := by
  apply Gr.hom_ext
  intro x
  rw [Ch.app_d _ _ (one_deg X),app_one,app_one,sign_zero,one_smul,sub_self,map_zero]
  rfl

end Vec

/-- DG category of small complexes. -/
@[instance_reducible] def vec : DGCat.{1} where
  Obj := Ch
  hom := Ch.hom
  id := Vec.one
  comp := Vec.seqPair
  id_deg := Vec.one_deg
  d_id := Vec.one_d
  comp_deg := Vec.seq_deg
  d_comp := Vec.seq_d
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : CoeSort vec.Obj Type := ⟨fun X => X.carrier⟩

end OAI.NumberTheory.Langlands.DG
