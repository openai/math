module

public import OAI.NumberTheory.Langlands.DG.Diag.PiDiag
import OAI.NumberTheory.Langlands.DG.Quasi

/-!
# Products also on Homs of diagrams
-/

public section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory DGCat Diag

-- Diagram/product category projections through multiple layers.
set_option backward.isDefEq.lazyProjDelta false

universe u

variable {I : Type} (C : I → DGCat.{u}) (K : Shape)

@[expose] noncomputable def piDiag :
    Strict (K ⤇ DGCat.pi C) (DGCat.pi fun i => K ⤇ C i) :=
  Strict.pi fun i => (piProj C i).post K

lemma piDiag_obj : Function.Bijective (piDiag C K).obj :=
  ⟨fun _ _ h => Diag.pi_ext (congrFun h), fun d => ⟨Diag.pi d, funext (proj_pi d)⟩⟩

variable (X Y : Diag K (DGCat.pi C))

lemma piDiag_map : Function.Bijective (@(piDiag C K).map X Y) := by
  constructor
  · intro f g h
    apply hom_ext
    intro j k a
    apply DGCat.pi_ext
    intro i
    rw [← Strict.eval_post, ← Strict.eval_post]
    have : ((piProj C i).post K).map f = ((piProj C i).post K).map g :=
      congrArg (piProj _ i).map h
    rw [this]
  intro f
  induction f using Gr.induction with
  | add f g s t =>
    obtain ⟨_,rfl⟩ := s; obtain ⟨_,rfl⟩ := t
    exact ⟨_,map_add _ _ _⟩
  | pure n f h =>
    let m i := (piProj _ i).map f
    have d i : Deg n (m i) := (piProj _ i).map.deg h
    let a j k : K.edge j k →ₗ[ℚ] (DGCat.pi C).hom (X.ob j) (Y.ob k) :=
      Gr.family (fun i => eval (m i)) n fun i => deg_eval (d i)
    have da j k : OfDeg n (a j k) :=
      fun {_ _} he => Gr.deg_pi_iff.mpr fun i => deg_eval (d i) he
    let g : (K ⤇ DGCat.pi C).hom X Y := co.symm (Shape.mkCo (a _ _) n da)
    refine ⟨g,DGCat.pi_ext (fun i => ?_)⟩
    change ((piProj C i).post K).map g = m i
    exact hom_ext (fun _ => by rw [Strict.eval_post]; rfl)

private lemma from_pi {C : I → DGCat} {D : DGCat} (F : ∀ i, Strict D (C i))
    (h : (Strict.pi F).QFF) (X Y : D.Obj) :
    Function.Bijective (fun f : X ⟶ Y => fun i => (F i).h.map f) := by
  have p (f : X ⟶ Y) i : (F i).h.map f = piEval ((Strict.pi F).h.map f) i :=
    Strict.comp_h_map (Strict.pi F) (piProj _ i) f
  refine ⟨fun _ _ e => (h.bijective X Y).injective
    (piEval_ext (fun i => (p _ i).symm.trans ((congrFun e i).trans (p _ i)))), fun f => ?_⟩
  obtain ⟨g,e⟩ := (h.bijective X Y).surjective (piHom f)
  exact ⟨g,funext fun i => by beta_reduce; rw [p,e]; exact piEval_piHom ..⟩

lemma piDiag_h : Function.Bijective (fun f : X ⟶ Y =>
    fun i => ((piProj C i).post K).h.map f) :=
  from_pi _ (show (piDiag C K).QFF from
    fun _ _ => Chain.quasiIso_of_bijective _ (piDiag_map ..)) X Y

end OAI.NumberTheory.Langlands.DG
