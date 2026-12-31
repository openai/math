module

public import OAI.NumberTheory.Langlands.DG.Arity.Preserve
public import OAI.NumberTheory.Langlands.DG.Arity.Idempotent
public import OAI.NumberTheory.Langlands.DG.Tri

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits




variable {C : DGCat} {D : DGCat} [Stable C] [Stable D]
  {F : Strict C D} {X : D.Obj} {U : C.Obj} (x : X ⟶ F.h.obj U)

def Weak (F : Strict C D) {X : D.Obj} {U : C.Obj} (x : X ⟶ F.h.obj U) : Prop :=
  ∀ {V} (y : X ⟶ F.h.obj V), ∃ f : U ⟶ V, x ≫ F.h.map f = y

private theorem factor (w : Weak F x) {V} (f : U ⟶ V) (h : x ≫ F.h.map f = 0) :
    ∃ e : U ⟶ U, x ≫ F.h.map e = x ∧ e ≫ f = 0 := by
  obtain ⟨R,j,t⟩ := C.triCat.fiber f
  obtain ⟨y,u⟩ := (F.exact t).lift h
  obtain ⟨g,rfl⟩ := w y
  exact ⟨g ≫ j,by rw [Functor.map_comp,← Category.assoc]; exact u, by rw [Category.assoc,t.comp,comp_zero]⟩

private theorem projector [HasProducts.{0} C.Obj] (w : Weak F x) (s : ProdPres F.h) :
    ∃ e : U ⟶ U, x ≫ F.h.map e = x ∧ e ≫ e = e ∧
      ∀ {V} (f : U ⟶ V), x ≫ F.h.map f = 0 → e ≫ f = 0 := by
  let I := { f : U ⟶ U // x ≫ F.h.map f = 0 }
  let v : I → C.Obj := fun _ => U
  obtain ⟨p,hp⟩ := (pi_prods v).lift (fun i => i.1)
  have h : x ≫ F.h.map p = 0 := (s (pi_prods v)).ext (fun i => by
    rw [Category.assoc,← Functor.map_comp,hp,zero_comp]; exact i.2)
  obtain ⟨e,r,k⟩ := factor x w p h
  have u (g : U ⟶ U) (a : x ≫ F.h.map g = x) : e ≫ g = e := by
    let i : I := ⟨g - 𝟙 _, by rw [F.h.map_sub,F.h.map_id,Preadditive.comp_sub,a,Category.comp_id,sub_self]⟩
    have z : e ≫ (g - 𝟙 U) = 0 := by
      have l : p ≫ Pi.π v i = g - 𝟙 U := hp i
      rw [← l,← Category.assoc,k,zero_comp]
    rw [Preadditive.comp_sub,Category.comp_id,sub_eq_zero] at z
    exact z
  refine ⟨e,r,u e r,?_⟩
  intro V f hf
  obtain ⟨g,a,b⟩ := factor x w f hf
  rw [← u g a,Category.assoc,b,comp_zero]

theorem Weak.hasReflection [HasCoproducts.{0} C.Obj] [HasProducts.{0} C.Obj]
    {x : X ⟶ F.h.obj U} (w : Weak F x) (s : ProdPres F.h) : F.HasReflection X := by
  obtain ⟨e,r,h,k⟩ := projector x w s
  obtain ⟨Y,i,p,t,rfl⟩ := Arity.split (C := C.triCat) e h
  refine ⟨Y,x ≫ F.h.map p,fun Z => ?_⟩
  constructor
  · intro f g a
    have z : x ≫ F.h.map (p ≫ (f-g)) = 0 := by
      rw [Functor.map_comp,F.h.map_sub,← Category.assoc,Preadditive.comp_sub,sub_eq_zero]
      exact a
    have l := k _ z
    rw [Category.assoc,← Category.assoc i,t,Category.id_comp] at l
    apply sub_eq_zero.mp
    rw [← Category.id_comp (f-g),← t,Category.assoc,l,comp_zero]
  intro z
  obtain ⟨f,rfl⟩ := w z
  refine ⟨i ≫ f,?_⟩
  dsimp only
  rw [Category.assoc,← Functor.map_comp,← Category.assoc,Functor.map_comp,← Category.assoc,r]

end Arity
end OAI.NumberTheory.Langlands.DG
