module

public import OAI.NumberTheory.Langlands.DG.Strict.Reflection
public import OAI.NumberTheory.Langlands.DG.Arity.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {I : Type}

/-- Presentation of a power by projections, with diagonal. -/
structure Power (I : Type) (C : DGCat) (D : DGCat) where
  pr : I → Strict D C
  bij : ∀ X Y, Function.Bijective (fun f : X ⟶ Y => fun i => (pr i).h.map f)
  diag : Strict C D
  refl : ∀ i, (pr i).comp diag = Strict.id C

namespace Power

variable {C : DGCat} {D : DGCat} (P : Power I C D)
  {X : D.Obj} {Y Z : C.Obj}

theorem et (i) (Y) : (P.pr i).h.obj (P.diag.obj Y) = Y :=
  congrArg (fun F : Strict C C => F.obj Y) (P.refl i)

def inj (u : X ⟶ P.diag.obj Y) (i) : (P.pr i).h.obj X ⟶ Y :=
  (P.pr i).h.map u ≫ eqToHom (P.et i Y)

def proj (u : P.diag.obj Y ⟶ X) (i) : Y ⟶ (P.pr i).h.obj X :=
  eqToHom (P.et i Y).symm ≫ (P.pr i).h.map u


theorem bij_inj (X Y) : Function.Bijective (P.inj (X := X) (Y := Y)) :=
  let e i := (eqToIso (P.et i Y)).homToEquiv (Z := (P.pr i).h.obj X)
  (Equiv.piCongrRight e).bijective.comp (P.bij ..)

theorem bij_proj (X Y) : Function.Bijective (P.proj (X := X) (Y := Y)) :=
  let e i := (eqToIso (P.et i Y)).homFromEquiv (Z := (P.pr i).h.obj X)
  (Equiv.piCongrRight e).bijective.comp (P.bij ..)

private theorem e (i) : P.diag.h ⋙ (P.pr i).h = 𝟭 C.Obj := by
  rw [← Strict.comp_h,P.refl,Strict.id_h]

theorem inj_comp (u : X ⟶ P.diag.obj Y) (f : Y ⟶ Z) (i) :
    P.inj (u ≫ P.diag.h.map f) i = P.inj u i ≫ f := by
  rw [inj,inj,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg ((P.pr i).h.map u ≫ ·) (eqToHom_naturality (fun F => F.map f) (P.e i))

theorem proj_comp (u : P.diag.obj Y ⟶ X) (f : Z ⟶ Y) (i) :
    P.proj (P.diag.h.map f ≫ u) i = f ≫ P.proj u i := by
  rw [proj,proj,Functor.map_comp,← Category.assoc,← Category.assoc]
  exact congrArg (· ≫ (P.pr i).h.map u) (eqToHom_naturality (fun F => F.map f) (P.e i).symm).symm

theorem sums_iff (u : X ⟶ P.diag.obj Y) :
    Sums (P.inj u) ↔ P.diag.Reflects u := by
  refine forall_congr' (fun Z => ?_)
  have k : (fun f : Y ⟶ Z => fun i => P.inj u i ≫ f) =
      P.inj ∘ (fun f => u ≫ P.diag.h.map f) :=
    funext fun _ => funext fun _ => (P.inj_comp ..).symm
  rw [k,(P.bij_inj X Z).of_comp_iff']

theorem prods_iff (u : P.diag.obj Y ⟶ X) :
    Prods (P.proj u) ↔ P.diag.Coreflects u := by
  refine forall_congr' (fun Z => ?_)
  have k : (fun f : Z ⟶ Y => fun i => f ≫ P.proj u i) =
      P.proj ∘ (fun f => P.diag.h.map f ≫ u) :=
    funext fun _ => funext fun _ => (P.proj_comp ..).symm
  rw [k,(P.bij_proj X Z).of_comp_iff']

theorem hasReflection [HasCoproducts.{0} C.Obj] (X) : P.diag.HasReflection X := by
  let x i := (P.pr i).h.obj X
  obtain ⟨u,e⟩ := (P.bij_inj X _).2 (Sigma.ι x)
  exact ⟨_,u,(P.sums_iff u).mp (e.symm ▸ sigma_sums x)⟩

theorem hasCoreflection [HasProducts.{0} C.Obj] (X) : P.diag.HasCoreflection X := by
  let x i := (P.pr i).h.obj X
  obtain ⟨u,e⟩ := (P.bij_proj X _).2 (Pi.π x)
  exact ⟨_,u,(P.prods_iff u).mp (e.symm ▸ pi_prods x)⟩

end Power

end Arity
end OAI.NumberTheory.Langlands.DG
