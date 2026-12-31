module

public import OAI.NumberTheory.Langlands.DG.Arity.Power
public import OAI.NumberTheory.Langlands.DG.PiDiagFF

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {I : Type}


open DGCat

namespace Power

variable {C : DGCat} {D : DGCat} {K : Shape}

/-- Product API on diagrams. -/
structure Good (P : Power I C D) (K : Shape) : Prop where
  surj : Function.Surjective (fun X => fun i => ((P.pr i).post K).h.obj X)
  bij : ∀ X Y : Diag K D,
    Function.Bijective (fun f : X ⟶ Y => fun i => ((P.pr i).post K).h.map f)

variable {P : Power I C D} (g : Good P K)

@[instance_reducible] def top (g : Good P K) : Power I (K ⤇ C) (K ⤇ D) where
  pr i := (P.pr i).post K
  bij := g.bij
  diag := P.diag.post K
  refl i := by rw [← Strict.comp_post,P.refl,Strict.id_post]

variable {X : Diag K D} {Y : Diag K C}

private theorem av {A B : Diag K C} (e : A = B) (k : K.Obj) :
    atV (eqToHom e) k = eqToHom (by rw [e]) := by subst e; simp

private theorem av_pr {Z : Diag K D} (f : X ⟶ Z) (i) (k : K.Obj) :
    atV (((top g).pr i).h.map f) k = (P.pr i).h.map (atV f k) :=
  atV_post (P.pr i) f k

private theorem av_inj (u : X ⟶ (top g).diag.obj Y) (k) :
    (fun i => atV ((top g).inj u i) k) = P.inj (Y := Y.ob k) (atV u k) := by
  funext i
  rw [inj,atV_comp,av,av_pr]
  rfl

private theorem av_proj (u : (top g).diag.obj Y ⟶ X) (k) :
    (fun i => atV ((top g).proj u i) k) = P.proj (Y := Y.ob k) (atV u k) := by
  funext i
  rw [proj,atV_comp,av,av_pr]
  rfl

variable [Stable C]

private theorem sums_top [HasCoproducts.{0} C.Obj] (u : X ⟶ (top g).diag.obj Y) :
    Sums ((top g).inj u) ↔ ∀ k, Sums (fun i => atV ((top g).inj u i) k) := by
  rw [sums_iff]
  constructor
  · intro h k
    rw [av_inj]
    exact (P.sums_iff _).mpr (Strict.Reflects.vertex (F := P.diag) h (fun _ => P.hasReflection _) k)
  intro h
  refine P.diag.reflects u (fun k => (P.sums_iff _).mp ?_)
  have hk := h k
  rw [av_inj] at hk
  exact hk

include g

private theorem sums_av [HasCoproducts.{0} C.Obj] {x : I → Diag K C} (j : ∀ i, x i ⟶ Y) :
    Sums j ↔ ∀ k, Sums (fun i => atV (j i) k) := by
  have surj : Function.Surjective (fun X => fun i => ((top g).pr i).h.obj X) := g.surj
  obtain ⟨X,rfl⟩ := surj x
  obtain ⟨u,rfl⟩ := ((top g).bij_inj X Y).2 j
  exact sums_top g u

private theorem sums_ex [HasCoproducts.{0} C.Obj] (x : I → Diag K C) :
    ∃ Y, ∃ j : ∀ i, x i ⟶ Y, Sums j := by
  obtain ⟨X,rfl⟩ := g.surj x
  obtain ⟨Y,u,r⟩ := Strict.hasReflection_diag (x := X) (fun _ => P.hasReflection _)
  exact ⟨_,_,((top g).sums_iff u).mpr r⟩

private theorem prods_top [HasProducts.{0} C.Obj] (u : (top g).diag.obj Y ⟶ X) :
    Prods ((top g).proj u) ↔ ∀ k, Prods (fun i => atV ((top g).proj u i) k) := by
  rw [prods_iff]
  constructor
  · intro h k
    rw [av_proj]
    exact (P.prods_iff _).mpr (Strict.Coreflects.vertex (F := P.diag) h (fun _ => P.hasCoreflection _) k)
  intro h
  refine P.diag.coreflects u (fun k => (P.prods_iff _).mp ?_)
  have hk := h k
  rw [av_proj] at hk
  exact hk

private theorem prods_av [HasProducts.{0} C.Obj] {x : I → Diag K C} (j : ∀ i, Y ⟶ x i) :
    Prods j ↔ ∀ k, Prods (fun i => atV (j i) k) := by
  have surj : Function.Surjective (fun X => fun i => ((top g).pr i).h.obj X) := g.surj
  obtain ⟨X,rfl⟩ := surj x
  obtain ⟨u,rfl⟩ := ((top g).bij_proj X Y).2 j
  exact prods_top g u

private theorem prods_ex [HasProducts.{0} C.Obj] (x : I → Diag K C) :
    ∃ Y, ∃ j : ∀ i, Y ⟶ x i, Prods j := by
  obtain ⟨X,rfl⟩ := g.surj x
  obtain ⟨Y,u,r⟩ := Strict.hasCoreflection_diag (x := X) (fun _ => P.hasCoreflection _)
  exact ⟨_,_,((top g).prods_iff u).mpr r⟩

end Power

namespace Power

variable (I) (C : DGCat) (K : Shape)

/-- Product category. -/
def base : Power I C (pi (fun _ : I => C)) where
  pr := piProj _
  bij X Y := by
    constructor
    · exact fun _ _ e => pi_hom_ext (congrFun e)
    intro f
    obtain ⟨g,h⟩ := pi_hom_exists (X := X) (Y := Y) f
    exact ⟨_,funext h⟩
  diag := Strict.pi (fun _ => Strict.id C)
  refl _ := Strict.proj_pi ..

theorem good : Good (base I C) K := by
  have e : (base I C).pr = piProj (fun _ : I => C) := rfl
  constructor
  · rw [e]
    intro x
    exact ⟨Diag.pi x,funext (Diag.proj_pi x)⟩
  · rw [e]
    exact piDiag_h (fun _ : I => C) K

end Power

variable {C : DGCat} [Stable C] {K : Shape}

theorem sums_atV [HasCoproducts.{0} C.Obj] {x : I → Diag K C} {Y} (j : ∀ i, x i ⟶ Y) :
    Sums j ↔ ∀ k, Sums (fun i => atV (j i) k) :=
  Power.sums_av (Power.good I C K) j

theorem prods_atV [HasProducts.{0} C.Obj] {x : I → Diag K C} {Y} (p : ∀ i, Y ⟶ x i) :
    Prods p ↔ ∀ k, Prods (fun i => atV (p i) k) :=
  Power.prods_av (Power.good I C K) p

instance [HasCoproducts.{0} C.Obj] : HasCoproducts.{0} (K ⤇ C).Obj :=
  coproducts (fun i => Power.sums_ex (Power.good i C K))

instance [HasProducts.{0} C.Obj] : HasProducts.{0} (K ⤇ C).Obj :=
  products (fun i => Power.prods_ex (Power.good i C K))

end Arity
end OAI.NumberTheory.Langlands.DG
