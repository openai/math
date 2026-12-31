module

import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoeffStalk

/-!
# Affine-open criterion of local quasi-isomorphism
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function NumberTheory.Langlands.AG Space


lemma Colim.full {I : Type*} [Category* I] {A : I → Ab} {a : Ab.Transitions A}
    {X : Ab} {u : ∀ i, A i →+ X} (h : Colim a u) (P : ObjectProperty I)
    (hP : ∀ i : I, ∃ j, P j ∧ Nonempty (i ⟶ j)) :
    Colim (A := fun i : P.FullSubcategory ↦ A i.obj)
      (fun f ↦ a (P.ι.map f)) (fun i ↦ u i.obj) where
  id i := h.id _
  comp f g := h.comp _ _
  w f := h.w _
  rep z := by
    obtain ⟨i,x,rfl⟩ := h.rep z
    obtain ⟨j,hj,⟨f⟩⟩ := hP i
    exact ⟨⟨j,hj⟩,_,h.w f x⟩
  kill x hx := by
    obtain ⟨i,g,hg⟩ := h.kill x hx
    obtain ⟨j,hj,⟨f⟩⟩ := hP i
    exact ⟨⟨j,hj⟩,ObjectProperty.homMk (g ≫ f),
      (h.comp _ _ x).trans (by rw [hg,map_zero])⟩

namespace Coeff

variable {X : Spc} {A B C : Coeff X} {S : Site}

lemma Hom.local_fn {f : A.Hom B}
    (h : ∀ (q : S.Pt X) (M : S.Nhd q.x), ∃ N, (f.app N.u).QI ∧ Nonempty (M ⟶ N)) :
    f.Local S := by
  intro q i
  let P : ObjectProperty (S.Nhd q.x) := fun N ↦ (f.app N.u).QI
  have a := ((A.colim S q.x).H i).full P (h q)
  have b := ((B.colim S q.x).H i).full P (h q)
  exact ⟨a.injective b _ _ (fun _ _ e ↦ Cx.comm_H (f.res (P.ι.map e).map (P.ι.map e).over) i)
      (fun M ↦ Cx.comm_H (f.stalk_germ M.obj) i) (fun M ↦ (M.property i).1),
    b.surjective _ _ (fun M ↦ Cx.comm_H (f.stalk_germ M.obj) i) (fun M ↦ (M.property i).2)⟩

lemma localSES_fn {f : A.Hom B} {g : B.Hom C}
    (h : ∀ (q : S.Pt X) (M : S.Nhd q.x),
      ∃ N, Cx.SES (f.app N.u) (g.app N.u) ∧ Nonempty (M ⟶ N)) :
    LocalSES S f g := by
  intro q i
  let P : ObjectProperty (S.Nhd q.x) := fun N ↦ Cx.SES (f.app N.u) (g.app N.u)
  have a := (A.colim S q.x i).full P (h q)
  have b := (B.colim S q.x i).full P (h q)
  have c := (C.colim S q.x i).full P (h q)
  exact ⟨a.injective b _ _ (fun _ _ e ↦ f.res (P.ι.map e).map (P.ι.map e).over i)
      (fun M ↦ f.stalk_germ M.obj i) (fun M ↦ (M.property i).inj),
    a.exact b c _ _ _ _ (fun _ _ e ↦ g.res (P.ι.map e).map (P.ι.map e).over i)
      (fun M ↦ f.stalk_germ M.obj i) (fun M ↦ g.stalk_germ M.obj i)
      (fun M ↦ (M.property i).exact),
    c.surjective _ _ (fun M ↦ g.stalk_germ M.obj i) (fun M ↦ (M.property i).surj)⟩

variable [Concrete] [IsScheme X]

lemma zar_affine (P : ∀ {U : Spc}, (U ⟶ X) → Prop)
    (h : ∀ {R : Type} [CommRing R] (u : spec R ⟶ X), OpenImm u → P u)
    (q : zariski.Pt X) (M : zariski.Nhd q.x) :
    ∃ N, P N.u ∧ Nonempty (M ⟶ N) := by
  have hi := Concrete.zar M.chart
  have := hi.scheme
  obtain ⟨R,_,j,y,hj,w⟩ := spec.chart_at M.t
  exact ⟨⟨_,_,zarChart (hj.comp hi),sp y,(congrArg (· ≫ M.u) w).trans M.w⟩,
    h _ (hj.comp hi),⟨j,rfl,w⟩⟩

lemma Hom.local_zar {f : A.Hom B}
    (h : ∀ {R : Type} [CommRing R] (u : spec R ⟶ X), OpenImm u → (f.app u).QI) :
    f.Local zariski :=
  Hom.local_fn (zar_affine (fun u ↦ (f.app u).QI) h)

lemma localSES_zar {f : A.Hom B} {g : B.Hom C}
    (h : ∀ {R : Type} [CommRing R] (u : spec R ⟶ X),
      OpenImm u → Cx.SES (f.app u) (g.app u)) :
    LocalSES zariski f g :=
  localSES_fn (zar_affine (fun u ↦ Cx.SES (f.app u) (g.app u)) h)

end Coeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory


