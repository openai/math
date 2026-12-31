module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Rinse
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Stamp
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Glaze
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Split

/-!
# Mask independence from movement stamps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

open Supply PIT Emission Cuisine Cache.Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {M : Type} [GeneralizedBooleanAlgebra M]

namespace Banco

variable {h : Perch x U F G m} {t : Trolley h M}

open Rees Filter
open Cache.Pane hiding Tint

/-- Chosen X stamp. -/
abbrev XS (t : Trolley h M) (q : Pane.Tint t) (Ω : M) :=
  StampX (t := cart t Ω) q ((cart t Ω).hull.T q.1)

/-- Chosen Y stamp. -/
abbrev YS (t : Trolley h M) (Ω : M) :=
  StampY (cart t Ω) (cart t Ω).hull.S

abbrev XList (t : Trolley h M) (q : Pane.Tint t) (Ω : M) :=
  (atGens h.X).obj ((cart t Ω).hull.T q.1).src

abbrev YList (t : Trolley h M) (Ω : M) :=
  ((sill t).glance h.Y).obj (cart t Ω).hull.S.src

variable {Ω Ω' : M}
 (hinge : Shuttle.Hinged h.hedgeX (x.viewer m))

attribute [local irreducible] tw DGCat.instCategoryObj DGCat.instPreadditiveObj
  Aisle.glance atGens


omit [Serre.Available] in
private lemma front {C : Type*} [Category* C] {X Y S T : C}
    {e : X ≅ S} {f : Y ≅ T} {u : X ⟶ Y} {v : S ⟶ T}
    (k : u ≫ f.hom = e.hom ≫ v) :
    e.inv ≫ u ≫ f.hom = v := by rw [k,Iso.inv_hom_id_assoc]

include hinge

lemma alongX {q : Pane.Tint t} (i : XS t q Ω) (j : XS t q Ω') {a b : h.seed} (u : a ⟶ b) :
    (i.letX a).iso.inv ≫ (XList t q Ω).map u ≫ (i.letX b).iso.hom =
      (j.letX a).iso.inv ≫ (XList t q Ω').map u ≫ (j.letX b).iso.hom := by
  rcases hinge.split u with z | ⟨e,rfl⟩
  · have w (Ω : M) : (XList t q Ω).map u = 0 := atGens_zero _ _ _ z
    rw [w Ω,w Ω',Limits.zero_comp,Limits.zero_comp,Limits.comp_zero,Limits.comp_zero]
  · obtain ⟨r,x,f⟩ := i.move e
    obtain ⟨s,y,g⟩ := j.move e
    have hrs : r = s := by ext1; exact x.trans y.symm
    subst s
    exact (front f).trans (front g).symm

lemma alongY (i : YS t Ω) (j : YS t Ω') {a b : Gilt t} (u : a ⟶ b) :
    (i.letY a).iso.inv ≫ (YList t Ω).map u ≫ (i.letY b).iso.hom =
      (j.letY a).iso.inv ≫ (YList t Ω').map u ≫ (j.letY b).iso.hom := by
  rcases Pane.split (t := t) hinge u with z | ⟨e,rfl⟩
  · have w (Ω : M) : (YList t Ω).map u = 0 := glance_zero _ _ _ _ z
    rw [w Ω,w Ω',Limits.zero_comp,Limits.zero_comp,Limits.comp_zero,Limits.comp_zero]
  · let g (Ω : M) : Pane.Shift (t := cart t Ω) a b := ⟨e.e,e.f,e.go⟩
    obtain ⟨r,x,f⟩ := i.move (g Ω)
    obtain ⟨s,y,k⟩ := j.move (g Ω')
    have hrs : r = s := by ext1; exact x.trans y.symm
    subst s
    exact (front f).trans (front k).symm

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
