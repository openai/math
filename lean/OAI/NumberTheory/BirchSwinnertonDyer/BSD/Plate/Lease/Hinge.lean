module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Deformation.Deformation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramQP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Bicart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair

/-!
# Suspending with the deformation space

Termwise geometry for the reader lift.
Purity argument adapted from the pair case in PoGeo.

For a smooth closed pair Y → X, take the deformation space Z. We
exhibit the diagram

```
  Y × Gm → X × Gm
    ↓        ↓
  Y × A  →   Z
```

functorially and see that restricting relative cohomology is
an isomorphism. Namely, cohomology with support on the central
fiber maps isomorphically to the same for Y × A, by purity
and retraction of the normal bundle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lease

open CategoryTheory AlgebraicGeometry Function
open scoped Common.Analytic
open Sing QP Resolve Resolve.Deformation

section
variable {k : Type} [Field k] {X Y Z : QP k}

/-- A deformation. -/
def Hinge (i : Y ⟶ X) (p : Z ⟶ X) (t : Z ⟶ ga k) : Prop :=
  ∃ I, Defines I i.hom ∧ Family I p t

variable {i : Y ⟶ X} {p : Z ⟶ X} {t : Z ⟶ ga k}

section

variable (s : k →+* ℂ)

private theorem purity_bijective
    {Z D U Y A V : QP k}
    {g : Z ⟶ D} {f : U ⟶ D}
    {a : Y ⟶ A} {b : V ⟶ A}
    {j : A ⟶ D} {h : Y ⟶ Z} {k : V ⟶ U}
    (hg : ClosedCodim g 1) (ha : ClosedCodim a 1)
    (t : QP.Complement g f) (t' : QP.Complement a b)
    (sq : PB h a g j) (w : b ≫ j = k ≫ f) (hh : Bijective (h.B s ℚ)) :
    Bijective (relBMap w s ℚ) := by
  rw [← (hg.purity_bijective t s ℚ).of_comp_iff _]
  rw [show relBMap w s ℚ ∘ hg.purity t s ℚ = ha.purity t' s ℚ ∘ h.B s ℚ from
    funext (hg.pull_purity t s ha t' sq w)]
  exact (ha.purity_bijective t' s ℚ).comp hh

private theorem exchange
    {D U A V : QP k}
    {f : U ⟶ D} {b : V ⟶ A}
    {j : A ⟶ D} {k : V ⟶ U}
    (w : b ≫ j = k ≫ f) (h : Bijective (relBMap w s ℚ)) :
    Bijective (relBMap w.symm s ℚ) := by
  have e := pull_square (b.cont s) (f.cont s) (k.cont s) (j.cont s)
    (pt_square w s) ℚ
  exact ((DG.Bicart.iff_qi e).mpr h).flip.qi

private theorem retract {Z : QP k} (h : Y ⟶ Z) (r : Z ⟶ Y) (p : Z.cyl ⟶ Z)
    (e : h ≫ r = 𝟙 Y) (e₀ : Z.atZero ≫ p = r ≫ h) (e₁ : Z.atOne ≫ p = 𝟙 Z) :
    Bijective (h.B s ℚ) := by
  have hl : LeftInverse (r.B s ℚ) (h.B s ℚ) := fun x => by
    rw [Hom.B_B,←e₀,B_cyl,e₁,Hom.B_id]
    rfl
  exact ⟨hl.injective,(h.B_leftInverse s ℚ _ e).surjective⟩

end

abbrev cross (X : QP k) : X.prod (gm k) ⟶ X.cyl :=
  Hom.prod (𝟙 X) (gmIncl k)

abbrev openSide (i : Y ⟶ X) := i.prod (𝟙 (gm k))

/-- Deformation diagram data. -/
structure Links (i : Y ⟶ X) (p : Z ⟶ X) (t : Z ⟶ ga k) where
  j : Y.cyl ⟶ Z
  f : X.prod (gm k) ⟶ Z
  jp : j ≫ p = prodFst _ _ ≫ i
  jt : j ≫ t = prodSnd _ _
  fp : f ≫ p = prodFst _ _
  ft : f ≫ t = prodSnd _ _ ≫ gmIncl k
  comm : openSide i ≫ f = cross Y ≫ j
  rel (s : k →+* ℂ) : Bijective (relBMap comm s ℚ)

lemma Hinge.links (h : Hinge i p t) : Nonempty (Links i p t) := by
  obtain ⟨_,d,hf⟩ := h
  have := hf.smooth (d.smooth.mp Y.smooth)
  obtain ⟨j,_,jp,jt⟩ := hf.axis d
  obtain ⟨f,fp,qf,pf⟩ := hf.torus jp jt
  refine ⟨j,f,jp,jt,fp,qf.comm,pf.comm,fun s => ?_⟩
  obtain ⟨Z,g,h,qg,pg,r,p,e,e₀,e₁⟩ := hf.special d jp jt
  have c : QP.Complement (gaZero k) (gmIncl k) := by
    refine ⟨inferInstance,inferInstance,?_⟩
    intro K _ a x
    change _ ↔ x ∉ Set.range (fun _ : Unit => (0 : K))
    rw [range_gmIncl,isUnit_iff_ne_zero]
    simp
  have d : ClosedCodim (gaZero k) 1 :=
    .of_dim (trivial_dim _) (ga_dim _) rfl
  have cd := c.of_pb qg.flip qf.flip
  have cy := cd.of_pb pg pf
  have dy : ClosedCodim Y.atZero 1 := (pb_atParam Y (gaZero _)).codim d
  exact exchange s pf.comm.symm
    (purity_bijective s (qg.flip.codim d) dy cd cy pg _ (retract s h r p e e₀ e₁))

def Hinge.link (h : Hinge i p t) : Links i p t := h.links.some

namespace Hinge

variable {X' Y' Z' : QP k} {i' : Y' ⟶ X'} {p' : Z' ⟶ X'} {t' : Z' ⟶ ga k}
  (h : Hinge i p t) (h' : Hinge i' p' t')

lemma j_natural {y : Y ⟶ Y'} {x : X ⟶ X'} {z : Z ⟶ Z'}
    (a : i ≫ x = y ≫ i') (b : z ≫ p' = p ≫ x) (c : z ≫ t' = t) :
    y.prod (𝟙 _) ≫ h'.link.j = h.link.j ≫ z := by
  have fam := h'.choose_spec.2
  symm
  apply fam.unique
  · rw [Category.assoc,b,← Category.assoc,h.link.jp,Category.assoc,a,
      Category.assoc,h'.link.jp]
    rfl
  · rw [Category.assoc,c,h.link.jt,Category.assoc,h'.link.jt]
    rfl
  · rw [Category.assoc,c,h.link.jt]
    exact time_cart _

lemma f_natural {x : X ⟶ X'} {z : Z ⟶ Z'}
    (b : z ≫ p' = p ≫ x) (c : z ≫ t' = t) :
    openSide x ≫ h'.link.f = h.link.f ≫ z := by
  have fam := h'.choose_spec.2
  symm
  apply fam.unique
  · rw [Category.assoc,b,← Category.assoc,h.link.fp,Category.assoc,h'.link.fp]
    rfl
  · rw [Category.assoc,c,h.link.ft,Category.assoc,h'.link.ft]
    rfl
  · rw [Category.assoc,c,h.link.ft]
    have : Smooth (prodSnd X (gm k) ≫ gmIncl k).hom.scheme.left := by
      rw [comp_hom, Common.Sch.scheme_comp,Over.comp_left]
      infer_instance
    exact time_cart _

end Hinge

end

variable {k : Type} [Field k]
variable {C : Type*} [Category C]
variable {X Y Z : C ⥤ QP k}

/-- Cross a diagram with a line. -/
abbrev aff (X : C ⥤ QP k) := X ⋙ ProdCat.right (ga k)
abbrev cyl (X : C ⥤ QP k) := X ⋙ ProdCat.right (gm k)
abbrev affMap (u : Y ⟶ X) : aff Y ⟶ aff X :=
  Functor.whiskerRight u (ProdCat.right _)
abbrev cylMap (u : Y ⟶ X) : cyl Y ⟶ cyl X :=
  Functor.whiskerRight u (ProdCat.right _)

def affProj (Y : C ⥤ QP k) : aff Y ⟶ Y where
  app _ := prodFst _ _
  naturality _ _ _ := rfl

def cylOne (Y : C ⥤ QP k) : Y ⟶ cyl Y where
  app _ := atParam _ (gmOne _)
  naturality _ _ _ := rfl

def bridge (Y : C ⥤ QP k) : cyl Y ⟶ aff Y where
  app _ := cross _
  naturality _ _ _ := rfl

def crush (Y : C ⥤ QP k) : cyl Y ⟶ cyl Y where
  app _ := prodFst _ _ ≫ atParam _ (gmOne _)
  naturality _ _ _ := rfl


/-- Data for the suspension step. -/
structure Step (C : Type*) [Category C] (k : Type) [Field k] where
  Y : C ⥤ QP k
  X : C ⥤ QP k
  Z : C ⥤ QP k
  i : Y ⟶ X
  p : Z ⟶ X
  t : Z ⟶ (Functor.const C).obj (ga k)
  hinge (a) : Hinge (i.app a) (p.app a) (t.app a)

namespace Step

variable (S : Step C k)

lemma time_comm {a b} (u : a ⟶ b) :
    S.Z.map u ≫ S.t.app b = S.t.app a :=
  (S.t.naturality u).trans (Category.comp_id _)

def j : aff S.Y ⟶ S.Z where
  app a := (S.hinge a).link.j
  naturality a b u := (S.hinge a).j_natural (S.hinge b)
    (S.i.naturality u).symm (S.p.naturality u) (S.time_comm u)

def f : cyl S.X ⟶ S.Z where
  app a := (S.hinge a).link.f
  naturality a b u := (S.hinge a).f_natural (S.hinge b)
    (S.p.naturality u) (S.time_comm u)

lemma jp : S.j ≫ S.p = affProj S.Y ≫ S.i :=
  NatTrans.ext (funext fun a => (S.hinge a).link.jp)

lemma comm : cylMap S.i ≫ S.f = bridge S.Y ≫ S.j :=
  NatTrans.ext (funext fun a => (S.hinge a).link.comm)

def e : S.Z ⟶ S.Z := S.p ≫ cylOne S.X ≫ S.f


def rx : S.Z ⟶ cyl S.X := S.p ≫ cylOne S.X

def ry (Y : C ⥤ QP k) : aff Y ⟶ cyl Y := affProj Y ≫ cylOne Y

lemma j_rx : S.j ≫ S.rx = ry S.Y ≫ cylMap S.i := by
  rw [rx, ← Category.assoc, S.jp]
  rfl

lemma f_rx : S.f ≫ S.rx = crush S.X := by
  apply NatTrans.ext; funext a
  rw [rx,← Category.assoc,NatTrans.comp_app,NatTrans.comp_app]
  change ((S.hinge a).link.f ≫ S.p.app a) ≫ _ = _
  rw [(S.hinge a).link.fp]
  rfl

lemma e_eq : S.e = S.rx ≫ S.f := by rw [e, rx, Category.assoc]

lemma ep : S.e ≫ S.p = S.p := by
  apply NatTrans.ext; funext a
  rw [S.e_eq, Category.assoc, NatTrans.comp_app, NatTrans.comp_app]
  change _ ≫ (S.hinge a).link.f ≫ S.p.app a = _
  rw [(S.hinge a).link.fp]
  rfl

lemma idempotent : S.e ≫ S.e = S.e := by
  change S.e ≫ S.p ≫ cylOne S.X ≫ S.f = _
  rw [← Category.assoc,S.ep]
  rfl

/-- A map of pairs (and deformations). -/
structure Pass (S T : Step C k) where
  y : S.Y ⟶ T.Y
  x : S.X ⟶ T.X
  z : S.Z ⟶ T.Z
  ix : S.i ≫ x = y ≫ T.i
  zp : z ≫ T.p = S.p ≫ x
  zt : z ≫ T.t = S.t

variable {S} {T : Step C k}

lemma Pass.jz (g : Pass S T) : S.j ≫ g.z = affMap g.y ≫ T.j :=
  NatTrans.ext (funext fun a =>
    ((S.hinge a).j_natural (T.hinge a) (congr($(g.ix).app a))
      (congr($(g.zp).app a)) (congr($(g.zt).app a))).symm)

lemma Pass.fz (g : Pass S T) : S.f ≫ g.z = cylMap g.x ≫ T.f :=
  NatTrans.ext (funext fun a =>
    ((S.hinge a).f_natural (T.hinge a) (congr($(g.zp).app a))
      (congr($(g.zt).app a))).symm)

end Step

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lease
