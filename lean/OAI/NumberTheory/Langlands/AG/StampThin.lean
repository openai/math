module

public import OAI.NumberTheory.Langlands.AG.EStamp.StampPow
public import OAI.NumberTheory.Langlands.AG.Thin
public import OAI.NumberTheory.Langlands.AG.EQCFrob

import OAI.NumberTheory.Langlands.AG.FrobLine

/-! # Thinning stamps, including equivariant stamps -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
    {A : CommAlgCat.{0} k}

namespace QIdeal.Stamp

def scalarChange (σ : k →+* k) (s : Stamp X) : Stamp (X.baseChange σ) where
  L := ⟨(QC.baseChange σ).obj s.L.sheaf, fun _ x => s.L.isLine x⟩
  e := (QC.baseChange σ).map s.e

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [IsPerfect p X] [IsPerfect p Y]

def rootOne (s : Stamp X) : Stamp X :=
  (s.scalarChange (rootTwist p)).pull (X.rootOne p)

def thin (s : Stamp X) : ℕ → Stamp X
  | 0 => s
  | n+1 => (thin s n).rootOne p

@[simp] lemma ideal_thin (s : Stamp X) (n : ℕ) :
    (s.thin p n).ideal = s.ideal.thin p n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (QIdeal.rootOne p) ih

lemma pull_rootOne (s : Stamp X) (f : Y ⟶ X) :
    (s.rootOne p).pull f = (s.pull f).rootOne p :=
  congrArg (s.scalarChange (rootTwist p)).pull (show f ≫ X.rootOne p = Y.rootOne p ≫ f.baseChange _ from
    Space.hom_ext fun _ => Space.rootOne_nat p f)

lemma pull_thin (s : Stamp X) (n : ℕ) (f : Y ⟶ X) :
    (s.thin p n).pull f = (s.pull f).thin p n := by
  induction n <;> simp [thin, pull_rootOne, *]

end QIdeal.Stamp

namespace EStamp

lemma pull_eq {f f' : Y ⟶ X} (m : H.Map G f) (m' : H.Map G f') (s : EStamp G)
    (e : f = f') (d : m.arr = m'.arr) : s.pull m = s.pull m' := by
  subst f'
  cases m
  cases m'
  cases d
  rfl

def scalarChange (σ : k →+* k) (s : EStamp G) : EStamp (G.scalarChange σ) where
  L := ⟨(EQC.scalarChange σ).obj s.L.sheaf, fun _ x => s.L.isLine x⟩
  e := (EQC.scalarChange σ).map s.e


lemma Same.scalarChange (σ : k →+* k) {s t : EStamp G} (h : s.Same t) :
    (s.scalarChange σ).Same (t.scalarChange σ) := by
  obtain ⟨i, e⟩ := h
  exact ⟨(EQC.scalarChange σ).mapIso i, congrArg (EQC.scalarChange σ).map e⟩

end EStamp

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

namespace GD

variable [PerfectRing k p]

def rootOne [IsPerfect p X] (G : GD X) [IsPerfect p G.arr] :
    Map G (G.scalarChange (rootTwist p)) (X.rootOne p) where
  arr := G.arr.rootOne p
  src a := (Space.rootOne_nat p G.src a).symm
  tgt a := (Space.rootOne_nat p G.tgt a).symm
  comp {A} a b h := by
    apply (IsPerfect.bijective (X := G.arr) (p := p) A).injective
    change _ = G.arr.map _ (G.comp _ _ _)
    erw [Space.map_rootOne, G.map_comp]
    congr 1 <;> exact (Space.map_rootOne ..).symm

end GD

namespace EStamp

def frob (s : EStamp G) : EStamp G :=
  (s.scalarChange (pfrob k p)).pull (G.relFrob p)

/-- Frobenius-semilinear identification of stamps, i.e., a semilinear
map respecting markings and inducing a base-change isomorphism on each
test. This identifies `t` up to isomorphism; we use it below to compare
a stamp with the Frobenius pullback of its root, hence its root to the
power p. -/
structure Frost (s t : EStamp G) where
  v {A : CommAlgCat.{0} k} (x : X A) : s.L.sheaf.val.obj x →ₛₗ[pfrob A p] t.L.sheaf.val.obj x
  bc {A : CommAlgCat.{0} k} (x : X A) : IsBC (v x)
  nat {A B : CommAlgCat.{0} k} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y)
      (m : s.L.sheaf.val.obj x) :
      v y (s.L.sheaf.val.map φ h m) = t.L.sheaf.val.map φ h (v x m)
  act {A : CommAlgCat.{0} k} {x y : X A} {a} (h : G.Edge a x y) (m : s.L.sheaf.val.obj x) :
      v y (s.L.sheaf.act h m) = t.L.sheaf.act h (v x m)
  app {A : CommAlgCat.{0} k} (x : X A) (m : s.L.sheaf.val.obj x) :
      t.e.hom.app x (v x m) = (s.e.hom.app x m : A) ^ p

namespace Frost

open QC

variable {p} {s t u : EStamp G} (i : Frost p s t) (j : Frost p s u)

private def appMap (x : X A) :
    t.L.sheaf.val.obj x →ₗ[A] u.L.sheaf.val.obj x :=
  (i.bc x).lift (j.v x)

private lemma app_v (x : X A) (m) : i.appMap j x (i.v x m) = j.v x m :=
  (i.bc x).lift_apply ..

private def qcMap : t.L.sheaf.val ⟶ u.L.sheaf.val :=
  Hom.mk' (i.appMap j) (by
    intro A B x y φ h a
    induction a using (i.bc x).inductionOn with
    | mem => rw [← i.nat, app_v, app_v, j.nat]
    | add _ _ h g => rw [QC.map_add', map_add, map_add, QC.map_add', h, g]
    | smul _ _ h => rw [QC.map_smul', map_smul, map_smul, QC.map_smul', h])

private def map : t.L.sheaf ⟶ u.L.sheaf :=
  ⟨i.qcMap j, by
    intro A x y a h m
    change i.appMap j y _ = u.L.sheaf.act h (i.appMap j x m)
    induction m using (i.bc x).inductionOn with
    | mem => rw [← i.act, app_v, app_v, j.act]
    | add _ _ h g => rw [map_add, map_add, map_add, map_add, h, g]
    | smul _ _ h => rw [map_smul, map_smul, map_smul, map_smul, h]⟩

private lemma map_inv : i.map j ≫ j.map i = 𝟙 _ := by
  ext A x m
  induction m using (i.bc x).inductionOn with
  | mem a =>
    change j.appMap i x (i.appMap j x (i.v x a)) = i.v x a
    rw [app_v, app_v]
  | add _ _ h g => rw [Hom.app_add, Hom.app_add, h, g]
  | smul _ _ h => rw [Hom.app_smul, Hom.app_smul, h]

include i j in
private lemma same : t.Same u := by
  refine ⟨⟨i.map j, j.map i, i.map_inv j, j.map_inv i⟩, ?_⟩
  ext A x m
  induction m using (i.bc x).inductionOn with
  | mem a =>
    change u.e.hom.app x (i.appMap j x (i.v x a)) = t.e.hom.app x (i.v x a)
    rw [app_v, i.app, j.app]
  | add _ _ h g => rw [Hom.app_add, Hom.app_add, h, g]
  | smul _ _ h => rw [Hom.app_smul, Hom.app_smul, h]

end Frost
private def frostFrob (s : EStamp G) : Frost p s (s.frob p) where
  v x := s.L.val.sheaf.toFrobPull p x
  bc x := s.L.val.sheaf.isBC_toFrobPull p x
  nat φ h m := s.L.val.sheaf.toFrobPull_map p φ h m
  act h m := s.L.sheaf.toFrobPull_act p h m
  app x m := QC.toFrobPull_nat p s.e.hom x m

private lemma pow_apply (s : EStamp G) (x : X A) (n : ℕ) (a : s.L.val.sheaf.obj x) :
    ((s.pow n).e.hom.app x (s.L.val.purePower n a) : A) = (s.e.hom.app x a : A) ^ n := by
  induction n with
  | zero => rw [_root_.pow_zero, QC.Line.purePower]; rfl
  | succ n ih =>
    cases n with
    | zero => rw [_root_.pow_one, QC.Line.purePower]; rfl
    | succ => rw [QC.Line.purePower, _root_.pow_succ, ← ih]; rfl

lemma frob_same_pow (s : EStamp G) : (s.frob p).Same (s.pow p) := by
  refine ⟨s.L.frobPowerIso p, EQC.hom_ext ?_⟩
  ext A x a
  let t : _ →ₛₗ[pfrob A p] (s.frob p).L.sheaf.val.obj x :=
    s.L.val.sheaf.toFrobPull p x
  have ht : IsBC t := s.L.val.sheaf.isBC_toFrobPull p x
  induction a using ht.inductionOn with
  | mem a =>
    change (s.pow p).e.hom.app x
      ((s.L.val.frobPowerMap p).app x (s.L.val.sheaf.toFrobPull p x a)) = _
    rw [s.L.val.frobPowerMap_apply, pow_apply]
    exact (QC.toFrobPull_nat p s.e.hom x a).symm
  | add _ _ h g => erw [QC.Hom.app_add, QC.Hom.app_add, h, g]
  | smul _ _ h => erw [QC.Hom.app_smul, QC.Hom.app_smul, h]

variable [PerfectRing k p] [IsPerfect p X] [IsPerfect p G.arr] [IsPerfect p Y] [IsPerfect p H.arr]

def rootOne (s : EStamp G) : EStamp G :=
  (s.scalarChange (rootTwist p)).pull (G.rootOne p)

private def frostRoot (s : EStamp G) : Frost p (s.rootOne p) s where
  v {A} x := s.L.sheaf.val.mapL (rootProj p A) (Space.map_rootOne p x)
  bc x := s.L.sheaf.val.isBC _ _
  nat {A B} {x y} φ h m := by
    subst y
    have e := ((X.rootOne p).naturality φ x).symm
    change s.L.sheaf.val.map (rootProj p B) (Space.map_rootOne p (X.map φ x))
      (s.L.sheaf.val.map (restrictMap _ φ) e m) =
      s.L.sheaf.val.map φ rfl (s.L.sheaf.val.map (rootProj p A) _ m)
    erw [QC.map_map, QC.map_map]
    congr 1
    exact rootProj_naturality p φ
  act {A} {x y a} h m :=
    s.L.sheaf.map_act (rootProj p A)
      ((h.push (G.rootOne p)).ofScalarChange _) h (Space.map_rootOne p x)
      (Space.map_rootOne p y) (Space.map_rootOne p a) m
  app {A} x m := s.e.hom.naturality (rootProj p A) (Space.map_rootOne p x) m

lemma Same.rootOne {s t : EStamp G} (h : s.Same t) :
    (s.rootOne p).Same (t.rootOne p) :=
  (h.scalarChange _).pull _

lemma rootOne_mul (s t : EStamp G) :
    (s.mul t).rootOne p = (s.rootOne p).mul (t.rootOne p) := rfl

lemma rootOne_pow (s : EStamp G) (n : ℕ) :
    (s.pow n).rootOne p = (s.rootOne p).pow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n
    · rfl
    · rw [pow_succ_succ, pow_succ_succ, rootOne_mul, ih]

lemma pow_rootOne (s : EStamp G) : ((s.rootOne p).pow p).Same s := by
  exact (frob_same_pow ..).symm.trans ((frostFrob p _).same (frostRoot p s))

lemma pull_rootOne (s : EStamp G) {f : Y ⟶ X} (m : H.Map G f) :
    (s.rootOne p).pull m = (s.pull m).rootOne p :=
  pull_eq (m.trans (G.rootOne p)) ((H.rootOne p).trans (m.scalarChange _))
    (s.scalarChange _)
    (hom_ext fun _ => rootOne_nat p f)
    (hom_ext fun _ => rootOne_nat p m.arr)

def thin (s : EStamp G) : ℕ → EStamp G
  | 0 => s
  | n+1 => (thin s n).rootOne p

@[simp] lemma thin_zero (s : EStamp G) : s.thin p 0 = s := rfl

lemma Same.thin {s t : EStamp G} (h : s.Same t) (n : ℕ) :
    (s.thin p n).Same (t.thin p n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.rootOne p

lemma thin_stamp (s : EStamp G) (n : ℕ) :
    (s.thin p n).stamp = s.stamp.thin p n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (QIdeal.Stamp.rootOne p) ih

@[simp] lemma thin_ideal (s : EStamp G) (n : ℕ) :
    (s.thin p n).ideal = s.ideal.thin p n := by
  simp [ideal, thin_stamp]

@[simp] lemma thin_supp (s : EStamp G) (n : ℕ) :
    (s.thin p n).supp = s.supp := by simp [supp]

lemma pull_thin (s : EStamp G) (n : ℕ) {f : Y ⟶ X} (m : H.Map G f) :
    (s.thin p n).pull m = (s.pull m).thin p n := by
  induction n <;> simp [thin, pull_rootOne, *]

@[simp] lemma thin_mul (s t : EStamp G) (n : ℕ) :
    (s.mul t).thin p n = (s.thin p n).mul (t.thin p n) := by
  induction n <;> simp [thin, rootOne_mul, *]

@[simp] lemma thin_pow (s : EStamp G) (a n : ℕ) :
    (s.pow a).thin p n = (s.thin p n).pow a := by
  induction n <;> simp [thin, rootOne_pow, *]

lemma pow_thin_succ (s : EStamp G) (n : ℕ) :
    ((s.thin p (n+1)).pow p).Same (s.thin p n) := pow_rootOne p _

lemma pow_thin_add (s : EStamp G) (n m : ℕ) :
    ((s.thin p (n+m)).pow (p^m)).Same (s.thin p n) := by
  induction m with
  | zero => rw [_root_.pow_zero, pow_one]; exact .refl _
  | succ m ih =>
    rw [_root_.pow_succ']
    exact (pow_mul ..).trans <| ((pow_thin_succ p s (n+m)).pow _).trans ih

lemma pow_thin (s : EStamp G) (n : ℕ) : ((s.thin p n).pow (p^n)).Same s := by
  simpa using pow_thin_add p s 0 n

end EStamp
end OAI.NumberTheory.Langlands.AG
