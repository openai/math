module

public import OAI.NumberTheory.Langlands.AG.QCTest
public import OAI.NumberTheory.Langlands.AG.EQC.Basic

import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.AG.EQC.Tensor

/-!
# Constructing equivariant morphisms and actions on perfect tests
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EQC
open _root_.CategoryTheory QC Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {A : CommAlgCat.{0} k}
variable (p : ℕ)

def transportHom (E : EQC G) :
    (QC.pull G.src).obj E.val ⟶ (QC.pull G.tgt).obj E.val :=
  QC.Hom.mk' (fun _ => E.act ⟨rfl,rfl⟩) (fun φ h v =>
    (E.map_act φ _ _ _ _ h v).symm)

/-- Action given only on perfect tests. -/
structure OnPerfect (G : GD X) (M : QC X) where
  act {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : X A} {a}
    (h : G.Edge a x y) : M.obj x →ₗ[A] M.obj y
  bij {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : X A} {a}
    (h : G.Edge a x y) : Function.Bijective (act h)
  comp {A : CommAlgCat.{0} k} [PerfectRing A p] {x y z : X A} {a b}
    (h : G.Edge a x y) (i : G.Edge b y z) (m : M.obj x) :
    act i (act h m) = act (h.comp i) m
  map_act {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    {x y : X A} {x' y' : X B} {a a'} (φ : A ⟶ B)
    (h : G.Edge a x y) (h' : G.Edge a' x' y')
    (hx : X.map φ x = x') (hy : X.map φ y = y') (e : G.arr.map φ a = a') (m : M.obj x) :
    M.map φ hy (act h m) = act h' (M.map φ hx m)

variable [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

section
variable {E F : EQC G}

lemma perfect_ext [PerfectLocal p X] {f g : E ⟶ F}
    (h : ∀ (P : CommAlgCat.{0} k) [PerfectRing P p] (x : X P) (m : E.val.obj x),
      f.hom.app x m = g.hom.app x m) :
    f = g :=
  hom_ext (QC.perfect_ext p h)

def ofPerfect [PerfectLocal p G.arr] (f : E.val ⟶ F.val)
    (h : ∀ (P : CommAlgCat.{0} k) [PerfectRing P p] {x y : X P} {a}
      (h : G.Edge a x y) (m : E.val.obj x),
      f.app y (E.act h m) = F.act h (f.app x m)) :
    E ⟶ F where
  hom := f
  app_act := by
    have e : E.transportHom ≫ (QC.pull G.tgt).map f =
        (QC.pull G.src).map f ≫ F.transportHom :=
      QC.perfect_ext p (fun P _ a => h P (a := a) ⟨rfl,rfl⟩)
    rintro A _ _ a ⟨rfl,rfl⟩ m
    exact congrArg (·.app a m) e

variable [PerfectLocal p G.arr] [PerfectLocal p X]
    (f : ∀ {P : CommAlgCat.{0} k} [PerfectRing P p] (x : X P),
      E.val.obj x →ₗ[P] F.val.obj x)
    (hf : ∀ {P Q : CommAlgCat.{0} k} [PerfectRing P p] [PerfectRing Q p]
      {x : X P} {y : X Q} (φ : P ⟶ Q) (h : X.map φ x = y) (m : E.val.obj x),
      f y (E.val.map φ h m) = F.val.map φ h (f x m))
    (ha : ∀ (P : CommAlgCat.{0} k) [PerfectRing P p] {x y : X P} {a}
      (h : G.Edge a x y) (m : E.val.obj x),
      f y (E.act h m) = F.act h (f x m))

def perfectHom : E ⟶ F :=
  ofPerfect p (QC.perfectHom p f hf) (fun _ _ _ _ _ h m => by
    rw [QC.perfectHom_app p f hf, QC.perfectHom_app p f hf]
    exact ha _ h m)

lemma perfectHom_app {P : CommAlgCat.{0} k} [PerfectRing P p] (x : X P) (m : E.val.obj x) :
    (perfectHom p f hf ha).hom.app x m = f x m :=
  QC.perfectHom_app p f hf x m

include hf ha in
lemma exists_perfectHom :
    ∃ g : E ⟶ F, ∀ (P : CommAlgCat.{0} k) [PerfectRing P p] (x : X P)
      (m : E.val.obj x), g.hom.app x m = f x m :=
  ⟨_,fun _ _ => perfectHom_app p f hf ha⟩

omit [PerfectLocal p G.arr] in
lemma isIso_of_perfect (f : E ⟶ F)
    (h : ∀ (P : CommAlgCat.{0} k) [PerfectRing P p] (x : X P),
      Function.Bijective (f.hom.app x)) :
    IsIso f := by
  have := QC.isIso_of_perfect p _ h
  let e : E ≅ F := mkIso (asIso f.hom) (fun g m => f.app_act g m)
  exact e.isIso_hom
end

namespace OnPerfect
variable {p} [PerfectLocal p G.arr] {M : QC X} (D : OnPerfect p G M)

def extendHom : (QC.pull G.src).obj M ⟶ (QC.pull G.tgt).obj M :=
  QC.perfectHom p (fun _ => D.act ⟨rfl,rfl⟩) (fun φ h m =>
    (D.map_act φ _ _ _ _ h m).symm)

lemma extend_app [PerfectRing A p] (a : G.arr A) (m : M.obj (G.src.app a)) :
    D.extendHom.app a m = D.act (a := a) ⟨rfl,rfl⟩ m :=
  QC.perfectHom_app (M := (QC.pull G.src).obj M) (N := (QC.pull G.tgt).obj M)
    p (fun _ => D.act ⟨rfl,rfl⟩) (fun φ h m => (D.map_act φ _ _ _ _ h m).symm) a m

def extendAct {x y : X A} {a : G.arr A} (h : G.Edge a x y) :
    M.obj x →ₗ[A] M.obj y :=
  h.src ▸ h.tgt ▸ D.extendHom.appL a

lemma extendAct_eq [PerfectRing A p] {x y : X A} {a : G.arr A} (h : G.Edge a x y) :
    D.extendAct h = D.act h := by
  rcases h with ⟨rfl,rfl⟩
  exact LinearMap.ext (fun m => D.extend_app a m)

lemma bij_extendAct {x y : X A} {a : G.arr A} (h : G.Edge a x y) :
    Function.Bijective (D.extendAct h) := by
  have : IsIso D.extendHom := QC.isIso_of_perfect p _ fun _ _ a => by
    have h : G.Edge a (G.src.app a) (G.tgt.app a) := ⟨rfl,rfl⟩
    change Function.Bijective (D.extendAct h)
    rw [extendAct_eq]
    exact D.bij h
  rcases h with ⟨rfl,rfl⟩
  exact D.extendHom.app_bijective a

lemma extend_map {B : CommAlgCat.{0} k} {x y : X A} {x' y' : X B} {a a'} (φ : A ⟶ B)
    (h : G.Edge a x y) (h' : G.Edge a' x' y')
    (hx : X.map φ x = x') (hy : X.map φ y = y') (e : G.arr.map φ a = a') (m : M.obj x) :
    M.map φ hy (D.extendAct h m) = D.extendAct h' (M.map φ hx m) := by
  rcases h with ⟨rfl,rfl⟩
  rcases h' with ⟨rfl,rfl⟩
  exact (D.extendHom.naturality _ e m).symm

def along (x y : Y ⟶ X) (a : Y ⟶ G.arr)
    (h : ∀ {A} (t : Y A), G.Edge (a.app t) (x.app t) (y.app t)) :
    (QC.pull x).obj M ⟶ (QC.pull y).obj M :=
  QC.Hom.mk' (fun t => D.extendAct (h t)) (by
    rintro _ _ _ _ φ rfl m
    exact (D.extend_map φ _ _ _ _ (a.naturality ..).symm m).symm)

lemma along_comp [PerfectLocal p Y] (x y z : Y ⟶ X) (a b c : Y ⟶ G.arr)
    (h : ∀ {A} (t : Y A), G.Edge (a.app t) (x.app t) (y.app t))
    (i : ∀ {A} (t : Y A), G.Edge (b.app t) (y.app t) (z.app t))
    (j : ∀ {A} (t : Y A), G.Edge (c.app t) (x.app t) (z.app t))
    (e : ∀ {A} (t : Y A), G.comp (a.app t) (b.app t) ((h t).link (i t)) = c.app t) :
    D.along x y a @h ≫ D.along y z b @i = D.along x z c @j := by
  refine QC.perfect_ext p fun _ _ t m => ?_
  change D.extendAct (i t) (D.extendAct (h t) m) = D.extendAct (j t) m
  erw [extendAct_eq,extendAct_eq,extendAct_eq,D.comp]
  suffices ∀ {c'} (hc : G.Edge c' (x.app t) (z.app t)),
      G.comp (a.app t) (b.app t) ((h t).link (i t)) = c' →
      D.act ((h t).comp (i t)) m = D.act hc m from this (j t) (e t)
  rintro _ _ rfl
  rfl

lemma extend_comp [PerfectLocal p X] {x y z : X A} {a b : G.arr A}
    (h : G.Edge a x y) (i : G.Edge b y z) (m : M.obj x) :
    D.extendAct i (D.extendAct h m) = D.extendAct (h.comp i) m := by
  let a₁ := pb.fst G.tgt G.src
  let a₂ := pb.snd G.tgt G.src
  let c : pb G.tgt G.src ⟶ G.arr :=
    { app := fun t => G.comp _ _ t.property
      naturality := fun _ _ => (G.map_comp ..).symm }
  have e := D.along_comp (a₁ ≫ G.src) (a₁ ≫ G.tgt) (a₂ ≫ G.tgt)
    a₁ a₂ c (fun _ => ⟨rfl,rfl⟩) (fun t => ⟨t.property.symm,rfl⟩)
    (fun _ => ⟨G.src_comp .., G.tgt_comp ..⟩) (fun _ => rfl)
  rcases h with ⟨rfl,rfl⟩
  obtain rfl := i.tgt
  exact congrArg (·.app ⟨(a,b),i.src.symm⟩ m) e

variable [PerfectLocal p X]

@[instance_reducible] def extend : EQC G where
  val := M
  act := D.extendAct
  act_bij := D.bij_extendAct
  act_act h i _ e m := by cases e; exact D.extend_comp h i m
  map_act := D.extend_map

lemma extend_act [PerfectRing A p] {x y : X A} {a : G.arr A} (h : G.Edge a x y) :
    D.extend.act h = D.act h :=
  D.extendAct_eq ..

end OnPerfect
end OAI.NumberTheory.Langlands.AG.EQC
