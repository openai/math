module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Banner
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel

/-!
# Simultaneous reading of arrows and boundaries

Given a complex for every object of T (e.g. T indexes coefficient complexes;
values may be complexes of diagrams), an archive further records
* a roof for every arrow,
* a boundary roof for every square.

Roof shape: A → M ← N → B, read when middle arrow is a quasi-isomorphism.
No localization is needed for the statements.

* An actual diagram X gives `archive X`, with ordinary arrows and the standard
  boundary roof for squares. For coefficient SESs include a zero vertex to
  make a square; if X also gives a SES with zero vertex, this roof is valid.
* A diagram Z on shelf slots gives `read Z`, also an archive on T, reindexing
  each arrow/square individually and using the arrows between copies.
* Given DQRel (Shelf.proj ⋙ X) Z, we have
  `Archive.Same (archive X) (read Z)` (`simultaneous`).
  This means a zigzag of strict comparisons by quasi-isomorphisms, each step
  simultaneous over all arrows and squares. Thus in derived language it
  provides objectwise isomorphisms respecting all arrows and all valid
  boundaries, and in particular all read-offs that should be valid are.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

attribute [local instance] Abelian.hasFiniteBiproducts
open CochainComplex.mappingFiber

variable {D T S : Type*} [Category* D] [Abelian D] [Category* T] [Category* S]
  {A B A' B' : CochainComplex D ℤ}

structure Roof (A B : CochainComplex D ℤ) where
  M : CochainComplex D ℤ
  N : CochainComplex D ℤ
  f : A ⟶ M
  q : N ⟶ M
  g : N ⟶ B


def Roof.Rel (r : Roof A B) (r' : Roof A' B') (a : A ⟶ A') (b : B ⟶ B') : Prop :=
  ∃ (m : r.M ⟶ r'.M) (n : r.N ⟶ r'.N), QuasiIso m ∧ QuasiIso n ∧
    r.f ≫ m = a ≫ r'.f ∧ r.q ≫ m = n ≫ r'.q ∧ r.g ≫ b = n ≫ r'.g

def Roof.Valid (r : Roof A B) : Prop := QuasiIso r.q

lemma Roof.Rel.valid {r : Roof A B} {r' : Roof A' B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (h : r.Rel r' a b) : r.Valid ↔ r'.Valid := by
  obtain ⟨m,n,hm,hn,_,e,_⟩ := h
  unfold Valid
  rw [← quasiIso_iff_comp_right _ m, e, quasiIso_iff_comp_left]


structure Panel (T : Type*) [Category* T] (A C : T) where
  B : T
  Z : T
  i : A ⟶ B
  p : B ⟶ C
  l : A ⟶ Z
  b : Z ⟶ C
  w : i ≫ p = l ≫ b

structure Archive (T D : Type*) [Category* T] [Category* D] [Abelian D] where
  obj (x : T) : CochainComplex D ℤ
  arrow {x y : T} (f : x ⟶ y) : Roof (obj x) (obj y)
  boundary {x y : T} (s : Panel T x y) : Roof (loop (obj y)) (obj x)


namespace Archive

inductive Same : Archive T D → Archive T D → Prop
  | step {X Y} (e : ∀ x, X.obj x ⟶ Y.obj x) (he : ∀ x, QuasiIso (e x))
     (ar : ∀ {x y} (f : x ⟶ y), (X.arrow f).Rel (Y.arrow f) (e x) (e y))
     (bd : ∀ {x y} (s : Panel T x y),
       (X.boundary s).Rel (Y.boundary s) (loopMap (e y)) (e x)) :
     Same X Y
  | symm {X Y} : Same X Y → Same Y X
  | trans {X Y Z} : Same X Y → Same Y Z → Same X Z

variable {X Y : Archive T D} {x y : T}

lemma Same.arrow (h : Same X Y) (f : x ⟶ y) :
    (X.arrow f).Valid ↔ (Y.arrow f).Valid := by
  induction h with
  | step _ _ ar => exact (ar f).valid
  | symm _ v => exact v.symm
  | trans _ _ u v => exact u.trans v

lemma Same.boundary (h : Same X Y) (s : Panel T x y) :
    (X.boundary s).Valid ↔ (Y.boundary s).Valid := by
  induction h with
  | step _ _ _ bd => exact (bd s).valid
  | symm _ v => exact v.symm
  | trans _ _ u v => exact u.trans v

end Archive


variable {x y z : T} (X : ChDiagram T D)

def arrowRoof (f : x ⟶ z) (e : y ⟶ z) : Roof (X.obj x) (X.obj y) :=
  ⟨X.obj z, X.obj y, X.map f, X.map e, 𝟙 _⟩


def Panel.roof (s : Panel T x z) (e : y ⟶ z) :
    Roof (loop (X.obj y)) (X.obj x) where
  M := mappingFiber (X.map s.p)
  N := mappingFiber (X.map s.l)
  f := map _ _ 0 (X.map e) (by simp)
  q := map _ _ (X.map s.i) (X.map s.b)
    (by rw [← X.map_comp, ← X.map_comp, s.w])
  g := π _

def Panel.SES (s : Panel T x z) : Prop :=
  IsZero (X.obj s.Z) ∧ IsSES (X.map s.i) (X.map s.p)

def archive : Archive T D where
  obj := X.obj
  arrow f := arrowRoof X f (𝟙 _)
  boundary s := s.roof X (𝟙 _)

lemma archive_arrow_valid (f : x ⟶ y) : ((archive X).arrow f).Valid := by
  change QuasiIso (X.map (𝟙 y))
  rw [X.map_id]
  infer_instance


lemma Panel.standard (s : Panel T x y) (h : s.SES X) :
    let r := (archive X).boundary s
    r.f = ι (X.map s.p) ∧ IsIso r.g ∧
    r.q = r.g ≫ kernelMap _ _ h.2.zero := by
  dsimp only [archive, roof]
  have g := π_isIso_of_isZero (X.map s.l) h.1
  refine ⟨?_,g,?_⟩
  · simp [ι]
  let k := kernelMap (𝟙 _) (X.map s.l) (h.1.eq_of_tgt ..)
  have ek : k ≫ π (X.map s.l) = 𝟙 _ := kernelMap_π ..
  have : IsIso k := by
    rw [show k = inv (π (X.map s.l)) from IsIso.eq_inv_of_inv_hom_id ek]
    infer_instance
  rw [← cancel_epi k, ← Category.assoc k, ek]
  exact (kernelMap_natural _ _ _ _ _ _ _ _ _ rfl _).symm


lemma archive_boundary_valid (s : Panel T x y) (h : s.SES X) :
    ((archive X).boundary s).Valid := by
  obtain ⟨_,hg,e⟩ := s.standard X h
  have := quasiIso_kernelMap _ _ h.2
  rw [Roof.Valid, e]
  exact (quasiIso_iff_comp_left ((archive X).boundary s).g _).mpr this


variable {X} {Y : ChDiagram T D} (u : X ⟶ Y) (h : ∀ i, QuasiIso (u.app i))
include h

lemma arrowRoof_rel (f : x ⟶ z) (e : y ⟶ z) :
    (arrowRoof X f e).Rel (arrowRoof Y f e) (u.app x) (u.app y) :=
  ⟨u.app z, u.app y, h _, h _, u.naturality _, u.naturality _, by simp [arrowRoof]⟩

lemma Panel.roof_rel (s : Panel T x z) (e : y ⟶ z) :
    (s.roof X e).Rel (s.roof Y e) (loopMap (u.app y)) (u.app x) := by
  dsimp only [Roof.Rel, roof]
  refine ⟨map _ _ _ _ (u.naturality s.p).symm,
    map _ _ _ _ (u.naturality s.l).symm,
    inferInstance, inferInstance, ?_, ?_, (map_π ..).symm⟩
  · simp [loopMap, ← mappingFiber.map_comp, u.naturality]
  · simp [← mappingFiber.map_comp, u.naturality]

omit h

lemma archive_same (d : DQRel X Y) : Archive.Same (archive X) (archive Y) := by
  induction d with
  | step u h =>
    exact .step u.app h (fun f ↦ arrowRoof_rel u h f _) (fun s ↦ s.roof_rel u h _)
  | symm _ p => exact p.symm
  | trans _ _ p q => exact p.trans q


namespace Shelf

open scoped Classical

lemma hom_ext {a b : Shelf T} {f g : a ⟶ b} (e : f.hom = g.hom) : f = g := by
  rcases f with ⟨_,_⟩
  rcases g with ⟨_,_⟩
  cases e; rfl

def beside (x y : T) : Shelf T := ⟨{x,y},y,by simp⟩

def send (f : x ⟶ y) : single x ⟶ beside x y :=
  ⟨f,by simp [single, beside]⟩

variable (s : Panel T x y)

def large : Shelf T := ⟨{x,y,s.B,s.Z},y,by simp⟩

def spread : Panel (Shelf T) (single x) (large s) where
  B := beside x s.B
  Z := beside x s.Z
  i := send s.i
  p := ⟨s.p, by simp [large, beside]⟩
  l := send s.l
  b := ⟨s.b, by simp [large, beside]⟩
  w := hom_ext s.w

end Shelf


/-- Simultaneous read-offs from a shelf diagram. -/
def read (Z : ChDiagram (Shelf T) D) : Archive T D where
  obj x := Z.obj (.single x)
  arrow {x y} f := arrowRoof Z (Shelf.send f) (Shelf.inOne (.beside x y))
  boundary s := (Shelf.spread s).roof Z (Shelf.inOne (.large s))


variable {Z Z' : ChDiagram (Shelf T) D}

lemma read_same (d : DQRel Z Z') : Archive.Same (read Z) (read Z') := by
  induction d with
  | step u h =>
    exact .step (fun x ↦ u.app (.single x)) (fun _ ↦ h _)
      (fun f ↦ arrowRoof_rel u h (Shelf.send f) _)
      (fun s ↦ (Shelf.spread s).roof_rel u h _)
  | symm _ p => exact p.symm
  | trans _ _ p q => exact p.trans q

/-- The read-offs all match simultaneously. -/
theorem simultaneous (d : DQRel (Shelf.proj T ⋙ X) Z) :
    Archive.Same (archive X) (read Z) :=
  read_same d


section Projection

variable {N : Type*} [Category* N] (p : T ⥤ S ⥤ N)

/-- View a big diagram along T with coefficients in S-diagrams. -/
def view (D : Type*) [Category* D] [Abelian D] :
    ChDiagram N D ⥤ ChDiagram T (S ⥤ D) :=
  (Functor.whiskeringRight S N _) ⋙
    (Functor.whiskeringLeft _ _ _).obj p ⋙ post T (pack S D)

lemma view_dq {U V : ChDiagram N D} (h : DQRel U V) :
    DQRel ((view p D).obj U) ((view p D).obj V) := by
  induction h with
  | step f hf =>
    exact .step ((view p D).map f)
      (fun x ↦ (quasiIso_iff_evaluation _).mpr (fun i ↦ hf ((p.obj x).obj i)))
  | symm _ v => exact v.symm
  | trans _ _ v w => exact v.trans w

def glimpse (i : S) : T ⥤ N := p ⋙ ev N i

lemma Panel.view_SES (s : Panel T x y) (U : ChDiagram N D)
    (h : ∀ i, s.SES (glimpse p i ⋙ U)) :
    s.SES ((view p D).obj U) :=
  ⟨(pack S D).map_isZero ((Functor.isZero_iff ((p.obj s.Z) ⋙ U)).mpr fun i ↦ (h i).1),
   IsSES.of_f fun n ↦ IsSES.of_app fun i ↦ (h i).2.f n⟩

end Projection
end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
