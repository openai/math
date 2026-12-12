import OAI.CategoryTheory.DG.CellGenerators
import OAI.CategoryTheory.DG.DGCat.Limits
import OAI.CategoryTheory.DGCat.FixedObjectModel

/-!
Attaching a cell freely adjoins a homogeneous arrow with prescribed differential.
-/

/-! ## DG cell attachments -/

namespace OAI.CategoryTheory.DG
open OAI.CategoryTheory.DGCat

noncomputable section

open _root_.CategoryTheory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

structure AttachingCells (A : DG.DGCat) where
  I : Type
  src : I → A.Obj
  tgt : I → A.Obj
  deg : I → Degree
  attachingCycle : ∀ i, A.homComplex (src i) (tgt i)
  attachingCycle_gr : ∀ i, attachingCycle i ∈ (A.homComplex (src i) (tgt i)).G (deg i + step)
  attachingCycle_closed : ∀ i, (A.homComplex (src i) (tgt i)).d (attachingCycle i) = 0

namespace AttachingCells

open _root_.OAI.CategoryTheory.DG.DGCat DGCat.FixedObjects DGCat.FixedObjects.SphereDisk

variable {A B : DG.DGCat} (C : AttachingCells A)

abbrev sphere (i) := SphereDisk.sphere (C.src i) (C.tgt i) (C.deg i + step)

abbrev disk (i) := SphereDisk.disk (C.src i) (C.tgt i) (C.deg i)

def inc : (∐ C.sphere) ⟶ (∐ C.disk) :=
  Sigma.desc (fun i => boundaryInclusion _ _ _ ≫ Sigma.ι C.disk i)

def base (i) : C.sphere i ⟶ FixedObjects.ofDGCategory A :=
  ofCycle ⟨C.attachingCycle i, C.attachingCycle_gr i, C.attachingCycle_closed i⟩

def attachingMap : (∐ C.sphere) ⟶ FixedObjects.ofDGCategory A :=
  Sigma.desc C.base

def pushoutCat := pushout C.attachingMap C.inc

/-- Free attachment. -/
abbrev attach : DGCat := { C.pushoutCat.toDGCategory with Obj := A.Obj }

def pushoutι : FixedObjects.ofDGCategory A ⟶ C.pushoutCat := pushout.inl C.attachingMap C.inc

def pushoutCell (i) : C.disk i ⟶ C.pushoutCat := Sigma.ι _ i ≫ pushout.inr _ _

@[reducible] def ι : DGFunctor A C.attach := { Hom.toDGFunctor C.pushoutι with obj := fun x => x }

/-- Added morphisms. -/
def gen (i) : C.attach.homComplex (C.src i) (C.tgt i) :=
  Hom.homMap (C.pushoutCell i) _ _ (diskGen _ _ _)

lemma gen_gr (i) : C.gen i ∈ (C.attach.homComplex (C.src i) (C.tgt i)).G (C.deg i) :=
  (Hom.homMap (C.pushoutCell i) _ _).preservesDegree (diskGen_degree ..)

lemma d_gen (i) :
    (C.attach.homComplex (C.src i) (C.tgt i)).d (C.gen i) =
      C.ι.map (C.src i) (C.tgt i) (C.attachingCycle i) := by
  have e : boundaryInclusion _ _ _ ≫ C.pushoutCell i = C.base i ≫ C.pushoutι := by
    have h := congrArg (Sigma.ι C.sphere i ≫ ·)
      (pushout.condition (f := C.attachingMap) (g := C.inc)).symm
    rw [inc, attachingMap, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.assoc] at h
    exact h
  have h := Hom.congr_apply e _ _ (sphereGen _ _ _)
  rw [comp_apply, comp_apply, boundaryInclusion, base, ofCycle_apply, ofCycle_apply] at h
  exact ((Hom.homMap (C.pushoutCell i) _ _).commute_d _).symm.trans h

section

variable {X : FixedObjects A.Obj} (f : FixedObjects.ofDGCategory A ⟶ X)

variable (x : ∀ i, X.homComplex (C.src i) (C.tgt i))
  (gr : ∀ i, x i ∈ (X.homComplex (C.src i) (C.tgt i)).G (C.deg i))
  (d : ∀ i, (X.homComplex (C.src i) (C.tgt i)).d (x i) = Hom.homMap f (C.src i) (C.tgt i)
      (C.attachingCycle i))

include gr d

def pushoutLift : C.pushoutCat ⟶ X :=
  pushout.desc f (Sigma.desc fun i => ofElement ⟨x i, gr i⟩) (by
    unfold attachingMap inc
    refine Sigma.hom_ext _ _ (fun i => ?_)
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc]
    apply sphere_ext
    rw [DGCat.FixedObjects.comp_apply, DGCat.FixedObjects.comp_apply, base, boundaryInclusion, ofCycle_apply, ofCycle_apply]
    exact ((Hom.homMap _ _ _).commute_d _ |>.trans
      ((congrArg _ (ofElement_apply _)).trans (d i))).symm)

lemma pushoutLift_ι : C.pushoutι ≫ C.pushoutLift f x gr d = f :=
  pushout.inl_desc ..

lemma pushoutLift_gen (i) :
    Hom.homMap (C.pushoutLift f x gr d) (C.src i) (C.tgt i) (C.gen i) = x i := by
  have h : C.pushoutCell i ≫ C.pushoutLift f x gr d = ofElement ⟨x i, gr i⟩ := by
    erw [pushoutCell, pushoutLift, Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc]
  exact (Hom.congr_apply h _ _ (diskGen _ _ _)).trans (ofElement_apply _)

omit gr d in
lemma pushout_ext {g h : C.pushoutCat ⟶ X}
    (e : C.pushoutι ≫ g = C.pushoutι ≫ h)
    (e' : ∀ i, Hom.homMap g (C.src i) (C.tgt i) (C.gen i) =
      Hom.homMap h (C.src i) (C.tgt i) (C.gen i)) : g = h := by
  refine pushout.hom_ext e ?_
  refine Sigma.hom_ext _ _ (fun i => disk_ext ?_)
  exact e' i

end

@[reducible] def select (ι : Type) (b : ι → B.Obj) : FixedObjects ι where
  homComplex x y := B.homComplex (b x) (b y)
  comp x y z := B.comp (b x) (b y) (b z)
  unit x := B.unit (b x)
  unit_closed _ := ⟨B.unit_deg, B.unit_closed _⟩
  assoc x y z := B.assoc' x y z
  comp_unit _ _ _ := B.id_comp _
  unit_comp _ _ _ := B.comp_id _

abbrev restrictObjects (f : DGFunctor A B) :
    FixedObjects.ofDGCategory A ⟶ select A.Obj f.obj :=
  ⟨f.map, @f.map_comp, f.map_unit⟩

abbrev toDGFunctor {b : A.Obj → B.Obj}
    (g : FixedObjects.ofDGCategory A ⟶ select A.Obj b) : DGFunctor A B :=
  ⟨b, Hom.homMap g, @Hom.map_comp _ _ _ g, Hom.map_unit g⟩

section

variable (f : DGFunctor A B)
  (x : ∀ i, B.homComplex (f.obj (C.src i)) (f.obj (C.tgt i)))
  (gr : ∀ i, x i ∈ (B.homComplex (f.obj (C.src i)) (f.obj (C.tgt i))).G (C.deg i))
  (d : ∀ i, (B.homComplex (f.obj (C.src i)) (f.obj (C.tgt i))).d (x i) =
    f.map (C.src i) (C.tgt i) (C.attachingCycle i))

include gr d

/-- Extend a functor across the cells. -/
@[reducible] def lift : DGFunctor C.attach B :=
  toDGFunctor (C.pushoutLift (restrictObjects f) x gr d)

lemma lift_ι : (C.lift f x gr d).comp C.ι = f :=
  congrArg (toDGFunctor (A := A)) (C.pushoutLift_ι (restrictObjects f) x gr d)

lemma lift_map (a b z) :
    (C.lift f x gr d).map a b (C.ι.map a b z) = f.map a b z :=
  Hom.congr_apply (C.pushoutLift_ι (restrictObjects f) x gr d) a b z

lemma lift_gen (i) :
    (C.lift f x gr d).map (C.src i) (C.tgt i) (C.gen i) = x i :=
  C.pushoutLift_gen (restrictObjects f) x gr d i

end

/-- Extensionality for dg functors out of a cell attachment. -/
lemma ext {f g : DGFunctor C.attach B} (e : f.comp C.ι = g.comp C.ι)
    (e' : ∀ i, HEq (f.map (C.src i) (C.tgt i) (C.gen i))
      (g.map (C.src i) (C.tgt i) (C.gen i))) : f = g := by
  have eo : f.obj = g.obj := congrArg (@DGFunctor.obj A B) e
  cases f; cases g
  cases eo
  rename_i b fm fc fu gm gc gu
  let f : DGFunctor C.attach B := ⟨b, fm, @fc, fu⟩
  let g : DGFunctor C.attach B := ⟨b, gm, @gc, gu⟩
  have h : restrictObjects f = restrictObjects g := by
    apply C.pushout_ext _ (fun i => eq_of_heq (e' i))
    exact eq_of_heq (show HEq (restrictObjects (f.comp C.ι)) (restrictObjects (g.comp C.ι)) by
      rw [show f.comp C.ι = g.comp C.ι from e])
  exact congrArg toDGFunctor h

end AttachingCells

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG
open OAI.CategoryTheory.DGCat

noncomputable section

namespace DGCat

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open MonoidalCategory

variable {A B C : DG.DGCat}

/-- Boundary datum. -/
structure Boundary (A : DG.DGCat) where
  src : A.Obj
  tgt : A.Obj
  degree : Degree
  val : A.homComplex src tgt
  mem : val ∈ (A.homComplex src tgt).G (degree + step)
  closed : (A.homComplex src tgt).d val = 0

structure Disk (A : DG.DGCat) where
  src : A.Obj
  tgt : A.Obj
  degree : Degree
  val : A.homComplex src tgt
  mem : val ∈ (A.homComplex src tgt).G degree

def Boundary.map (f : A ⟶ B) (x : Boundary A) : Boundary B where
  src := f.obj x.src
  tgt := f.obj x.tgt
  degree := x.degree
  val := f.map _ _ x.val
  mem := (f.map _ _).preservesDegree x.mem
  closed := by rw [← CochainMap.commute_d, x.closed]; exact CochainMap.map_zero _

lemma Boundary.map_mk (f : A ⟶ B) {a b k x m c} {s t}
    (hs : f.obj a = s) (ht : f.obj b = t) {y m' c'}
    (hv : (on f hs ht).map x = y) :
    Boundary.map f ⟨a, b, k, x, m, c⟩ = ⟨s, t, k, y, m', c'⟩ := by
  subst s t y; rfl

def Disk.map (f : A ⟶ B) (x : Disk A) : Disk B where
  src := f.obj x.src
  tgt := f.obj x.tgt
  degree := x.degree
  val := f.map _ _ x.val
  mem := (f.map _ _).preservesDegree x.mem

def Disk.bd (x : Disk A) : Boundary A :=
  ⟨x.src, x.tgt, x.degree, _, ((A.homComplex _ _).cx.d_mem_cycles rfl x.mem).1,
      (A.homComplex _ _).dd x.val⟩

lemma Disk.bd_map (f : A ⟶ B) (x : Disk A) :
    (x.map f).bd = x.bd.map f := by
  unfold bd map Boundary.map
  simp only [← CochainMap.commute_d]

lemma Disk.normalize {x : Disk A} {b : Boundary A} (h : x.bd = b) :
    ∃ y hy, (A.homComplex b.src b.tgt).d y = b.val ∧ Disk.mk b.src b.tgt b.degree y hy = x := by
  subst b
  exact ⟨x.val, x.mem, rfl, rfl⟩

lemma Disk.mk_congr {s t : A.Obj} {k x y hx hy} (e : x = y) :
    Disk.mk s t k x hx = Disk.mk s t k y hy := by cases e; rfl

lemma Disk.heq {x y : Disk A} (h : x = y) : HEq x.val y.val := by cases h; rfl

def cellGenerators : CellGenerators DG.DGCat where
  point := 𝟙_ DG.DGCat
  boundaries := {
    obj := Boundary
    map := fun f => ↾(Boundary.map f)
    map_id := by intro; rfl
    map_comp := by intros; rfl
  }
  disks := {
    obj := Disk
    map := fun f => ↾(Disk.map f)
    map_id := by intro; rfl
    map_comp := by intros; rfl
  }
  boundary := {
    app := fun _ => ↾Disk.bd
    naturality := by intros; ext x; exact Disk.bd_map _ x
  }

lemma cellGenerators_trivialFibrations (f : A ⟶ B) :
    cellGenerators.liftingClass f ↔ Function.Surjective f.obj ∧
      ∀ (b : Boundary A) (y : Disk B), y.bd = b.map f →
        ∃ x : Disk A, x.bd = b ∧ x.map f = y := by

  refine and_congr ?_ Iff.rfl
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (point y)
    exact ⟨x.obj (), obj_congr hx ()⟩
  · intro h y
    obtain ⟨x, hx⟩ := h (y.obj ())
    exact ⟨point x, unit_ext hx⟩

end DGCat

namespace AttachingCells

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

variable {A B : DG.DGCat} (C : AttachingCells A)

abbrev incl : A ⟶ C.attach := C.ι

def boundary (i : C.I) : Boundary A :=
  ⟨C.src i, C.tgt i, C.deg i, C.attachingCycle i, C.attachingCycle_gr i, C.attachingCycle_closed i⟩

def diskGen (i : C.I) : Disk C.attach :=
  ⟨C.src i, C.tgt i, C.deg i, C.gen i, C.gen_gr i⟩

lemma attachingCycle_gen (i : C.I) :
    (C.diskGen i).bd = (C.boundary i).map C.incl := by
  unfold diskGen boundary Disk.bd Boundary.map
  simp only [C.d_gen]

lemma disk_ext {g h : C.attach ⟶ B} (e : C.incl ≫ g = C.incl ≫ h)
    (eg : ∀ i, (C.diskGen i).map g = (C.diskGen i).map h) :
    g = h :=
  C.ext e (fun i => Disk.heq (eg i))

set_option backward.isDefEq.respectTransparency false in
lemma lift_disk (f : A ⟶ B) (x : C.I → Disk B)
    (h : ∀ i, (x i).bd = (C.boundary i).map f) :
    ∃ g : C.attach ⟶ B, C.incl ≫ g = f ∧ ∀ i, (C.diskGen i).map g = x i := by
  choose y hy dy e using fun i => Disk.normalize (h i)
  refine ⟨C.lift f y hy dy, C.lift_ι .., fun i => ?_⟩
  rw [← e]
  unfold diskGen Disk.map
  simp only [C.lift_gen]
  rfl

def attachment : cellGenerators.Attachment C.boundary where
  obj := C.attach
  ι := C.incl
  gen := C.diskGen
  boundary := C.attachingCycle_gen
  lift := C.lift_disk
  ext := C.disk_ext

abbrev ofData {I : Type} (b : I → Boundary A) : AttachingCells A where
  I := I
  src i := (b i).src
  tgt i := (b i).tgt
  deg i := (b i).degree
  attachingCycle i := (b i).val
  attachingCycle_gr i := (b i).mem
  attachingCycle_closed i := (b i).closed

abbrev over (f : A ⟶ B) : AttachingCells B :=
  ofData (fun i => (C.boundary i).map f)

variable (f : A ⟶ B)

/-- Pushforward of a cell attachment. -/
def pushMap : C.attach ⟶ (C.over f).attach :=
  C.lift (f ≫ (C.over f).incl) (C.over f).gen (C.over f).gen_gr
    (C.over f).d_gen

lemma incl_pushMap : C.incl ≫ C.pushMap f = f ≫ (C.over f).incl :=
  C.lift_ι ..

lemma pushMap_map (a b x) :
    (C.pushMap f).map a b (C.ι.map a b x) =
      (C.over f).ι.map _ _ (f.map a b x) :=
  C.lift_map ..

lemma pushMap_gen (i : C.I) :
    (C.pushMap f).map _ _ (C.gen i) = (C.over f).gen i :=
  C.lift_gen ..

lemma pushMap_disk (i : C.I) :
    (C.diskGen i).map (C.pushMap f) = (C.over f).diskGen i :=
  Disk.mk_congr (C.pushMap_gen f i)

lemma pushMap_isPushout :
    IsPushout f C.incl (C.over f).incl (C.pushMap f) :=
  C.attachment.push f (C.over f).attachment _ (fun _ => rfl)
    (C.incl_pushMap f).symm (C.pushMap_disk f)

end AttachingCells

end

end OAI.CategoryTheory.DG
