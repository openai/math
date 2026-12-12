import OAI.Geometry.ExoticSphere.Holonomy.SurfacePathModels
import OAI.Geometry.ExoticSphere.JetRealization.PhasedAction
import OAI.Geometry.ExoticSphere.JetRealization.PositiveModel
import OAI.RepresentationTheory.CurrentAlgebra.DualModes
import OAI.RepresentationTheory.Graded.FreeExtension

/-!
An entrywise linear comparison on the first diagonal extends to a multiplicative comparison of the
disk diagrams.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical

namespace JetRealization.PositiveModel
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

open OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords Holonomy
  MonoidalCategory OAI.CategoryTheory.BigradedDG

local notation "Dsk" => ReflectionContexts diskReflections
local notation "Pal" => diskMatrixLabels Dsk
local notation "Loc" => RepresentationTheory.Graded.SlotSystem.slots Dsk

abbrev firstCobarDiagram (key : ReflectionSign) : SplitDiagram Dsk DGCat :=
  (Loc).cobarDiagram (phasedAction
      RepresentationTheory.CurrentAlgebra.equivariantCoordinates_free.joint)
    (reflectionTwist diskReflections key) Pal

abbrev firstScalarInclusion (key : ReflectionSign) : (Pal).scalarDiagram ⟶ firstCobarDiagram key :=
  (Pal).includeScalars ((Loc).formsAction
      (phasedAction RepresentationTheory.CurrentAlgebra.equivariantCoordinates_free.joint)
      (reflectionTwist diskReflections key) False)

abbrev firstCell (key : ReflectionSign) (x : Dsk) (s t : (Pal).Label x) : Cochain :=
  ((firstCobarDiagram key).obj x).homComplex s t

variable {P : DiskOperations Dsk}

structure LinearComparison (p : PositiveModel P) where
  reflectionSign : ReflectionSign
  linearMap (x : Dsk) (s t : (Pal).Label x) :
    firstCell reflectionSign x s t ⟶ (p.relabeled.obj x).homComplex s t
  includeScalars (x : Dsk) (s t : (Pal).Label x) :
    ((firstScalarInclusion reflectionSign).app x).map s t ≫ linearMap x s t = (p.scalarInclusion.app x).map s t
  left {x : Dsk} {r s t : (Pal).Label x}
      (a : ((Pal).scalarDiagram.obj x).homComplex s t) (v : firstCell reflectionSign x r s) :
    RepresentationTheory.Graded.chainMap (linearMap x r t) ((((firstCobarDiagram reflectionSign).obj x).comp r s t).e
        (RepresentationTheory.Graded.chainMap (((firstScalarInclusion reflectionSign).app x).map s t) a) v) =
      ((p.relabeled.obj x).comp r s t).e
        (RepresentationTheory.Graded.chainMap ((p.scalarInclusion.app x).map s t) a) (RepresentationTheory.Graded.chainMap (linearMap x r s) v)
  right {x : Dsk} {r s t : (Pal).Label x}
      (a : ((Pal).scalarDiagram.obj x).homComplex r s) (v : firstCell reflectionSign x s t) :
    RepresentationTheory.Graded.chainMap (linearMap x r t) ((((firstCobarDiagram reflectionSign).obj x).comp r s t).e v
        (RepresentationTheory.Graded.chainMap (((firstScalarInclusion reflectionSign).app x).map r s) a)) =
      ((p.relabeled.obj x).comp r s t).e (RepresentationTheory.Graded.chainMap (linearMap x s t) v)
        (RepresentationTheory.Graded.chainMap ((p.scalarInclusion.app x).map r s) a)
  push {x y : Dsk} {f : x ⟶ y} (hf : Active f) (s t : (Pal).Label x) :
    linearMap x s t ≫ (p.relabeled.map hf).map s t =
      ((firstCobarDiagram reflectionSign).map hf).map s t ≫ linearMap y ((Pal).tag f s) ((Pal).tag f t)
  split {x y z : Dsk} {f : x ⟶ y} {g : x ⟶ z} (c : Cuts f g) {s t : (Pal).Label x}
      (d : Degree) (hd : d.2 ≤ 2) (v : firstCell reflectionSign x s t)
      (hv : v ∈ (firstCell reflectionSign x s t).G d) :
    RepresentationTheory.Graded.chainMap ((p.relabeled.split c).map s t) (RepresentationTheory.Graded.chainMap (linearMap x s t) v) =
      RepresentationTheory.Graded.chainMap (linearMap y ((Pal).tag f s) ((Pal).tag f t) ⊗ₘ
        linearMap z ((Pal).tag g s) ((Pal).tag g t))
        (RepresentationTheory.Graded.chainMap (((firstCobarDiagram reflectionSign).split c).map s t) v)
  high {x : Dsk} {s t : (Pal).Label x} (d : Degree) (hd : 2 < d.2)
      (v : firstCell reflectionSign x s t) (hv : v ∈ (firstCell reflectionSign x s t).G d) :
    RepresentationTheory.Graded.chainMap (linearMap x s t) v = 0
  closed {x : Dsk} {s t : (Pal).Label x} (v : firstCell reflectionSign x s t)
      (hv : v ∈ (firstCell reflectionSign x s t).G (-1, 2)) :
    ((p.relabeled.obj x).homComplex s t).d (RepresentationTheory.Graded.chainMap (linearMap x s t) v) = 0
  injective {x : Dsk} {s t : (Pal).Label x} (v : firstCell reflectionSign x s t)
      (hv : v ∈ (firstCell reflectionSign x s t).G (-1, 2)) :
    RepresentationTheory.Graded.chainMap (linearMap x s t) v = 0 → v = 0
  cycleQuotient {x : Dsk} {s t : (Pal).Label x} (w : (p.relabeled.obj x).homComplex s t)
      (hw : w ∈ ((p.relabeled.obj x).homComplex s t).G (-1, 2))
      (dw : ((p.relabeled.obj x).homComplex s t).d w = 0) :
    ∃ v ∈ (firstCell reflectionSign x s t).G (-1, 2), RepresentationTheory.Graded.chainMap (linearMap x s t) v = w

end JetRealization.PositiveModel

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JetRealization.PositiveModel
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Algebraic
open scoped TensorProduct
open OAI.RepresentationTheory.Graded.MatrixKernel OAI.RepresentationTheory.CurrentAlgebra

universe v u

set_option genInjectivity false

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.RepresentationTheory.Graded.FreeExtension

open OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords Holonomy
  MonoidalCategory

local notation "Dsk" => ReflectionContexts diskReflections
local notation "Pal" => diskMatrixLabels Dsk
local notation "Loc" => RepresentationTheory.Graded.SlotSystem.slots Dsk

variable {P : DiskOperations Dsk}

structure MultiplicativeComparison (p : PositiveModel P) where
  key : ReflectionSign
  map {x : Dsk} {s t : (Pal).Label x} :
    firstCell key x s t →ₗ[ℂ] (p.relabeled.obj x).homComplex s t
  graded {x : Dsk} {s t : (Pal).Label x} {d : Degree} {v : firstCell key x s t}
      (hv : v ∈ (firstCell key x s t).G d) :
    map v ∈ ((p.relabeled.obj x).homComplex s t).G d
  mul {x : Dsk} {r s t : (Pal).Label x} (u : firstCell key x s t) (v : firstCell key x r s) :
    map ((((firstCobarDiagram key).obj x).comp r s t).e u v) =
      ((p.relabeled.obj x).comp r s t).e (map u) (map v)
  includeScalars {x : Dsk} {s t : (Pal).Label x} (a : ((Pal).scalarDiagram.obj x).homComplex s t) :
    map (RepresentationTheory.Graded.chainMap (((firstScalarInclusion key).app x).map s t) a) =
      RepresentationTheory.Graded.chainMap ((p.scalarInclusion.app x).map s t) a
  low {x : Dsk} {s t : (Pal).Label x} {d : Degree} (hd : d.2 ≤ 2)
      {v : firstCell key x s t} (hv : v ∈ (firstCell key x s t).G d) :
    ((p.relabeled.obj x).homComplex s t).d (map v) = map ((firstCell key x s t).d v)
  resolves {x : Dsk} {s t : (Pal).Label x} {m : ℕ}
      {v : firstCell key x s t} (hv : v ∈ (firstCell key x s t).G (bidegree 1 m))
      (h : map ((firstCell key x s t).d v) ∈ ((p.relabeled.obj x).homComplex s t).d.range) :
    ((p.relabeled.obj x).homComplex s t).d (map v) = map ((firstCell key x s t).d v)
  push {x y : Dsk} {f : x ⟶ y} (hf : Active f) {s t : (Pal).Label x}
      {d : Degree} (hd : d.2 ≤ 2) {v : firstCell key x s t}
      (hv : v ∈ (firstCell key x s t).G d) :
    RepresentationTheory.Graded.chainMap ((p.relabeled.map hf).map s t) (map v) =
      map (RepresentationTheory.Graded.chainMap (((firstCobarDiagram key).map hf).map s t) v)
  split {x y z : Dsk} {f : x ⟶ y} {g : x ⟶ z} (c : Cuts f g) {s t : (Pal).Label x}
      {d : Degree} (hd : d.2 ≤ 2) {v : firstCell key x s t}
      (hv : v ∈ (firstCell key x s t).G d) :
    RepresentationTheory.Graded.chainMap ((p.relabeled.split c).map s t) (map v) =
      TensorProduct.map (@map y ((Pal).tag f s) ((Pal).tag f t))
        (@map z ((Pal).tag g s) ((Pal).tag g t))
        (RepresentationTheory.Graded.chainMap (((firstCobarDiagram key).split c).map s t) v)
  closed {x : Dsk} {s t : (Pal).Label x} (v : firstCell key x s t)
      (hv : v ∈ (firstCell key x s t).G (-1, 2)) :
    ((p.relabeled.obj x).homComplex s t).d (map v) = 0
  injective {x : Dsk} {s t : (Pal).Label x} (v : firstCell key x s t)
      (hv : v ∈ (firstCell key x s t).G (-1, 2)) :
    map v = 0 → v = 0
  cycleQuotient {x : Dsk} {s t : (Pal).Label x} (w : (p.relabeled.obj x).homComplex s t)
      (hw : w ∈ ((p.relabeled.obj x).homComplex s t).G (-1, 2))
      (dw : ((p.relabeled.obj x).homComplex s t).d w = 0) :
    ∃ v ∈ (firstCell key x s t).G (-1, 2), map v = w

abbrev firstReductiveAction (x : Dsk) :=
  (Loc).reductiveAction (phasedAction equivariantCoordinates_free.joint) x

namespace LinearComparison
variable {p : PositiveModel P} (w : LinearComparison p)

lemma includeScalars_apply {x : Dsk} {s t : (Pal).Label x}
    (a : ((Pal).scalarDiagram.obj x).homComplex s t) :
    RepresentationTheory.Graded.chainMap (w.linearMap x s t) (RepresentationTheory.Graded.chainMap
        (((firstScalarInclusion w.reflectionSign).app x).map s t) a) =
      RepresentationTheory.Graded.chainMap ((p.scalarInclusion.app x).map s t) a :=
  congrArg (fun f => RepresentationTheory.Graded.chainMap f a) (w.includeScalars x s t)

def preliminaryMap (x : Dsk) :
    InitialMap (firstReductiveAction x) ((Pal).matrixModules x) (Morita.IndexedCategory.ofCategory
        (p.relabeled.obj x)) where
  app := w.linearMap x _ _
  unit i := by
    have e := w.includeScalars_apply (((Pal).scalarDiagram.obj x).unit i)
    rw [show RepresentationTheory.Graded.chainMap _ _ =
        _ from ((firstScalarInclusion w.reflectionSign).app x).map_unit i] at e
    exact e.trans ((p.scalarInclusion.app x).map_unit i)
  left {i j k} a v := by
    have e := w.left a v
    rw [← w.includeScalars_apply a] at e
    exact e
  right {i j k} v a := by
    have e := w.right a v
    rw [← w.includeScalars_apply a] at e
    exact e

section

variable (f : ∀ x : Dsk, ExtendedMap (w.preliminaryMap x))

def extendMap {x : Dsk} {s t : (Pal).Label x} :
    firstCell w.reflectionSign x s t →ₗ[ℂ] (p.relabeled.obj x).homComplex s t :=
  (f x).app

set_option maxRecDepth 2048

lemma agrees (x : Dsk) (s t : (Pal).Label x) :
    AgreesLow (A := firstCell w.reflectionSign x s t) (B := (p.relabeled.obj x).homComplex s t)
      (w.extendMap f) (RepresentationTheory.Graded.chainMap (w.linearMap x s t)) :=
  fun hd _ hv => (f x).low hd hv

lemma chain_low {x : Dsk} {s t : (Pal).Label x} {d : Degree} (hd : d.2 ≤ 2)
    {v : firstCell w.reflectionSign x s t} (hv : v ∈ (firstCell w.reflectionSign x s t).G d) :
    ((p.relabeled.obj x).homComplex s t).d (w.extendMap f v) =
      w.extendMap f ((firstCell w.reflectionSign x s t).d v) := by
  have ht : (d + step).2 ≤ 2 := by simpa [step]
  rw [w.agrees f x s t hd v hv,
    w.agrees f x s t ht _ ((firstCell w.reflectionSign x s t).cx.d_mem hv)]
  exact ((w.linearMap x s t).comm v).symm

lemma externalTensor (x y : Dsk) (s t : (Pal).Label x) (u v : (Pal).Label y) :
    AgreesLow (A := firstCell w.reflectionSign x s t ⊗ firstCell w.reflectionSign y u v)
      (B := (p.relabeled.obj x).homComplex s t ⊗ (p.relabeled.obj y).homComplex u v)
      (TensorProduct.map (w.extendMap f) (w.extendMap f))
      (RepresentationTheory.Graded.chainMap (w.linearMap x s t ⊗ₘ w.linearMap y u v)) :=
  agreesLow_map ((firstReductiveAction x).mat_within) ((firstReductiveAction y).mat_within)
    (w.agrees f x s t) (w.agrees f y u v)

def toMultiplicative : MultiplicativeComparison p where
  key := w.reflectionSign
  map := w.extendMap f
  graded hv := (f _).graded hv
  mul u v := (f _).mul u v
  includeScalars {x s t} a := by
    have h :
        RepresentationTheory.Graded.chainMap (((firstScalarInclusion w.reflectionSign).app x).map s
            t) a ∈
        (firstCell w.reflectionSign x s t).G 0 :=
      (canonicalAction (firstReductiveAction x) ((Pal).matrixModules x)).grade a
    exact (w.agrees f x s t (by decide) _ h).trans (w.includeScalars_apply a)
  low {_ _ _ _} hd {_} hv := w.chain_low f hd hv
  resolves {x s t m v} hv h := by
    by_cases hm : 1 < m
    · exact (f x).resolve hm hv h
    · exact w.chain_low f (by change 2 * (m : ℤ) ≤ 2; omega) hv
  push {x y g} hg {s t d} hd {v} hv := by
    rw [w.agrees f x s t hd v hv,
      w.agrees f y _ _ hd _ ((((firstCobarDiagram w.reflectionSign).map hg).map s t).preservesDegree hv)]
    exact congrArg (fun F => RepresentationTheory.Graded.chainMap F v) (w.push hg s t)
  split {x y z _ _} c {s t d} hd {v} hv := by
    erw [w.agrees f x s t hd v hv,
      w.externalTensor f y z _ _ _ _ hd _ ((((firstCobarDiagram w.reflectionSign).split c).map s t).preservesDegree hv)]
    exact w.split c d hd v hv
  closed v hv := by
    rw [w.agrees f _ _ _ (by decide) v hv]
    exact w.closed v hv
  injective v hv := by
    rw [w.agrees f _ _ _ (by decide) v hv]
    exact w.injective v hv
  cycleQuotient u hu du := by
    obtain ⟨v, hv, e⟩ := w.cycleQuotient u hu du
    exact ⟨v, hv, (w.agrees f _ _ _ (by decide) v hv).trans e⟩

end

include w in
theorem multiplicativeComparison : Nonempty (MultiplicativeComparison p) :=
  ⟨w.toMultiplicative (fun x =>
    (((firstReductiveAction x).tensorGeneration (disk_spans x)).turn (w.preliminaryMap x)).some)⟩

end LinearComparison

end JetRealization.PositiveModel

end

end OAI.Geometry.ExoticSphere
