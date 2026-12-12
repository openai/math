import OAI.Geometry.ExoticSphere.JetRealization.PositiveModel

/-!
The lowest cycles admit scalar actions and tensor splittings. Their classes identify the degree-zero
kernel and the first diagonal of a tensor product.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical TensorProduct

namespace JetRealization.FirstDiagonal
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG Function

abbrev firstDegree : Degree := (-1, 2)

open OAI.CategoryTheory.DG.Truncation.SupportCone

variable {X Y A : Cochain} {i j k : Degree}

def GradedCycles (X : Cochain) (i : Degree) : Submodule ℂ X :=
  X.G i ⊓ LinearMap.ker X.d

def GradedCycles.map (f : X ⟶ Y) (i : Degree) :
    GradedCycles X i →ₗ[ℂ] GradedCycles Y i :=
  (RepresentationTheory.Graded.chainMap f).restrict fun _ hx =>
    ⟨f.preservesDegree hx.1, ((f.comm _).symm.trans
      ((congrArg (RepresentationTheory.Graded.chainMap f) hx.2).trans (map_zero _)))⟩

def GradedCycles.classMap : GradedCycles X i →ₗ[ℂ] X.coh.G i where
  toFun x := ⟨X.cl x.val x.property.2, X.cl_G x.property.2 x.property.1⟩
  map_add' x y := Subtype.ext (X.cl_add x.property.2 y.property.2)
  map_smul' c x := Subtype.ext (X.cl_smul x.property.2 c)

abbrev PositiveSupport (X : Cochain) :=
  RepresentationTheory.Graded.SupportedIn X.cx.toGrading evenDiagonalCone.contains

def NoIncoming (i : Degree) : Prop := ¬evenDiagonalCone.contains (i - step)

lemma noIncoming_zero : NoIncoming 0 := by unfold NoIncoming evenDiagonalCone; decide

lemma noIncoming_firstDegree : NoIncoming firstDegree := by
  unfold NoIncoming evenDiagonalCone; decide

namespace GradedCycles

lemma classMap_bijective (h : PositiveSupport X) (hi : NoIncoming i) :
    Bijective (classMap (X := X) (i := i)) := by
  constructor
  · intro x y e
    let a :=
      Morita.primitiveOfEq x.property.1 y.property.1 (cx := x.property.2) (cy := y.property.2)
      (congrArg Subtype.val e)
    have : a.val = 0 := by_contra fun n => hi (h a.degree n)
    exact Subtype.ext (sub_eq_zero.mp (a.boundary.symm.trans
      ((congrArg X.d this).trans (map_zero _))))
  · rintro ⟨x, hx⟩
    obtain ⟨x, g, d, rfl⟩ := X.surj_G hx
    exact ⟨⟨x, g, d⟩, rfl⟩

lemma map_bijective {A B : DGCat} (f : A ⟶ B) (s t : A.Obj)
    (h : evenDiagonalCone.Supported A) (g : evenDiagonalCone.Supported B) (hi : NoIncoming i)
    (b : Bijective (Truncation.gradedCohomologyMap f s t i)) : Bijective (map (f.map s t) i) := by
  have : Bijective (classMap ∘ map (f.map s t) i) :=
    b.comp (classMap_bijective (h s t) hi)
  exact ((classMap_bijective (g _ _) hi).of_comp_iff' _).mp this

def pair (p : Pairing X Y A) (e : i+j = k) :
    GradedCycles X i →ₗ[ℂ] GradedCycles Y j →ₗ[ℂ] GradedCycles A k := by
  refine LinearMap.mk₂ ℂ (fun x y => ⟨p.e x.val y.val, ?_⟩) ?_ ?_ ?_ ?_
  · exact ⟨e ▸ p.deg x.property.1 y.property.1,
      show A.d _ = 0 by
        rw [p.diff x.property.1, show X.d _ = 0 from x.property.2,
          show Y.d _ = 0 from y.property.2]
        simp⟩
  · exact fun x x' y => Subtype.ext
      ((congrArg (fun f : Y →ₗ[ℂ] A => f y.val) (map_add p.e x.val x'.val)))
  · exact fun c x y => Subtype.ext
      (congrArg (fun f : Y →ₗ[ℂ] A => f y.val) (map_smul p.e c x.val))
  · exact fun x y y' => Subtype.ext (map_add (p.e x.val) y.val y'.val)
  · exact fun c x y => Subtype.ext (map_smul (p.e x.val) c y.val)

def tensorMap (e : i+j = k) :
    GradedCycles X i ⊗[ℂ] GradedCycles Y j →ₗ[ℂ] GradedCycles (CategoryTheory.BigradedDG.tensor X Y)
      k :=
  TensorProduct.lift (pair (product X Y) e)

def firstTensorMap (X Y : Cochain) :
    ((GradedCycles X firstDegree ⊗[ℂ] GradedCycles Y 0) ×
        (GradedCycles X 0 ⊗[ℂ] GradedCycles Y firstDegree)) →ₗ[ℂ]
      GradedCycles (CategoryTheory.BigradedDG.tensor X Y) firstDegree :=
  (tensorMap (add_zero firstDegree)).coprod (tensorMap (zero_add firstDegree))

private def cycleProjection (X : Cochain) (i : Degree) : X →ₗ[ℂ] GradedCycles X i :=
  ((GradedCycles X i).projectionOnto _ (GradedCycles X i).exists_isCompl.choose_spec).comp
    (X.cx.proj i)

private lemma cycleProjection_eq (x : GradedCycles X i) : cycleProjection X i x.val = x := by
  unfold cycleProjection
  rw [LinearMap.comp_apply, X.cx.mem_component.mp x.property.1]
  simp

private def tensorProjection (X Y : Cochain) (k i j : Degree) :
    GradedCycles (CategoryTheory.BigradedDG.tensor X Y) k →ₗ[ℂ] GradedCycles X i ⊗[ℂ] GradedCycles Y
      j :=
  (TensorProduct.map (cycleProjection X i) (cycleProjection Y j)).comp (GradedCycles _ k).subtype

private lemma tensorProjection_self (e : i+j = k) (v : GradedCycles X i ⊗[ℂ] GradedCycles Y j) :
    tensorProjection X Y k i j (tensorMap e v) = v := by
  induction v using TensorProduct.inductionOn with
  | add => simp [*]
  | tmul x y =>
    change cycleProjection X i x.val ⊗ₜ[ℂ] cycleProjection Y j y.val = _
    rw [cycleProjection_eq, cycleProjection_eq]

private lemma tensorProjection_ne {m n : Degree} (e : i+j = k) (d : m ≠ i)
    (v : GradedCycles X i ⊗[ℂ] GradedCycles Y j) :
    tensorProjection X Y k m n (tensorMap e v) = 0 := by
  induction v using TensorProduct.inductionOn with
  | add => simp [*]
  | tmul x y =>
    change cycleProjection X m x.val ⊗ₜ[ℂ] cycleProjection Y n y.val = _
    unfold cycleProjection
    rw [LinearMap.comp_apply, X.cx.proj_eq_zero_of_ne d x.property.1, map_zero,
      TensorProduct.zero_tmul]

lemma firstTensorMap_injective : Injective (firstTensorMap X Y) := by
  apply LeftInverse.injective (g := fun t =>
    (tensorProjection X Y firstDegree firstDegree 0 t, tensorProjection X Y firstDegree 0 firstDegree t))
  rintro ⟨x, y⟩
  dsimp only
  rw [firstTensorMap, LinearMap.coprod_apply, map_add, tensorProjection_self,
      tensorProjection_ne _ (by decide),
    map_add,tensorProjection_ne _ (by decide),tensorProjection_self,add_zero,zero_add]

lemma firstDegree_decomposition (hi : evenDiagonalCone.contains i)
    (hj : evenDiagonalCone.contains j) (e : firstDegree = i + j) :
    i = firstDegree ∧ j = 0 ∨ i = 0 ∧ j = firstDegree := by
  simp only [firstDegree, evenDiagonalCone, totalDegree, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero] at *
  omega

lemma firstTensorMap_bijective (hx : PositiveSupport X) (hy : PositiveSupport Y) :
    Bijective (firstTensorMap X Y) := by
  refine ⟨firstTensorMap_injective, fun z => ?_⟩
  have b :=
    classMap_bijective (X := CategoryTheory.BigradedDG.tensor X Y)
      (evenDiagonalCone.chain_pair hx hy) noIncoming_firstDegree
  let f :=
    ((CategoryTheory.BigradedDG.tensor X Y).coh.G firstDegree).subtype.comp
      (classMap.comp (firstTensorMap X Y))
  suffices (classMap z).val ∈ LinearMap.range f by
    obtain ⟨u, hu⟩ := this
    exact ⟨u, b.1 (Subtype.ext hu)⟩
  refine Morita.Kunneth.fixedDegree_induction (· ∈ LinearMap.range f) (Submodule.zero_mem _)
    (fun _ _ _ _ => Submodule.add_mem _) ?_ _ (classMap z).property
  intro i j x y gx' gy' e
  by_cases ex : x = 0
  · subst x
    simp [Morita.crossProduct]
  by_cases ey : y = 0
  · subst y
    simp [Morita.crossProduct]
  obtain ⟨x, gx, dx, rfl⟩ := X.surj_G gx'
  obtain ⟨y, gy, dy, rfl⟩ := Y.surj_G gy'
  rcases firstDegree_decomposition (hx gx (by rintro rfl; exact ex (X.cl_zero _)))
      (hy gy (by rintro rfl; exact ey (Y.cl_zero _))) e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨(⟨x, gx, dx⟩ ⊗ₜ[ℂ] ⟨y, gy, dy⟩, 0), ?_⟩
    simp only [f, firstTensorMap, LinearMap.comp_apply, LinearMap.coprod_apply, map_zero, add_zero]
    rfl
  · refine ⟨(0, ⟨x, gx, dx⟩ ⊗ₜ[ℂ] ⟨y, gy, dy⟩), ?_⟩
    simp only [f, firstTensorMap, LinearMap.comp_apply, LinearMap.coprod_apply, map_zero, zero_add]
    rfl

end GradedCycles

/-! Auxiliary language to trace cut coherence identities on single homogeneous entries. `MapsTo
f x y` means `DGCat`-map `f` sends `x` to `y`. -/

open MonoidalCategory

variable {A B C D : DGCat} {a a' : A.Obj} {b b' : B.Obj} {c c' : C.Obj} {d d' : D.Obj}

def MapsTo (f : A ⟶ B) (x : A.homComplex a a') (y : B.homComplex b b') : Prop :=
  ∃ (e : f.obj a = b) (e' : f.obj a' = b'), RepresentationTheory.Graded.chainMap
    (DGCat.on f e e') x = y

/-- Pure tensor typed for tensor `DGCat`. -/
def tensorElt (x : A.homComplex a a') (y : B.homComplex b b') :
    (A ⊗ B).homComplex (a, b) (a', b') :=
  (product _ _).e x y

namespace MapsTo

variable {f : A ⟶ B} {x : A.homComplex a a'} {y : B.homComplex b b'}

lemma app (f : A ⟶ B) (x : A.homComplex a a') :
    MapsTo f x (RepresentationTheory.Graded.chainMap (f.map a a') x) :=
  ⟨rfl, rfl, rfl⟩

lemma id (x : A.homComplex a a') : MapsTo (𝟙 A) x x := app _ _

lemma unique {y' : B.homComplex b b'} (h : MapsTo f x y) (k : MapsTo f x y') : y = y' := by
  obtain ⟨_, _, rfl⟩ := h; obtain ⟨_, _, rfl⟩ := k
  rfl

lemma comp {g : B ⟶ C} {z : C.homComplex c c'}
    (h : MapsTo f x y) (k : MapsTo g y z) : MapsTo (f ≫ g) x z := by
  obtain ⟨rfl, rfl, rfl⟩ := h; obtain ⟨rfl, rfl, rfl⟩ := k
  exact app _ _

lemma cancel {g : B ⟶ C} {z : C.homComplex c c'}
    (h : MapsTo f x y) (k : MapsTo (f ≫ g) x z) : MapsTo g y z := by
  obtain ⟨rfl, rfl, rfl⟩ := h; obtain ⟨rfl, rfl, rfl⟩ := k
  exact app _ _

lemma tensor {g : C ⟶ D} {u : C.homComplex c c'} {v : D.homComplex d d'}
    (h : MapsTo f x y) (k : MapsTo g u v) :
    MapsTo (f ⊗ₘ g) (tensorElt x u) (tensorElt y v) := by
  obtain ⟨rfl, rfl, rfl⟩ := h; obtain ⟨rfl, rfl, rfl⟩ := k
  exact app _ _

lemma right (h : MapsTo f x y) (z : C.homComplex c c') :
    MapsTo (f ▷ C) (tensorElt x z) (tensorElt y z) := by
  rw [← tensorHom_id]; exact h.tensor (id z)

lemma left (h : MapsTo f x y) (z : C.homComplex c c') :
    MapsTo (C ◁ f) (tensorElt z x) (tensorElt z y) := by
  rw [← id_tensorHom]; exact (id z).tensor h

lemma assoc (x : A.homComplex a a') (y : B.homComplex b b') (z : C.homComplex c c') :
    MapsTo (α_ A B C).hom (tensorElt (tensorElt x y) z) (tensorElt x (tensorElt y z)) :=
  app _ _

lemma braid (hx : x ∈ (A.homComplex a a').G i) (hy : y ∈ (B.homComplex b b').G j)
    (h : i = 0 ∨ j = 0) :
    MapsTo (β_ A B).hom (tensorElt x y) (tensorElt y x) := by
  refine ⟨rfl, rfl, (Tensor.symmH_eq _ _ hx hy).trans ?_⟩
  rcases h with rfl|rfl
  · rw [zero_koszulSign, one_smul]; rfl
  · rw [koszulSign_zero, one_smul]; rfl

lemma leftUnitorInv (x : A.homComplex a a') :
    MapsTo (λ_ A).inv x (tensorElt ((𝟙_ DGCat).unit ()) x) :=
  app _ _

lemma unit (f : A ⟶ B) (a : A.Obj) : MapsTo f (A.unit a) (B.unit (f.obj a)) :=
  ⟨rfl, rfl, f.map_unit _⟩

lemma inv (h : MapsTo f x y) [IsIso f] : MapsTo (inv f) y x :=
  h.cancel (by rw [IsIso.hom_inv_id]; exact id x)

lemma injective {x x' : GradedCycles (A.homComplex a a') i} (h : MapsTo f x.val y)
    (k : MapsTo f x'.val y)
    (ha : evenDiagonalCone.Supported A) (hb : evenDiagonalCone.Supported B)
      (hf : DGCat.QuasiFullyFaithful f) (hi : NoIncoming i) :
    x = x' := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact (GradedCycles.map_bijective f a a' ha hb hi (Truncation.gradedCohomologyMap_ff hf a a' i)).1
    (Subtype.ext (k.unique (app _ _)))

end MapsTo

end JetRealization.FirstDiagonal
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical TensorProduct

namespace JetRealization.FirstDiagonal
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG Function

open OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords Holonomy
  MonoidalCategory OAI.CategoryTheory.DG.Truncation.SupportCone
  OAI.RepresentationTheory.Graded.MatrixKernel

attribute [local instance] DGCat.relativeDK

local notation "Dsk" => ReflectionContexts diskReflections
local notation "P" => diskMatrixLabels Dsk

variable {R : DiskOperations Dsk} (p : PositiveModel R)
variable {x y a b : Dsk} {f : x ⟶ y} {l : x ⟶ a} {r : x ⟶ b}

variable {i j k : Degree} {s t u : (P).Label x}

/-- Underlying cells. -/
abbrev homComplex (x : Dsk) (s t : (P).Label x) := (p.relabeled.obj x).homComplex s t

/-- Cycles in a given degree. -/
abbrev HomCycles (x : Dsk) (i : Degree) (s t : (P).Label x) : Type :=
  GradedCycles (homComplex p x s t) i

/-- Degree zero from scalars. -/
def scalarCycle (x : Dsk) (s t : (P).Label x) :
    ScalarIntertwiner ((P).matrixModules x) s t ≃ₗ[ℂ] HomCycles p x 0 s t :=
  let plain :
      ScalarIntertwiner ((P).matrixModules x) s t ≃ₗ[ℂ] GradedCycles
        (((P).scalarCategory x).homComplex s t) 0 :=
    { toFun := fun m => ⟨m, ((P).concentrated x).zeroCone m, ((P).concentrated x).differential_eq_zero m⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : evenDiagonalCone.Supported ((P).scalarCategory x) := ((P).concentrated x).mono (by
    rintro i (e : i = 0); subst i; exact evenDiagonalCone.zero)
  plain.trans (LinearEquiv.ofBijective _
    (GradedCycles.map_bijective (p.scalarInclusion.app x) s t h (p.supported x) noIncoming_zero (p.zero x s t)))

lemma scalarCycle_comp (m : ScalarIntertwiner ((P).matrixModules x) t u)
    (n : ScalarIntertwiner ((P).matrixModules x) s t) :
    (scalarCycle p x s u (compose m n)).val =
      ((p.relabeled.obj x).comp s t u).e (scalarCycle p x t u m).val (scalarCycle p x s t n).val :=
  (p.scalarInclusion.app x).map_comp m n

lemma scalarCycle_id (x : Dsk) (s : (P).Label x) :
    (scalarCycle p x s s (identityMatrix _ s)).val = (p.relabeled.obj x).unit s :=
  (p.scalarInclusion.app x).map_unit s

def left (i : Degree) :
    ScalarIntertwiner ((P).matrixModules x) t u →ₗ[ℂ] HomCycles p x i s t →ₗ[ℂ] HomCycles p x i s
      u :=
  (GradedCycles.pair ((p.relabeled.obj x).comp s t u) (zero_add i)).comp
    (scalarCycle p x t u).toLinearMap

def right (i : Degree) :
    ScalarIntertwiner ((P).matrixModules x) s t →ₗ[ℂ] HomCycles p x i t u →ₗ[ℂ] HomCycles p x i s
      u :=
  (GradedCycles.pair ((p.relabeled.obj x).comp s t u) (add_zero i)).flip.comp
    (scalarCycle p x s t).toLinearMap

lemma left_val (m : ScalarIntertwiner ((P).matrixModules x) t u) (v : HomCycles p x i s t) :
    (left p i m v).val = ((p.relabeled.obj x).comp s t u).e (scalarCycle p x t u m).val v.val := rfl

lemma right_val (m : ScalarIntertwiner ((P).matrixModules x) s t) (v : HomCycles p x i t u) :
    (right p i m v).val = ((p.relabeled.obj x).comp s t u).e v.val (scalarCycle p x s t m).val :=
      rfl

def cycleBimodule (x : Dsk) (i : Degree) :
    ScalarBimodule ((P).matrixModules x) (HomCycles p x i) where
  left := left p i
  right := right p i
  left_identityMatrix m := by
    apply Subtype.ext
    rw [left_val, scalarCycle_id]
    exact (p.relabeled.obj x).units.after _ _ m.val
  right_identityMatrix m := by
    apply Subtype.ext
    rw [right_val, scalarCycle_id]
    exact (p.relabeled.obj x).units.before _ _ m.val
  left_compose f g m := by
    apply Subtype.ext
    rw [left_val, left_val, left_val, scalarCycle_comp]
    exact ((p.relabeled.obj x).assoc' ..).symm
  right_compose f g m := by
    apply Subtype.ext
    rw [right_val, right_val, right_val, scalarCycle_comp]
    exact (p.relabeled.obj x).assoc' ..
  left_right _ _ _ := Subtype.ext ((p.relabeled.obj x).assoc' ..)

lemma left_scalarCycle (m : ScalarIntertwiner ((P).matrixModules x) t u)
    (n : ScalarIntertwiner ((P).matrixModules x) s t) :
    (cycleBimodule p x 0).left m (scalarCycle p x s t n) = scalarCycle p x s u (compose m n) :=
  Subtype.ext (scalarCycle_comp p m n).symm

lemma right_scalarCycle (m : ScalarIntertwiner ((P).matrixModules x) t u)
    (n : ScalarIntertwiner ((P).matrixModules x) s t) :
    (cycleBimodule p x 0).right n (scalarCycle p x t u m) = scalarCycle p x s u (compose m n) :=
  Subtype.ext (scalarCycle_comp p m n).symm

def mapCycles (i : Degree) (h : Active f) (s t : (P).Label x) :
    HomCycles p x i s t →ₗ[ℂ] HomCycles p y i ((P).tag f s) ((P).tag f t) :=
  GradedCycles.map ((p.relabeled.map h).map s t) i

lemma mapCycles_bijective (hi : NoIncoming i) (h : Active f)
    (e : Slot x ≃ Slot y) (w : ∀ j, slotMap f j = some (e j)) (s t : (P).Label x) :
    Bijective (mapCycles p i h s t) :=
  GradedCycles.map_bijective (p.relabeled.map h) s t (p.supported x) (p.supported y) hi
    (Truncation.gradedCohomologyMap_ff (p.invertsReparametrizations.express h e w).1 s t i)

def mapScalar (h : Active f) :
    ScalarIntertwiner ((P).matrixModules x) s t →ₗ[ℂ] ScalarIntertwiner ((P).matrixModules y)
      ((P).tag f s) ((P).tag f t) :=
  RepresentationTheory.Graded.chainMap (((P).scalarDiagram.map h).map s t)

lemma mapScalar_val (h : Active f) (m : ScalarIntertwiner ((P).matrixModules x) s t) (i j) :
    (mapScalar h m).val ((P).col f i) ((P).col f j) = m.val i j :=
  (P).scalarDiagram_map h m j i

lemma mapCycles_scalarCycle (h : Active f) (m : ScalarIntertwiner ((P).matrixModules x) s t) :
    mapCycles p 0 h s t (scalarCycle p x s t m) =
      scalarCycle p y _ _ (mapScalar h m) :=
  Subtype.ext (congrArg (fun g : ((P).scalarCategory x).homComplex s t ⟶
        _ => RepresentationTheory.Graded.chainMap g m)
    (DGCat.on_congr (p.scalarInclusion.natural h).symm (a := s) (b := t) rfl rfl rfl rfl))

lemma mapCycles_left (h : Active f) (m : ScalarIntertwiner ((P).matrixModules x) t u)
    (v : HomCycles p x i s t) :
    mapCycles p i h s u ((cycleBimodule p x i).left m v) =
      (cycleBimodule p y i).left (mapScalar h m) (mapCycles p i h s t v) := by
  apply Subtype.ext
  dsimp only [cycleBimodule]
  rw [left_val p (mapScalar h m), ← mapCycles_scalarCycle]
  exact (p.relabeled.map h).map_comp (scalarCycle p x t u m).val v.val

lemma mapCycles_right (h : Active f) (m : ScalarIntertwiner ((P).matrixModules x) s t)
    (v : HomCycles p x i t u) :
    mapCycles p i h s u ((cycleBimodule p x i).right m v) =
      (cycleBimodule p y i).right (mapScalar h m) (mapCycles p i h t u v) := by
  apply Subtype.ext
  dsimp only [cycleBimodule]
  rw [right_val p (mapScalar h m), ← mapCycles_scalarCycle]
  exact (p.relabeled.map h).map_comp v.val (scalarCycle p x s t m).val

/-! Cut/join in low degrees. Typically k is (-1,2), the two inputs of degrees (0,0) and (-1,2)
in either order. -/

def splitEquiv (hk : NoIncoming k) (c : Cuts l r) (s t : (P).Label x) :
    HomCycles p x k s t ≃ₗ[ℂ] GradedCycles (CategoryTheory.BigradedDG.tensor
      (homComplex p a ((P).tag l s) ((P).tag l t)) (homComplex p b ((P).tag r s) ((P).tag r t))) k :=
  LinearEquiv.ofBijective _
    (GradedCycles.map_bijective (p.relabeled.split c) s t (p.supported x)
        (evenDiagonalCone.tensor (p.supported a) (p.supported b))
      hk (Truncation.gradedCohomologyMap_ff (p.segal c).1 s t k))

def joinCycles (c : Cuts l r) (hk : NoIncoming k) (e : i+j = k) (s t : (P).Label x) :
    HomCycles p a i ((P).tag l s) ((P).tag l t) ⊗[ℂ]
      HomCycles p b j ((P).tag r s) ((P).tag r t) →ₗ[ℂ] HomCycles p x k s t :=
  (splitEquiv p hk c s t).symm.toLinearMap.comp (GradedCycles.tensorMap e)

lemma split_joinCycles (c : Cuts l r) (hk : NoIncoming k) (e : i+j = k) (s t : (P).Label x)
    (v : HomCycles p a i ((P).tag l s) ((P).tag l t))
    (w : HomCycles p b j ((P).tag r s) ((P).tag r t)) :
    RepresentationTheory.Graded.chainMap ((p.relabeled.split c).map s t)
      (joinCycles p c hk e s t (v ⊗ₜ[ℂ] w)).val = tensorElt v.val w.val :=
  congrArg Subtype.val ((splitEquiv p hk c s t).apply_symm_apply
    (GradedCycles.tensorMap e (v ⊗ₜ[ℂ] w)))

lemma mapsTo_joinCycles (c : Cuts l r) (hk : NoIncoming k) (e : i+j = k) (s t : (P).Label x)
    (v : HomCycles p a i ((P).tag l s) ((P).tag l t))
    (w : HomCycles p b j ((P).tag r s) ((P).tag r t)) :
    MapsTo (p.relabeled.split c) (joinCycles p c hk e s t (v ⊗ₜ[ℂ] w)).val
      (tensorElt v.val w.val) :=
  ⟨rfl, rfl, split_joinCycles p c hk e s t v w⟩

lemma joinCycles_unique (c : Cuts l r) (hk : NoIncoming k) (e : i+j = k)
    (v : HomCycles p a i ((P).tag l s) ((P).tag l t))
    (w : HomCycles p b j ((P).tag r s) ((P).tag r t)) (z : HomCycles p x k s t)
    (h : MapsTo (p.relabeled.split c) z.val (tensorElt v.val w.val)) :
    z = joinCycles p c hk e s t (v ⊗ₜ[ℂ] w) :=
  h.injective (mapsTo_joinCycles p c hk e s t v w)
    (p.supported x) (evenDiagonalCone.tensor (p.supported a) (p.supported b)) (p.segal c).1 hk

lemma split_scalarCycle (c : Cuts l r) (s t : (P).Label x)
    (m : ScalarIntertwiner ((P).matrixModules a) ((P).tag l s) ((P).tag l t))
    (n : ScalarIntertwiner ((P).matrixModules b) ((P).tag r s) ((P).tag r t)) :
    RepresentationTheory.Graded.chainMap ((p.relabeled.split c).map s t)
      (scalarCycle p x s t ((P).tensorScalar c s t (m ⊗ₜ[ℂ] n))).val =
      tensorElt (scalarCycle p a _ _ m).val (scalarCycle p b _ _ n).val := by
  let z := (P).tensorScalar c s t (m ⊗ₜ[ℂ] n)
  have h := congrArg (fun g => RepresentationTheory.Graded.chainMap g z)
    (DGCat.on_congr (p.scalarInclusion.split c) (a := s) (b := t) rfl rfl rfl rfl)
  refine h.trans ?_
  have dz :
      RepresentationTheory.Graded.chainMap (((P).scalarDiagram.split c).map s t) z =
        tensorElt m n :=
    ((P).tensorScalar c s t).symm_apply_apply _
  exact congrArg (RepresentationTheory.Graded.chainMap
      (((p.scalarInclusion.app a) ⊗ₘ (p.scalarInclusion.app b)).map _ _)) dz

lemma joinCycles_scalarCycle (c : Cuts l r) (s t : (P).Label x)
    (m : ScalarIntertwiner ((P).matrixModules a) ((P).tag l s) ((P).tag l t))
    (n : ScalarIntertwiner ((P).matrixModules b) ((P).tag r s) ((P).tag r t)) :
    joinCycles p c noIncoming_zero (add_zero 0) s t (scalarCycle p a _ _ m ⊗ₜ[ℂ] scalarCycle p b _ _
        n) =
      scalarCycle p x s t ((P).tensorScalar c s t (m ⊗ₜ[ℂ] n)) :=
  (joinCycles_unique p c _ _ _ _ _ ⟨rfl, rfl, split_scalarCycle p c s t m n⟩).symm

lemma joinCycles_left (c : Cuts l r) (hk : NoIncoming k) (e : i+j = k) (s t u : (P).Label x)
    (m : ScalarIntertwiner ((P).matrixModules a) ((P).tag l t) ((P).tag l u))
    (n : ScalarIntertwiner ((P).matrixModules b) ((P).tag r t) ((P).tag r u))
    (v : HomCycles p a i ((P).tag l s) ((P).tag l t))
    (w : HomCycles p b j ((P).tag r s) ((P).tag r t)) :
    joinCycles p c hk e s u ((cycleBimodule p a i).left m v ⊗ₜ[ℂ] (cycleBimodule p b j).left n w) =
      (cycleBimodule p x k).left ((P).tensorScalar c t u (m ⊗ₜ[ℂ] n))
        (joinCycles p c hk e s t (v ⊗ₜ[ℂ] w)) := by
  symm
  refine joinCycles_unique p c hk e _ _ _ ⟨rfl, rfl, ?_⟩
  dsimp only [cycleBimodule, DGCat.on_rfl]
  rw [left_val]
  refine ((p.relabeled.split c).map_comp _ _).trans ?_
  refine (congrArg₂ (fun x y => (((p.relabeled.obj a) ⊗ (p.relabeled.obj b)).comp _ _ _).e x y)
    (split_scalarCycle p c t u m n) (split_joinCycles p c hk e s t v w)).trans ?_
  refine (Tensor.pair_eq ((p.relabeled.obj a).comp _ _ _) ((p.relabeled.obj b).comp _ _ _)
    (scalarCycle p b _ _ n).property.1 v.property.1 _ _).trans ?_
  rw [zero_koszulSign, one_smul]
  rfl

lemma joinCycles_right (c : Cuts l r) (hk : NoIncoming k) (e : i+j = k) (s t u : (P).Label x)
    (m : ScalarIntertwiner ((P).matrixModules a) ((P).tag l s) ((P).tag l t))
    (n : ScalarIntertwiner ((P).matrixModules b) ((P).tag r s) ((P).tag r t))
    (v : HomCycles p a i ((P).tag l t) ((P).tag l u))
    (w : HomCycles p b j ((P).tag r t) ((P).tag r u)) :
    joinCycles p c hk e s u ((cycleBimodule p a i).right m v ⊗ₜ[ℂ] (cycleBimodule p b j).right n
        w) =
      (cycleBimodule p x k).right ((P).tensorScalar c s t (m ⊗ₜ[ℂ] n))
        (joinCycles p c hk e t u (v ⊗ₜ[ℂ] w)) := by
  symm
  refine joinCycles_unique p c hk e _ _ _ ⟨rfl, rfl, ?_⟩
  dsimp only [cycleBimodule, DGCat.on_rfl]
  rw [right_val]
  refine ((p.relabeled.split c).map_comp _ _).trans ?_
  refine (congrArg₂ (fun x y => (((p.relabeled.obj a) ⊗ (p.relabeled.obj b)).comp _ _ _).e x y)
    (split_joinCycles p c hk e t u v w) (split_scalarCycle p c s t m n)).trans ?_
  refine (Tensor.pair_eq ((p.relabeled.obj a).comp _ _ _) ((p.relabeled.obj b).comp _ _ _)
    w.property.1 (scalarCycle p a _ _ m).property.1 _ _).trans ?_
  rw [koszulSign_zero, one_smul]
  rfl

lemma joinCycles_flip (c : Cuts l r) (hk : NoIncoming k) (e : i+j = k) (e' : j+i = k)
    (h : i = 0 ∨ j = 0) (s t : (P).Label x)
    (v : HomCycles p a i ((P).tag l s) ((P).tag l t))
    (w : HomCycles p b j ((P).tag r s) ((P).tag r t)) :
    joinCycles p c hk e s t (v ⊗ₜ[ℂ] w) =
      joinCycles p c.flip hk e' s t (w ⊗ₜ[ℂ] v) := by
  refine joinCycles_unique p c.flip hk e' w v _ ?_
  rw [p.relabeled.flip c]
  exact (mapsTo_joinCycles p c hk e s t v w).comp (MapsTo.braid v.property.1 w.property.1 h)

abbrev joinFirst (c : Cuts l r) (s t : (P).Label x) :=
  joinCycles p c noIncoming_firstDegree (add_zero firstDegree) s t

theorem bijective_joinFirst_coprod (c : Cuts l r) (s t : (P).Label x) :
    Bijective ((joinFirst p c s t).coprod (joinFirst p c.flip s t)) := by
  let T := splitEquiv p noIncoming_firstDegree c s t
  have hb := GradedCycles.firstTensorMap_bijective (p.supported a ((P).tag l s) ((P).tag l t))
    (p.supported b ((P).tag r s) ((P).tag r t))
  have h := T.symm.bijective.comp (hb.comp
    (bijective_id.prodMap (TensorProduct.comm ℂ _ _).bijective))
  have e : ∀ z, joinFirst p c.flip s t z =
      joinCycles p c noIncoming_firstDegree (zero_add firstDegree) s t (TensorProduct.comm ℂ _ _ z) := by
    intro z
    induction z with
    | tmul v w =>
      exact (joinCycles_flip p c noIncoming_firstDegree (zero_add firstDegree)
          (add_zero firstDegree)
        (Or.inl rfl) s t w v).symm
    | add => simp [*]
  convert h using 1
  apply funext
  rintro ⟨v, w⟩
  simp only [LinearMap.coprod_apply, e, comp_apply, GradedCycles.firstTensorMap, Prod.map_apply,
      id_eq, map_add]
  rfl

lemma joinFirst_induction (c : Cuts l r) (s t : (P).Label x)
    (g : HomCycles p x firstDegree s t → Prop)
    (_zero : g 0) (add : ∀ u v, g u → g v → g (u+v))
    (fst : ∀ v m, g (joinFirst p c s t (v ⊗ₜ[ℂ] scalarCycle p b _ _ m)))
    (snd : ∀ v m, g (joinFirst p c.flip s t (v ⊗ₜ[ℂ] scalarCycle p a _ _ m)))
    (z) : g z := by
  obtain ⟨⟨z, w⟩, rfl⟩ := (bijective_joinFirst_coprod p c s t).2 z
  simp only [LinearMap.coprod_apply]
  apply add
  · induction z with
    | add _ _ i j => rw [map_add]; exact add _ _ i j
    | tmul v m =>
      obtain ⟨m, rfl⟩ := (scalarCycle p b _ _).surjective m
      exact fst v m
  · induction w with
    | add _ _ i j => rw [map_add]; exact add _ _ i j
    | tmul v m =>
      obtain ⟨m, rfl⟩ := (scalarCycle p a _ _).surjective m
      exact snd v m

lemma firstCycles_empty (h : IsEmpty (Slot x)) (s t : (P).Label x)
    (v : HomCycles p x firstDegree s t) : v = 0 := by
  let f := DGCat.on (p.relabeled.unit h).hom (a := s) (b := t) rfl rfl
  apply Subtype.ext
  apply (DGCat.chain_iso_bijective f).1
  change RepresentationTheory.Graded.chainMap f v.val = RepresentationTheory.Graded.chainMap f 0
  rw [map_zero]
  exact RepresentationTheory.Graded.scalarDG_vanishes (by decide : firstDegree ≠ 0)
    (f.preservesDegree v.property.1)

end JetRealization.FirstDiagonal

end

end OAI.Geometry.ExoticSphere
