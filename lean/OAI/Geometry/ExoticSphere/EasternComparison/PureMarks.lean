import OAI.CategoryTheory.BigradedDG.Morita.KernelRefinement
import OAI.CategoryTheory.DG.MarkedBimodule.Basic

/-!
A pure marking corresponds to a degree-zero cohomology class. Pairing markings gives composition of
pointed kernel classes.
-/

/-! Degree-zero plain marks. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

/-- A degree-zero mark. -/
structure PureMark (V : Cochain) where
  val : GrassmannH V
  pure : IsPure 0 val

namespace PureMark

variable {U V W : Cochain}

lemma ext {x y : PureMark U} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

def scalarComponent (x : PureMark U) := Grassmann.coeff ∅ x.val

lemma plain_scalarComponent (x : PureMark U) :
    GrassmannH.pure x.scalarComponent = x.val := x.pure.rest

lemma gr (x : PureMark U) : Morita.Homogeneous 0 x.scalarComponent := x.pure.1

lemma scalarComponent_inj : Function.Injective (scalarComponent (U := U)) :=
  fun x y h => ext (by rw [← x.plain_scalarComponent, ← y.plain_scalarComponent, h])

def ofClass {x : Morita.Cohomology U} (h : Morita.Homogeneous 0 x) : PureMark U :=
  ⟨GrassmannH.pure x, pure_spec h⟩

lemma ofClass_scalarComponent {x : Morita.Cohomology U} (h : Morita.Homogeneous 0 x) :
    (ofClass h).scalarComponent = x :=
  coeff_pure_zero h

def map (g : Morita.CohomologyMap U V) (x : PureMark U) : PureMark V :=
  ⟨GrassmannH.map g x.val, x.pure.map g⟩

lemma eq_scalarComponent (g : Morita.CohomologyMap U V) (x : PureMark U) (y : PureMark V) :
    GrassmannH.map g x.val = y.val ↔ g x.scalarComponent = y.scalarComponent :=
  ⟨fun h => congrArg scalarComponent (ext (x := PureMark.map g x) (y := y) h),
   fun h => congrArg val (scalarComponent_inj (a₁ := PureMark.map g x) (a₂ := y) h)⟩

lemma map_bij (g : Morita.CohomologyMap U V) (h : Function.Bijective g) :
    Function.Bijective (PureMark.map g) := by
  constructor
  · exact fun _ _ e => scalarComponent_inj (h.1 (congrArg scalarComponent e))
  · intro y
    exact ⟨PureMark.map (g.inv h) y, scalarComponent_inj (g.apply_inv h _)⟩

def shift {n : ℤ} (g : ShiftedHomologyMap U V n) (e : n = 0) (x : PureMark U) : PureMark V :=
  ⟨g.grassmann x.val, by subst n; rw [← ShiftedHomologyMap.grassmann_toHMap]; exact x.pure.map _⟩

lemma shift_bij {n} (g : ShiftedHomologyMap U V n) (e : n = 0) (h : Function.Bijective g) :
    Function.Bijective (PureMark.shift g e) := by
  subst n
  rw [show PureMark.shift g rfl = PureMark.map g.toHMap from
    funext fun _ => ext (g.grassmann_toHMap _).symm]
  exact PureMark.map_bij _ h

def pair (p : Pairing U V W) (x : PureMark U) (y : PureMark V) : PureMark W :=
  ⟨post p x.val y.val, (zero_add (0 : Degree)) ▸ x.pure.post y.pure p⟩

lemma pair_scalarComponent (p : Pairing U V W) (x : PureMark U) (y : PureMark V) :
    (PureMark.pair p x y).scalarComponent = p.H.e x.scalarComponent y.scalarComponent :=
  congrArg scalarComponent (ext (x := PureMark.pair p x y) (y := PureMark.map
        (Morita.CohomologyMap.atLeft p x.gr) y)
    (by
      change post p x.val y.val = GrassmannH.map _ _
      rw [← x.plain_scalarComponent, post_pure_left p x.gr]
    ))

end PureMark

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable {i : I} {j : J} {k : K} {P Q : Morita.Bimodule A B}

/-- A marked representative. -/
def kernelClass (P : Morita.Bimodule A B) (x : PureMark (P.c i j)) :
    KernelClass (atObject A i) (atObject B j) :=
  (Morita.PointedBimodule.mk P x.scalarComponent x.gr).kernelClass

lemma kernelClass_plain (P : Morita.Bimodule A B) (x : PureMark (P.c i j)) {z : P.cohomology i j}
    (g : Morita.Homogeneous 0 z) (h : x.scalarComponent = z) :
    kernelClass P x = (Morita.PointedBimodule.mk P z g).kernelClass := by subst z; rfl

lemma kernelClass_halo (P : Morita.Bimodule A B) {z : P.cohomology i j}
    (g : Morita.Homogeneous 0 z) :
    kernelClass P (PureMark.ofClass g) = (Morita.PointedBimodule.mk P z g).kernelClass :=
  kernelClass_plain _ _ _ (PureMark.ofClass_scalarComponent g)

lemma kernelClass_join (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C)
    (x : PureMark (P.c i j)) (y : PureMark (Q.c j k)) :
    kernelClass (P ⊚ Q) (PureMark.pair (Morita.Bimodule.insertPair ..) x y)
      = kernelClass P x ≫ᶜ kernelClass Q y :=
  (kernelClass_plain _ _ (x.gr.barPairing_zero y.gr)
    (PureMark.pair_scalarComponent (Morita.Bimodule.insertPair ..) x y)).trans
    (KernelClass.comp_mk x.gr y.gr)

variable {x : PureMark (P.c i j)} {y : PureMark (Q.c i j)}

lemma kernelClass_le (f : DerivedHom P Q) (hf : DerivedHom.mapGrassmannH f x.val = y.val) :
    kernelClass P x ≪ᶜ kernelClass Q y :=
  KernelClass.refines_of_DerivedHom_raw x.gr y.gr f.zigzag
    ((f.zigzag_h _).trans ((PureMark.eq_scalarComponent _ x y).1 hf))

lemma kernelClass_eq (f : DerivedHom P Q) [IsIso f] (hf : DerivedHom.mapGrassmannH f x.val =
      y.val) :
    kernelClass P x = kernelClass Q y :=
  KernelClass.eq_of_DerivedHom_raw x.gr y.gr f.zigzag
    (fun _ _ => by rw [funext (DerivedHom.zigzag_h f)]; exact DerivedHom.fiberH_bijective ..)
    ((f.zigzag_h _).trans ((PureMark.eq_scalarComponent _ x y).1 hf))

lemma kernelClass_le_iff :
    kernelClass P x ≪ᶜ kernelClass Q y ↔
    ∃ f : DerivedHom P Q, DerivedHom.mapGrassmannH f x.val = y.val := by
  constructor
  · intro h
    obtain ⟨g⟩ := KernelClass.refines_iff.mp h
    exact ⟨g.map.derivedHom, (PureMark.eq_scalarComponent _ x y).2
      ((Morita.Zigzag.derivedHom_cohomology ..).trans g.map_point)⟩
  · rintro ⟨f, h⟩
    exact kernelClass_le f h

lemma kernelClass_eq_iff :
    kernelClass P x = kernelClass Q y ↔
    ∃ f : DerivedHom P Q, IsIso f ∧ DerivedHom.mapGrassmannH f x.val = y.val := by
  constructor
  · intro h
    obtain ⟨g⟩ := KernelClass.eq_iff.mp h
    exact ⟨g.map.derivedHom, inferInstance, (PureMark.eq_scalarComponent _ x y).2
      ((Morita.Zigzag.derivedHom_cohomology ..).trans g.map_point)⟩
  · rintro ⟨f, i, h⟩
    exact kernelClass_eq f h

end EasternComparison

end

end OAI.Geometry.ExoticSphere
