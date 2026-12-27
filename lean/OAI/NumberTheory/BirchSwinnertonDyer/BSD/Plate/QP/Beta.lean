module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import Mathlib.Topology.Homotopy.Contractible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt
import Mathlib.Analysis.Convex.Contractible

/-!
# Shorthand: Betti on a smooth variety
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

open Sing

variable {R S : Type} [CommRing R] [CommRing S]
variable {X Y Z : QP R}

/-- Total Betti cohomology of complex points. -/
abbrev B (X : QP R) (s : R →+* ℂ) (M : Type) [AddCommGroup M] : DG :=
  Betti (X.pt s) M

theorem Hom.cont (f : X ⟶ Y) (s : R →+* ℂ) : Continuous (f.pt s) :=
  (f.pt s).hom.continuous

/-- Pullback on total Betti cohomology. -/
abbrev Hom.B (f : X ⟶ Y) (s : R →+* ℂ) (M : Type) [AddCommGroup M] :
    (Y.B s M).Hom (X.B s M) :=
  bPull (f.cont s) M

section
variable (s : R →+* ℂ) (M : Type) [AddCommGroup M]

theorem Hom.B_id (X : QP R) :
    (𝟙 X : X ⟶ X).B s M = (X.B s M).id := bPull_id _ _

theorem Hom.B_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).B s M = (f.B s M).comp (g.B s M) :=
  bPull_comp (g.cont s) (f.cont s) M

theorem Hom.B_B (f : X ⟶ Y) (g : Y ⟶ Z) (x : Z.B s M) :
    f.B s M (g.B s M x) = (f ≫ g).B s M x := by rw [B_comp]; rfl

theorem Hom.B_linear (f : X ⟶ Y) (A : Type) [CommRing A] [Module A M] :
    (f.B s M).Linear A :=
  bPull_linear _ _ _

theorem Hom.B_leftInverse (f : X ⟶ Y) (g : Y ⟶ X) (e : f ≫ g = 𝟙 X) :
    Function.LeftInverse (f.B s M) (g.B s M) := fun x => by
  rw [B_B, e, B_id]; rfl

theorem Hom.B_bijective (f : X ⟶ Y) [IsIso f] : Function.Bijective (f.B s M) :=
  ⟨((inv f).B_leftInverse s M f (by simp)).injective,
   (f.B_leftInverse s M (inv f) (by simp)).surjective⟩

-- Strict through base change.
theorem B_bc (X : QP R) (a : R →+* S) (t : S →+* ℂ) :
    (X.bc a).B t M = X.B (t.comp a) M := rfl

theorem Hom.B_bc (f : X ⟶ Y) (a : R →+* S) (t : S →+* ℂ) :
    (f.bc a).B t M = f.B (t.comp a) M := rfl

end

/-! ## Affine spaces and homotopy -/

section
open Function
variable (s : R →+* ℂ) (M : Type) [AddCommGroup M]

instance : ContractibleSpace ((ga R).pt s) := by
  change @ContractibleSpace ℂ ((GS.Ga R).pointTopology s)
  rw [GS.Ga.pointTopology_eq]; infer_instance

instance (I : Type) [Finite I] : ContractibleSpace ((affine R I).pt s) :=
  (Sch.AffineSpace.homeo I s).contractibleSpace

theorem B_prodFst (X Y : QP R) [ContractibleSpace (Y.pt s)] :
    Bijective ((prodFst X Y).B s M) := by
  let e : (X.prod Y).pt s ≃ₜ X.pt s × Y.pt s := Sch.prodHomeo _ _ _
  change Bijective (bPull (continuous_fst.comp e.continuous) M)
  rw [bPull_comp continuous_fst e.continuous]
  change Bijective (bPull e.continuous M ∘ bPull continuous_fst M)
  exact Bijective.comp (pull_qi_homeomorph e M) (pull_qi_fst _ _ _)

theorem B_atParam_comp (X : QP R) (t : trivial R ⟶ Y) (x : X.B s M) :
    (X.atParam t).B s M ((prodFst X Y).B s M x) = x :=
  (X.atParam t).B_leftInverse s M _ rfl x

theorem B_atParam (X : QP R) (t : trivial R ⟶ Y) [ContractibleSpace (Y.pt s)] :
    Bijective ((X.atParam t).B s M) := by
  rw [← Bijective.of_comp_iff _ (B_prodFst s M X Y)]
  rw [show _ ∘ _ = id from funext (B_atParam_comp s M X t)]
  exact bijective_id

theorem B_atParam_eq (X : QP R) (t u : trivial R ⟶ Y) [ContractibleSpace (Y.pt s)] :
    (X.atParam t).B s M = (X.atParam u).B s M := by
  ext x
  obtain ⟨y,rfl⟩ := (B_prodFst s M X Y).surjective x
  rw [B_atParam_comp, B_atParam_comp]

theorem B_atZero (X : QP R) : Bijective (X.atZero.B s M) :=
  B_atParam s M _ _

theorem B_atOne (X : QP R) : Bijective (X.atOne.B s M) :=
  B_atParam s M _ _

theorem B_atZero_eq_atOne (X : QP R) : X.atZero.B s M = X.atOne.B s M :=
  B_atParam_eq s M _ _ _

theorem B_cyl (f : X.cyl ⟶ Y) :
    (X.atZero ≫ f).B s M = (X.atOne ≫ f).B s M := by
  rw [Hom.B_comp, Hom.B_comp, B_atZero_eq_atOne]

end

/-! ## Relative cohomology and commuting squares -/

/-- Betti cohomology of a pair. -/
abbrev Hom.relB (j : X ⟶ Y) (s : R →+* ℂ) (M : Type) [AddCommGroup M] : DG :=
  RelBetti (j.cont s) M

variable {U V W : QP R} {i : U ⟶ X} {j : V ⟶ Y} {k : W ⟶ Z}
variable {f : X ⟶ Y} {g : Y ⟶ Z} {u : U ⟶ V} {v : V ⟶ W}

theorem pt_square (w : i ≫ f = u ≫ j) (s : R →+* ℂ) (x : U.pt s) :
    f.pt s (i.pt s x) = j.pt s (u.pt s x) :=
  congrArg (fun h : U ⟶ Y => h.pt s x) w

/-- Pullback on relative cohomology. -/
abbrev relBMap (w : i ≫ f = u ≫ j) (s : R →+* ℂ) (M : Type) [AddCommGroup M] :
    (j.relB s M).Hom (i.relB s M) :=
  bRelPull (i.cont s) (j.cont s) (u.cont s) (f.cont s) (pt_square w s) M

variable (s : R →+* ℂ) (M : Type) [AddCommGroup M]

theorem relBMap_id (i : U ⟶ X) :
    relBMap (show i ≫ 𝟙 X = 𝟙 U ≫ i from by simp) s M = (i.relB s M).id :=
  bRelPull_id ..

theorem relBMap_relBMap (w : i ≫ f = u ≫ j) (w' : j ≫ g = v ≫ k)
    (x : k.relB s M) :
    relBMap w s M (relBMap w' s M x) =
      relBMap (show i ≫ (f ≫ g) = (u ≫ v) ≫ k by
        rw [← Category.assoc, w, Category.assoc, w', Category.assoc]) s M x :=
  bRelPull_bRelPull ..

theorem relBMap_linear (w : i ≫ f = u ≫ j) (A : Type) [CommRing A] [Module A M] :
    (relBMap w s M).Linear A :=
  bRelPull_linear _ _ _ _ _ _ _

-- Strict through base change.
theorem Hom.relB_bc (i : U ⟶ X) (a : R →+* S) (t : S →+* ℂ) :
    (i.bc a).relB t M = i.relB (t.comp a) M := rfl

theorem relBMap_bc (w : i ≫ f = u ≫ j) (a : R →+* S) (t : S →+* ℂ) :
    relBMap (show i.bc a ≫ f.bc a = u.bc a ≫ j.bc a from
      congrArg (fun h : U ⟶ Y => h.bc a) w) t M = relBMap w (t.comp a) M := rfl

/-! Rewriting wrappers. -/

variable {M} {N : Type} [AddCommGroup N] {A : Type} [CommRing A]

theorem relBMap_in (w : i ≫ f = u ≫ j) (x : V.B s M) :
    relBMap w s M (bRelIn (j.cont s) M x) = bRelIn (i.cont s) M (u.B s M x) :=
  bRelPull_bRelIn ..

theorem out_relBMap (w : i ≫ f = u ≫ j) (x : j.relB s M) :
    bRelOut (i.cont s) M (relBMap w s M x) = f.B s M (bRelOut (j.cont s) M x) :=
  bRelOut_bRelPull ..

theorem relBMap_bRelCoeff (w : i ≫ f = u ≫ j) (g : M →+ N) (x : j.relB s M) :
    relBMap w s N (bRelCoeff (j.cont s) g x) =
      bRelCoeff (i.cont s) g (relBMap w s M x) :=
  bRelPull_bRelCoeff ..

theorem relBMap_bRelCup (w : i ≫ f = u ≫ j) (x : j.relB s A) (y : Y.B s A) :
    relBMap w s A (bRelCup (j.cont s) A x y) =
      bRelCup (i.cont s) A (relBMap w s A x) (f.B s A y) :=
  bRelPull_bRelCup ..

variable (f)

theorem Hom.B_bCoeff (g : M →+ N) (x : Y.B s M) :
    f.B s N (bCoeff _ g x) = bCoeff _ g (f.B s M x) :=
  bPull_bCoeff ..

theorem Hom.B_bCup (x y : Y.B s A) :
    f.B s A (bCup _ A x y) = bCup _ A (f.B s A x) (f.B s A y) :=
  bPull_bCup ..

theorem Hom.B_bCnst (m : M) : f.B s M (bCnst _ M m) = bCnst _ M m :=
  bPull_bCnst ..

theorem Hom.B_bOne (A : Type) [CommRing A] : f.B s A (bOne _ A) = bOne _ A :=
  bPull_bOne ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
