import OAI.CategoryTheory.BigradedDG.BarMappingCone

/-!
Tensor products of bigraded categories use the Koszul sign when two middle factors are exchanged.
Graded retractions record decompositions of the identity after passage to cohomology.
-/

/-! ## Removing positive widths (strict dg model) -/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

namespace Semicategory
variable {D : Semicategory}

def Detected (u : D.Units) {ι : Type} (f : ι → D.Obj) (x : D.Obj) :=
  ∀ M : RightModule D, M.Unital u → (∀ i, (M.C (f i)).cx.Acyclic) → (M.C x).cx.Acyclic

def Generates (u : D.Units) {ι : Type} (f : ι → D.Obj) := ∀ x, Detected u f x

end Semicategory

open Semicategory

namespace Width
universe u

variable (D : Semicategory)

structure Grid where
  Lab : Type
  Slot : Type
  finiteSlots : Fintype Slot
  ob : Lab → D.Obj
  count : Lab → Slot → ℕ

attribute [instance] Grid.finiteSlots

end Width

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG.TensorCategory

noncomputable section
open Function Set OAI.Algebra.BigradedComplex BigradedDG

structure UnitalCategory where
 category : Semicategory
 units : category.Units

namespace UnitalCategory

abbrev Obj (C : UnitalCategory) := C.category.Obj

abbrev restrict (C : UnitalCategory) {ι : Type} (f : ι → C.Obj) : UnitalCategory :=
  ⟨C.category.sub f, C.units.sub f⟩

end UnitalCategory

section
variable {A B C D E F : Cochain}
local infixr:80 " ⇟ " => tensor

def assocInv (A B C : Cochain) : Hom (A ⇟ (B ⇟ C)) ((A ⇟ B) ⇟ C) :=
 Tensor.lift (Pairing.compose (product A B) (product (A ⇟ B) C))

theorem assocInv_tmul (x y z) : assocInv A B C ((product _ _).e x ((product B C).e y z)) =
 (product (A ⇟ B) C).e ((product A B).e x y) z := by unfold assocInv; rw [Tensor.lift_prod, Pairing.compose_prod]

private def assocBilinear (A B C : Cochain) :
 (A ⇟ B)→ₗ[ℂ] C→ₗ[ℂ] A ⇟ B ⇟ C := Tensor.linear (show A→ₗ[ℂ] B→ₗ[ℂ] C→ₗ[ℂ] A ⇟ B ⇟ C from
   ((LinearMap.llcomp ℂ C (B ⇟ C) (A ⇟ B ⇟ C)).comp (product _ _).e).flip.comp (product B C).e |>.flip)

private theorem assocBilinear_tmul (x y z) : assocBilinear A B C ((product A B).e x y) z =
 (product A (B ⇟ C)).e x ((product B C).e y z) := rfl

def assocHom (A B C : Cochain) : Hom ((A ⇟ B) ⇟ C) (A ⇟ B ⇟ C) :=
 Tensor.lift {
  e := assocBilinear A B C
  deg i j x y h u := by
    refine Tensor.on_degree _ _ (fun t => assocBilinear _ _ _ t y ∈ (tensor _ _).G _) ?_ ?_ ?_ h
    · simp
    · intro m n g x hx t ht; rw [assocBilinear_tmul, g, add_assoc]
      exact (product _ _).deg hx ((product _ _).deg ht u)
    intro a b h k; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h k
  diff i x h y := by
    apply Pairing.diff_grade_of_deriv (assocBilinear A B C) ?_ _ h _; intro x y
    induction x using Tensor.induction with
    | _zero=> simp
    | _add=> simp only [map_add, LinearMap.add_apply, *]; abel
    | _prod=> rw [assocBilinear_tmul,Pairing.deriv,Pairing.deriv,(product A B).deriv,Pairing.parity_e,map_add (assocBilinear A B C),LinearMap.add_apply,
                 assocBilinear_tmul, assocBilinear_tmul, assocBilinear_tmul, map_add]; abel }

theorem assocHom_tmul (x y z) : assocHom A B C ((product _ _).e ((product A B).e x y) z) =
 (product _ _).e x ((product B C).e y z) := assocBilinear_tmul ..

private def shuffle (A B C D : Cochain) : Hom ((A ⇟ B) ⇟ (C ⇟ D)) ((A ⇟ C) ⇟ (B ⇟ D)) :=
 (assocInv A C (B ⇟ D)).comp <| (Tensor.map A.id <| (assocHom C B D).comp <|
     (Tensor.map (Tensor.lift (product C B).braided) D.id).comp (assocInv B C D)).comp (assocHom A B (C ⇟ D))

private theorem shuffle_tmul {a b c d i j} (h : b ∈ B.G i) (t : c ∈ C.G j) :
 shuffle A B C D ((product _ _).e ((product _ _).e a b) ((product _ _).e c d)) =
 koszulSign i j • (product _ _).e ((product _ _).e a c) ((product _ _).e b d) := by
  rw [shuffle, CochainMap.comp_apply, CochainMap.comp_apply, assocHom_tmul, Tensor.map_prod,
      CochainMap.comp_apply, CochainMap.comp_apply,
    assocInv_tmul, Tensor.map_prod, Tensor.lift_prod, Pairing.braided_apply _ t h, koszulSign_comm j i, map_smul, LinearMap.smul_apply,
    CochainMap.map_smul, assocHom_tmul, map_smul, CochainMap.map_smul, assocInv_tmul]; rfl

def tensorPair (p : Pairing A B E) (q : Pairing C D F) : Pairing (A ⇟ C) (B ⇟ D) (E ⇟ F) :=
 (product (A ⇟ C) (B ⇟ D)).post ((Tensor.map (Tensor.lift p) (Tensor.lift q)).comp
     (shuffle A C B D))

theorem tensorPair_tmul (p : Pairing A B E) (q : Pairing C D F) {b c i j} (a d) (h : b ∈ B.G i)
    (t : c ∈ C.G j) :
 (tensorPair p q).e ((product _ _).e a c) ((product _ _).e b d) = koszulSign j i • (product _ _).e
   (p.e a b) (q.e c d) := by
 rw [tensorPair, Pairing.e_post, CochainMap.comp_apply, shuffle_tmul t h, CochainMap.map_smul, Tensor.map_prod]; rfl

theorem tensor_induction (A B : Cochain) (p : tensor A B→ Prop) (z : p 0)
    (t : ∀ i j x, x ∈ A.G i → ∀ y, y ∈ B.G j → p ((product A B).e x y))
    (a : ∀ x y, p x → p y → p (x+y)) (x : tensor A B) : p x := by
 induction x using (A ⇟ B).cx.toGrading.induction with
 | H i x h=> exact Tensor.on_degree A B p z (fun r s _ => t r s) a h
 | A=> exact a _ _ (by assumption) (by assumption)

def tensorCategory (A B : UnitalCategory) : Semicategory where
 Obj := A.Obj × B.Obj
 homComplex x y := tensor (A.category.homComplex x.1 y.1) (B.category.homComplex x.2 y.2)
 comp x y z := tensorPair (A.category.comp x.1 y.1 z.1) (B.category.comp x.2 y.2 z.2)
 assoc' := @fun a b c d z y x => by
   induction x using tensor_induction with
   | z=>simp
   | a=>simp [*]
   | t p q x hx x' hx'=>
    induction y using tensor_induction with
    | z=>simp
    | a=>simp [*]
    | t i j y hy y' hy'=>
     induction z using tensor_induction with
     | z=>simp
     | a =>simp [*]
     | t r s z hz z' hz'=>
       rw [tensorPair_tmul _ _ _ _ hx hy', tensorPair_tmul _ _ _ _ hy hz', map_smul,
           map_smul (tensorPair _ _).e,
         LinearMap.smul_apply, tensorPair_tmul _ _ _ _ ((A.category.comp a.1 b.1 c.1).deg hy hx) hz',
         tensorPair_tmul _ _ _ _ hx ((B.category.comp b.2 c.2 d.2).deg hz' hy'), A.category.assoc', B.category.assoc',
         smul_smul, smul_smul, koszulSign_add, add_koszulSign]; ring_nf

@[simp] theorem cross_zero_left (i : Degree) : koszulSign 0 i = 1 := by simp [koszulSign]

@[simp] theorem cross_zero_right (i : Degree) : koszulSign i 0 = 1 := by simp [koszulSign]

def tensorUnits (A B : UnitalCategory) : (tensorCategory A B).Units where
 u x := (product _ _).e (A.units.u x.1) (B.units.u x.2)
 deg i := zero_add (0 : Degree) ▸ (product _ _).deg (A.units.deg i.1) (B.units.deg i.2)
 d i := (product _ _).deriv_closed (A.units.d i.1) (B.units.d i.2)
 after a b := fun y => by
   change (tensorPair _ _).e _ y = y
   induction y using tensor_induction (A.category.homComplex a.1 b.1) (B.category.homComplex a.2 b.2) with
   | z=>simp
   | t i j y h z v=> rw [tensorPair_tmul _ _ _ _ h (B.units.deg b.2),A.units.after,B.units.after,cross_zero_left,one_smul]
   | a=>simp [*]
 before a b := fun y => by
   change (tensorPair _ _).e y _ = y
   induction y using tensor_induction (A.category.homComplex a.1 b.1) (B.category.homComplex a.2 b.2) with
   | z=>simp
   | t i j y h z v=> rw [tensorPair_tmul _ _ _ _ (A.units.deg _) v,A.units.before,B.units.before,cross_zero_right,one_smul]
   | a=>simp [*]

end

attribute [local implicit_reducible] Semicategory.op
@[implicit_reducible]
def UnitalCategory.opposite (G : UnitalCategory) : UnitalCategory := ⟨G.category.op, {
 u := G.units.u
 deg := G.units.deg
 d := G.units.d
 after a b := fun y => by
   induction y using (G.category.homComplex b a).cx.toGrading.induction with
   | A=> simp [*]
   | H i x hx=> change (G.category.comp _ _ _).braided.e _ x = _; rw [Pairing.braided_apply _ hx (G.units.deg b),cross_zero_right,G.units.before,one_smul]
 before a b := fun y => by
   induction y using (G.category.homComplex b a).cx.toGrading.induction with
   | A=> simp [*]
   | H i x hx=> change (G.category.comp _ _ _).braided.e x _ = _; rw [Pairing.braided_apply _ (G.units.deg a) hx,cross_zero_left,G.units.after,one_smul] }⟩

structure CategoryOn (A : Type) where
 homComplex : A→ A→Cochain
 comp : ∀ a b c, Pairing (homComplex b c) (homComplex a b) (homComplex a c)
 assoc : ∀ a b c d x y z, (comp a c d).e z ((comp a b c).e y x) = (comp a b d).e ((comp b c d).e z y) x
 unit : (show Semicategory from ⟨A, homComplex, comp, @fun a b c d z y x => assoc a b c d x y z⟩).Units

namespace CategoryOn
variable {A : Type}

abbrev toCategory (t : CategoryOn A) : UnitalCategory := ⟨_, t.unit⟩

abbrev fromCategory (G : UnitalCategory) (x : A → G.Obj) : CategoryOn A where
 homComplex := (G.restrict x).category.homComplex
 comp := (G.restrict x).category.comp
 assoc _ _ _ _ a b c := (G.restrict x).category.assoc' c b a
 unit := (G.restrict x).units

end CategoryOn

abbrev UnitalCategory.tensor (A B : UnitalCategory) : UnitalCategory :=
  ⟨tensorCategory A B, tensorUnits A B⟩

variable {n : ℕ} (G : Fin (n+1) → UnitalCategory)

abbrev Objects := ∀ i, (G i).Obj

end

end OAI.CategoryTheory.BigradedDG.TensorCategory

/-! Use the actual signed tensor models and total cohomology (all homogeneous pieces included). -/

namespace OAI.CategoryTheory.BigradedDG.TensorCategory

open Function Set OAI.Algebra.BigradedComplex BigradedDG

noncomputable section

-- Independent of units on modules.
structure CentralClass (G : UnitalCategory) (p : Degree) where
 component : ∀ a : G.Obj, (G.category.homComplex a a).coh
 homogeneous a : component a ∈ (G.category.homComplex a a).coh.G p
 naturality a b (x : (G.category.homComplex a b).coh) :
   (G.category.comp a b b).H.e (component b) x = (G.category.comp a a b).H.e x (component a)

variable {A : UnitalCategory}

def idClass (i : A.Obj) := (A.category.homComplex i i).cl (A.units.u i) (A.units.d i)

end

end OAI.CategoryTheory.BigradedDG.TensorCategory

/-!
## A coordinate-free way of handing off the *geometric* decompositions

Actual homogeneous arrows, actual factorization of identities.
-/

namespace OAI.CategoryTheory.BigradedDG.GradedRetract

noncomputable section
open Function Set OAI.Algebra.BigradedComplex BigradedDG TensorCategory

variable (D : UnitalCategory)

abbrev Hom (a b : D.Obj) := (D.category.homComplex a b).coh.V

abbrev compose {a b c : D.Obj} :
    GradedRetract.Hom D b c →ₗ[ℂ] GradedRetract.Hom D a b →ₗ[ℂ] GradedRetract.Hom D a c :=
  (D.category.comp a b c).H.e
local infixr:71 " ** " => compose D

structure Retraction (x : D.Obj) where
 Index : Type
 [finite : Fintype Index]
 obj : Index → D.Obj
 shift : Index → Degree
 totalDegree_zero j : totalDegree (shift j) = 0
 sectionMap (j : Index) : (D.category.homComplex x (obj j)).coh.V
 projection (j : Index) : (D.category.homComplex (obj j) x).coh.V
 sectionMap_mem j : sectionMap j ∈ (D.category.homComplex x (obj j)).coh.G (shift j)
 projection_mem j : projection j ∈ (D.category.homComplex (obj j) x).coh.G (- shift j)
 sum_eq_id : ∑ j, (D.category.comp x (obj j) x).H.e (projection j) (sectionMap j) = idClass (A := D) x
attribute [instance] Retraction.finite

section
variable {D} {x y : D.Obj} {s t : D.Obj→ Prop}

def GeneratedBy (D : UnitalCategory) (x : D.Obj) (P : D.Obj → Prop) : Prop :=
 ∃ b : Retraction D x, ∀ j, P (b.obj j)

end

structure CohomologyFunctor (B : UnitalCategory) where
 obj : D.Obj → B.Obj
 map (a b : D.Obj) : BigradedDG.Hom (D.category.homComplex a b).coh (B.category.homComplex (obj a) (obj b)).coh
 map_id a : map a a (idClass a) = idClass (obj a)
 map_comp (a b c) (g f) : map a c (g ** f) = compose B (map b c g) (map a b f)

variable {D}

structure GradedEquiv (X Y : Cochain) where
 linearEquiv : X ≃ₗ[ℂ] Y
 mem_iff i x : x ∈ X.G i ↔ linearEquiv x ∈ Y.G i

/-- Mate transport. -/
structure GradedHomAdjunction (f g : CohomologyFunctor D D) where
 homEquiv (x y : D.Obj) : GradedEquiv (D.category.homComplex (f.obj x) y).coh (D.category.homComplex x (g.obj y)).coh

end

end OAI.CategoryTheory.BigradedDG.GradedRetract

/-! ## Object change from the adjunction comparisons -/

namespace OAI.CategoryTheory.BigradedDG.GradedRetract

open Function Set OAI.Algebra.BigradedComplex BigradedDG TensorCategory

noncomputable section

variable {A B : UnitalCategory} {x y z : A.Obj} {p q : Degree}

structure ShiftedIso (A : UnitalCategory) (x y : A.Obj) (p : Degree) where
 hom : GradedRetract.Hom A x y
 inv : GradedRetract.Hom A y x
 hom_mem : hom ∈ (A.category.homComplex x y).coh.G p
 inv_mem : inv ∈ (A.category.homComplex y x).coh.G (-p)
 inv_comp_hom : compose A inv hom = idClass x
 hom_comp_inv : compose A hom inv = idClass y

end

end OAI.CategoryTheory.BigradedDG.GradedRetract

namespace OAI.CategoryTheory.BigradedDG.TensorCategory

noncomputable section
open Function Set OAI.Algebra.BigradedComplex BigradedDG

variable {A B : UnitalCategory}

-- Rules for one coordinate at a time.
structure DGFunctor (A B : UnitalCategory) where
 obj : A.Obj → B.Obj
 map : ∀ i j, Hom (A.category.homComplex i j) (B.category.homComplex (obj i) (obj j))
 map_comp i j k x y : map i k ((A.category.comp i j k).e x y) = (B.category.comp _ _ _).e (map j k x) (map i j y)
 map_id i : map i i (A.units.u i) = B.units.u (obj i)

end

end OAI.CategoryTheory.BigradedDG.TensorCategory

/-! ## Adjoint-side testing -/

namespace OAI.CategoryTheory.BigradedDG.TensorCategory

noncomputable section
open Function Set OAI.Algebra.BigradedComplex BigradedDG

open GradedRetract

variable {A B : UnitalCategory} {ι : Type}

variable (f : ι → A.Obj) (x : A.Obj)

attribute [local implicit_reducible] Semicategory.op

namespace DGFunctor

def cohomologyFunctor (a : DGFunctor A B) : CohomologyFunctor A B where
 obj := a.obj
 map i j := mapH (a.map i j)
 map_id i := (B.category.homComplex (a.obj i) _).cl_congr (a.map_id i)
 map_comp i j k g f := by
   obtain ⟨g, _, rfl⟩ := (A.category.homComplex j k).surj g; obtain ⟨f, _, rfl⟩ := (A.category.homComplex i j).surj f
   exact (B.category.homComplex _ _).cl_congr (a.map_comp i j k g f)

end DGFunctor

end

end OAI.CategoryTheory.BigradedDG.TensorCategory

namespace OAI.CategoryTheory.BigradedDG.TensorCategory

noncomputable section
open Function Set OAI.Algebra.BigradedComplex BigradedDG

variable {I : Type}
namespace CategoryOn

abbrev pointwiseTensor (A B : CategoryOn I) : CategoryOn I :=
  fromCategory (A.toCategory.tensor B.toCategory) (fun x => (x, x))

end CategoryOn

end

end OAI.CategoryTheory.BigradedDG.TensorCategory

namespace OAI.CategoryTheory.BigradedDG.TensorCategory

open Function Set OAI.Algebra.BigradedComplex BigradedDG

universe u
variable {I : Type u}

inductive TensorTree (I : Type u) : Type u
 | leaf (i : I)
 | join (v w : TensorTree I)

namespace TensorTree
local infixr:80 " ⋈ " => join
def indices : TensorTree I→List I
 | leaf i => [i]
 | join a b=> a.indices ++ b.indices

def ofFin : {n : ℕ} → (Fin (n+1) → TensorTree I) → TensorTree I
 | 0,A => A 0
 | n+1,A => join (A 0) (ofFin (n:=n) (fun i=> A i.succ))

def map {B : Type*} (f : I→B) : TensorTree I → TensorTree B
 | .leaf a=> leaf (f a)
 | .join a b=> join (map f a) (map f b)

inductive Permutation : TensorTree I → TensorTree I → Type u
 | refl (t) : Permutation t t
 | swap (c d) : Permutation (c ⋈ d) (d ⋈ c)
 | assoc (c d e) : Permutation (c ⋈ d ⋈ e) ((c ⋈ d) ⋈ e)
 | join {a b c d} : Permutation a b → Permutation c d → Permutation (a ⋈ c) (b ⋈ d)
 | trans {a b c} : Permutation a b → Permutation b c → Permutation a c
 | symm {a b} : Permutation a b → Permutation b a

variable {J : Type} (f : I → CategoryOn J)

noncomputable def tensorIndex : TensorTree I → CategoryOn J
 | .leaf i=> f i
 | .join a b=> (tensorIndex a).pointwiseTensor (tensorIndex b)

end TensorTree

end OAI.CategoryTheory.BigradedDG.TensorCategory

/-! For both the match and the seam graph. Uses pre-chosen layouts for leg assembly to avoid
imposing on different preparations that the orders commute without proved comparisons. -/

namespace OAI.CategoryTheory.BigradedDG.TensorCategory

noncomputable section
open Function Set OAI.Algebra.BigradedComplex BigradedDG

variable {I : Type}

structure UnitalLeftModule (A : UnitalCategory) where
 leftModule : LeftModule A.category
 unital : leftModule.Unital A.units

end

end OAI.CategoryTheory.BigradedDG.TensorCategory

/-! ## Graph Hom takes a diagonal coend, orientations both -/

namespace OAI.CategoryTheory.BigradedDG.TensorCategory

open Function Set OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

attribute [local implicit_reducible] Semicategory.op tensorCategory
variable (A : UnitalCategory)

abbrev envelopingCategory (A : UnitalCategory) := A.opposite.tensor A

end

end OAI.CategoryTheory.BigradedDG.TensorCategory
