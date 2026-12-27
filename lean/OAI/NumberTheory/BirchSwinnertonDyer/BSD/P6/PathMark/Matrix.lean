module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Family
public import Mathlib.CategoryTheory.SingleObj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Good

/-! # Matrices on trivial vector bundles

Over a smooth affine over ℚ, morphisms between trivial bundles are
matrices. In particular the automorphisms of the free bundle are
given by the general linear group over the ring. Includes the
standard bundle as a representation of that group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory AlgebraicGeometry
open scoped Matrix
namespace BSD.P6.PathMark

variable {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

namespace VB
namespace Aff

private abbrev c : (QP.spec a ha).space.AffChart where
  S := R
  a := a
  pt := specId a
  openImmersion := by
    change IsOpenImmersion ((spec a).probe (specId a))
    infer_instance

private lemma mem (x : (QP.spec a ha).space.All) : x ∈ (c a ha).region :=
  (c a ha).contains_map_pt x.pt.val x.pt.prop

private lemma val_eq (x : (QP.spec a ha).space.All) (r : R) :
    (c a ha).value r x = x.pt.val r :=
  ((c a ha).value_eq (mem _ _ x) r).trans
    (DFunLike.congr_fun ((c a ha).lift_map_pt x.pt.val x.pt.prop) _)

lemma algAt (x : (QP.spec a ha).space.All) (r : R) :
    AlgAt (fun y : (QP.spec a ha).space.All => y.pt.val r) x :=
  ((c a ha).algAt (mem _ _ x) r).congr (.of_forall (fun y => (val_eq _ _ y r).symm))

lemma ext {p q : R} (h : ∀ x : (QP.spec a ha).space.All, x.pt.val p = x.pt.val q) :
    p = q := by
  let : GoodBase ℚ := .of_field (algebraMap ℚ ℂ)
  exact (c a ha).eq_of_value (a := p) (b := q) (fun x _ => by rw [val_eq,val_eq]; exact h x)

lemma realizer (f : (QP.spec a ha).space.All → ℂ) (h : ∀ x, AlgAt f x) :
    ∃ r : R, ∀ x, x.pt.val r = f x := by
  let : GoodBase ℚ := .of_field (algebraMap ℚ ℂ)
  obtain ⟨r,hr⟩ := (c a ha).exists_value f (fun x _ => h x)
  exact ⟨r,fun x => ((hr (mem _ _ x)).trans (val_eq ..)).symm⟩

def sec (v : I → R) : (VB.free (QP.spec a ha) I).Sect :=
  VB.sectionOf (fun x i => x.pt.val (v i)) (fun x i => algAt _ _ x (v i))

lemma value_sec (v : I → R) (x) :
    (sec a ha v).value x = ((fun i => x.pt.val (v i)) : I → ℂ) :=
  VB.value_sectionOf ..

lemma sec_bijective : Function.Bijective (sec (I := I) a ha) := by
  constructor
  · intro v w e
    funext i
    apply ext a ha
    intro x
    exact congrFun (show (fun i => x.pt.val (v i)) = fun i => x.pt.val (w i) from by
      rw [← value_sec, ← value_sec, e]) i
  · intro s
    choose v h using fun i =>
      realizer a ha (fun x => s.value x i) (fun x => s.valid_value x i)
    exact ⟨v,VB.sect_ext (fun x => by rw [value_sec]; exact funext fun i => h i x)⟩

end Aff

open Aff

/-- A rectangular matrix, acting on column vectors. -/
def matrix (M : Matrix I J R) : free (QP.spec a ha) J ⟶ free (QP.spec a ha) I :=
  write (fun j => sec a ha (fun i => M i j))

lemma matrix_bijective : Function.Bijective (matrix (I := I) (J := J) a ha) := by
  constructor
  · intro M N e
    ext i j
    have k := congrArg (gen _ j ≫ ·) e
    change _ ≫ write _ = _ ≫ write _ at k
    rw [gen_write, gen_write] at k
    exact congrFun ((sec_bijective _ _).injective k) i
  · intro f
    choose v hv using fun j => (sec_bijective _ _).surjective (gen _ j ≫ f)
    refine ⟨Matrix.of (fun i j => v j i), gen_ext (fun j => ?_)⟩
    rw [matrix,gen_write]; exact hv j

lemma matrix_atPt (M : Matrix I J R) (x) (v : J → ℂ) :
    (matrix a ha M).atPt x v = (M.map x.pt.val) *ᵥ v := by
  rw [matrix,write_atPt]
  simp_rw [value_sec]
  change (∑ j, v j • (fun i => _)) = _
  funext i
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

lemma matrix_map {S : Type} [CommRing S] (b : ℚ →+* S) (hb : b.Smooth)
    (f : R →+* S) (M : Matrix I J R) (w : f.comp a = b) :
    matrix b hb (M.map f) =
    (matrix a ha M).pull (X := QP.spec a ha) (Y := QP.spec b hb) ⟨specMap f w⟩ := by
  refine hom_ext (fun x v => ?_)
  rw [matrix_atPt]
  let u : QP.spec b hb ⟶ QP.spec a ha := ⟨specMap f w⟩
  exact (matrix_atPt a ha M (u.hom.allApp x) v).symm

lemma matrix_mul (M : Matrix I J R) (N : Matrix J K R) :
    matrix a ha (M * N) = matrix a ha N ≫ matrix a ha M :=
  hom_ext fun x v => by
    rw [comp_atPt,LinearMap.comp_apply,matrix_atPt,matrix_atPt,matrix_atPt,
      Matrix.mulVec_mulVec,Matrix.map_mul]

variable (I)

def matrixEnd : Matrix I I R ≃* End (free (QP.spec a ha) I) where
  __ := Equiv.ofBijective _ (matrix_bijective a ha)
  map_mul' := matrix_mul a ha

variable [DecidableEq I]

lemma matrix_one : matrix a ha (1 : Matrix I I R) = 𝟙 _ :=
  map_one (matrixEnd a ha I)

/-- Automorphisms of the trivial bundle are the general linear group. -/
def matrixAut : (Matrix I I R)ˣ ≃* Aut (free (QP.spec a ha) I) :=
  (Units.mapEquiv (matrixEnd a ha I)).trans (Aut.unitsEndEquivAut _)

lemma matrixAut_hom (g : (Matrix I I R)ˣ) :
    (matrixAut a ha I g).hom = matrix a ha g.val :=
  rfl

end VB

namespace VRep

variable (n : ℕ)

@[instance_reducible]
def matrixF : SingleObj ((Matrix (Fin n) (Fin n) R)ˣ) ⥤ VB (QP.spec a ha) where
  obj _ := VB.free (QP.spec a ha) (Fin n)
  map g := (VB.matrixAut a ha (Fin n) g).hom
  map_id _ := VB.matrix_one ..
  map_comp _ _ := VB.matrix_mul ..

/-- The standard representation of the general linear group. -/
@[instance_reducible]
def matrix : VRep ((Functor.const (SingleObj ((Matrix (Fin n) (Fin n) R)ˣ))).obj (QP.spec a ha)) :=
  system (matrixF a ha n) fun _ => by infer_instance

lemma matrix_arrow {i j : SingleObj ((Matrix (Fin n) (Fin n) R)ˣ)}
    (g : i ⟶ j) :
    (matrix a ha n).arrow g = VB.matrix a ha (Units.val g) :=
  arrow_system ..

lemma matrix_rank : (matrix a ha n).Rank n :=
  fun _ x => (VB.rank_free x).trans (Nat.card_fin n)

end VRep
end BSD.P6.PathMark

end OAI.NumberTheory.BirchSwinnertonDyer
