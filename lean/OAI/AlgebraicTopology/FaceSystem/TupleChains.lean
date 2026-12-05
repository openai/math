module

public import OAI.AlgebraicTopology.FaceSystem.Complex

namespace OAI

@[expose] public section

/-!
# chains of formal tuples and cones

Slot 0 again allowed for augmentation. Carry along into the singular chain complex
by an affine map once specified.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.FaceSystem
open LinearMap Function AugmentedComplex
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} {n : ℕ}
variable {W : Type*} [AddCommGroup W] [Module k W]
def deleteCoord {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → X) := x ∘ i.succAbove
@[implicit_reducible] def Tuple (X : Type v) : FaceSystem where
  C n := Fin n → X
  face := deleteCoord
  face_comm i j x := funext fun t => congrArg x (Fin.succAbove_succAbove_succAbove_predAbove i j t)
namespace Tuple
abbrev complex (k : Type u) [CommRing k] (X : Type v) := (Tuple X).chain k
abbrev generator (x : Fin n → X) : (complex k X).M n := basisVector x
abbrev linearExtend (f : (Fin n → X) → W) : (complex k X).M n →ₗ[k] W := FaceSystem.linearExtension f
@[simp] lemma linearExtend_apply (f : (Fin n → X) → W) (x) : linearExtend (k := k) f (generator x) = (f x : W) := free_on (A := Tuple X) (k := k) f x
lemma boundary_basis (x : Fin (n+1) → X) : (complex k X).d (generator x) =∑ i : Fin (n+1),
    (-1 : k)^(i : ℕ) • generator (deleteCoord i x) := d_basis _
lemma ext_tupleMap {f g : (complex k X).M n →ₗ[k] W}
    (h : ∀ x : Fin n→ X, f (generator x)=g (generator x)) : f=g := ext_chainMap h

def push (f : X → Y) : (complex k X).Hom (complex k Y) := FaceSystem.map (f := fun _ a => f ∘ a) (fun _ _ _ => rfl)
@[simp] lemma push_axis (f : X → Y) (a : Fin n → X) : (push (k := k) f).f (generator a) = generator (f ∘ a) :=
    linearExtend_apply _ _
lemma push_comp (f : X → Y) (g : Y → Z) (x : (complex k X).M n) : (push g).f ((push f).f x) =
    (push (g ∘ f)).f x := by
  refine DFunLike.congr_fun (show (push g).f (n:=n) ∘ₗ (push (k:=k) f).f=(push (g ∘ f)).f from ?_) x
  apply ext_tupleMap; intro a; simp only [LinearMap.comp_apply, push_axis]; rfl
lemma push_id : push (k := k) (_root_.id (α := X)) = Hom.id _ := by
  apply Hom.ext; intro n; apply LinearMap.congr_fun (ext_tupleMap ?_); intro x; rw [push_axis]; rfl

def cone (p : X) : (complex k X).M n →ₗ[k] (complex k X).M (n+1) :=
    linearExtend (fun a => generator (Fin.cons p a))
lemma cone_on (p : X) (a : Fin n → X) : cone p (generator a) =
    (generator (Fin.cons p a) : (complex k X).M _) := linearExtend_apply _ _

lemma off_zero (a : Fin n → X) (p) : deleteCoord 0 (Fin.cons p a) = a := by ext; simp [deleteCoord]
lemma off_succ (i : Fin (n+1)) (a : Fin (n+1) → X) (p) : deleteCoord i.succ
    (Fin.cons p a) = Fin.cons p (deleteCoord i a) := by
  funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [deleteCoord]

lemma boundary_cone_zero (p : X) (x : (complex k X).M 0) : (complex k X).d (cone p x) = x := by
 refine DFunLike.congr_fun (show (complex k X).d ∘ₗ cone p = .id (M := (complex k X).M 0) from ?_) x
 apply ext_tupleMap; intro a; change (complex k X).d (cone p (generator a)) = _; rw [cone_on, boundary_basis]; simp [off_zero]
lemma boundary_cone_succ (p : X) (x : (complex k X).M (n+1)) : (complex k X).d
    (cone p x) = x-cone p ((complex k X).d x) := by
 refine DFunLike.congr_fun (show (complex k X).d ∘ₗ cone p = LinearMap.id (M := (complex k X).M (n+1)) - (cone p) ∘ₗ (complex k X).d from ?_) x
 apply ext_tupleMap; intro a; change (complex k X).d (cone p (generator a)) = generator a-cone p ((complex k X).d (generator a)); rw [cone_on, boundary_basis, Fin.sum_univ_succ, boundary_basis, map_sum]; simp_rw [off_succ, map_smul, cone_on]
 simp [off_zero, pow_succ, sub_eq_add_neg]
lemma boundary_cone_cycle (p : X) {x : (complex k X).M n} (hx : (complex k X).Cycle x) :
    (complex k X).d (cone p x) = x := by
  cases n with
  | zero => exact boundary_cone_zero ..
  | succ n => rw [boundary_cone_succ, (Cycle.iff_d_eq_zero _).mp hx, map_zero, sub_zero]
lemma push_cons (f : X → Y) (x : Fin n → X) (p) : f ∘ Fin.cons p x = Fin.cons (f p) (f ∘ x) := by
  funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
lemma push_cone (f : X → Y) (p : X) (x : (complex k X).M n) : (push f).f (cone p x) = cone (f p)
    ((push f).f x) := by
  refine DFunLike.congr_fun (show (push f).f ∘ₗ cone p=cone (k:=k) (f p) (n:=n) ∘ₗ (push f).f from ?_) x
  apply ext_tupleMap; intro a; simp [cone_on, push_cons]
end Tuple
end AlgebraicTopology.FaceSystem

end

end

end OAI
