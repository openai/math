module

public import OAI.NumberTheory.Langlands.RefineryCentered
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Centered external references
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)

def CRef := {x : M.Ref s // x.Centered}

namespace CRef

open Langlands

instance : MetricSpace (M.CRef s) := inferInstanceAs (MetricSpace (Subtype _))
instance : Zero (M.CRef s) := ⟨⟨0,Ref.centered_zero⟩⟩
instance : CompleteSpace (M.CRef s) := Ref.isClosed_centered.isComplete.completeSpace_coe
instance : CAT0 (M.CRef s) := Ref.geoConvex_centered.cat

variable {M s}

def ref (x : M.CRef s) : M.Ref s := x.1

theorem centered (x : M.CRef s) : x.ref.Centered := x.2

@[ext] theorem ext {x y : M.CRef s} (h : x.ref = y.ref) : x = y :=
  Subtype.ext h

@[simp] theorem ref_zero : (0 : M.CRef s).ref = 0 := rfl

theorem isometry_ref : Isometry (ref : M.CRef s → _) :=
  Isometry.of_dist_eq fun _ _ => rfl

@[simp] theorem ref_interp (x y : M.CRef s) (t) :
    (interp x y t).ref = interp x.ref y.ref t :=
  isometry_ref.interp ..

variable [s.Good]

instance : SMul Sym (M.CRef s) where
  smul g x := ⟨_,x.centered.smul g⟩

instance : MulAction Sym (M.CRef s) where
  one_smul x := ext (one_smul Sym x.ref)
  mul_smul g h x := ext (mul_smul g h x.ref)

def tensor (x y : M.CRef s) : M.CRef s :=
  ⟨_,x.centered.tensor y.centered⟩

@[simp] theorem ref_smul (g : Sym) (x : M.CRef s) :
    (g • x).ref = g • x.ref := rfl

@[simp] theorem ref_tensor (x y : M.CRef s) :
    (x.tensor y).ref = x.ref.tensor y.ref := rfl

@[simp] theorem smul_zero (g : Sym) : g • (0 : M.CRef s) = 0 :=
  ext (Ref.smul_zero g)

theorem isometry_smul (g : Sym) : Isometry (fun x : M.CRef s => g • x) :=
  Isometry.of_dist_eq fun x y =>
    ((Ref.similarity_smul g).isometry rfl).dist_eq x.ref y.ref

@[simp] theorem supports_ref {z} {x : M.CRef s} :
    Supports z x.ref ↔ Supports z x :=
  ⟨fun h g hg => ext (h g hg), fun h g hg => congrArg ref (h g hg)⟩

theorem supported (x : M.CRef s) : Supported x := by
  obtain ⟨_,l,h⟩ := x.ref.supported
  exact ⟨_,l,supports_ref.mp h⟩

theorem apart_ref {x y : M.CRef s} (d : Apart x y) : Apart x.ref y.ref := by
  obtain ⟨_,_,a,b,p,q,h⟩ := d
  exact ⟨_,_,a,b,supports_ref.mpr p,supports_ref.mpr q,h⟩

theorem smul_tensor (g : Sym) (x y : M.CRef s) :
    g • (x.tensor y) = (g • x).tensor (g • y) :=
  ext (Ref.smul_tensor ..)

theorem supports_tensor {z} {x y : M.CRef s} (hx : Supports z x) (hy : Supports z y) :
    Supports z (x.tensor y) :=
  fun g hg => by rw [smul_tensor,hx g hg,hy g hg]

@[simp] theorem tensor_zero (x : M.CRef s) : x.tensor 0 = x :=
  ext (x.ref.tensor_zero)

theorem tensor_comm (x y : M.CRef s) : x.tensor y = y.tensor x :=
  ext (Ref.tensor_comm ..)

theorem tensor_assoc {x y z : M.CRef s}
    (d : Apart x y) (e : Apart x z) (f : Apart y z) :
    (x.tensor y).tensor z = x.tensor (y.tensor z) :=
  ext (Ref.tensor_assoc (apart_ref d) (apart_ref e) (apart_ref f))

theorem dist_tensor_sq {x x' y y' : M.CRef s} (d : Apart (x,x') (y,y')) :
    dist (x.tensor y) (x'.tensor y') ^ 2 = dist x x'^2 + dist y y'^2 := by
  have h : Apart (x.ref,x'.ref) (y.ref,y'.ref) := by
    exact (d.map (fun p => (p.1.ref,p.2.ref)) (fun _ => rfl)).symm.map
      (fun p => (p.1.ref,p.2.ref)) (fun _ => rfl) |>.symm
  exact Ref.centered_dist_tensor_sq x.centered x'.centered h

end CRef

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
