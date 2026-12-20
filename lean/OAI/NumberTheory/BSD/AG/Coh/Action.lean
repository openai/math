module
public import OAI.NumberTheory.BSD.AG.Coh.VB
import OAI.NumberTheory.BSD.AG.Coh.Compare
import OAI.NumberTheory.BSD.AG.Coh.Cech

/-!
# Linear families of bundle morphisms

An A-module parametrizes bundle maps over a fixed morphism of spaces.
These induce tensor product maps on cohomology. If the parametrizing
module is flat, then we can glue bijectivity in a range of degrees
using Mayer–Vietoris.

This will be used for Künneth, with the module of sections of a bundle
on another space.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB

open TensorProduct Function

variable {X Y : Space} {A : Type} [CommRing A] [Over A X] [Over A Y]
  {E E' : VB X} {F F' : VB Y} {f : AG.Hom Y X}
  {D : Type*} [AddCommGroup D] [Module A D]

variable (A D) in
structure Action (f : AG.Hom Y X) (E : VB X) (F : VB Y) where
  over : f.IsOver A
  map : D →ₗ[A] (E.pull f ⟶ᵥ F)

namespace Action

variable (a : Action A D f E F) (a' : Action A D f E' F')

def restrict (U : Open X) :
    Action A D (f.restrict U) (E.pull U.incl) (F.pull (f.pre U).incl) where
  over := by
    apply AG.Hom.IsOver.of_comp (f := U.incl) (fun _ ↦ rfl)
    exact (a.over.comp (g := (f.pre U).incl) (fun _ ↦ rfl) :)
  map := {
    toFun := fun d ↦ (a.map d).pull (f.pre U).incl
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by
      intro b d
      rw [map_smul]
      exact (Hom.smul_pull b (a.map d) (g := (f.pre U).incl) (fun _ ↦ rfl) :)
  }

@[implicit_reducible]
def H (n : ℕ) : D ⊗[A] E.H n →ₗ[A] F.H n :=
  TensorProduct.lift {
    toFun := fun d ↦ ((Hom.HbaseLinear A _ _ n) (a.map d)).comp (E.HpullOver a.over n)
    map_add' := by intros; rw [map_add, map_add, LinearMap.add_comp]
    map_smul' := by intros; rw [map_smul, map_smul]; rfl
  }

theorem H_tmul (n : ℕ) (d : D) (x : E.H n) :
    a.H n (d ⊗ₜ[A] x) = (a.map d).H n (E.Hpull f n x) :=
  by rw [H, TensorProduct.lift.tmul]; rfl

@[implicit_reducible]
def Γ : D ⊗[A] E.Γ →ₗ[A] F.Γ :=
  (F.Hzero.restrictScalars A).toLinearMap ∘ₗ a.H 0 ∘ₗ
    (TensorProduct.congr (.refl A D) (E.Hzero.symm.restrictScalars A)).toLinearMap

theorem Γ_tmul (d : D) (s : E.Γ) :
    a.Γ (d ⊗ₜ[A] s) = (a.map d).Γ (E.Γpull f s) := by
  simp [Γ, H_tmul, Hom.Hzero_H, Hzero_Hpull]

theorem bijective_Γ_iff : Bijective a.Γ ↔ Bijective (a.H 0) := by
  rw [Γ, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (F.Hzero.bijective.of_comp_iff' _).trans
    ((TensorProduct.congr (.refl A D) (E.Hzero.symm.restrictScalars A)).bijective.of_comp_iff _)

theorem natural (n : ℕ) (g : E ⟶ᵥ E') (h : F ⟶ᵥ F')
    (c : ∀ d, h.comp (a.map d) = (a'.map d).comp (g.pull f))
    (x : D ⊗[A] E.H n) :
    a'.H n ((g.Hbase A n).lTensor D x) = h.H n (a.H n x) := by
  induction x with
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | tmul _ _ =>
    rw [LinearMap.lTensor_tmul, H_tmul, H_tmul, Hom.Hbase_apply, Hom.Hpull_H,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply (h.H n), ← Hom.comp_H, ← Hom.comp_H, c]

private def sh (d : D) : Sh.Map f E.sh F.sh :=
  (a.map d).sh.comp (E.shPull f)

private theorem tmul (n : ℕ) (d : D) (x : E.H n) :
    (a.H n).toAddMonoidHom (d ⊗ₜ[A] x) = (a.sh d).H n x :=
  (a.H_tmul n d x).trans (Sh.Map.comp_H (a.map d).sh (E.shPull f) x).symm

private theorem post (d : D) {Z : Space} (g : AG.Hom Z Y) (x : E.sh.Raw) :
    (F.shPull g).act ((a.sh d).act x) =
      ((a.map d).pull g).sh.act ((E.shPull (f.comp g)).act x) := by
  rw [sh, Sh.Map.comp_act, ← Sh.Map.comp_act (F.shPull g), shPull_natural, shPull_comp]
  rfl

private theorem sq (U : Open X) (d : D) :
    Sh.Square (E.shPull U.incl) (a.sh d) ((a.restrict U).sh d)
      (F.shPull (f.pre U).incl) where
  base := rfl
  comm x := by
    rw [post, sh, Sh.Map.comp_act, ← Sh.Map.comp_act _ (E.shPull U.incl), ← shPull_comp]
    rfl

private theorem pre {Z : Space} (G : VB Z) (g : AG.Hom X Z)
    (m : (G.pull g).pull f ⟶ᵥ F) (x : G.sh.Raw) :
    (m.sh.comp ((G.pull g).shPull f)).act ((G.shPull g).act x) =
      m.sh.act ((G.shPull (g.comp f)).act x) := by
  rw [shPull_comp]
  rfl

private theorem sq' {U V : Open X} (h : U ≤ V) (d : D) :
    Sh.Square ((E.pull V.incl).shPull (Open.map h)) ((a.restrict V).sh d)
      ((a.restrict U).sh d)
      ((F.pull (f.pre V).incl).shPull
        (Open.map (show f.pre U ≤ f.pre V from fun _ he ↦ h he))) where
  base := rfl
  comm x := by
    have e := pre (f := f.restrict U) (E.pull V.incl) (Open.map h)
      ((a.restrict U).map d) x
    exact e.trans ((a.restrict V).post d (Open.map
      (show f.pre U ≤ f.pre V from fun _ he ↦ h he)) x).symm

def Good (m : ℕ) : Prop :=
  ∀ n ≤ m, Bijective (a.H n)

/-- Bijectivity through degree m glues along open covers. -/
theorem glue [Module.Flat A D] {U V : Open X} (cov : ∀ x, x ∈ U ∨ x ∈ V) (m : ℕ)
    (hu : (a.restrict U).Good m) (hv : (a.restrict V).Good m)
    (hi : (a.restrict (U ⊓ V)).Good m) : a.Good m :=
  have cov' : ∀ y, y ∈ f.pre U ∨ y ∈ f.pre V := fun y ↦ cov (f.point y)
  ((E.mv cov).bijective_tensor_le (R := A) (F.mv (U := f.pre U) (V := f.pre V) cov')
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    a.sh (a.restrict U).sh (a.restrict V).sh (a.restrict (U ⊓ V)).sh
    (fun n ↦ (a.H n).toAddMonoidHom)
    (fun n ↦ ((a.restrict U).H n).toAddMonoidHom)
    (fun n ↦ ((a.restrict V).H n).toAddMonoidHom)
    (fun n ↦ ((a.restrict (U ⊓ V)).H n).toAddMonoidHom)
    (a.sq U) (a.sq V)
    (a.sq' (inf_le_left (a := U) (b := V))) (a.sq' (inf_le_right (a := U) (b := V)))
    a.tmul (a.restrict U).tmul (a.restrict V).tmul (a.restrict (U ⊓ V)).tmul
    m hu hv hi :)

end Action
end OAI.NumberTheory.BSD.AG.VB
