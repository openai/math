module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sheaf
public import Mathlib.CategoryTheory.Preadditive.Basic

/-! # Preadditive structure on `RAb` -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Probe

variable {P : Probe.{u}} {U V : P.C}

namespace PreAb.Hom

variable {X Y : P.PreAb}

/-- Pointwise operations. -/
instance : AddCommGroup (Hom X Y) :=
  letI : Zero (Hom X Y) := ⟨⟨fun _ => 0, by intros; simp, by intros; simp⟩⟩
  letI : Add (Hom X Y) := ⟨fun f g => ⟨fun x => f x + g x, by intros; simp,
    by intros; simp; exact add_add_add_comm ..⟩⟩
  letI : Neg (Hom X Y) := ⟨fun f => ⟨fun x => -f x, by intros; simp,
    by intros; simp [add_comm]⟩⟩
  letI : Sub (Hom X Y) := ⟨fun f g => ⟨fun x => f x - g x, by intros; simp,
    by intros; simp; exact add_sub_add_comm ..⟩⟩
  letI : SMul ℕ (Hom X Y) := ⟨fun n f => ⟨fun x => n • f x, by intros; simp,
    by intros; simp [smul_add]⟩⟩
  letI : SMul ℤ (Hom X Y) := ⟨fun n f => ⟨fun x => n • f x, by intros; simp,
    by intros; simp [smul_add]⟩⟩
  Function.Injective.addCommGroup (fun f => @f.app)
    (fun _ _ h => ext _ _ <| fun x => congrFun (congrFun h _) x)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem zero_apply (x : X U) : (0 : Hom X Y) x = 0 := rfl
@[simp] theorem add_apply (f g : Hom X Y) (x : X U) : (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply (f : Hom X Y) (x : X U) : (-f) x = -f x := rfl
@[simp] theorem sub_apply (f g : Hom X Y) (x : X U) : (f - g) x = f x - g x := rfl
@[simp] theorem nsmul_apply (n : ℕ) (f : Hom X Y) (x : X U) : (n • f) x = n • f x := rfl
@[simp] theorem zsmul_apply (n : ℤ) (f : Hom X Y) (x : X U) : (n • f) x = n • f x := rfl

end PreAb.Hom

namespace RAb

instance : Preadditive P.RAb where
  homGroup X Y := inferInstanceAs (AddCommGroup (PreAb.Hom X.toPreAb Y.toPreAb))
  add_comp _ _ _ _ _ h := hom_ext _ _ fun _ => h.app_add _ _
  comp_add _ _ _ _ _ _ := rfl

variable {X Y : P.RAb}

@[simp] theorem zero_apply (x : X U) : (0 : X ⟶ Y) x = 0 := rfl
@[simp] theorem add_apply (f g : X ⟶ Y) (x : X U) : (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply (f : X ⟶ Y) (x : X U) : (-f) x = -f x := rfl
@[simp] theorem sub_apply (f g : X ⟶ Y) (x : X U) : (f - g) x = f x - g x := rfl
@[simp] theorem nsmul_apply (n : ℕ) (f : X ⟶ Y) (x : X U) : (n • f) x = n • f x := rfl
@[simp] theorem zsmul_apply (n : ℤ) (f : X ⟶ Y) (x : X U) : (n • f) x = n • f x := rfl

def evalHom (Y : P.RAb) (x : X U) : (X ⟶ Y) →+ Y U where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (x : X U) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (evalHom Y x) _ _

@[simp] theorem apply_sum {ι : Type*} (f : X ⟶ Y) (s : Finset ι) (x : ι → X U) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) :=
  map_sum (f.appAdd U) _ _

theorem congr_apply {f g : X ⟶ Y} (h : f = g) (x : X U) : f x = g x := h ▸ rfl

end RAb

@[simp] theorem PreAb.res_sum (X : P.PreAb) {ι : Type*}
    (f : V ⟶ U) (s : Finset ι) (x : ι → X U) :
    X.res f (∑ i ∈ s, x i) = ∑ i ∈ s, X.res f (x i) :=
  map_sum (X.resAdd f) _ _
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
