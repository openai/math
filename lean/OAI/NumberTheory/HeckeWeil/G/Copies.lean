module
public import OAI.NumberTheory.HeckeWeil.G.Web
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Pi

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR

/-- Copy slots for equal-width blocks. -/
structure Slots where
  idx : Type
  [fin : Fintype idx]
  [ne : Nonempty idx]

attribute [instance] Slots.fin Slots.ne
instance : CoeSort Slots Type := ⟨Slots.idx⟩

namespace Slots

abbrev of (I : Type) [Fintype I] [Nonempty I] : Slots := ⟨I⟩
abbrev prod (I J : Slots) := of (I × J)
abbrev two := of Bool

/-- General linear action on copy coordinates. -/
abbrev GLQ (I : Slots) := (I → ℚ) ≃ₗ[ℚ] (I → ℚ)

def boolShear : two.GLQ where
  toFun x
    | false => x false
    | true => x false + x true
  invFun x
    | false => x false
    | true => x true - x false
  left_inv x := by funext b; cases b <;> simp
  right_inv x := by funext b; cases b <;> simp
  map_add' x y := by funext b; cases b <;> simp; ring
  map_smul' c x := by funext b; cases b <;> simp [mul_add]

end Slots

/-- Availability of copy coordinates, as registers in their own right. -/
class Copies (F : Frame) where
  copy : Slots → F
  write (I : Slots) (ω : F.Ω) : I ≃ F.L (copy I) ω

  perm (I J : Slots) (e : I ≃ J) : copy I ⟶ᵍ copy J
  eval_perm (I J : Slots) (e : I ≃ J) (ω i) :
    F.eval (perm I J e) ω (write I ω i) = write J ω (e i)

  fuse (I J : Slots) : copy I ▣ copy J ⟶ᵍ copy (I.prod J)
  eval_fuse (I J : Slots) (ω i j) :
    F.eval (fuse I J) ω (F.pack (write I ω i, write J ω j)) =
      write (I.prod J) ω (i, j)

  ctrl (I : Slots) {A B : F} (g : I → (A ⟶ᵍ B)) :
    copy I ▣ A ⟶ᵍ copy I ▣ B
  eval_ctrl (I : Slots) {A B : F} (g : I → (A ⟶ᵍ B)) (ω i a) :
    F.eval (ctrl I g) ω (F.pack (write I ω i, a)) =
      F.pack (write I ω i, F.eval (g i) ω a)

namespace Frame
export OAI.NumberTheory.HeckeWeil.G.Copies (copy write perm fuse ctrl eval_perm eval_fuse eval_ctrl)
end Frame

attribute [simp] Copies.eval_perm Copies.eval_fuse Copies.eval_ctrl

variable {F : Frame} [Copies F]

/-- Single-coordinate block entry (classical equality on slots). -/
def Slots.only (I : Slots) {X : Sort*} (i : I) (x u : X) : I → X := by
  classical
  exact fun j => if j = i then x else u

/-- A column supported at a single slot. -/
def Slots.Single (I : Slots) (g : I.GLQ) (i j : I) : Prop :=
  ∃ c : ℚ, g (I.only i 1 0) = I.only j c 0

class BlockData (W : Web F) where
  stack (I : Slots) {A : F} : (I → W A) → W (F.copy I ▣ A)
  mix (I : Slots) {A : F} : I.GLQ → W (F.copy I ▣ A) → W (F.copy I ▣ A)

export BlockData (stack mix)

section
variable {W : Web F} [BlockData W] {A : F}

abbrev pairStack (x y : W A) : W (F.copy Slots.two ▣ A) :=
  stack .two fun | false => x | true => y

scoped infixr:72 " ⊕ᵍ " => pairStack

abbrev shear (x y : W A) : W (F.copy Slots.two ▣ A) :=
  mix .two Slots.boolShear (x ⊕ᵍ y)
end

/-- Array operations on equal blocks. -/
class Blocks (W : Web F) [Lat W] extends BlockData W where
  stack_inf (I : Slots) {A : F} (x y : I → W A) :
    stack I (fun i => x i ⊓ y i) = stack I x ⊓ stack I y
  stack_sup (I : Slots) {A : F} (x y : I → W A) :
    stack I (fun i => x i ⊔ y i) = stack I x ⊔ stack I y
  stack_shift (I : Slots) {A : F} (x : I → W A) (s : ℝ) :
    stack I (fun i => shift (x i) s) = shift (stack I x) s
  dist_stack (I : Slots) {A : F} (x y : I → W A) :
    dist (stack I x) (stack I y) ^ 2 = (∑ i, dist (x i) (y i) ^ 2) / Fintype.card I
  stack_const (I : Slots) {A : F} (x : W A) :
    stack I (fun _ => x) = 0 ⊗ᵍ x
  stack_ten (I : Slots) {A B : F} (x : I → W A) (y : W B) :
    F.assoc _ _ _ ▷ᵍ (stack I x ⊗ᵍ y) = stack I (fun i => x i ⊗ᵍ y)
  ctrl_stack (I : Slots) {A B : F} (g : I → (A ⟶ᵍ B)) (x : I → W A) :
    F.ctrl I g ▷ᵍ stack I x = stack I (fun i => g i ▷ᵍ x i)
  perm_stack (I J : Slots) {A : F} (e : I ≃ J) (x : I → W A) :
    (F.perm I J e ⊠ᵍ F.id A) ▷ᵍ stack I x = stack J (fun j => x (e.symm j))
  fuse_stack (I J : Slots) {A : F} (x : I → J → W A) :
    ((F.assoc _ _ _)⁻¹ᵍ ≫ᵍ F.fuse I J ⊠ᵍ F.id A) ▷ᵍ stack I (fun i => stack J (x i)) =
      stack (I.prod J) (fun ij => x ij.1 ij.2)

  mix_id (I : Slots) {A : F} (x : W (F.copy I ▣ A)) :
    mix I (.refl ..) x = x
  mix_trans (I : Slots) {A : F} (g h : I.GLQ) (x : W (F.copy I ▣ A)) :
    mix I (g.trans h) x = mix I h (mix I g x)
  mix_inf (I : Slots) {A : F} (g : I.GLQ) (x y : W (F.copy I ▣ A)) :
    mix I g (x ⊓ y) = mix I g x ⊓ mix I g y
  mix_shift (I : Slots) {A : F} (g : I.GLQ) (x : W (F.copy I ▣ A)) (s : ℝ) :
    mix I g (shift x s) = shift (mix I g x) s
  dist_mix (I : Slots) {A : F} (g : I.GLQ) (x y : W (F.copy I ▣ A)) :
    dist (mix I g x) (mix I g y) = dist x y
  mix_act (I : Slots) {A B : F} (g : I.GLQ) (e : A ⟶ᵍ B) (x : W (F.copy I ▣ A)) :
    mix I g ((F.id _ ⊠ᵍ e) ▷ᵍ x) = (F.id _ ⊠ᵍ e) ▷ᵍ mix I g x
  mix_ten (I : Slots) {A B : F} (g : I.GLQ) (x : W (F.copy I ▣ A)) (y : W B) :
    mix I g (F.assoc _ _ _ ▷ᵍ (x ⊗ᵍ y)) =
      F.assoc _ _ _ ▷ᵍ (mix I g x ⊗ᵍ y)
  mix_const (I : Slots) {A : F} (g : I.GLQ) (x : W A) :
    mix I g (stack I (fun _ => x)) = stack I (fun _ => x)
  mix_only (I : Slots) {A : F} (g : I.GLQ) (i j : I) (hg : I.Single g i j)
      (x u : W A) (h : u ≤ x) :
    mix I g (stack I (I.only i x u)) = stack I (I.only j x u)

  shear_elim {A : F} (x y u v : W A) (h₁ : u ≤ x) (h₂ : u ≤ y)
      (h₃ : x ≤ v) (h₄ : y ≤ v) :
    shear x y ⊓ (v ⊕ᵍ u) = ((x ⊓ y) ⊕ᵍ u) ∧
    shear x y ⊔ (v ⊕ᵍ u) = (v ⊕ᵍ (x ⊔ y))

end OAI.NumberTheory.HeckeWeil.G
