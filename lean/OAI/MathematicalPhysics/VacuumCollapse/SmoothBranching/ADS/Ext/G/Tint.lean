module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# G iteration: variations and complexification

A few conventions to refer to complexification of real data,
including tensor-valued data. For instance, `tint2` gives the
complexification of a real bilinear map. It can just as well be
used if the map is bilinear only on admissible data.

`var1`, `var2`, `var3` are directional derivatives in zoom calculus,
complexified in the variations about a real state.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

/-! ## Complexified data -/

/-- Data of shape Z are the "complex" version of data of shape A.
A can be inferred from Z. -/
class Tint (Z : Type) (A : outParam Type) where
  /-- Real part -/
  re : Z → A
  /-- Imaginary part -/
  im : Z → A
  pack : A → A → Z
  re_pack (x y : A) : re (pack x y) = x
  im_pack (x y : A) : im (pack x y) = y
  pack_both (z : Z) : pack (re z) (im z) = z

/-- Hint to allow Z to be inferred from A too. -/
class Hue (A : Type) (Z : outParam Type) : Prop where

instance [Zoom] : Hue K KC :=
  {}

instance : Hue ℝ ℂ :=
  {}

variable {A B Z W : Type}

instance [Hue A Z] [Hue B W] : Hue (A × B) (Z × W) :=
  {}

instance {ι : Type} [Hue A Z] : Hue (ι → A) (ι → Z) :=
  {}

instance {ι κ : Type} [Hue A Z] : Hue (Matrix ι κ A) (Matrix ι κ Z) :=
  {}

namespace Tint

attribute [simp] re_pack im_pack pack_both

instance : Tint ℂ ℝ where
  re := Complex.re
  im := Complex.im
  pack := Complex.mk
  re_pack _ _ := rfl
  im_pack _ _ := rfl
  pack_both _ := rfl

instance [Zoom] : Tint KC K where
  re := KC.re
  im := KC.im
  pack := KC.mk
  re_pack _ _ := by simp
  im_pack _ _ := by simp
  pack_both _ := by simp

instance [Tint Z A] [Tint W B] : Tint (Z × W) (A × B) where
  re z := (re z.1, re z.2)
  im z := (im z.1, im z.2)
  pack a b := (pack a.1 b.1, pack a.2 b.2)
  re_pack _ _ := by simp
  im_pack _ _ := by simp
  pack_both _ := by simp

instance {ι : Type} [Tint Z A] : Tint (ι → Z) (ι → A) where
  re z i := re (z i)
  im z i := im (z i)
  pack a b i := pack (a i) (b i)
  re_pack _ _ := funext fun _ => re_pack ..
  im_pack _ _ := funext fun _ => im_pack ..
  pack_both _ := funext fun _ => pack_both ..

instance {ι κ : Type} [Tint Z A] : Tint (Matrix ι κ Z) (Matrix ι κ A) :=
  inferInstanceAs (Tint (ι → κ → Z) _)

variable [Tint Z A]

theorem ext {z w : Z} (hr : re z = re w) (hi : im z = im w) : z = w :=
  (pack_both z).symm.trans ((congrArg₂ pack hr hi).trans (pack_both w))

/-- Conjugation, leaving slots intact (not Hermitian conjugation on matrices!). -/
def bar [Neg A] (z : Z) : Z :=
  pack (re z) (- im z)

@[simp] theorem re_bar [Neg A] (z : Z) : re (bar z) = re z := re_pack ..
@[simp] theorem im_bar [Neg A] (z : Z) : im (bar z) = - im z := im_pack ..

@[simp] theorem bar_bar [InvolutiveNeg A] (z : Z) : bar (bar z) = z := by
  apply ext <;> simp

/-- Embed real data. -/
def wash [Hue A Z] [Zero A] (a : A) : Z :=
  pack a 0

@[simp] theorem re_wash [Hue A Z] [Zero A] (a : A) : re (wash a) = a := re_pack ..
@[simp] theorem im_wash [Hue A Z] [Zero A] (a : A) : im (wash a) = 0 := im_pack ..

end Tint

open Tint (re im pack)

section

variable [Tint Z A] [Tint W B]

/-- Extend to complex inputs. -/
def tint [Hue A Z] [Hue B W] (f : A → B) (z : Z) : W :=
  pack (f (re z)) (f (im z))

variable [AddCommGroup B]

/-- Extend a bilinear expression to complex inputs. -/
def tint2 [Hue A Z] [Hue B W] (f : A → A → B) (x y : Z) : W :=
  pack (f (re x) (re y) - f (im x) (im y))
       (f (im x) (re y) + f (re x) (im y))

/-- Extend a trilinear expression to complex inputs. -/
def tint3 [Hue A Z] [Hue B W] (f : A → A → A → B) (x y z : Z) : W :=
  pack (f (re x) (re y) (re z) - f (im x) (im y) (re z) -
        f (im x) (re y) (im z) - f (re x) (im y) (im z))
       (f (im x) (re y) (re z) + f (re x) (im y) (re z) +
        f (re x) (re y) (im z) - f (im x) (im y) (im z))

end

/-! ## Variations -/

section

variable [Zoom] [Hue A Z] [Hue B W] [Tint Z A] [Tint W B]
variable [Add A] [SMul K A]
variable [AddCommGroup B] [SMul K B] [Prices B]

/-- First derivative extended to complex directions. -/
def var1 (f : A → B) (x : A) : Z → W :=
  tint (difZ f x)

/-- Second derivative extended to complex directions. -/
def var2 (f : A → B) (x : A) : Z → Z → W :=
  tint2 fun v w => difZ (fun y => difZ f y w) x v

/-- Third derivative extended to complex directions. -/
def var3 (f : A → B) (x : A) : Z → Z → Z → W :=
  tint3 fun u v w => difZ (fun y => difZ (fun z => difZ f z w) y v) x u

end

namespace Tint

/-! ## Additive rules -/

class Plus (Z A : Type) [Tint Z A] [Add Z] [Add A] : Prop where
  re_add (z w : Z) : re (z + w) = re z + re w
  im_add (z w : Z) : im (z + w) = im z + im w

export Plus (re_add im_add)

instance : Plus ℂ ℝ := ⟨Complex.add_re, Complex.add_im⟩

instance [Zoom] : Plus KC K := ⟨KC.add_re, KC.add_im⟩

section
variable [Tint Z A] [Add Z] [Add A] [Plus Z A]

instance [Tint W B] [Add W] [Add B] [Plus W B] : Plus (Z × W) (A × B) where
  re_add _ _ := Prod.ext (re_add ..) (re_add ..)
  im_add _ _ := Prod.ext (im_add ..) (im_add ..)

instance {ι : Type} : Plus (ι → Z) (ι → A) where
  re_add _ _ := funext fun _ => re_add ..
  im_add _ _ := funext fun _ => im_add ..

instance {ι κ : Type} : Plus (Matrix ι κ Z) (Matrix ι κ A) :=
  inferInstanceAs (Plus (ι → κ → Z) (ι → κ → A))

end

section
variable [Tint Z A] [AddCommGroup Z] [AddCommGroup A] [Plus Z A]

def reAdd : Z →+ A := AddMonoidHom.mk' re re_add
def imAdd : Z →+ A := AddMonoidHom.mk' im im_add

attribute [simp] re_add im_add

@[simp] theorem re_zero : re (0 : Z) = 0 := (reAdd (Z:=Z)).map_zero
@[simp] theorem im_zero : im (0 : Z) = 0 := (imAdd (Z:=Z)).map_zero

@[simp] theorem re_neg (z : Z) : re (-z) = -re z := (reAdd (Z:=Z)).map_neg z
@[simp] theorem im_neg (z : Z) : im (-z) = -im z := (imAdd (Z:=Z)).map_neg z

@[simp] theorem re_sub (z w : Z) : re (z-w) = re z - re w := (reAdd (Z:=Z)).map_sub z w
@[simp] theorem im_sub (z w : Z) : im (z-w) = im z - im w := (imAdd (Z:=Z)).map_sub z w

end

/-! ## Linear rules -/

class Via (F Z A : Type) [Tint Z A] [SMul F Z] [SMul F A] : Prop where
  re_smul (t : F) (z : Z) : re (t • z) = t • re z
  im_smul (t : F) (z : Z) : im (t • z) = t • im z

export Via (re_smul im_smul)

instance : Via ℝ ℂ ℝ where
  re_smul _ _ := Complex.smul_re ..
  im_smul _ _ := Complex.smul_im ..

instance [Zoom] : Via K KC K where
  re_smul _ _ := KC.smul_re ..
  im_smul _ _ := KC.smul_im ..

section
variable {F : Type} [Tint Z A] [SMul F Z] [SMul F A] [Via F Z A]

instance [Tint W B] [SMul F W] [SMul F B] [Via F W B] :
    Via F (Z × W) (A × B) where
  re_smul _ _ := Prod.ext (re_smul ..) (re_smul ..)
  im_smul _ _ := Prod.ext (im_smul ..) (im_smul ..)

instance {ι : Type} : Via F (ι → Z) (ι → A) where
  re_smul _ _ := funext fun _ => re_smul ..
  im_smul _ _ := funext fun _ => im_smul ..

instance {ι κ : Type} : Via F (Matrix ι κ Z) (Matrix ι κ A) :=
  inferInstanceAs (Via F (ι → κ → Z) (ι → κ → A))

end

def axes (F Z : Type) [Field F] [AddCommGroup Z] [AddCommGroup A]
    [Module F Z] [Module F A] [Tint Z A] [Plus Z A] [Via F Z A] :
    Z ≃ₗ[F] A × A where
  toFun z := (re z, im z)
  invFun p := pack p.1 p.2
  left_inv := pack_both
  right_inv _ := Prod.ext (re_pack ..) (im_pack ..)
  map_add' _ _ := Prod.ext (re_add ..) (im_add ..)
  map_smul' _ _ := Prod.ext (re_smul ..) (im_smul ..)

variable [Zoom]

class Turns (Z A : Type) [Tint Z A] [SMul KC Z] [AddCommGroup A] [SMul K A] : Prop where
  re_cmul (t : KC) (z : Z) : re (t • z) = t.re • re z - t.im • im z
  im_cmul (t : KC) (z : Z) : im (t • z) = t.re • im z + t.im • re z

export Turns (re_cmul im_cmul)

instance : Turns KC K where
  re_cmul _ _ := KC.mul_re ..
  im_cmul _ _ := KC.mul_im ..

section
variable [Tint Z A] [AddCommGroup A] [SMul KC Z] [SMul K A] [Turns Z A]

instance [Tint W B] [AddCommGroup B] [SMul KC W] [SMul K B] [Turns W B] :
    Turns (Z × W) (A × B) where
  re_cmul _ _ := Prod.ext (re_cmul ..) (re_cmul ..)
  im_cmul _ _ := Prod.ext (im_cmul ..) (im_cmul ..)

instance {ι : Type} : Turns (ι → Z) (ι → A) where
  re_cmul _ _ := funext fun _ => re_cmul ..
  im_cmul _ _ := funext fun _ => im_cmul ..

instance {ι κ : Type} : Turns (Matrix ι κ Z) (Matrix ι κ A) :=
  inferInstanceAs (Turns (ι → κ → Z) (ι → κ → A))

end

/-! ## Price rules -/

class Priced (Z A : Type) [Tint Z A] [Prices Z] [Prices A] : Prop where
  price_iff {p : ℝ} {z : Z} : Price p z ↔ Price p (re z) ∧ Price p (im z)

export Priced (price_iff)

instance : Priced KC K := ⟨price_kc_iff⟩

variable [Tint Z A] [Prices Z] [Prices A] [Priced Z A]

instance [Tint W B] [Prices W] [Prices B] [Priced W B] :
    Priced (Z × W) (A × B) where
  price_iff := (and_congr price_iff price_iff).trans and_and_and_comm

instance {ι : Type} : Priced (ι → Z) (ι → A) where
  price_iff := (forall_congr' fun _ => price_iff).trans forall_and

instance {ι κ : Type} : Priced (Matrix ι κ Z) (Matrix ι κ A) :=
  inferInstanceAs (Priced (ι → κ → Z) (ι → κ → A))

end Tint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
