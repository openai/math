module
public import OAI.NumberTheory.BSD.Cat.SMC.Probe

/-!
# Biadditive structure for SMCs and additive probes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat.SMC
open Obj

class Preadd (C : SMC) [C.Tensor] where
  [group (X Y : C.Obj) : AddCommGroup (X ⟶ˢ Y)]
  comp_add {X Y Z : C.Obj} (g : Y ⟶ˢ Z) (f f' : X ⟶ˢ Y) :
    g ∘ˢ (f + f') = g ∘ˢ f + g ∘ˢ f'
  add_comp {X Y Z : C.Obj} (g g' : Y ⟶ˢ Z) (f : X ⟶ˢ Y) :
    (g + g') ∘ˢ f = g ∘ˢ f + g' ∘ˢ f
  tens_add {X X' Y Y' : C.Obj} (f : X ⟶ˢ X') (g g' : Y ⟶ˢ Y') :
    f ⊗ʰ (g + g') = f ⊗ʰ g + f ⊗ʰ g'
  add_tens {X X' Y Y' : C.Obj} (f f' : X ⟶ˢ X') (g : Y ⟶ˢ Y') :
    (f + f') ⊗ʰ g = f ⊗ʰ g + f' ⊗ʰ g

attribute [implicit_reducible, instance] Preadd.group
attribute [simp] Preadd.comp_add Preadd.add_comp Preadd.tens_add Preadd.add_tens

variable {C : SMC} [C.Tensor] [C.Preadd]
variable {X X' Y Y' Z : C.Obj}

namespace Preadd

def post (X : C.Obj) (g : Y ⟶ˢ Z) : (X ⟶ˢ Y) →+ (X ⟶ˢ Z) :=
  AddMonoidHom.mk' _ (comp_add g)

def pre (f : X ⟶ˢ Y) (Z : C.Obj) : (Y ⟶ˢ Z) →+ (X ⟶ˢ Z) :=
  AddMonoidHom.mk' (fun g => g ∘ˢ f) (fun g g' => add_comp g g' f)

def left (f : X ⟶ˢ X') (Y Y' : C.Obj) :
    (Y ⟶ˢ Y') →+ (X ⊗ˢ Y ⟶ˢ X' ⊗ˢ Y') :=
  AddMonoidHom.mk' _ (tens_add f)

def right (X X' : C.Obj) (g : Y ⟶ˢ Y') :
    (X ⟶ˢ X') →+ (X ⊗ˢ Y ⟶ˢ X' ⊗ˢ Y') :=
  AddMonoidHom.mk' (fun f => f ⊗ʰ g) (fun f f' => add_tens f f' g)

@[simp] theorem comp_zero (g : Y ⟶ˢ Z) :
    g ∘ˢ (0 : X ⟶ˢ Y) = 0 := map_zero (post X g)

@[simp] theorem comp_neg (g : Y ⟶ˢ Z) (a : X ⟶ˢ Y) :
    g ∘ˢ (-a) = -(g ∘ˢ a) := map_neg (post X g) a

@[simp] theorem comp_sub (g : Y ⟶ˢ Z) (a b : X ⟶ˢ Y) :
    g ∘ˢ (a - b) = g ∘ˢ a - g ∘ˢ b := map_sub (post X g) a b

@[simp] theorem comp_sum (g : Y ⟶ˢ Z)
    {ι : Type*} (s : Finset ι) (a : ι → X ⟶ˢ Y) :
    g ∘ˢ (∑ i ∈ s, a i) = ∑ i ∈ s, g ∘ˢ (a i) :=
  map_sum (post X g) a s

@[simp] theorem zero_comp (f : X ⟶ˢ Y) :
    (0 : Y ⟶ˢ Z) ∘ˢ f = 0 := map_zero (pre f Z)

@[simp] theorem neg_comp (f : X ⟶ˢ Y) (a : Y ⟶ˢ Z) :
    (-a) ∘ˢ f = -(a ∘ˢ f) := map_neg (pre f Z) a

@[simp] theorem sub_comp (f : X ⟶ˢ Y) (a b : Y ⟶ˢ Z) :
    (a - b) ∘ˢ f = a ∘ˢ f - b ∘ˢ f := map_sub (pre f Z) a b

@[simp] theorem sum_comp (f : X ⟶ˢ Y)
    {ι : Type*} (s : Finset ι) (a : ι → Y ⟶ˢ Z) :
    (∑ i ∈ s, a i) ∘ˢ f = ∑ i ∈ s, (a i) ∘ˢ f :=
  map_sum (pre f Z) a s

@[simp] theorem tens_zero (f : X ⟶ˢ X') :
    f ⊗ʰ (0 : Y ⟶ˢ Y') = 0 := map_zero (left f Y Y')

@[simp] theorem tens_neg (f : X ⟶ˢ X') (a : Y ⟶ˢ Y') :
    f ⊗ʰ (-a) = -(f ⊗ʰ a) := map_neg (left f Y Y') a

@[simp] theorem tens_sub (f : X ⟶ˢ X') (a b : Y ⟶ˢ Y') :
    f ⊗ʰ (a - b) = f ⊗ʰ a - f ⊗ʰ b := map_sub (left f Y Y') a b

@[simp] theorem tens_sum (f : X ⟶ˢ X')
    {ι : Type*} (s : Finset ι) (a : ι → Y ⟶ˢ Y') :
    f ⊗ʰ (∑ i ∈ s, a i) = ∑ i ∈ s, f ⊗ʰ (a i) :=
  map_sum (left f Y Y') a s

@[simp] theorem zero_tens (g : Y ⟶ˢ Y') :
    (0 : X ⟶ˢ X') ⊗ʰ g = 0 := map_zero (right X X' g)

@[simp] theorem neg_tens (g : Y ⟶ˢ Y') (a : X ⟶ˢ X') :
    (-a) ⊗ʰ g = -(a ⊗ʰ g) := map_neg (right X X' g) a

@[simp] theorem sub_tens (g : Y ⟶ˢ Y') (a b : X ⟶ˢ X') :
    (a - b) ⊗ʰ g = a ⊗ʰ g - b ⊗ʰ g := map_sub (right X X' g) a b

@[simp] theorem sum_tens (g : Y ⟶ˢ Y')
    {ι : Type*} (s : Finset ι) (a : ι → X ⟶ˢ X') :
    (∑ i ∈ s, a i) ⊗ʰ g = ∑ i ∈ s, (a i) ⊗ʰ g :=
  map_sum (right X X' g) a s

end Preadd

namespace Probe

class Regular (P : Probe C) : Prop extends Separates P where
  add_act {X Y : C.Obj} (f g : X ⟶ˢ Y) (x : P.Pt X) :
    P.act (f + g) x = P.act f x + P.act g x
  act_injective {X Y : C.Obj} (f : X ⟶ˢ Y)
      (h : ∀ ⦃W⦄ ⦃g g' : W ⟶ˢ X⦄, f ∘ˢ g = f ∘ˢ g' → g = g') :
    Function.Injective (P.act f)
  spans_act {X Y : C.Obj} (f : X ⟶ˢ Y)
      (h : ∀ (Z : C.Obj) ⦃W⦄ ⦃g g' : Z ⊗ˢ Y ⟶ˢ W⦄,
        g ∘ˢ Z.id ⊗ʰ f = g' ∘ˢ Z.id ⊗ʰ f → g = g') :
    P.Spans (P.act f)

export Regular (add_act act_injective spans_act)

attribute [simp] Regular.add_act

variable (P : Probe C) [P.Regular]

def actOn (x : P.Pt X) (Y : C.Obj) : (X ⟶ˢ Y) →+ P.Pt Y :=
  AddMonoidHom.mk' (fun f => P.act f x) (fun _ _ => add_act _ _ x)

@[simp] theorem actOn_apply (x : P.Pt X) (f : X ⟶ˢ Y) :
    P.actOn x Y f = P.act f x := rfl

@[simp] theorem zero_act (x : P.Pt X) :
    P.act (0 : X ⟶ˢ Y) x = 0 := map_zero (P.actOn x Y)

@[simp] theorem neg_act (x : P.Pt X) (a : X ⟶ˢ Y) :
    P.act (-a) x = -P.act a x := map_neg (P.actOn x Y) a

@[simp] theorem sub_act (x : P.Pt X) (a b : X ⟶ˢ Y) :
    P.act (a - b) x = P.act a x - P.act b x := map_sub (P.actOn x Y) a b

@[simp] theorem sum_act (x : P.Pt X)
    {ι : Type*} (s : Finset ι) (a : ι → X ⟶ˢ Y) :
    P.act (∑ i ∈ s, a i) x = ∑ i ∈ s, P.act (a i) x :=
  map_sum (P.actOn x Y) a s

end Probe
end OAI.NumberTheory.BSD.Cat.SMC
