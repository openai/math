module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Carries
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End

/-!
# Rational maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

/-- Rational map: an arrow of generic fibers admitting a representing span
with generically epimorphic left leg. Equivalently, graph a rational cut.
Ring multiplication on rational endomorphisms is in evaluation order
(`g * f` means "first f, then g"). -/
@[ext] structure RHom (X Y : A.C) where
  gen : GenHom X Y
  span : ∃ (W : A.C) (p : W ⟶ X) (q : W ⟶ Y),
    Epi (A.η.map p) ∧ A.η.map q = A.η.map p ≫ gen

namespace RHom

lemma gen_injective : Function.Injective (gen : RHom X Y → _) :=
  fun _ _ => RHom.ext

/-- Integral maps viewed as rational maps. -/
def map (p : X ⟶ Y) : RHom X Y where
  gen := A.η.map p
  span := ⟨X, 𝟙 _, p, by infer_instance, by simp⟩

@[simp] lemma gen_map (p : X ⟶ Y) : (map p).gen = A.η.map p := rfl

instance : Zero (RHom X Y) :=
  ⟨⟨0, by simpa only [gen_map, Functor.map_zero] using (map (0 : X ⟶ Y)).span⟩⟩

instance : One (RHom X X) :=
  ⟨⟨𝟙 _, by simpa only [gen_map, A.η.map_id] using (map (𝟙 X)).span⟩⟩

@[simp] lemma gen_one : (1 : RHom X X).gen = 𝟙 _ := rfl
@[simp] lemma gen_zero : (0 : RHom X Y).gen = 0 := rfl

private lemma gen_epi_fst (p : U ⟶ W) (q : V ⟶ W) [Epi (A.η.map q)] :
    Epi (A.η.map (pullback.fst p q)) := by
  rw [← pullbackComparison_comp_fst]
  infer_instance

/-- Composition of rational maps. -/
def comp (f : RHom X Y) (g : RHom Y Z) : RHom X Z where
  gen := f.gen ≫ g.gen
  span := by
    obtain ⟨S, p, q, ep, h⟩ := f.span
    obtain ⟨T, p', q', ep', h'⟩ := g.span
    refine ⟨_, pullback.fst q p' ≫ p, pullback.snd q p' ≫ q', ?_, ?_⟩
    · rw [Functor.map_comp]
      have := gen_epi_fst q p'
      infer_instance
    · rw [Functor.map_comp, h', ← Category.assoc, ← Functor.map_comp, ← pullback.condition,
        Functor.map_comp, h]
      simp

end RHom

scoped infixr:80 " ≫ᵣ " => RHom.comp

namespace RHom

@[simp] lemma gen_comp (f : RHom X Y) (g : RHom Y Z) : (f ≫ᵣ g).gen = f.gen ≫ g.gen := rfl

@[simp] lemma assoc (f : RHom X Y) (g : RHom Y Z) (h : RHom Z Z') :
    (f ≫ᵣ g) ≫ᵣ h = f ≫ᵣ g ≫ᵣ h := RHom.ext (Category.assoc ..)

@[simp] lemma one_comp (f : RHom X Y) : 1 ≫ᵣ f = f := RHom.ext (Category.id_comp ..)
@[simp] lemma comp_one (f : RHom X Y) : f ≫ᵣ 1 = f := RHom.ext (Category.comp_id ..)

instance : Neg (RHom X Y) := ⟨fun f => {
  gen := -f.gen
  span := by
    obtain ⟨S,p,q,e,h⟩ := f.span
    exact ⟨S, p, -q, e, by simp [h]⟩
}⟩

instance : Add (RHom X Y) := ⟨fun f g => {
  gen := f.gen + g.gen
  span := by
    obtain ⟨S, p, q, ep, h⟩ := f.span
    obtain ⟨T, p', q', ep', h'⟩ := g.span
    refine ⟨_, pullback.fst p p' ≫ p, (pullback.fst p p' ≫ q) + (pullback.snd p p' ≫ q'), ?_, ?_⟩
    · rw [Functor.map_comp]
      have := gen_epi_fst p p'
      infer_instance
    · rw [Functor.map_add, Functor.map_comp, Functor.map_comp, h, h', Preadditive.comp_add]
      simp only [← Category.assoc, ← Functor.map_comp, pullback.condition]
}⟩

@[simp] lemma gen_neg (f : RHom X Y) : (-f).gen = -f.gen := rfl
@[simp] lemma gen_add (f g : RHom X Y) : (f+g).gen = f.gen + g.gen := rfl

instance : AddCommGroup (RHom X Y) where
  add_assoc _ _ _ := RHom.ext (add_assoc ..)
  zero_add _ := RHom.ext (zero_add ..)
  add_zero _ := RHom.ext (add_zero ..)
  add_comm _ _ := RHom.ext (add_comm ..)
  neg_add_cancel _ := RHom.ext (neg_add_cancel ..)
  nsmul := nsmulRec
  zsmul := zsmulRec

def genAdd (X Y : A.C) : RHom X Y →+ GenHom X Y where
  toFun := gen
  map_zero' := rfl
  map_add' := gen_add

variable {ι : Type*}

@[simp] lemma gen_sub (f g : RHom X Y) : (f - g).gen = f.gen - g.gen :=
  map_sub (genAdd X Y) f g
@[simp] lemma gen_sum (s : Finset ι) (f : ι → RHom X Y) :
    (∑ i ∈ s, f i).gen = ∑ i ∈ s, (f i).gen :=
  map_sum (genAdd X Y) f s

@[simp] lemma comp_zero (f : RHom X Y) : f ≫ᵣ (0 : RHom Y Z) = 0 := by ext; simp
@[simp] lemma zero_comp (f : RHom Y Z) : (0 : RHom X Y) ≫ᵣ f = 0 := by ext; simp
@[simp] lemma comp_neg (f : RHom X Y) (g : RHom Y Z) :
    f ≫ᵣ (-g) = -(f ≫ᵣ g) := by ext; simp
@[simp] lemma neg_comp (f : RHom X Y) (g : RHom Y Z) :
    (-f) ≫ᵣ g = -(f ≫ᵣ g) := by ext; simp
lemma comp_add (f : RHom X Y) (g g' : RHom Y Z) :
    f ≫ᵣ (g + g') = f ≫ᵣ g + f ≫ᵣ g' := RHom.ext (Preadditive.comp_add ..)
lemma add_comp (f f' : RHom X Y) (g : RHom Y Z) :
    (f + f') ≫ᵣ g = f ≫ᵣ g + f' ≫ᵣ g := RHom.ext (Preadditive.add_comp ..)
lemma comp_sub (f : RHom X Y) (g g' : RHom Y Z) :
    f ≫ᵣ (g - g') = f ≫ᵣ g - f ≫ᵣ g' := by simp [sub_eq_add_neg, comp_add]
lemma sub_comp (f f' : RHom X Y) (g : RHom Y Z) :
    (f - f') ≫ᵣ g = f ≫ᵣ g - f' ≫ᵣ g := by simp [sub_eq_add_neg, add_comp]
lemma comp_sum (f : RHom X Y) (s : Finset ι) (g : ι → RHom Y Z) :
    f ≫ᵣ (∑ i ∈ s, g i) = ∑ i ∈ s, f ≫ᵣ g i := by ext; simp [Preadditive.comp_sum]
lemma sum_comp (s : Finset ι) (f : ι → RHom X Y) (g : RHom Y Z) :
    (∑ i ∈ s, f i) ≫ᵣ g = ∑ i ∈ s, f i ≫ᵣ g := by ext; simp [Preadditive.sum_comp]

instance : Ring (RHom X X) where
  mul g f := f ≫ᵣ g
  mul_assoc _ _ _ := (assoc ..).symm
  one_mul := comp_one
  mul_one := one_comp
  mul_zero := zero_comp
  zero_mul := comp_zero
  left_distrib _ _ _ := add_comp ..
  right_distrib _ _ _ := comp_add ..

lemma mul_def (f g : RHom X X) : f * g = g ≫ᵣ f := rfl
@[simp] lemma gen_mul (f g : RHom X X) : (f*g).gen = g.gen ≫ f.gen := rfl

def genEnd (X : A.C) : RHom X X →+* End (A.η.obj X) where
  toFun f := End.coeEnd f.gen
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma genEnd_coeHom (f : RHom X X) : (genEnd X f).coeHom = f.gen := rfl

@[simp] lemma map_id (X : A.C) : map (𝟙 X) = 1 := RHom.ext (A.η.map_id _)

@[simp] lemma map_comp (p : X ⟶ Y) (q : Y ⟶ Z) : map (p ≫ q) = map p ≫ᵣ map q :=
  RHom.ext (A.η.map_comp _ _)

@[simp] lemma map_zero : map (0 : X ⟶ Y) = 0 := by ext; simp
@[simp] lemma map_add (p q : X ⟶ Y) : map (p+q) = map p + map q := by ext; simp
@[simp] lemma map_neg (p : X ⟶ Y) : map (-p) = -map p := by ext; simp
@[simp] lemma map_sub (p q : X ⟶ Y) : map (p-q) = map p - map q := by ext; simp
@[simp] lemma map_sum (s : Finset ι) (p : ι → (X ⟶ Y)) :
    map (∑ i ∈ s, p i) = ∑ i ∈ s, map (p i) := by ext; simp

lemma map_injective [Bundle Y] : Function.Injective (map : (X ⟶ Y) → RHom X Y) :=
  fun _ _ h => generic_map_injective (congrArg gen h)

def mapEnd (X : A.C) : End X →+* RHom X X where
  toFun f := map f.coeHom
  map_one' := map_id _
  map_mul' _ _ := map_comp _ _
  map_zero' := map_zero
  map_add' _ _ := map_add _ _

lemma mapEnd_apply (f : End X) : mapEnd X f = map f.coeHom := rfl

@[simp] lemma gen_mapEnd (f : End X) : (mapEnd X f).gen = A.η.map f.coeHom := rfl

/-- Tensor product of rational maps. -/
def tensor (f : RHom X Y) (g : RHom X' Y') : RHom (X⊗X') (Y⊗Y') where
  gen := genTensor f.gen g.gen
  span := by
    obtain ⟨S, p, q, ep, h⟩ := f.span
    obtain ⟨T, p', q', ep', h'⟩ := g.span
    refine ⟨_, p ⊗ₘ p', q ⊗ₘ q', ?_, ?_⟩
    · rw [← genTensor_map]
      unfold genTensor
      infer_instance
    · rw [← genTensor_map, ← genTensor_map, h, h', genTensor_comp]

@[simp] lemma gen_tensor (f : RHom X Y) (g : RHom X' Y') :
    (f.tensor g).gen = genTensor f.gen g.gen := rfl

lemma tensor_comp (f : RHom X Y) (g : RHom X' Y') (f' : RHom Y Z) (g' : RHom Y' Z') :
    f.tensor g ≫ᵣ f'.tensor g' = (f ≫ᵣ f').tensor (g ≫ᵣ g') :=
  RHom.ext (genTensor_comp ..)

lemma tensor_mul (f : RHom X X) (g : RHom X' X') (f' : RHom X X) (g' : RHom X' X') :
    (f*f').tensor (g*g') = f.tensor g * f'.tensor g' := (tensor_comp ..).symm

lemma map_tensorHom (p : X ⟶ Y) (q : X' ⟶ Y') :
    map (p ⊗ₘ q) = (map p).tensor (map q) := RHom.ext (genTensor_map ..).symm

@[simp] lemma tensor_one_one : tensor (1 : RHom X X) (1 : RHom X' X') = 1 := by
  simpa using (map_tensorHom (𝟙 X) (𝟙 X')).symm

@[simp] lemma tensor_zero (f : RHom X Y) :
    f.tensor (0 : RHom X' Y') = 0 := by ext; simp [genTensor, tensorHom_def]
@[simp] lemma zero_tensor (g : RHom X' Y') :
    tensor (0 : RHom X Y) g = 0 := by ext; simp [genTensor, tensorHom_def]
lemma tensor_add (f : RHom X Y) (g g' : RHom X' Y') :
    f.tensor (g+g') = f.tensor g + f.tensor g' := by
  ext
  simp [genTensor, tensorHom_def, Preadditive.comp_add, Preadditive.add_comp]
lemma add_tensor (f f' : RHom X Y) (g : RHom X' Y') :
    (f+f').tensor g = f.tensor g + f'.tensor g := by
  ext
  simp [genTensor, tensorHom_def, Preadditive.comp_add, Preadditive.add_comp]
lemma tensor_sum (f : RHom X Y) (s : Finset ι) (g : ι → RHom X' Y') :
    f.tensor (∑ i ∈ s, g i) = ∑ i ∈ s, f.tensor (g i) :=
  _root_.map_sum (show _ →+ _ from ⟨⟨f.tensor, tensor_zero f⟩, tensor_add f⟩) g s
lemma sum_tensor (s : Finset ι) (f : ι → RHom X Y) (g : RHom X' Y') :
    tensor (∑ i ∈ s, f i) g = ∑ i ∈ s, tensor (f i) g :=
  _root_.map_sum (show _ →+ _ from
    ⟨⟨fun f => tensor f g, zero_tensor g⟩, fun f f' => add_tensor f f' g⟩) f s
@[simp] lemma tensor_neg (f : RHom X Y) (g : RHom X' Y') :
    f.tensor (-g) = -f.tensor g := by rw [eq_neg_iff_add_eq_zero, ← tensor_add]; simp
@[simp] lemma neg_tensor (f : RHom X Y) (g : RHom X' Y') :
    (-f).tensor g = -f.tensor g := by rw [eq_neg_iff_add_eq_zero, ← add_tensor]; simp

def left (X : A.C) (f : RHom Y Z) : RHom (X⊗Y) (X⊗Z) := tensor 1 f

def right (f : RHom X Y) (Z : A.C) : RHom (X⊗Z) (Y⊗Z) := tensor f 1

@[simp] lemma gen_left (X : A.C) (f : RHom Y Z) : (f.left X).gen = genTensor (𝟙 _) f.gen := rfl
@[simp] lemma gen_right (f : RHom X Y) (Z : A.C) : (f.right Z).gen = genTensor f.gen (𝟙 _) := rfl

lemma map_whiskerLeft (X : A.C) (p : Y ⟶ Z) : map (X ◁ p) = left X (map p) := by
  rw [← id_tensorHom, map_tensorHom, map_id, left]
lemma map_whiskerRight (p : X ⟶ Y) (Z : A.C) : map (p ▷ Z) = right (map p) Z := by
  rw [← tensorHom_id, map_tensorHom, map_id, right]

lemma left_comp_right (f : RHom X Y) (g : RHom X' Y') :
    g.left _ ≫ᵣ f.right _ = f.tensor g := by
  rw [left, right, tensor_comp, one_comp, comp_one]

lemma right_comp_left (f : RHom X Y) (g : RHom X' Y') :
    f.right _ ≫ᵣ g.left _ = f.tensor g := by
  rw [left, right, tensor_comp, one_comp, comp_one]

@[simp] lemma left_one (X : A.C) :
    left X (1 : RHom Y Y) = 1 := tensor_one_one
@[simp] lemma left_comp (X : A.C) (f : RHom Y Z) (g : RHom Z W) :
    left X (f ≫ᵣ g) = left X f ≫ᵣ left X g := by simp [left, tensor_comp]
@[simp] lemma left_mul (X : A.C) (f g : RHom Y Y) :
    left X (f*g) = left X f * left X g := left_comp ..
@[simp] lemma left_zero (X : A.C) :
    left X (0 : RHom Y Z) = 0 := tensor_zero _
@[simp] lemma left_add (X : A.C) (f g : RHom Y Z) :
    left X (f+g) = left X f + left X g := tensor_add ..
@[simp] lemma right_one (X : A.C) :
    right (1 : RHom Y Y) X = 1 := tensor_one_one
@[simp] lemma right_comp (f : RHom Y Z) (g : RHom Z W) (X : A.C) :
    right (f ≫ᵣ g) X = right f X ≫ᵣ right g X := by simp [right, tensor_comp]
@[simp] lemma right_mul (f g : RHom Y Y) (X : A.C) :
    right (f*g) X = right f X * right g X := right_comp ..
@[simp] lemma right_zero (X : A.C) :
    right (0 : RHom Y Z) X = 0 := zero_tensor _
@[simp] lemma right_add (f g : RHom Y Z) (X : A.C) :
    right (f+g) X = right f X + right g X := add_tensor ..
@[simp] lemma left_neg (X : A.C) (f : RHom Y Z) :
    left X (-f) = -left X f := tensor_neg ..
@[simp] lemma left_sum (X : A.C) (s : Finset ι) (f : ι → RHom Y Z) :
    left X (∑ i ∈ s, f i) = ∑ i ∈ s, left X (f i) := tensor_sum ..

def leftEnd (X Y : A.C) : RHom Y Y →+* RHom (X⊗Y) (X⊗Y) where
  toFun f := left X f
  map_one' := left_one X
  map_mul' _ _ := left_mul ..
  map_zero' := left_zero X
  map_add' _ _ := left_add ..

@[simp] lemma leftEnd_apply (X) (f : RHom Y Y) :
    leftEnd X Y f = left X f := rfl
@[simp] lemma right_neg (f : RHom Y Z) (X : A.C) :
    right (-f) X = -right f X := neg_tensor ..
@[simp] lemma right_sum (s : Finset ι) (f : ι → RHom Y Z) (X : A.C) :
    right (∑ i ∈ s, f i) X = ∑ i ∈ s, right (f i) X := sum_tensor ..

def rightEnd (Y X : A.C) : RHom Y Y →+* RHom (Y⊗X) (Y⊗X) where
  toFun f := right f X
  map_one' := right_one X
  map_mul' _ _ := right_mul ..
  map_zero' := right_zero X
  map_add' _ _ := right_add ..

@[simp] lemma rightEnd_apply (X) (f : RHom Y Y) :
    rightEnd Y X f = right f X := rfl

lemma commute_right_left (f : RHom X X) (g : RHom Y Y) :
    Commute (f.right Y) (g.left X) := by
  unfold Commute SemiconjBy
  rw [mul_def, mul_def, right_comp_left, left_comp_right]

lemma braiding (f : RHom X X') (g : RHom Y Y') :
    f.tensor g ≫ᵣ map (β_ _ _).hom = map (β_ _ _).hom ≫ᵣ g.tensor f :=
  RHom.ext (genTensor_braiding ..)

lemma associator (f : RHom X X') (g : RHom Y Y') (h : RHom Z Z') :
    (f.tensor g).tensor h ≫ᵣ map (α_ _ _ _).hom =
      map (α_ _ _ _).hom ≫ᵣ f.tensor (g.tensor h) := by
  ext
  open Functor.LaxMonoidal in
  rw [← cancel_epi (μ A.η (X⊗Y) Z), ← cancel_epi (μ A.η X Y ▷ A.η.obj Z)]
  simp [genTensor]
  rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
  simp
  rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc]
  simp

open Functor.LaxMonoidal

lemma leftUnitor (f : RHom X X') :
    f.left (𝟙_ A.C) ≫ᵣ map (λ_ _).hom = map (λ_ _).hom ≫ᵣ f := by
  ext
  rw [← cancel_epi (μ A.η _ _), ← cancel_epi (ε A.η ▷ A.η.obj X)]
  simp [genTensor]
  rw [← whisker_exchange_assoc, ← left_unitality, ← left_unitality_assoc]
  simp

lemma rightUnitor (f : RHom X X') :
    f.right (𝟙_ A.C) ≫ᵣ map (ρ_ _).hom = map (ρ_ _).hom ≫ᵣ f := by
  ext
  rw [← cancel_epi (μ A.η _ _), ← cancel_epi (A.η.obj X ◁ ε A.η)]
  simp [genTensor]
  rw [whisker_exchange_assoc, ← right_unitality, ← right_unitality_assoc]
  simp

/-- Rational map from a generic map bounded by denominators on source and target. -/
def ofCarries {d e : Depth A} {g : GenHom X Y} (h : Carries d e g) : RHom X Y where
  gen := g
  span := by
    obtain ⟨φ, h⟩ := h
    exact ⟨_, d.tr X, _, inferInstance, h⟩

@[simp] lemma gen_ofCarries {d e : Depth A} {g : GenHom X Y} (h : Carries d e g) :
    (ofCarries h).gen = g := rfl

/-- Rank on generic fibers. -/
def rank (f : RHom X Y) : ℝ := rk f.gen

/-- Pushforward of a cut. -/
abbrev push (f : RHom X Y) (S : Cut X) : Cut Y := S.push f.gen

/-- Pullback of a cut. -/
abbrev pull (f : RHom X Y) (S : Cut Y) : Cut X := S.pull f.gen

end RHom
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
