module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

/-!
# Additive Hom groups and endomorphism rings of differential complexes

Use `.f` to apply a morphism, as in `DCBasic`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.DC

variable {R : Type} [Ring R] {X Y Z : DC R}

abbrev End (X : DC R) := X ⟶d X

namespace Hom

instance : Add (X ⟶d Y) := ⟨fun a b => ⟨a.f + b.f, by simp, by simp⟩⟩
instance : Neg (X ⟶d Y) := ⟨fun a => ⟨-a.f, by simp, by simp⟩⟩
instance : Sub (X ⟶d Y) := ⟨fun a b => ⟨a.f - b.f, by simp, by simp⟩⟩
instance : SMul ℕ (X ⟶d Y) := ⟨fun n a => ⟨n • a.f, by simp, by simp⟩⟩
instance : SMul ℤ (X ⟶d Y) := ⟨fun n a => ⟨n • a.f, by simp, by simp⟩⟩

instance : AddCommGroup (X ⟶d Y) :=
  Function.Injective.addCommGroup Hom.f (fun _ _ => Hom.ext) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

variable (a b : X ⟶d Y)

@[simp] theorem add_f : (a+b).f = a.f + b.f := rfl
@[simp] theorem neg_f : (-a).f = -a.f := rfl
@[simp] theorem sub_f : (a-b).f = a.f - b.f := rfl
@[simp] theorem nsmul_f (n : ℕ) : (n • a).f = n • a.f := rfl
@[simp] theorem zsmul_f (n : ℤ) : (n • a).f = n • a.f := rfl

def fAdd : (X ⟶d Y) →+ ((no_index (X : Type)) →ₗ[R] (no_index (Y : Type))) :=
  ⟨⟨Hom.f,rfl⟩, fun _ _ => rfl⟩

@[simp] theorem sum_f {ι : Type*} (s : Finset ι) (f : ι → (X ⟶d Y)) :
    (∑ i ∈ s, f i).f = ∑ i ∈ s, (f i).f :=
  map_sum fAdd f s

theorem add_comp (g h : Y ⟶d Z) (a : X ⟶d Y) :
    (g+h).comp a = g.comp a + h.comp a := rfl

theorem comp_add (g : Y ⟶d Z) (a b : X ⟶d Y) :
    g.comp (a+b) = g.comp a + g.comp b := by ext; simp

instance : Ring (X ⟶d X) where
  one := X.id
  mul := Hom.comp
  mul_one := comp_id
  one_mul := id_comp
  mul_zero := comp_zero
  zero_mul := zero_comp
  mul_assoc := comp_assoc
  left_distrib := comp_add
  right_distrib := add_comp

theorem one_eq : (1 : X ⟶d X) = X.id := rfl
theorem mul_eq (f g : X ⟶d X) : f*g = f.comp g := rfl

@[simp] theorem one_f : (1 : X ⟶d X).f = .id := rfl
@[simp] theorem mul_f (f g : X ⟶d X) :
    (f*g).f = f.f.comp g.f := rfl

@[simp] theorem add_part (i : ℤ) : (a+b).part i = a.part i + b.part i := rfl
@[simp] theorem add_cycles (i : ℤ) : (a+b).cycles i = a.cycles i + b.cycles i := rfl
@[simp] theorem add_H (i : ℤ) : (a+b).H i = a.H i + b.H i := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := X.mkH_surjective i x
  simp

end Hom

namespace End

def fRing (X : DC R) : End X →+* Module.End R X where
  toFun := Hom.f
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fRing_injective (X : DC R) : Function.Injective (fRing X) :=
  fun _ _ => Hom.ext

def partRing (X : DC R) (i : ℤ) : End X →+* Module.End R (X.part i) where
  toFun f := f.part i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

def cyclesRing (X : DC R) (i : ℤ) : End X →+* Module.End R (X.cycles i) where
  toFun f := f.cycles i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

def hRing (X : DC R) (i : ℤ) : End X →+* Module.End R (X.H i) where
  toFun f := f.H i
  map_zero' := Hom.zero_H _
  map_add' _ _ := Hom.add_H ..
  map_one' := id_H ..
  map_mul' _ _ := Hom.comp_H ..

@[simp] theorem fRing_apply (f : End X) : fRing X f = f.f := rfl
@[simp] theorem partRing_apply (i : ℤ) (f : End X) :
    partRing X i f = f.part i := rfl
@[simp] theorem cyclesRing_apply (i : ℤ) (f : End X) :
    cyclesRing X i f = f.cycles i := rfl
@[simp] theorem hRing_apply (i : ℤ) (f : End X) :
    hRing X i f = f.H i := rfl

end End

/-! ### Descent through a surjective morphism -/

namespace Hom
open Function

theorem exists_descHom (q : X ⟶d Y) (hq : Surjective q.f)
    (f : X ⟶d Z) (hf : ∀ x, q.f x = 0 → f.f x = 0) :
    ∃ g : Y ⟶d Z, ∀ x, g.f (q.f x) = f.f x := by
  choose s hs using fun y => hq y
  let g (y) := f.f (s y)
  have hg (x) : g (q.f x) = f.f x :=
    sub_eq_zero.mp <| (map_sub f.f (s (q.f x)) x).symm.trans <| hf _ (by simp [hs])
  let L : Y →ₗ[R] Z :=
    { toFun := g
      map_add' := by
        intro y z
        obtain ⟨x,rfl⟩ := hq y
        obtain ⟨x',rfl⟩ := hq z
        rw [← map_add, hg,hg,hg,map_add]
      map_smul' := by
        intro r y
        obtain ⟨x,rfl⟩ := hq y
        rw [← map_smul, hg,hg,map_smul]; rfl }
  have hL (x) : L (q.f x) = f.f x := hg x
  refine ⟨⟨L,?_,?_⟩,hL⟩
  · intro y
    obtain ⟨x,rfl⟩ := hq y
    rw [hL,f.d_f,q.d_f,hL]
  · intro i y
    obtain ⟨x,rfl⟩ := hq y
    rw [hL,f.p_f,q.p_f,hL]

theorem exists_descAction {A : Type*} [Ring A]
    (q : X ⟶d Y) (hq : Surjective q.f) (φ : A →+* End X)
    (hf : ∀ a x, q.f x = 0 → q.f ((φ a).f x) = 0) :
    ∃ ψ : A →+* End Y, ∀ a x, (ψ a).f (q.f x) = q.f ((φ a).f x) := by
  have ex (a : A) : ∃ g : End Y, ∀ x, g.f (q.f x) = q.f ((φ a).f x) :=
    q.exists_descHom hq (q.comp (φ a)) (hf a)
  choose g hg using ex
  refine ⟨{ toFun := g
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_ }, hg⟩
  · ext y
    obtain ⟨x,rfl⟩ := hq y
    simp [hg]
  · intro a b
    ext y
    obtain ⟨x,rfl⟩ := hq y
    simp [hg]
  · ext y
    obtain ⟨x,rfl⟩ := hq y
    simp [hg]
  · intro a b
    ext y
    obtain ⟨x,rfl⟩ := hq y
    simp [hg]
