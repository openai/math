module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Raise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw

/-!
# Rational arrows between integral objects

Denominator clearing; strong arrows of arithmetic depth.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Log.Proj

open Depth

variable {R : P2.Realization} {X Y Z : Raw R.A}

/-! ## Clearing a finite family -/

namespace Hom

/-- Arithmetic reading of a rational arrow. -/
abbrev viaΛ (f : X.rational ⟶ Y.rational) :
    R.W.extend.obj X ⟶ R.W.extend.obj Y :=
  (Raw.baseChange R.W.aqΛ).map f

lemma rational_viaΛ (f : X ⟶ Y) :
    f.rational.viaΛ = R.W.extend.map f := rfl

lemma viaΛ_injective :
    Function.Injective (viaΛ (X := X) (Y := Y)) :=
  (Raw.faithful_baseChange R.W.aqΛ R.W.aqΛ_injective).map_injective

lemma viaΛ_lift (f : X.rational ⟶ Y.rational) (hf : IntMap f.viaΛ) :
    ∃ g : X ⟶ Y, g.rational = f :=
  ⟨R.W.lowerMap f.viaΛ hf, viaΛ_injective (R.W.extend_lowerMap f.viaΛ hf)⟩

lemma viaΛ_nsmul (d : ℕ) (f : X.rational ⟶ Y.rational) :
    (d • f).viaΛ = d • f.viaΛ :=
  (Raw.baseChange R.W.aqΛ).map_nsmul

private lemma entry_nsmul {K : Type*} [Ring K] {A B : Raw K} (f : A ⟶ B)
    (d : ℕ) (i j) : (d • f).matrix i j = d • f.matrix i j := by
  let g : (A ⟶ B) →+ K := ⟨⟨fun f => f.matrix i j, rfl⟩, fun _ _ => rfl⟩
  exact map_nsmul g d f

lemma int_family {ι : Type*} [Finite ι] {U V : ι → Raw R.A}
    (f : ∀ i, (U i).rational ⟶ (V i).rational) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, IntMap (d • (f i).viaΛ) := by
  let F (i : Σ i, (V i).rational.shape × (U i).rational.shape) :=
    (f i.1).viaΛ.matrix i.2.1 i.2.2
  have h : ∀ i, RatSpan.Cleared R.W.integral (F i) :=
    fun i => R.W.aqΛ_mem ((f i.1).matrix i.2.1 i.2.2)
  obtain ⟨d, hd, h⟩ := RatSpan.cleared_family h
  refine ⟨d, hd, fun i y x => ?_⟩
  rw [entry_nsmul]
  exact h ⟨i,y,x⟩

lemma clear_family {ι : Type*} [Finite ι] {U V : ι → Raw R.A}
    (f : ∀ i, (U i).rational ⟶ (V i).rational) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ g : U i ⟶ V i, g.rational = d • f i := by
  obtain ⟨d, hd, h⟩ := int_family f
  exact ⟨d, hd, fun i => viaΛ_lift _ (by rw [viaΛ_nsmul]; exact h i)⟩

lemma clear (f : X.rational ⟶ Y.rational) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : X ⟶ Y, g.rational = d • f := by
  obtain ⟨d, hd, h⟩ := clear_family (fun _ : Unit => f)
  exact ⟨d, hd, h ()⟩

lemma potent_viaΛ (f : X.rational ⟶ Y.rational) (r : Regime) :
    ((RCat.core R.W.tameΛ r).map f.viaΛ).Potent := by
  obtain ⟨d, hd, h⟩ := int_family (fun _ : Unit => f)
  exact RCat.potent_core _ _ (R.W.intObj_extend _) (R.W.intObj_extend _) hd (h ())

end Hom

/-! ## Strong incarnation -/

/-- Integral functor to strong cores via Λ. -/
abbrev bulbFunctor (R : P2.Realization) : Raw R.A ⥤ SCat R.W.tameΛ Regime.H :=
  RCat.core R.W.tameA .H ⋙ R.W.extendRCat .H ⋙ ICat.strong R.W.tameΛ Regime.H

abbrev bulb (X : Raw R.A) := (bulbFunctor R).obj X

namespace Hom

def bulb (f : X.rational ⟶ Y.rational) : X.bulb ⟶ Y.bulb :=
  ((RCat.core R.W.tameΛ Regime.H).map f.viaΛ).raiseStrong (f.potent_viaΛ .H)

lemma rational_bulb (f : X ⟶ Y) :
    f.rational.bulb = (bulbFunctor R).map f := rfl

local notation "π" => SCat.forget R.W.tameΛ Regime.H
local notation "F" => Raw.baseChange R.W.aqΛ ⋙ RCat.core R.W.tameΛ Regime.H

lemma forget_bulb (f : X.rational ⟶ Y.rational) :
    (π).map f.bulb = (F).map f := rfl

lemma bulb_id : bulb (𝟙 X.rational) = 𝟙 _ :=
  viaForget ((F).map_id _)

lemma bulb_comp (f : X.rational ⟶ Y.rational) (g : Y.rational ⟶ Z.rational) :
    (f ≫ g).bulb = f.bulb ≫ g.bulb :=
  viaForget ((F).map_comp f g)

lemma bulb_zero : (0 : X.rational ⟶ Y.rational).bulb = 0 :=
  viaForget ((F).map_zero X.rational Y.rational)

lemma bulb_add (f g : X.rational ⟶ Y.rational) :
    (f+g).bulb = f.bulb + g.bulb :=
  viaForget ((F).map_add)

@[simps]
def bulbAddHom (X Y : Raw R.A) : (X.rational ⟶ Y.rational) →+ (X.bulb ⟶ Y.bulb) where
  toFun := bulb
  map_zero' := bulb_zero
  map_add' := bulb_add

lemma bulb_nsmul (d : ℕ) (f : X.rational ⟶ Y.rational) :
    (d • f).bulb = d • f.bulb :=
  map_nsmul (bulbAddHom X Y) d f

lemma bulb_sum {ι : Type*} (s : Finset ι) (f : ι → (X.rational ⟶ Y.rational)) :
    (∑ i ∈ s, f i).bulb = ∑ i ∈ s, (f i).bulb :=
  map_sum (bulbAddHom X Y) _ _

lemma bulb_injective :
    Function.Injective (bulb (X := X) (Y := Y)) := by
  intro f g h
  exact viaΛ_injective (congrArg (fun e => e.mat () ()) h)

end Hom

end BSD.Log.Proj

end OAI.NumberTheory.BirchSwinnertonDyer
