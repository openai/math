module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Point.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Generators

/-!
# The Weierstrass coordinates
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common P6.Three89
open BSDSpec.Quintic (Model Coord)
open scoped Classical
def shape : Model F1.spec where
  chart K := by exact (Cubic.ofPt Point.W (algebraMap ℚ K)).symm
  natural {K L _ _ _ _} g x := by
    let p := (Cubic.ofPt Point.W (algebraMap ℚ K)).symm x
    have h := Cubic.map_ofPt Point.W g p
    rw [show Cubic.ofPt Point.W (algebraMap ℚ K) p = x from AddEquiv.apply_symm_apply _ _] at h
    exact (AddEquiv.symm_apply_eq _).mpr h

lemma coord_pt {K : Type} [Field K] [CharZero K] {x y : K} (h) :
    Coord shape (Point.pt x y h) x y := by
  have e := Cubic.ofPt_symm_aff Point.W (algebraMap ℚ K) h
  exact ⟨_,e⟩

lemma coord_R : Coord shape R (13:ℚ) 33 :=
  coord_pt (Point.eq_iff.mpr (by norm_num))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
