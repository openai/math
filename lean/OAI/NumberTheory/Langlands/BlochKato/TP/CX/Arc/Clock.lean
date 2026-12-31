module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Climate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Route

/-!
# Day and tariff conversion
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (S : Finset (Place ℚ))

abbrev stampX (x : ℕ) (k : ℝ) : Paint K := tack K x (Pixel.stamp S k)

theorem add_clock (x : ℕ) (d e k : ℝ) :
    slipway S x (d+k) (e+k) + stampX S x k = (slipway S x d e : Paint K) := by
  unfold slipway
  rw [ink_add,ink_self,map_add]
  change -(_ + stampX S x k) + _ = _
  abel

theorem ink_day (d : ℝ) : ink S d 0 = dye (S.erase archPin) d := by
  ext v
  rw [ink_apply,dye_apply]
  by_cases h : v.rational = archPin <;> simp [h]

theorem air_reprice (x y : ℕ) (d k D : ℝ) :
    slipway S x d (-k) - slipway S y D 0 - stampX S x k =
      stampX (S.erase archPin) y D - (stampX (S.erase archPin) x (d+k) : Paint K) := by
  rw [← add_clock S x d (-k) k,neg_add_cancel]
  unfold slipway
  rw [ink_day,ink_day]
  change -(stampX _ _ _) + _ - -(stampX _ _ _) - _ = _
  abel


variable (R : FIN.Route)

theorem clock_cold (x : ℕ) :
    -drip K x R.cold = slipway R.S x R.D R.D := by
  unfold slipway
  rw [ink_self]
  have : jet R.cold = dye R.S R.D := by
    ext v
    rw [jet_apply,dye_apply,FIN.Route.cold,FIN.blanket_apply]
  rw [← this]; rfl

theorem clock_day (h : FIN.arch ∈ R.S) (x : ℕ) :
    -drip K x R.day = slipway R.S x R.D 0 := by
  have : jet R.day = ink R.S R.D 0 := by
    ext v
    rw [jet_apply,ink_apply]
    by_cases a : v.rational = archPin
    · rw [a,R.day_arch h,ite_eq_left h,ite_eq_left rfl]
    · rw [R.day_ne a,FIN.Route.cold,FIN.blanket_apply,ite_eq_right a]
  unfold slipway
  rw [← this]; rfl

variable {U : Finset ℕ} {x y : ℕ}

theorem pegs_slip (hx : x ∈ U) (n) : Pegs K U (slip S x n) :=
  .neg (.tack hx _)

theorem pegs_hold (hx : x ∈ U) (hy : y ∈ U) (n) : Pegs K U (hold S x y n) :=
  .sub (.neg (.tack hx _)) (.tack hy _)


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
