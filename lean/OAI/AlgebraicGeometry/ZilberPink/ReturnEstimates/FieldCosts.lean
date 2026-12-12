module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.HeightTiers
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ScalarCost
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# The cost book

Elementary rules for scalar costs in worlds. Use with
`have := ‡book`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

class Book (M : World) [Arith M] : Prop where
  fits_iff {d h : ★ ℝ} {x : ★ ℂ} :
    FitsCost d h x ↔ isAlg x ∧ deg x ≤ d ∧ height x ≤ h
  deg_nonneg (x : ★ ℂ) : 0 ≤ deg x
  height_nonneg (x : ★ ℂ) : 0 ≤ height x
  one_le_deg {x : ★ ℂ} : isAlg x → 1 ≤ deg x
  fits_zero : FitsCost 1 0 0
  fits_one : FitsCost 1 0 1
  fits_add {d h e g : ★ ℝ} {x y : ★ ℂ} :
    FitsCost d h x → FitsCost e g y → FitsCost (d*e) (1+(h+g)) (x+y)
  fits_mul {d h e g : ★ ℝ} {x y : ★ ℂ} :
    FitsCost d h x → FitsCost e g y → FitsCost (d*e) (h+g) (x*y)
  fits_neg {d h : ★ ℝ} {x : ★ ℂ} : FitsCost d h x → FitsCost d h (-x)
  fits_inv {d h : ★ ℝ} {x : ★ ℂ} : FitsCost d h x → FitsCost d h x⁻¹
  fits_star {d h : ★ ℝ} {x : ★ ℂ} : FitsCost d h x → FitsCost d h (star x)
  fits_int (z : ★ ℤ) : FitsCost 1 (sLog (max 1 |(z : ★ ℝ)|)) z
  fits_upper {d h : ★ ℝ} {x : ★ ℂ} : FitsCost d h x → cnorm x ≤ sExp (d*h)
  fits_lower {d h : ★ ℝ} {x : ★ ℂ} : FitsCost d h x → x ≠ 0 → sExp (-(d*h)) ≤ cnorm x

theorem book : ∀ᵂ M, Book M := by
  eventually M =>
  constructor <;> transfer
  · exact ⟨fun h => ⟨h.alg, h.deg, h.height⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  · intro x; exact Nat.cast_nonneg _
  · intro x; exact OAI.NumberTheory.Transcendence.Arith.height_nonneg _
  · intro x h
    exact Cost.one_le ⟨h, le_rfl, le_rfl⟩
  · exact Cost.zero
  · exact Cost.one
  · exact Cost.add
  · exact Cost.mul
  · exact Cost.neg
  · exact Cost.inv
  · exact fun h => h.map (starRingEnd ℂ)
  · intro z; exact Cost.intCast _
  · exact Cost.norm_le
  · exact Cost.le_norm

export Book (fits_iff deg_nonneg height_nonneg one_le_deg fits_zero fits_one
  fits_add fits_mul fits_neg fits_inv fits_star fits_int fits_upper fits_lower)

variable [M : World] [Arith M] [Book M]
variable {d h d' h' : ★ ℝ} {x y : ★ ℂ} {l : Tier}

theorem fits_mono (hx : FitsCost d h x) (hd : d ≤ d') (hh : h ≤ h') : FitsCost d' h' x := by
  rw [fits_iff] at *
  exact ⟨hx.1,hx.2.1.trans hd,hx.2.2.trans hh⟩

namespace Paid

theorem fits (hx : Paid l x) : FitsCost (ReturnEstimates.deg x) (ReturnEstimates.height x) x :=
  fits_iff.mpr ⟨hx.alg, le_rfl, le_rfl⟩

theorem of_fits (hx : FitsCost d h x) (hd : l.wide d) (hh : l.high h) (g : Sound l) :
    Paid l x := by
  obtain ⟨h1,h2,h3⟩ := fits_iff.mp hx
  exact ⟨h1,g.wide.lower hd (deg_nonneg _) h2,g.high.lower hh (height_nonneg _) h3⟩

theorem zero (g : Sound l) : Paid l 0 := of_fits fits_zero g.wide.one g.high.zero g

theorem one (g : Sound l) : Paid l 1 := of_fits fits_one g.wide.one g.high.zero g

theorem add (hx : Paid l x) (hy : Paid l y) (g : Sound l) : Paid l (x+y) :=
  of_fits (fits_add hx.fits hy.fits) (g.mul hx.deg hy.deg (deg_nonneg _))
    (g.high.add g.high.one (g.high.add hx.height hy.height)) g

theorem mul (hx : Paid l x) (hy : Paid l y) (g : Sound l) : Paid l (x*y) :=
  of_fits (fits_mul hx.fits hy.fits) (g.mul hx.deg hy.deg (deg_nonneg _))
    (g.high.add hx.height hy.height) g

theorem neg (hx : Paid l x) (g : Sound l) : Paid l (-x) :=
  of_fits (fits_neg hx.fits) hx.deg hx.height g

theorem inv (hx : Paid l x) (g : Sound l) : Paid l x⁻¹ :=
  of_fits (fits_inv hx.fits) hx.deg hx.height g

theorem star (hx : Paid l x) (g : Sound l) : Paid l (star x) :=
  of_fits (fits_star hx.fits) hx.deg hx.height g

theorem sub (hx : Paid l x) (hy : Paid l y) (g : Sound l) : Paid l (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add (hy.neg g) g

theorem div (hx : Paid l x) (hy : Paid l y) (g : Sound l) : Paid l (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv g) g

end Paid

def Sound.field (g : Sound l) : IntermediateField ℚ (★ ℂ) := by
  let S : Subfield (★ ℂ) := {
    carrier := {x | Paid l x}
    zero_mem' := Paid.zero g
    one_mem' := Paid.one g
    add_mem' := fun hx hy => Paid.add hx hy g
    mul_mem' := fun hx hy => Paid.mul hx hy g
    neg_mem' := fun hx => Paid.neg hx g
    inv_mem' := fun _ hx => Paid.inv hx g }
  exact S.toIntermediateField (SubfieldClass.ratCast_mem S)

theorem Sound.mem_field (g : Sound l) : x ∈ g.field ↔ Paid l x := Iff.rfl

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
