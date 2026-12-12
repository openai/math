module

public import OAI.NumberTheory.Transcendence.Groups.WeightedBasis
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Reading a grading by its value at two

A convenient interface for externalizing Hodge flags without externalizing
mixed Hodge structures — just one matrix. Will let us get reasonably
conditioned frames in §L8.

Uses/adapts Groups.{WeightedBasis, Hodge.Growth, Arith.Finiteness.Tensor}.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Function OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems.FormalFlags FlagInterpolation

variable {K : Type} [Field K] [CharZero K]
variable {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

def twoU : Kˣ := Units.mk0 2 (by norm_num)

lemma twoU_val : (twoU : Kˣ).val = 2 := rfl

lemma twoU_power (n : ℤ) : ((twoU : Kˣ)^n).val = ((2^n : ℚ) : K) := by
  rw [Units.val_zpow_eq_zpow_val, twoU_val]
  rw [Rat.cast_zpow, Rat.cast_ofNat]

def DiagonalGrading (H : GL i K) (g : GL i K) (p : i → ℤ) : Prop :=
  H = weightedBasisHom p g twoU

def Casts (H : GL i K) (m : ℕ) : Prop :=
  ∃ (g : GL i K) (p : i → ℤ), DiagonalGrading H g p ∧ InScale m p

/-- Dormant flag. -/
def quiescent (H : GL i K) : Tape K i :=
  Classical.epsilon fun F => ∃ g p, DiagonalGrading H g p ∧ F = framed g.val p

variable {X g : GL i K} {Y h : GL j K}
variable {p : i → ℤ} {q : j → ℤ} {m n : ℕ}

omit [CharZero K] in
lemma shows_framed (g : GL i K) (p : i → ℤ) :
    Shows (framed g.val p) p g.val :=
  ⟨g.isUnit, rfl⟩

lemma DiagonalGrading.zoom (hx : DiagonalGrading X g p) (hy : DiagonalGrading Y h q)
    (f : Matrix j i K) (r : j) (c : i) :
    (h⁻¹.val * (Y.val * f * X⁻¹.val) * g.val) r c =
      ((2^ (q r - p c) : ℚ) : K) * (h⁻¹.val * f * g.val) r c := by
  have l : h⁻¹ * Y = weightDiag q twoU * h⁻¹ := by
    rw [show Y = _ from hy, weightedBasisHom_apply]
    group
  have r' : X⁻¹ * g = g * weightDiag p twoU⁻¹ := by
    rw [show X = _ from hx, weightedBasisHom_apply, map_inv]
    group
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, l, Matrix.mul_assoc,
    ← Units.val_mul, r']
  simp only [Units.val_mul, weightDiag_val, ← Matrix.mul_assoc]
  rw [mul_diagonal, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul]
  rw [← twoU_power, sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg, _root_.inv_zpow,
    Units.val_mul, Matrix.mul_assoc]
  ring

lemma DiagonalGrading.maps (hx : DiagonalGrading X g p) (hy : DiagonalGrading Y h q)
    {f : Matrix j i K} (e : f * X.val = Y.val * f) :
    Maps (framed g.val p) (framed h.val q) f := by
  rw [(shows_framed ..).maps_iff (shows_framed ..), ← Matrix.coe_units_inv]
  intro r c hr
  have t := hx.zoom hy f r c
  rw [← e, Matrix.mul_assoc f, Units.mul_inv, Matrix.mul_one] at t
  by_contra hn
  have eq : ((2^(q r-p c) : ℚ) : K) = 1 := mul_right_cancel₀ hn (by rw [← t, one_mul])
  rw [← Rat.cast_one (α := K), Rat.cast_inj] at eq
  have hlt := zpow_right_strictMono₀ (by decide : (1 : ℚ) < 2) hr
  simp [eq] at hlt

lemma DiagonalGrading.le {g' : GL i K} {p' : i → ℤ} (hx : DiagonalGrading X g p) (hy : DiagonalGrading X g' p') :
    framed g.val p ≤ framed g'.val p' :=
  maps_one_iff.mp (hx.maps hy (by simp))

lemma DiagonalGrading.read (hx : DiagonalGrading X g p) : quiescent X = framed g.val p := by
  have : ∃ g' p', DiagonalGrading X g' p' ∧ quiescent X = framed g'.val p' :=
    Classical.epsilon_spec (p := fun F => ∃ g' p', DiagonalGrading X g' p' ∧ F = framed g'.val p') ⟨_,g,p,hx,rfl⟩
  obtain ⟨_,_,hy,e⟩ := this
  exact e.trans (le_antisymm (hy.le hx) (hx.le hy))

namespace Casts

lemma maps (hx : Casts X m) (hy : Casts Y n)
    {f : Matrix j i K} (e : f * X.val = Y.val * f) :
    Maps (quiescent X) (quiescent Y) f := by
  obtain ⟨_,_,hx,_⟩ := hx
  obtain ⟨_,_,hy,_⟩ := hy
  rw [hx.read,hy.read]
  exact hx.maps hy e

lemma fits (hx : Casts X m) : Fits m (quiescent X) := by
  obtain ⟨g,p,h,s⟩ := hx
  rw [h.read]
  exact (shows_framed ..).fits_iff.mpr s

lemma mono (hx : Casts X m) (hle : m ≤ n) : Casts X n := by
  obtain ⟨g,p,h,s⟩ := hx
  exact ⟨g,p,h,fun i => by have := s i; omega⟩

lemma of_inj (hy : Casts Y m) {f : Matrix j i K} (e : f * X.val = Y.val * f)
    (hi : Injective f.mulVec) : Casts X m := by
  obtain ⟨h,q,hy,hq⟩ := hy
  let F := h⁻¹.val * f
  have a : F * X.val = (weightDiag q twoU).val * F := by
    unfold F
    rw [Matrix.mul_assoc, e, show Y = _ from hy, weightedBasisHom_apply]
    simp [← Matrix.mul_assoc]
  obtain ⟨k,u,hu⟩ := minj_exists_rows_unit (minj_mul (minj_gl h⁻¹) hi)
  refine ⟨u⁻¹,q ∘ k,?_, fun i => hq (k i)⟩

  rw [DiagonalGrading, weightedBasisHom_apply, inv_inv, _root_.mul_assoc, eq_inv_mul_iff_mul_eq]
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, hu, weightDiag_val]
  rw [weightDiag_val] at a
  ext r c
  have := congr_fun (congr_fun a (k r)) c
  rw [diagonal_mul] at this ⊢
  exact this

end Casts
end OAI.AlgebraicGeometry.ZilberPink.Availability
