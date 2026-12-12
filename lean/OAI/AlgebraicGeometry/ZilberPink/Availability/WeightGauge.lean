module

import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison
public import OAI.AlgebraicGeometry.ZilberPink.Availability.RationalGauge
public import OAI.AlgebraicGeometry.ZilberPink.Availability.TensorGrading
import OAI.AlgebraicGeometry.ZilberPink.Availability.FlagRetract

/-!
# Weight gauges

Convention: the descending flag here uses degree **minus** weight.
The parameter x is intended to be sqrt(k) at scale k.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]

variable {p q r : V → Prop}
variable {i j k l : Type}
variable [Fintype i] [DecidableEq i]
variable [Fintype j] [DecidableEq j]
variable [Fintype k] [DecidableEq k]
variable [Fintype l] [DecidableEq l]

open PeriodBounds
open FlagInterpolation MarkedSystems.FormalFlags FlagGeneration

/-- Weight gauge for a chosen rational frame. -/
def stamped (x : Vˣ) (g : GL i ℚ) (d : i → ℤ) : GL i V :=
  GeneralLinearGroup.map (Rat.castHom V) g * weightDiag d x

def Matches (p : V → Prop) (x : Vˣ) (F : ModuleFlag ℚ i) (D : GL i V) : Prop :=
  ∃ g d, F = framed g.val d ∧ GaugeClose p D (stamped x g d)

namespace stamped

variable (x : Vˣ)
variable (g : GL i ℚ) (d : i → ℤ)
variable (h : GL j ℚ) (e : j → ℤ)

lemma one : stamped x 1 d = weightDiag d x := by simp [stamped]

lemma sum :
    stamped x (glSum (g,h)) (Sum.elim d e) = glSum (stamped x g d, stamped x h e) := by
  rw [stamped, weightDiag_sum, map_glSum, ← map_mul]
  rfl

lemma tens :
    stamped x (glTens (g,h)) (fun t => d t.1 + e t.2) =
      glTens (stamped x g d, stamped x h e) := by
  rw [stamped, weightDiag_tens, map_glTens, ← map_mul]
  rfl

lemma dual :
    stamped x (glDual g) (-d) = glDual (stamped x g d) := by
  rw [stamped, weightDiag_dual, map_glDual, ← map_mul]
  rfl

variable {g d h e x}

lemma gaze [Alcove p] (hx : 1 ≤ x.val) {f : Matrix j i ℚ}
    (hf : Maps (framed g.val d) (framed h.val e) f) :
    ComparisonGauge p (stamped x g d) (stamped x h e) (f.map (Rat.castHom V)) := by
  rw [(shows_framed ..).maps_iff (shows_framed ..), ← Matrix.coe_units_inv] at hf
  let b := h⁻¹.val * f * g.val
  let s := Rat.castHom V
  have eq :
      (stamped x h e)⁻¹.val * f.map s * (stamped x g d).val =
      (weightDiag e x⁻¹).val * b.map s * (weightDiag d x).val := by
    unfold stamped b
    rw [_root_.mul_inv_rev, ← map_inv, ← map_inv, Units.val_mul, Units.val_mul,
      Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    rfl
  rw [ComparisonGauge,eq, weightDiag_val, weightDiag_val]
  intro r c
  rw [mul_diagonal,diagonal_mul,map_apply]
  by_cases w : e r - d c < 0
  · rw [show b r c = 0 from hf w,map_zero,mul_zero,zero_mul]
    exact Holds.zero
  rw [mul_comm _ (s _), _root_.mul_assoc]
  apply (show Holds p (s (b r c)) from OnRat.rat _).mul (q := p)
  rw [← Units.val_mul,_root_.inv_zpow, ← _root_.zpow_neg, ← _root_.zpow_add,
    Units.val_zpow_eq_zpow_val]
  refine Holds.of_le (OneCut.one (p := p)) ?_
  rw [abv_self, abs_of_pos (zpow_pos (lt_of_lt_of_le zero_lt_one hx) _)]
  exact zpow_le_one_of_nonpos₀ hx (by omega)

end stamped

lemma matches_framed [Alcove p] (x : Vˣ) (g : GL i ℚ) (d : i → ℤ) :
    Matches p x (framed g.val d) (stamped x g d) := ⟨_,_,rfl,.refl _⟩

lemma matches_std [Alcove p] (x : Vˣ) (d : i → ℤ) :
    Matches p x (FlagInterpolation.std d) (weightDiag d x) := by
  have : Matches p x (push 1 (FlagInterpolation.std d)) (stamped x 1 d) := matches_framed x 1 d
  rwa [push_one,stamped.one] at this

lemma exists_matches [Alcove p] (x : Vˣ) {F : ModuleFlag ℚ i} (h : F.Good) :
    ∃ D, Matches p x F D := by
  obtain ⟨_,_,rfl⟩ := h.exists_framed
  exact ⟨_, matches_framed ..⟩

namespace Matches

variable {x : Vˣ}
variable {F : ModuleFlag ℚ i} {G : ModuleFlag ℚ j}
variable {D D' : GL i V} {E : GL j V}

lemma good (a : Matches p x F D) : F.Good := by
  obtain ⟨_,_,rfl,_⟩ := a
  exact ModuleFlag.frame_good (Units.isUnit _) _

lemma dual (a : Matches p x F D) : Matches p x (dualF F) (glDual D) := by
  obtain ⟨_,_,rfl,h⟩ := a
  exact ⟨_,_,dual_framed .., by rw [stamped.dual]; exact h.dual⟩

variable [Alcove p]

lemma congr (a : Matches p x F D) (h : GaugeClose p D D') :
    Matches p x F D' := by
  obtain ⟨_,_,rfl,l⟩ := a
  exact ⟨_,_,rfl,h.symm.trans l⟩

lemma sum (a : Matches p x F D) (b : Matches p x G E) :
    Matches p x (F.plus G) (glSum (D,E)) := by
  obtain ⟨_,_,rfl,h⟩ := a
  obtain ⟨_,_,rfl,g⟩ := b
  exact ⟨_,_,plus_framed .., by rw [stamped.sum]; exact h.sum g⟩

lemma tens (a : Matches p x F D) (b : Matches p x G E) :
    Matches p x (F.tensor G) (glTens (D,E)) := by
  obtain ⟨_,_,rfl,h⟩ := a
  obtain ⟨_,_,rfl,g⟩ := b
  exact ⟨_,_,tensor_framed .., by rw [stamped.tens]; exact h.tens g⟩

variable {f : Matrix j i ℚ}

lemma gaze (a : Matches p x F D) (b : Matches p x G E)
    (hx : 1 ≤ x.val) (hf : Maps F G f) :
    ComparisonGauge p D E (f.map (Rat.castHom V)) := by
  obtain ⟨_,_,rfl,h⟩ := a
  obtain ⟨_,_,rfl,g⟩ := b
  have t := (g.symm.gaze.mul (stamped.gaze (p := p) hx hf)).mul h.gaze
  rwa [Matrix.one_mul,Matrix.mul_one] at t

lemma like (a : Matches p x F D) (b : Matches p x F D') (hx : 1 ≤ x.val) :
    GaugeClose p D D' := by
  rw [GaugeClose.iff, ← Matrix.map_one (Rat.castHom V) (map_zero _) (map_one _)]
  exact ⟨a.gaze b hx Maps.one, b.gaze a hx Maps.one⟩

lemma inherit (a : Matches p x F D) (b : Matches p x G E)
    (hx : 1 ≤ x.val) (hf : G.comap f = F) :
    Inherit p D E (f.map (Rat.castHom V)) := by
  obtain ⟨r,s⟩ := split_comap a.good b.good hf
  refine ⟨a.gaze b hx s.maps, _, ?_, b.gaze a hx s.retract⟩
  rw [← Matrix.map_mul, s.left, Matrix.map_one _ (map_zero _) (map_one _)]

lemma descend (a : Matches p x F D) (b : Matches p x G E)
    (hx : 1 ≤ x.val) (hf : F.map f = G) :
    Descend p D E (f.map (Rat.castHom V)) := by
  obtain ⟨r,s⟩ := split_map a.good b.good hf
  refine ⟨a.gaze b hx s.retract, _, ?_, b.gaze a hx s.maps⟩
  rw [← Matrix.map_mul, s.left, Matrix.map_one _ (map_zero _) (map_one _)]

end Matches
end OAI.AlgebraicGeometry.ZilberPink.Availability
