module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.WeightGauge

/-! Weight gauges: tweak the clock up to subpower; cancel shifts. -/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence Groups Matrix
open PeriodBounds MarkedSystems FormalFlags FlagGeneration

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {p : V → Prop} [Alcove p]
variable {i : Type} [Fintype i] [DecidableEq i]

section
variable {K : Type} [Field K] [Readout V K]

lemma Holds.unit_zpow {x : Kˣ} (a : Holds p x.val) (b : Holds p x⁻¹.val)
    (n : ℤ) : Holds p (x^n).val := by
  cases n with
  | ofNat n => simpa using a.pow n
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow,Units.val_pow_eq_pow_val]
    exact b.pow _

lemma Both.weight {x : Kˣ} (a : Holds p x.val) (b : Holds p x⁻¹.val)
    (d : i → ℤ) : Both p (weightDiag d x) := by
  constructor
  · rw [weightDiag_val]
    exact MaxEntry.diagonal (fun _ => a.unit_zpow b _)
  · rw [← map_inv,weightDiag_val]
    exact MaxEntry.diagonal (fun _ => b.unit_zpow (by rwa [inv_inv]) _)

end

lemma Matches.change_clock {x y : Vˣ} {F : ModuleFlag ℚ i} {D : GL i V} (h : Matches p x F D)
    (a : Holds p (x⁻¹*y).val) (b : Holds p (x⁻¹*y)⁻¹.val) : Matches p y F D := by
  obtain ⟨g,d,rfl,e⟩ := h
  refine ⟨_,_,rfl,e.trans (q := p) ?_⟩
  rw [GaugeClose,stamped,stamped,_root_.mul_inv_rev,_root_.mul_assoc,inv_mul_cancel_left,
    ← map_inv, ← _root_.map_mul]
  exact Both.weight a b d

lemma Matches.unshift {x : Vˣ} {g : GL i ℚ} {d : i → ℤ} {w : ℤ} {D : GL i V}
    (h : GaugeClose p D (stamped x g (fun a => w + d a))) :
    Matches p x
      ((framed g.val d).tensor (dualF (framed g.val d)))
      (glTens (D,glDual D)) := by
  have t := h.tens h.dual
  rw [← stamped.dual, ← stamped.tens] at t
  rw [dual_framed,tensor_framed]
  refine ⟨_,_,rfl,?_⟩
  convert t using 2
  funext z; simp only [Pi.neg_apply]; omega

end OAI.AlgebraicGeometry.ZilberPink.Availability
