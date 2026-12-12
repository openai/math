module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.CaseChange

/-! Scalar multiplication of case tests. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

variable [M : World] [Arith M]
variable {i j t : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]
  [DecidableEq t] [Fintype t]
variable {k β : ★ℝ}
variable {X : Case i} {Y : Case j} {Z : Case t} {m n v : ℕ}

namespace Case

variable {f : Matrix j i (★ℝ)} {g : Matrix i j (★ℝ)}

lemma Carries.split (h : X.Carries k Y f) (r : Y.Carries k X g)
    (e : MaxEntry (Subpower k) f) (c : MaxEntry (Subpower k) g)
    (gap : Gap k (swell k β)) (t : g * f = 1) :
    X.Into k β Y f ∧ Y.Onto k β X g := by
  have p : g.map cxMap * f.map cxMap = 1 := by
    rw [← Matrix.map_mul,t,Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨⟨e, ⟨_,⟨p,h.active,r.active⟩, c.cx.relax (.trans gap.subpower .poly)⟩,
    ⟨_,⟨p,h.dormant,r.dormant⟩,c.cx.relax .poly⟩,h.gauge,_,t,r.gauge⟩,
    c, ⟨_,⟨p,h.active,r.active⟩,e.cx.relax (.trans gap.subpower .poly)⟩,
    ⟨_,⟨p,h.dormant,r.dormant⟩,e.cx.relax .poly⟩,r.gauge,_,t,h.gauge⟩

variable [Giant k]

lemma carries_one (X : Case i) : X.Carries k X 1 := by
  refine ⟨?_,?_,ComparisonGauge.id⟩ <;> rw [Matrix.map_one _ (map_zero _) (map_one _)] <;> exact Maps.one

lemma nat_one (X : Case i) (gap : Gap k (swell k β)) {n : ℕ} (hn : n ≠ 0) :
    X.Into k β X (n • 1) ∧ X.Onto k β X (n • 1) := by
  have hp : (n : ★ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have e : Holds (Subpower k) (n : ★ℝ) := (Limited.natCast n).abs.subpower gap.lower
  have d : Holds (Subpower k) (n : ★ℝ)⁻¹ := by
    change Subpower k |(n:★ℝ)⁻¹|
    simpa only [Rat.cast_inv,Rat.cast_natCast] using (Limited.ratCast (n : ℚ)⁻¹).abs.subpower gap.lower
  have c := (carries_one X).smul _ e
  have a := (carries_one X).smul _ d
  rw [← Nat.cast_smul_eq_nsmul (★ℝ)]
  have one : MaxEntry (Subpower k) (1 : Matrix i i (★ℝ)) := MaxEntry.one
  exact ⟨(c.split a (one.smul e) (one.smul d) gap (by
      rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ hp,one_smul])).1,
    (a.split c (one.smul d) (one.smul e) gap (by
      rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ hp,one_smul])).2⟩

variable [Giant (swell k β)]

lemma Into.nat (h : X.Into k β Y f) (gap : Gap k (swell k β)) {n : ℕ} (hn : n ≠ 0) :
    X.Into k β Y (n • f) := by
  simpa only [Matrix.mul_smul,Matrix.mul_one] using h.mul (nat_one X gap hn).1

lemma Onto.nat (h : X.Onto k β Y f) (gap : Gap k (swell k β)) {n : ℕ} (hn : n ≠ 0) :
    X.Onto k β Y (n • f) := by
  simpa only [Matrix.mul_smul,Matrix.mul_one] using h.mul (nat_one X gap hn).2

end Case
end OAI.AlgebraicGeometry.ZilberPink.Availability
