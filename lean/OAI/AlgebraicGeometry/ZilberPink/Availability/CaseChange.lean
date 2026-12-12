module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.CaseOps

/-! Change of Betti basis. -/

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

lemma change_back (X : Case i) (g : GL i (★ℝ)) :
    (X.changeBy g).changeBy g⁻¹ = X := by
  apply Case.ext
  · simp only [changeBy, ← push_mul, map_inv, Units.inv_mul, push_one]
  · simp only [changeBy, ← push_mul, map_inv, Units.inv_mul, push_one]
  · simp [changeBy]

variable [Giant k]

lemma carries_change (X : Case i) (g : GL i (★ℝ)) :
    X.Carries k (X.changeBy g) g.val :=
  ⟨Maps.to_push,Maps.to_push,ComparisonGauge.iff.mpr ⟨1, MaxEntry.one, by rw [Matrix.mul_one]; rfl⟩⟩

lemma carries_back (X : Case i) (g : GL i (★ℝ)) :
    (X.changeBy g).Carries k X g⁻¹.val := by
  simpa only [change_back] using carries_change (k := k) (X.changeBy g) g⁻¹

lemma Carries.smul {f} (h : X.Carries k Y f) (c : ★ℝ) (hc : Holds (Subpower k) c) :
    X.Carries k Y (c • f) := by
  have e : (c • f).map cxMap = cxMap c • f.map cxMap := Matrix.ext fun _ _ => map_mul cxMap _ _
  refine ⟨by rw [e]; exact h.active.smul _, by rw [e]; exact h.dormant.smul _,?_⟩
  rw [ComparisonGauge, Matrix.mul_smul, Matrix.smul_mul]
  exact h.gauge.entry.smul hc

lemma into_change (X : Case i) (gap : Gap k (swell k β))
    {g : GL i (★ℝ)} (cheap : Both (Subpower k) g) :
    X.Into k β (X.changeBy g) g.val :=
  ⟨cheap.val,⟨_,Split.forward _ (cxGL g),cheap.cx.back.relax (.trans gap.subpower .poly)⟩,
    ⟨_,Split.forward _ (cxGL g),cheap.cx.back.relax .poly⟩,
    (carries_change _ _).gauge,_,g.inv_mul,(carries_back _ _).gauge⟩

lemma onto_back (X : Case i) (gap : Gap k (swell k β))
    {g : GL i (★ℝ)} (cheap : Both (Subpower k) g) :
    (X.changeBy g).Onto k β X g⁻¹.val := by
  refine ⟨cheap.back,⟨(cxGL g).val, ?_,cheap.cx.val.relax (.trans gap.subpower .poly)⟩,
    ⟨(cxGL g).val, ?_,cheap.cx.val.relax .poly⟩,
    (carries_back _ _).gauge,_,g.inv_mul,(carries_change _ _).gauge⟩
  all_goals
    rw [show g⁻¹.val.map cxMap = (cxGL g)⁻¹.val by rw [← map_inv]; rfl]
    exact Split.forward _ _

end Case

end OAI.AlgebraicGeometry.ZilberPink.Availability
