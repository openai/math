module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DepthTest.DepthCompare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DepthTest.DepthPull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Probe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsogenyLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.AFExact

/-!
# Window readings for depth tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open FundamentalCurve

variable {R S : Arith}


namespace DepthTest

/-- Compute lower depth and stabilization by window readings. -/
structure Readings (d : R.DepthTest) (a : ℝ → R.C → ℝ) : Prop where
  read t : IsReading (a t)
  spectator t : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Spectator (a t)
  lower u r : d.Lower u r ↔ rkArrow (a r) u.f = 0
  upper u {r : ℝ} : 0 ≤ r → (d.Upper u r ↔ ∀ t, a t u.loss ≤ a r u.loss)

namespace Readings

variable {a : ℝ → R.C → ℝ} {d : R.DepthTest}

theorem pull {b : ℝ → S.C → ℝ} {e : S.DepthTest} (h : e.Readings b)
    (J : AddMap R S) (hs : ∀ t, _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Spectator (fun X => b t (J.c X))) :
    (e.pull J).Readings (fun t X => b t (J.c X)) where
  read t := (h.read t).precomp J.exactC.rightExact
  spectator := hs
  lower u r := by
    rw [pull_lower, h.lower, (h.read r).rk_precomp J.exactC.rightExact]
    rfl
  upper u {_} hr := by
    simp_rw [pull_upper, h.upper _ hr, fun t => (h.read t).iso (u.mapLoss J)]

variable (h : d.Readings a)
include h

theorem val_right (u : R.Isogeny) (t) (A : R.Bundle) :
    a t (u.withRight A).loss = a t u.loss * A.rank := by
  rw [(h.read t).iso (u.rightLoss A), h.spectator t, A.rank_eq_rk]


theorem rk_right (u : R.Isogeny) (t) (A : R.Bundle) :
    rkArrow (a t) (u.withRight A).f = rkArrow (a t) u.f * A.rank :=
  (A.rank_eq_rk).symm ▸ (h.spectator t).rkArrow_wr (h.read t) u.f A.obj

theorem depthSpectator : d.Spectator where
  lower hu A := (h.lower ..).mpr (by rw [h.rk_right, (h.lower ..).mp hu, zero_mul])
  of_lower pos hu := (h.lower ..).mpr (by
    rwa [h.lower, h.rk_right, mul_eq_zero, or_iff_left pos.ne'] at hu)
  upper hr hu A := (h.upper _ hr).mpr fun t => by
    rw [h.val_right, h.val_right]
    exact mul_le_mul_of_nonneg_right ((h.upper _ hr).mp hu t) (R.rank_nonneg _)
  of_upper hr pos hu := (h.upper _ hr).mpr fun t => by
    have := (h.upper _ hr).mp hu t
    rwa [h.val_right, h.val_right, mul_le_mul_iff_left₀ pos] at this

/-- The loss of a deep isogeny still has the full value on the window,
even after tensoring by any object. -/
theorem deep_tensor {u : R.Isogeny} {r} (hu : d.Lower u r) (X : R.C) :
    a r (u.loss ⊗ₒ X) = u.rank * a r X := by
  obtain ⟨Y,p,hy,hp⟩ := R.cover' X
  let : IsBundle Y := ⟨hy⟩
  have epi : (u.src.obj ◁ₐ p).Epic := (R.rightExact_left _).map_epic hp

  have eq : (u.src.obj ◁ₐ p) ≫ₐ (u.f ▷ₐ X) = (u.f ▷ₐ Y) ≫ₐ (u.tgt.obj ◁ₐ p) := by
    simp [tMap_seq_tMap]
  have tz : rkArrow (a r) ((tRight X).map u.f) = 0 := by
    apply le_antisymm _ ((h.read _).rk_nonneg _)
    rw [← (h.read _).rk_epic_seq epi]
    change rkArrow _ (_ ≫ₐ (u.f ▷ₐ X)) ≤ 0
    rw [eq]
    apply ((h.read _).rk_seq_le_left _ _).trans
    rw [(h.spectator _).rkArrow_wr (h.read _), (h.lower ..).mp hu, zero_mul]
  rw [← (h.read _).rk_precomp (R.rightExact_right _)] at tz
  have tz' : a r (u.tgt.obj ⊗ₒ X) = a r (u.loss ⊗ₒ X) := sub_eq_zero.mp tz
  rw [← tz', (h.spectator _).left (h.read _), Isogeny.rank, Bundle.rank_eq_rk]

end Readings
end DepthTest
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
