module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.SeedClosure

/-! Properties of all powered sails. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence Groups OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Smooth
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

structure Regular (x : Smooth n) : Prop where
  positive : x.B.Positive x.F
  integral : ∃ g : GL n ℤ_[2], GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) g = x.m

def moveZ (x : Smooth n) : GL n ℤ_[2] :=
  Classical.epsilon fun g => GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) g = x.m

variable {x : Smooth n} {y : Smooth m}

lemma Regular.move (h : x.Regular) :
    GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) x.moveZ = x.m :=
  Classical.epsilon_spec h.integral

lemma Regular.unit : (unit n).Regular :=
  ⟨(OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.unit n).positive, 1, map_one _⟩

lemma Regular.tensor (h : x.Regular) (i : y.Regular) : (x.tensor y).Regular :=
  ⟨h.positive.tensor i.positive, glTens (x.moveZ, y.moveZ), by
    rw [map_glTens,h.move,i.move]; rfl⟩

lemma Regular.sum (h : x.Regular) (i : y.Regular) : (x.sum y).Regular :=
  ⟨h.positive.sum i.positive, glSum (x.moveZ, y.moveZ), by
    rw [map_glSum,h.move,i.move]; rfl⟩

lemma Regular.dual (h : x.Regular) : x.dual.Regular :=
  ⟨h.positive.dual, glDual x.moveZ, by rw [map_glDual,h.move]; rfl⟩

end Smooth

namespace Scale
open Nonstandard

lemma regular_borne [Tangent.Current] :
    ∀ᵂ M, ∀ {S : Scale} {n : ★ FI} {f : Fl n} {x : S.PhaseSection n},
      S.Rooted f → S.SeedSection f x →
      ∀ v, ☆((⬡(x v)).Regular) := by
  eventually M =>
  rintro S n f x rf ⟨a, _, h⟩ v
  obtain ⟨d, _, rd⟩ := rf.ready
  specialize h v
  transfer [h, rd]
  obtain ⟨_, rfl⟩ := h
  exact ⟨rd.good.positive _, rd.good.integral _ _ _⟩

lemma regular_powered [Tangent.Current] :
    ∀ᵂ M, ∀ {S : Scale} {n : ★ FI} {x : S.PhaseSection n},
      S.Powered x → ∀ v, ☆((⬡(x v)).Regular) := by
  eventually M =>
  intro S n x h v
  induction h with
  | unit => transfer; exact Smooth.Regular.unit
  | atom r x y =>
    have h := ‡regular_borne r x v
    have i := ‡regular_borne r y v
    transfer [h,i]
    exact h.tensor i.dual
  | sum _ _ h i => transfer [h,i]; exact h.sum i
  | tensor _ _ h i => transfer [h,i]; exact h.tensor i
  | dual _ h => transfer [h]; exact h.dual
end Scale

end OAI.AlgebraicGeometry.ZilberPink.Transport
