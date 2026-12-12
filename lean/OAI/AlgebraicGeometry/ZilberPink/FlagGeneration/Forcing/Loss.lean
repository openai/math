module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.FlagSystems
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# Plays

See FormalFlags.Tests (`Trial`) and §G6.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

namespace FlagCategory

variable {K : Type} [Field K] [CharZero K] (C : FlagCategory K)
  {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

structure FilteredOperator (m : ℤ) where
  op {I : Type} [DecidableEq I] [Fintype I] : C.FlagObject I → Op K I
  natural {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : C.FlagObject I} {Y : C.FlagObject J} {f} :
    X.Hom Y f → ∀ v, op Y (castA f *ᵥ v) = castA f *ᵥ op X v
  loss {I : Type} [DecidableEq I] [Fintype I] {X : C.FlagObject I} {F} :
    X.Test F → Loss m F (op X)

variable {C}

/-- Claim on all Plays: reduction at center respects any transverse flag. -/
def FlagObject.PreservesTransverse (X : C.FlagObject I) (F : ModuleFlag K I) : Prop :=
  ∀ m, ∀ T : C.FilteredOperator m, ∀ i, ∀ v ∈ F i,
    centerCoord (T.op X (PowerSeries.C ∘ v)) ∈ F (i-m)

def FlagObject.Frozen (X : C.FlagObject I) (b : ℤ) : Prop :=
  ∀ m ≤ b, ∀ T : C.FilteredOperator m, T.op X = 0

lemma FlagObject.exists_frozen (X : C.FlagObject I) : ∃ b, X.Frozen b := by
  obtain ⟨F, h, h'⟩ := X.playable
  have hg := (C.lr_good h).integral
  obtain ⟨i, hi⟩ := hg.top
  obtain ⟨j, hj⟩ := hg.bot
  refine ⟨i-j, fun m hm T => LinearMap.ext fun v => ?_⟩
  have hv := T.loss (X := X) ⟨h,h'⟩ i v (by rw [hi]; exact Submodule.mem_top)
  rwa [hg.bot_of_le hj (by omega), Submodule.mem_bot] at hv

/-- Induction on loss on a given object. -/
lemma FlagObject.loss_induction (X : C.FlagObject I) (p : ∀ m, C.FilteredOperator m → Prop)
    (zero : ∀ m, ∀ T : C.FilteredOperator m, T.op X = 0 → p m T)
    (step : ∀ m, (∀ T, p (m-1) T) → ∀ T, p m T) :
    ∀ m T, p m T := by
  obtain ⟨b, hb⟩ := X.exists_frozen
  have h (n : ℕ) (m) (hm : m ≤ b + n) : ∀ T, p m T := by
    induction n generalizing m with
    | zero => exact fun T => zero m T (hb m (by omega) T)
    | succ n ih => exact step m (ih _ (by omega))
  exact fun m => h (m-b).toNat m (by omega)

end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
