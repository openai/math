module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Derivations
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Rank
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorEvaluation
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix

/-!
# Turning Jet.Rank into internal rank
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

open Module

lemma compatible (X : SystemData) (e : TensorExpr) {C : Matrix (e.idx X.X.n) (e.idx X.X.n) ℤ}
    (h : MumfordTate.Intertwines X.X.n e C) : Compat (X.tensorSystem e) C := by
  intro y z
  change X.i → ℂ at y z
  change (X.X.ω.act e).atVec y z * C.map (Int.cast : ℤ → ℂ) =
    C.map _ * (X.X.ω.act e).atVec y z
  rw [Form.act_atVec]
  refine Matrix.ext_of_mulVec_single (fun i => ?_)
  erw [← mulVec_mulVec, ← mulVec_mulVec]
  exact (act_pulse h _ _).symm

lemma strong_of_test (l : Bridges) : ∀ᵂ M, ∀ {X : InternalSystem}, ☆(X.X.Good) → LimitedSize X →
    Jet.Rank X → ∀ {i}, StdArity i →
      ∀ {u e G h x π j r D y s t v w}, Jet.Test X u e G h i x π j r D y s t v w →
      ∀ {C : Jet.ZEnd X e}, Poly u (mnorm C) → ☆(MumfordTate.Intertwines X.X.n e C ∧ t = act C s) →
      ∀ {f : Selector (X.track e) i}, ☆(s = x ∘ f) →
      ∀ {θ}, Captures (.tiny u) θ x →
        (h : ★ ℕ) ≤ ☆(finrank ℂ (played (X.tensorSystem e) π f θ C x)) := by
  eventually M =>
  intro X g sm rank i hi u e G h x π j r D y s t v w a C poly eq f ef θ cap
  obtain ⟨A,ha⟩ := ‡exists_tensorConnection (f := RingHom.id _) sm g
    (fun _ _ _ _ => ⟨_,rfl⟩) (x := y) (fun _ => ⟨_,rfl⟩) a.stock
  have := ‡finite_track sm g a.stock
  obtain ⟨L,z,k⟩ := rank a ha
  have b := (‡tensorConnection_iff_baseConnection _ _ _ _ _).mp ha
  obtain ⟨p,pe⟩ : ∃ p : Selector (X.tensorSystem e).index i, ☆(π = p) := by
    transfer; exact ⟨_,rfl⟩
  have sEq : asVec ℂ _ s = see f x := by
    unfold see; lin_transfer [ef]; exact id
  have tEq : asVec ℂ _ t = lift C *ᵥ see f x := by
    rw [← sEq]; unfold lift; lin_transfer [eq]; exact fun h => h.2
  rw [sEq] at k
  rw [tEq] at z
  have hh := ‡(play_many l) b hi a.scale cap p f
    (by have proj := a.projected; transfer [proj,pe]; exact pe ▸ proj)
    poly (by transfer [eq]; exact compatible X e eq.1) L z k
  transfer [hh,pe]; subst π; exact hh

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
