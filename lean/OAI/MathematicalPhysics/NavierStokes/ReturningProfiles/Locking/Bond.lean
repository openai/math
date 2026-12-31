module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantControls
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.EchoTheory

/-!
# Transporting the slot comparison through an entire film

Take a film from each of two actual histories. `MovieBond` says their
secant, assigned length `σ`, can be probed up to unit length *with the
same third film working at every knot*. This common choice is useful
in residual renewal, where we want to subtract a known long-chord
estimate before pricing very many short time steps.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open PhysicalCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField ReturningProfiles StableCascade.Calendar Set

variable [Scale] [Params] [Calendar] [Almanac] [Markers] [Cinema]

structure Sec.Screen (P : Sec) (i : ℕ) (f : Fork → Film) : Prop where
  paid (b) : Cinema.paid i (f b)
  movie {a} : a ≤ maxAge → P.Movie i a f
  affine {a j} : a ≤ maxAge → j < K i →
    CtrlAffine i a j P.t (fun b => (f b).raw a j)

/-- Extrapolatable secant, from `f₀` to `f₁`. -/
structure MovieBond (i : ℕ) (σ : ℝ) (f₁ f₀ : Film) : Prop where
  pos : 0 < σ
  le : σ ≤ 1
  extend {L} : L ∈ Icc σ 1 → ∃ (P : Sec) (f : Fork → Film),
    P.Fine i σ L ∧ f (.tip .fst) = f₁ ∧ f .base = f₀ ∧
    (L = σ → f (.tip .snd) = f (.tip .fst)) ∧ P.Screen i f

variable {i a j : ℕ}

lemma Sec.Screen.roll {P : Sec} {f : Fork → Film}
    (s : P.Screen i f) (b : Fork) (ha : a ≤ maxAge) :
    Roll i a (f b) :=
  ⟨s.paid b, ha⟩

lemma MovieBond.probe {σ ε : ℝ} {f₁ f₀ : Film}
    (h : MovieBond i σ f₁ f₀) (low : 0 ≤ ε) (high : ε ≤ 1) :
    ∃ (L : ℝ) (P : Sec) (f₂ : Film),
      P.Probe σ L ε (Fork.triple f₀ f₁ f₂) ∧
      P.Screen i (Fork.triple f₀ f₁ f₂) := by
  obtain ⟨P, f, p, rfl, rfl, e, s⟩ :=
    h.extend ⟨le_max_left σ ε, max_le h.le high⟩
  refine ⟨max σ ε, P, f (.tip .snd), ?_⟩
  rw [Fork.triple_eta]
  exact ⟨⟨p.toShort, le_max_right .., low,
    (max_choice σ ε).symm.imp_right fun h => ⟨h, e h⟩⟩, s⟩

lemma Sec.Screen.exposed {P : Sec} {f : Fork → Film}
    (s : P.Screen i f) (ha : a ≤ maxAge) (hj : j ≤ K i) :
    Echo.Exposed i a j P (fun b => f b a j) :=
  ⟨(s.movie ha).node hj, fun b => (s.roll b ha).seen hj⟩

lemma MovieBond.bond {σ : ℝ} {f₁ f₀ : Film}
    (h : MovieBond i σ f₁ f₀) (ha : a ≤ maxAge) (hj : j ≤ K i) :
    Echo.Bond i a j σ (f₁ a j) (f₀ a j) := by
  refine ⟨h.pos, h.le, fun hl => ?_⟩
  obtain ⟨P, f, s, rfl, rfl, _, screen⟩ := h.extend hl
  exact ⟨P, fun b => f b a j, s, rfl, rfl, screen.exposed ha hj⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
