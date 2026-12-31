module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecoveryDefinition

/-!
# Localization interface

The cascade test `Transfers` is established in Construction. For the
stable first singularities it produces, see Launch.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Set
open scoped FastVector

/-- Qualitative decay for the finite seed and its components. -/
def HigherDecay (v : R3 → R3) : Prop :=
  ∀ k, ∃ D : ℝ, ∀ x, JetBoundAt k 1 (PhysicalRecovery.d x) v x (D / PhysicalRecovery.d x ^ 2)

open scoped ContDiff in
theorem HigherDecay.smooth {v} (h : HigherDecay v) : ContDiff ℝ ∞ v := by
  refine contDiff_infty.mpr fun k => ?_
  obtain ⟨_, hd⟩ := h k
  exact contDiff_iff_contDiffAt.mpr fun x => (hd x).smooth

namespace Certificate

/-- Seed data and closeness in a uniform jet neighborhood. -/
structure Seed where
  a : R3 → R3
  ρ : ℝ

def Seed.Accepts (s : Seed) (k : ℕ) (f : R3 → R3) : Prop :=
  JetBoundOn k 1 1 (f - s.a) univ s.ρ

structure Seed.Good (s : Seed) (p : PhysicalRecovery.Param) : Prop where
  pos : 0 < s.ρ
  sol : ∀ x, coordDivergence s.a x = 0
  decay : HigherDecay s.a
  start : ∀ f, s.Accepts p.k f → p.Start f

end Certificate

/-- A successful transfer. We ask for a lower bound on speed rather than gradient.
The upper bound is stated directly, without an explicit cover by scale regions. -/
structure GoodStep (p : PhysicalRecovery.Param) (life : EReal) (v : ℝ → R3 → R3) (e e' : Epoch) : Prop where
  nonneg : 0 ≤ e.t
  shrinks : e'.f.l ≤ e.f.l / 2
  center : dist e'.f.c e.f.c ≤ p.B ^ 3 * e.f.l
  time : e'.t - e.t ∈ Icc (e.f.l ^ 2 / 2) (2 * e.f.l ^ 2)
  reached : (e'.t : EReal) < life
  speed : ∀ t ∈ Icc e.t e'.t, ∀ x, ‖v t x‖ ≤ p.Q / p.weightRadius e x
  lower : ∃ t ∈ Icc e.t e'.t, ∃ x, 1 / (p.Q * e.f.l) ≤ ‖v t x‖

/-- Successful transfers through arbitrarily many epochs. -/
structure Steps (p : PhysicalRecovery.Param) (life : EReal) (v : ℝ → R3 → R3) (e : ℕ → Epoch) : Prop where
  initial : e 0 = .initial
  step : ∀ q, GoodStep p life v (e q) (e (q + 1))

/-- A cascade test: start near a fixed seed; even allow a small drift
(as needed for jump stability). Get the whole sequence of successful
transfers. Unlike the TR criterion in Paper IV this is stated after
continuation within individual epochs. -/
def Transfers : Prop :=
  ∃ (p : PhysicalRecovery.Param) (seed : Certificate.Seed), seed.Good p ∧
    ∃ σ > 0, ∀ life v w, DriftRegular p.ν p.k σ life v w →
      seed.Accepts p.k (v 0) → ∃ e, Steps p life v e

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
