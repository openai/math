module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Statement

/-!
# Preparing on K and staying regular on G

Statement for Lemma 6.2 (`lem:preserveG`, revised Paper V); the budget
and guard predicates are also used for the later prescriptions.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Events

open Set Filter
open scoped ENNReal Topology Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob

local notation "H" => Sobolev 3 R3

structure Valid (K G : Set ℝ) : Prop where
  positive : K ⊆ Ioi 0
  closed : IsClosed G
  floor : ∃ g > 0, G ⊆ Ici g
  disj : Disjoint G K

structure Budget where
  N : ℕ
  χ : Dyadic
  h : ℝ≥0∞
  β : ℝ
  high : 2 < h
  pos : 0 < β

/-- A smooth, compactly supported center with moment conditions.
Size bound on the σ-ball; on that same ball, global regularity
on the viscosity set G. -/
structure Guard (P : Budget) (G : Set ℝ) (a : H) (r : ℝ) : Prop extends TestCenter a where
  moments : HasVanishingMoments P.N a
  size : ∀ f ∈ sigmaBall a r, P.χ.besovLorentzQuasinorm P.h f < P.β
  life : ∀ f ∈ sigmaBall a r, ∀ ν ∈ G, SobolevSolution.lifespan ν 1 f = ⊤

theorem Guard.shrink {P : Budget} {G : Set ℝ} {a : H} {r s : ℝ} (h : Guard P G a r)
    (hs : s ≤ r) : Guard P G a s :=
  ⟨h.toTestCenter, h.moments, fun f hf => h.size f ⟨hf.1, hf.2.trans_le hs⟩,
    fun f hf => h.life f ⟨hf.1, hf.2.trans_le hs⟩⟩

/-- Uniform early-time norm bound and entry approximation. -/
structure Entry (δ ρ B ν : ℝ) (f w : H) : Prop where
  life : δ < SobolevSolution.lifespan ν 1 f
  close : dist (SobolevSolution.solution ν 1 f δ) w < ρ
  bound : ∀ t ∈ Icc 0 δ, ‖SobolevSolution.solution ν 1 f t‖ ≤ B

/-- **Preparation on disjoint viscosity sets** (revised V, Lemma 6.2).
As with `Control`, even order three targets; δ cutoff independent of budget. -/
def PreserveGlobal : Prop :=
  ∀ (K G : Set ℝ) [CompactSpace K], Valid K G →
  ∀ (Q : Type) [MetricSpace Q] [CompactSpace Q] (w : C(K × Q, H)),
    (∀ x, Solenoidal (w x)) →
  ∀ ρ > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ P : Budget,
    ∃ (a : C(Q, H)), SmoothFamily a ∧ ∃ r > 0, (∀ q, Guard P G (a q) r) ∧
    ∃ B, ∀ q, ∀ f ∈ sigmaBall (a q) r, ∀ ν : K, Entry δ ρ B ν f (w (ν, q))

end OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Events
