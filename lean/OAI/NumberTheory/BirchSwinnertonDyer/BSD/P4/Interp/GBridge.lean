module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Blades
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.P2 Topology
open scoped BSD.Common.Analytic

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

/-- Bridge for a single step `δ`. The initial endpoint lies over zero. -/
structure GBridge (G : GS ℚ) (δ : G.pts Ω) where
  B : Blades
  div : Division B.T G
  anchors : B.Anchors (X := G.pts Ω) (div.f.onPts _) 0 δ

namespace GBridge

variable {G : GS ℚ}

lemma nsmul_first {δ : G.pts Ω} (A : GBridge G δ)
    {n : ℕ+} {a : Bool} (i : A.B.Index (.first a) n) (hi : A.B.ok a i.base) :
    (n : ℕ) • A.div.divPoint i = 0 :=
  (A.div.divPoint_spec i).trans (A.anchors.first _ _ hi)

lemma nsmul_last {δ : G.pts Ω} (A : GBridge G δ)
    {n : ℕ+} (j : A.B.Index .last n) : (n : ℕ) • A.div.divPoint j = δ :=
  (A.div.divPoint_spec j).trans (A.anchors.last _)

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [Algebra ℚ K]

/-- Geometric collision with displacement condition `P`.
Here `v` is the place of embedding `σ`.
-/
def Close {δ : G.pts Ω} (A : GBridge G δ)
    (σ : Ω →ₐ[ℚ] K) (v : AbsPlace) (n : ℕ+) (H : ℝ) (P : G.pts K → Prop) : Prop :=
  ∀ (a : Bool) (i : A.B.Index (.first a) n), A.B.ok a i.base →
    ∃ j : A.B.Index .last n,
      DivTable.Close A.B.S σ.toRingHom i j.pt (A.B.cost n (.inl v)) H ∧
      P (G.mapPts σ (A.div.divPoint j - A.div.divPoint i))

/-- Archimedean focus. -/
def ArchFocus {δ : G.pts Ω} (A : GBridge G δ)
    (σ : Ω →ₐ[ℚ] ℂ) (z : G.LieOver ℂ) (c H : ℝ) : Prop :=
  G.mapPts σ δ = G.expOver ℂ z ∧
  ∀ (v : AbsPlace), (∀ x, ‖σ x‖ = v.abs x) →
    A.B.b (.inl v) ≤ c ∧
    ∀ n, A.Close σ v n H (· = G.expOver ℂ ((((n : ℕ) : ℂ)⁻¹) • z))

/-- Nonarchimedean focus. -/
def FinFocus {δ : G.pts Ω} (A : GBridge G δ)
    (σ : Ω →ₐ[ℚ] K) (U : Set (G.pts K)) (c H : ℝ) : Prop :=
  ∀ (v : AbsPlace), (∀ x, ‖σ x‖ = v.abs x) →
    A.B.b (.inl v) ≤ c ∧
    ∀ n : ℕ+, ‖((n : ℕ) : K)‖ = 1 → A.Close σ v n H (· ∈ U)

end GBridge

structure GLimits where
  d : ℕ
  M : Fin d → ℕ
  D : Fin d → ℕ
  c : ℝ
  pos : 0 < c

/-- Fixed finite number of bridges whose steps add to y. -/
structure GChain (G : GS ℚ) (L : GLimits) (y : G.pts Ω) where
  δ : Fin L.d → G.pts Ω
  leg (j) : GBridge G (δ j)
  total : ∑ j, δ j = y
  cap (j) : (leg j).B.M = L.M j
  coeff (j) : (leg j).B.D = L.D j

variable {G : GS ℚ} {L : GLimits}

def GChain.ArchNear {y : G.pts Ω} (A : GChain G L y) (σ : Ω →ₐ[ℚ] ℂ)
    (z : Fin L.d → G.LieOver ℂ) (H : ℝ) : Prop :=
  (∀ j, (A.leg j).B.b.width ≤ L.c) ∧
  ∃ S : Finset Ω, ∀ σ' : Ω →ₐ[ℚ] ℂ, (∀ x ∈ S, σ' x = σ x) →
    ∀ j, (A.leg j).ArchFocus σ' (z j) L.c H

def GChain.FinNear {y : G.pts Ω} (A : GChain G L y)
    {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [Algebra ℚ K]
    (σ : Ω →ₐ[ℚ] K) (U : Set (G.pts K)) (H : ℝ) : Prop :=
  ∃ S : Finset Ω, ∀ σ' : Ω →ₐ[ℚ] K, (∀ x ∈ S, σ' x = σ x) →
    ∀ j, (A.leg j).FinFocus σ' U L.c H

end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
