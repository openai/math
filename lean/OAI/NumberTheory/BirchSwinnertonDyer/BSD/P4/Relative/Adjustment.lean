module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Decomposition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Realizes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Restoration, central volume

For arithmetic Bloch and its projected variant. The marked central limit,
given acyclicity, adjusted by the local Euler terms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative

open _root_.CategoryTheory CategoryTheory Common P3 Paired Vol Fold Depth Potential P5
open Filter Set Real MeasureTheory InnerProductSpace
open scoped TensorProduct Topology

variable (B : Basin) (A : AV ℚ) (b : ℂ ⊗[ℤ] End A.toGS)

/-- Restored half-potential. -/
def R (S : Finset Nat.Primes) : ℂ → ℝ :=
  restore A.euler (primary B A.toGS 1 S) S

/-- Minus the split torus contribution per rank. -/
def gamma (S : Finset Nat.Primes) : ℂ → ℝ :=
  -restore (GS.Gm ℚ).euler (primary B (GS.Gm ℚ) 1 S) S

/-- Analog of R for a complex projector. -/
def restored (S : Finset Nat.Primes) : ℂ → ℝ :=
  restore (A.projEuler b) (primary B A.toGS b S) S

lemma restored_one (S) : restored B A 1 S = R B A S := by
  rw [restored, R, A.eulerCompatible.proj_one]

/-- Restored projected central torsion, logarithmic convention. -/
def central [A.BlochSetup] (S : Finset Nat.Primes) : ℝ :=
  torsion B A b S / 2 -
    log ‖(A.projEuler b).DS S 0‖ - A.projRank b * log ‖(GS.Gm ℚ).euler.DS S 0‖

variable {S : Finset Nat.Primes}

private lemma limit_D {E : Euler Nat.Primes} {σ : ℝ}
    (h : E.Good σ) (hs : σ < 0) (S : Finset Nat.Primes) :
    Tendsto (fun z => log ‖E.DS S z‖) (ap 0) (𝓝 (log ‖E.DS S 0‖)) :=
  ((E.analyticAt_DS S 0).continuousAt.tendsto.mono_left (ap_le_nhds 0)).norm.log
    (norm_ne_zero_iff.mpr (h.DS_ne_zero hs S))

/-- Leading expansion relative to `gamma`. -/
def Expansion (S : Finset Nat.Primes) (c : ℝ) : Prop :=
  Tendsto (fun z => restored B A b S z - A.projRank b * gamma B S z)
    (ap 0) (𝓝 c)

lemma expansion_one (c : ℝ) :
    Expansion B A 1 S c ↔
    Tendsto (fun z => R B A S z - A.rank * gamma B S z) (ap 0) (𝓝 c) := by
  rw [Expansion, restored_one, A.projRank_one_finrank, A.finrank_tensor_pts]


variable {b}

theorem expansion_of_acyclic [A.BlochSetup] (hb : IsIdempotentElem b) (hs : Guarded S)
    (ha : Entry S A.toGS.primary) (hg : Entry S A.G.primary)
    (hac : Dyad.Acyclic (atCenter B A S hs hg)) :
    Expansion B A b S (central B A b S) := by
  have ht := marked_center B A hs hg hac hb
  have he := (projected_decomposition B A hs hg ha hb).ae
  unfold Expansion central
  apply ((((ht.congr' (he.filter_mono (ap_le_ae _))).div_const 2).sub
    (limit_D (A.eulerCompatible.proj_good hb) (by norm_num) S)).sub
    ((limit_D (GS.eulerCompatible_Gm (K := ℚ)).good
      (by norm_num) S).const_mul (A.projRank b : ℝ))).congr
  intro z
  rw [restored, gamma, Pi.neg_apply, restore, restore]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
