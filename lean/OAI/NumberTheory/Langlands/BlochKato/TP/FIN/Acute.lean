module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Criteria

/-! A one-step propagation of shave kernels. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Filter
open scoped NNReal ENNReal Topology
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench
variable (Q : Bench A p I)

def twice : Bench A p I := {Q with D := 2*Q.D}

lemma cold_le_twice : Q.cold ≤ Q.twice.cold := by
  show blanket _ Q.D ≤ blanket _ (↑(2*Q.D : ℝ≥0))
  unfold blanket
  exact Finset.sum_le_sum fun i _ => Finsupp.single_le_single.mpr (by
    push_cast; rw [two_mul]; exact le_add_of_nonneg_right Q.D.2)

def release (n : ℕ) : Q.twice.Warm n →ₗ[A.E.R] Q.Warm n :=
  LinearMap.piMap fun i => ((((Q.vx i).up Q.cold_le_twice).slot.f n).H 1)

def Acute : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} {s : ι → ℝ≥0∞} {κ : ι → Cardinal.{0}}
    (P : Point.Transfer (fun _ => A.E) u s κ) (k : ι → ℕ),
    Tendsto k u atTop →
    Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1) →
    ∀ x ∈ P.submodule (fun i => Q.twice.rawTest.goal (k i)),
      P.lin (fun i => Q.shave (k i)) (P.lin (fun i => Q.release (k i)) x) = 0 →
        P.lin (fun i => Q.twice.shave (k i)) x = 0

end Bench

namespace Criteria

def Acute (A : Stage K) (p : ℕ) [Fact p.Prime] (tier : ENV.Staff (A.spools.warp p) I)
    (S : Finset CMP.VPlace) (J : Finset ℕ) : Prop :=
  ∀ᶠ b in boards, ∀ᶠ D in atTop, Bench.Acute ⟨⟨J,S,b,D⟩,tier⟩

end Criteria
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
