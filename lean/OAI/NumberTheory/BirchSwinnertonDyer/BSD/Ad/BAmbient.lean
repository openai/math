module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Layouts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Valid


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row Filter Topology
open scoped Classical


namespace Price

variable {lam : ℝ} (P : Price Base lam)
variable {A I : Type} [Fintype A] [Fintype I]

omit [Fintype I] in
/-- Price minus wire tariff decreases. -/
theorem antitone_cost (R : Rack I) (M : Matrix A I ℂ) :
    Antitone (P.cost R M) := by exact impl_antitone_cost P R M

/-- On full-row-rank matrices the price after subtracting wire tariff
has a finite limit, just the normalized log volume. -/
theorem Sharp.tendsto_cost {P : Price Base lam} (hp : P.Sharp) [DecidableEq A]
    (R : Rack I) (M : Matrix A I ℂ) (full : ∃ N : Matrix I A ℂ, M * N = 1) :
    Tendsto (P.cost R M) atTop (𝓝 (P.vol R M)) := by exact Sharp.impl_tendsto_cost hp R M full

theorem Sharp.vol_le {P : Price Base lam} (hp : P.Sharp) [DecidableEq A]
    (R : Rack I) (M : Matrix A I ℂ) (full : ∃ N : Matrix I A ℂ, M * N = 1) (h : ℝ) :
    P.vol R M ≤ P.cost R M h :=
  le_of_tendsto (hp.tendsto_cost R M full) <|
    (eventually_ge_atTop h).mono fun _ e => P.antitone_cost _ _ e

end Price

namespace Ambient

theorem valid (a : Ambient) : a.data.Valid := by exact impl_valid a

@[instance_reducible] def env (a : Ambient) : Env := ⟨a.data,a.valid⟩

variable (a : Ambient) {A B : Slot}

/-- Per-index per-row volume of a generator. -/
def per (G : a.env.Gen A) (i : ℕ) : ℝ :=
  (a.P i).vol (G.lay.rack i) (G.row i)

theorem total_eq (G : a.env.Gen A) : a.env.total G = A.dim * a.per G := by
  funext i
  change Nat.card (A i) * a.per G i = (_ : ℝ)
  rw [Nat.card_eq_fintype_card]
  rfl

theorem value_eq [Live A] (G : a.env.Gen A) :
    a.env.value A.own G = a.ζ (a.per G) := by
  rw [RowData.value,total_eq]
  exact a.tally_mul A.own _

theorem tendsto_per (G : a.env.Gen A) (i : ℕ) :
    Tendsto ((a.P i).cost (G.lay.rack i) (G.row i)) atTop (𝓝 (a.per G i)) := by
  obtain ⟨N,e⟩ := G.full
  exact (a.fits i).sharp.tendsto_cost _ _ ⟨_,congrArg (fun f : Op A A => f i) e⟩

theorem per_le (G : a.env.Gen A) (i : ℕ) (h : ℝ) :
    a.per G i ≤ (a.P i).cost (G.lay.rack i) (G.row i) h :=
  le_of_tendsto (a.tendsto_per G i) <|
    (eventually_ge_atTop h).mono fun _ e => (a.P i).antitone_cost _ _ e

end Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
