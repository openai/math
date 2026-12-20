module
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Company
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Transfer
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Diagram

/-!
# Simultaneous diagrams in paired limits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Join
open FA Lift OAI.NumberTheory.HeckeWeil AR Filter
open scoped Topology ENNReal

variable [RecognitionAPI.{1}] {ι : Type}

/-- Some cheap restriction on engine registers gives a paired diagram.
`Z` specifies flags known to be paired. -/
def Sourced (p : Triple) (E : Curve) (t : Tariff E) (U : Ultrafilter ι)
    (e : ι → Engine) (Λ : ι → ℝ) : Prop :=
  ∃ r : ∀ i, (e i).stage.F,
  let B i := (e i).stage.arch (r i)
  ∃ (C : ∀ i, (B i).L) (ε : ι → ℝ),
    (∀ᶠ i in U, 0 < len (C i)) ∧ Tendsto ε U (𝓝 0) ∧
    (∀ᶠ i in U, (B i).ht (C i) ≤ ↑(ε i * Λ i * len (C i) : ℝ)) ∧
    ∃ (L R : Type 1) (_ : RankLat L) (_ : RankLat R)
      (h : L → ℝ≥0∞) (δ : SectorData L) (D : Diagram E L)
      (Z : OAI.NumberTheory.ShaFiniteness.F L → Prop)
      (d : RankCone U (fun i => Set.Iic (C i)) R (fun i => (len (C i))⁻¹))
      (pair : Pairing L R),
      GoodCost h ∧ D.Valid p h δ Z t ∧
      (∀ x, Z x → ∃ y, pair.Rel x y) ∧
      Function.Surjective d.lim ∧
      pair.Transfers h (d.relax fun i => (B i).restrictedCost (Λ i) (C i))
        δ (d.delta fun i => (B i).restrictedDelta (Λ i) (C i))

/-- Paired diagrams in common engines, for each triple. -/
class PairSupply [RecognitionAPI.{1}] : Prop where
  supply :
    ∃ (D₀ : ℕ → ℕ) (t : ∀ E, Tariff E), (∀ E, (t E).Valid) ∧
    ∀ (s : Finset Curve), s.Nonempty → ∀ p : Triple,
    ∃ (ι : Type) (U : Ultrafilter ι) (_ : FreeUl U) (e : ι → Engine) (Λ : ι → ℝ),
      (∀ i, (e i).Ok D₀) ∧ Tendsto (fun i => (e i).field) U atTop ∧
      (∀ᶠ i in U, 1 ≤ Λ i) ∧
      ∀ E ∈ s, Sourced p E (t E) U e Λ

end OAI.NumberTheory.BSD.RADCOM.C04.Join
