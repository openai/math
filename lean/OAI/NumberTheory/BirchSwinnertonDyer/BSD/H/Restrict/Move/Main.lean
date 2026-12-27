module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Effects
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Microscope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move.Combine


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move

open _root_.Filter Filter SharedCat P2 Primary

variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)]
variable {V : ℕ → Type} {wt : ∀ n, V n → ℝ}
  {A : ∀ n, Body (X n) (wt n)} {B : ∀ n, Body (Y n) (wt n)}
variable {ι : Type} [Fintype ι] [LinearOrder ι] {I : ℕ → Ink ι}
  {g : ∀ n, Layout (I n) (X n)} {s : ∀ n, Showcase (I n)}
  {jump : ∀ n, V n → ℝ}

theorem microscope (T : ∀ n, Twin (A n) (B n))
    {W δ : ℝ} (hδ : 0 < δ) (hm : ∀ n, size (⊤ : X n) = W)
    (h : ∀ᶠ n in atTop, (g n).Good W ∧
      (s n).Good (g n) ((A n).effects (jump n)) W n δ)
    {u : Ultrafilter ℕ} (hu : ↑u ≤ (atTop : Filter ℕ)) :
    ∃ p : Plate u, ∃ M : ℝ → Microscope Y p,
      (∀ z, (M z).Sharp W (fun n => (T n).G) (fun n => (B n).cost)) ∧
      ∀ R : ℝ → Relay X u, (∀ z, (R z).Sees (M z) (fun n => (T n).G)) →
        ∀ z, Reaches (R z).tr g s W := by
  exact (assemble T hδ hm h hu).elim fun p =>
    ⟨p.plate, p.scope, p.sharp, p.reach hm (h.mono fun _ hn => hn.1)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move
