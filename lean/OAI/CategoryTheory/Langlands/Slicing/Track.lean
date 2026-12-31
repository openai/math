module

public import OAI.CategoryTheory.Langlands.Slicing.Reel.Show

/-!
# Adaptive initial slices for batches with point laws
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open _root_.MeasureTheory Set Filter Topology
open Skew Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}

/-- At each component we use evaluation at a single point. -/
def Points (B : Batch M) : Prop :=
  ∃ p : ∀ i j, (M i j).w.Ω, ∀ i j, B.law i j = Measure.dirac (p i j)

namespace Reel

variable {X : Tube M}
variable [Serre.Available.{0}] (r : Reel U X) (L : B.Limit U)

lemma sound (h : Points B) (Y : L.P.cat) (V : Sb Y) :
    ∃ f : Sigma J → ℝ, ∀ e : L.N.w.Ω,
      Tendsto f ((r.deck L).hear e) (𝓝 ((L.N.w.ev e).sb V)) := by
  obtain ⟨v,rfl⟩ := L.P.subPi_surjective Y V
  obtain ⟨p,hp⟩ := h
  refine ⟨fun a => ((M a.1 a.2).w.ev (p a.1 a.2)).sb (v a.1 a.2), fun e =>
    tendsto_map'_iff.mpr ((L.tendsto_ev_sub e Y v).congr' ?_)⟩
  refine (L.read e).of_ae (.of_forall fun i => (B.ae i _).mpr fun j _ => ?_)
  rw [hp, ae_dirac_eq]
  exact eventually_pure.mpr rfl

lemma tracks (h : Points B) : Nonempty (Tracks (r.showTape L).light) :=
  (r.showTape L).tracks (r.sound L h (X.W L 1))

end Reel

/-- Passage from finite-stage projection estimates to splitting.
All inputs have the same positive rank. We can vary models, bundles,
weights and laws over the stages of the batch. -/
theorem Tube.play [Serre.Available.{0}] [U.CI] (X : Tube M) (L : B.Limit U)
    (pos : 0 < X.rank) (h : ∀ i j, Station (X.raw i j) X.rank) :
    ∃ l : Light (X.limit L) X.rank, Points B → Nonempty (Tracks l) := by
  obtain ⟨r⟩ := Reel.can U pos (fun i j => (h i j).tapes)
  exact ⟨(r.showTape L).light, r.tracks L⟩

end OAI.CategoryTheory.Langlands.Slicing
