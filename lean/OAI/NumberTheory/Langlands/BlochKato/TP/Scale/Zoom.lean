module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.UltraStone

/-!
# Zoom a fixed Point to entropy units
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

open Set Filter

/-- Entropy-scale transfer of a fixed point. -/
abbrev Zoom (E : Point) :=
  Transfer (fun _ => E) (fun _ => Cardinal.mk (ℚ × E.M))

theorem zoom_exists (h : Point.Completion) (E : Point) : Nonempty (Zoom E) :=
  transfer_exists h _ _

private theorem orbit_lemma (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] :
    ∃ x : X, E.length X ≠ ⊤ → E.h univ (MulAction.orbit E.M x) ≤ 1 := by
  by_cases h : E.length X ≠ ⊤
  · have k : E.length (⊤ : Submodule E.R X) ≠ ⊤ := by simpa [E.length_top]
    obtain ⟨g,hg⟩ := E.approx_orbit k
    obtain ⟨i,hi⟩ := iInf_lt_iff.mp (hg.trans_lt zero_lt_one)
    exact ⟨_,fun _ => hi.le⟩
  · exact ⟨0,fun k => (h k).elim⟩

/-- Modules of finite length, even very large, transfer into the Stone class
(including compactness of predicates). Use tiny transfer weights and approximation
in each fiber by a single orbit. -/
theorem Zoom.thick {E : Point} (T : Zoom E) {X : ℕ → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module E.R (X i)]
    (hf : ∀ᶠ i in uf.f, E.length (X i) ≠ ⊤) : T.Full X := by
  choose x hx using fun i => orbit_lemma E (X i)
  refine T.full_of_cover (A := fun i => MulAction.orbit E.M (x i)) (fun _ => Point.stable_orbit _)
    (fun _ => ⟨_,MulAction.mem_orbit_self _⟩) ?_ ?_
  · exact Eventually.of_forall fun _ => (Cardinal.mk_range_le).trans
      (Cardinal.mk_le_of_injective (f := fun m => ((0:ℚ),m)) (fun _ _ h => congrArg Prod.snd h))
  · apply eq_univ_of_univ_subset
    rw [← T.set_univ]
    exact T.subset_of_le_one (Eventually.of_forall fun _ => Point.stable_univ)
      (Eventually.of_forall fun _ => Point.stable_orbit _) (hf.mono hx)
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
