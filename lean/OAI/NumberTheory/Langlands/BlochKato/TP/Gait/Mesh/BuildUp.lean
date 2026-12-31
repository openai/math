module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLatticeCloud
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Intersections in the copy

A copy preserves even arbitrary intersections of compact
submodules of a finite-length Stone module. Hence a discrepancy
passing all congruences (infinitely many tests) over the copied
lattice passes the entire ground test on representatives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh

open Set Filter

variable {E : Point} (T : TanShift E)
  {X : Type} [AddCommGroup X] [Module E.R X]

private abbrev vault (A : Submodule E.R X) : Submodule T.target.R (T.copy X) :=
  T.submodule (fun _ => A)

private lemma measure (A : Submodule E.R X) :
    T.target.length (vault T A) = E.length A := by
  refine tendsto_nhds_unique (T.tendsto_submodule_length _) ?_
  simp only [one_mul]
  exact tendsto_const_nhds

private lemma collect {I : Type} [Nonempty I]
    (s : E.Stone X) (f : E.length X ≠ ⊤) (A : I → Submodule E.R X)
    (compact : ∀ i, E.Compact (A i : Set X)) (dir : Directed (· ≥ ·) A) :
    vault T (⨅ i, A i) = ⨅ i, vault T (A i) := by
  apply (T.full_copy s).stone.eq_of_length_le
  · exact (T.full_copy s).compact (Point.Transfer.submoduleStable (fun _ => ⨅ i, A i))
  · rw [measure]
    exact ne_top_of_le_ne_top f (E.length_submodule_le _)
  · exact le_iInf fun i => T.submodule_mono (.of_forall fun _ => iInf_le A i)
  · rw [measure, s.length_iInf A dir compact (B := ⊤) (fun _ => le_top) (by simpa)]
    refine le_iInf fun i => ?_
    rw [← measure T (A i)]
    exact T.target.length_mono (iInf_le _ _)

lemma buildup {I : Type}
    (s : E.Stone X) (f : E.length X ≠ ⊤) (A : I → Submodule E.R X)
    (compact : ∀ i, E.Compact (A i : Set X))
    (x : T.copy X) (h : ∀ i, ∀ᶠ σ in T.env, T.rep x σ ∈ A i) :
    ∀ᶠ σ in T.env, ∀ i, T.rep x σ ∈ A i := by
  classical
  let B (t : Finset I) := ⨅ i ∈ t, A i
  have anti : Antitone B := fun _ _ l =>
    le_iInf₂ fun i ht => iInf₂_le i (l ht)
  have g (t : Finset I) : E.Compact (B t : Set X) :=
    s.iInf (fun i => s.iInf fun _ => compact i)
  suffices e : x ∈ vault T (⨅ t, B t) by
    refine (T.mem_submodule.mp e).mono fun σ hs i => ?_
    change T.rep x σ ∈ ⨅ t, B t at hs
    rw [Submodule.mem_iInf] at hs
    simpa [B] using hs {i}
  rw [collect T s f B g anti.directed_ge]
  rw [Submodule.mem_iInf]
  refine fun t => T.mem_submodule.mpr ?_
  have q : ∀ᶠ σ in T.env, ∀ i : t, T.rep x σ ∈ A i :=
    eventually_all.mpr fun i => h i
  simpa [B] using q

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh
