module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Peb
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Write

/-!
# Light: PIE

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


open Studio.RR
variable {E : Point} {A : Type} [AddCommGroup A] [Module E.R A] [Clear E A]
  {W U T M : Submodule E.R A} {I : Type} {K : I → Submodule E.R A}

/-- Finite interpolation cost, partial family. -/
lemma Epic.costPart (h : Epic W K) (w : Peb W) (k : ∀ i, Peb (K i)) (l : ∀ i, K i ≤ W)
    (s : Finset I) :
    Peb (W ⊓ ⨅ i ∈ s, K i) ∧
    spanLen W - spanLen (W ⊓ ⨅ i ∈ s, K i) = ∑ i ∈ s, (spanLen W - spanLen (K i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w
  | @insert i s n ih =>
    obtain ⟨u,c⟩ := ih
    have a : K i ⊔ (W ⊓ ⨅ j ∈ s, K j) = W := by
      refine le_antisymm (sup_le (l i) inf_le_left)
        ((h i).trans (sup_le_sup le_rfl (le_inf (rest_le _) (le_iInf fun j => le_iInf fun m =>
          rest_other (by rintro rfl; exact n m)))))
    rw [Finset.iInf_insert,inf_left_comm, Finset.sum_insert n, ← c]
    refine ⟨(k i).inf u, ?_⟩
    have t := (k i).val u
    rw [a] at t
    linarith only [t]


lemma Peb.gap_sup (u : Peb U) (w : Peb W) (t : Peb T) (h : W ≤ U) :
    spanLen (U ⊔ T) - spanLen (W ⊔ T) ≤ spanLen U - spanLen W := by
  linarith only [u.val t,w.val t,(w.inf t).mono (u.inf t) (inf_le_inf h le_rfl)]

/-- PIE then insert another space T. -/
lemma Epic.pie [Fintype I] (h : Epic W K) (g : Epic T K) (w : Peb W)
    (t : Peb T) (m : Peb M) (k : ∀ i, Peb (K i))
    (tw : T ≤ W) (mw : M ≤ W) (kw : ∀ i, K i ≤ W) (mk : ∀ i, M ≤ K i) :
    spanLen (W ⊓ ⨅ i, (K i ⊔ T)) - spanLen (M ⊔ T) ≤
      (spanLen W - spanLen M) - ∑ i, (spanLen W - spanLen (K i)) := by
  obtain ⟨u,c⟩ := h.costPart w k kw Finset.univ
  simp only [Finset.mem_univ,iInf_true] at c u
  rw [g.inter tw,← c]
  linarith only [u.gap_sup m t (le_inf mw (le_iInf mk))]

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
