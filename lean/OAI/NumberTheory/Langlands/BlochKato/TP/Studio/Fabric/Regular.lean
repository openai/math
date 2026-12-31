module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.RegularityTheorem.Regularity
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Propagate
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Budget
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps

/-!
# Forest regularity

The Loupe detects strict defects on degree-zero cycles. Cold deployment kills these defects.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {R P S B : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S} {l : Route P S}
  {d : Twist P S} {v : ℕ →₀ B}

private lemma pure_last (al : F.Aligned t) (passes : F.Passes t a)
    (hl : l.Legal a) (reg : ∀ M, M ⊂ l.cuts → F.Reg M) (d : Twist P S) :
    F.PureLast l.cuts d := by
  obtain ⟨v,mv,test⟩ := passes.chill al hl d
  rw [← add_zero d]
  apply mv.walk (fun x => F.PureLast l.cuts (d+x))
  · intro c hc p q sh x hp hq _
    rw [← add_assoc] at hp hq
    exact PureLast.propagate l.cuts_finite reg hc sh hp hq
  · intro x hx ex L c hc he
    have sub : L ⊂ l.cuts := he ▸ Set.ssubset_insert hc
    have card := (Set.ncard_lt_ncard sub l.cuts_finite).trans_le hl.cuts_card
    -- All payers cold at each corner. Cutting by L leaves lower bound one.
    apply Clear.of_lower al.pos
    apply (reg L sub).lower (l.cuts_finite.subset sub.1)
    intro e h
    have h' : e ∈ corners l.cuts (d+x) := by
      rw [← he, corners_insert hc]
      exact Or.inr h
    exact (al.chill test hx ex h').mono (by omega)

lemma Loupe.forest_reg (see : F.Loupe) (al : F.Aligned t) (passes : F.Passes t a)
    {K : Set (Twist P S)} (h : Forest a K) : F.Reg K := by
  induction K using (measure Set.ncard).wf.induction with
  | h K ih =>
    have small (M) (hM : M ⊂ K) := ih M (Set.ncard_lt_ncard hM h.finite) (h.subset hM.1)
    intro c hc L sub hn
    rcases (Set.insert_subset hc sub).eq_or_ssubset with he|hi
    · apply see.monic_of_clear (h.nonneg hc)
      obtain ⟨l,hl,rfl⟩ := h
      exact fun d => pure_last al passes hl small d L c hn he
    · exact (small _ hi).monic hn

theorem regularityTheorem : RegularityTheorem :=
  ⟨fun see al passes => ⟨al,passes,see.forest_reg al passes⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
