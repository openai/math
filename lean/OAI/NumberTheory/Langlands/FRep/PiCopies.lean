module

public import OAI.NumberTheory.Langlands.FRep.Defs
import OAI.NumberTheory.Langlands.FRep.FRepFactors

/-!
# Grouped copies of simple types
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k G : Type} [Field k] [Group G] {X : FRep k G}

/-- Present a semisimple representation by a finite index of distinct simples,
each repeated a positive number of times. -/
theorem Semisimple.exists_iso_pi_copies (h : X.Semisimple) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → FRep k G) (m : ι → ℕ),
      (∀ i, (V i).Simple) ∧ (Pairwise fun i j => ¬ (V i).Iso (V j)) ∧
        (∀ i, 0 < m i) ∧ X.Iso (pi fun i => (V i).copies (m i)) := by
  classical
  refine ⟨↥X.factors.toFinset, inferInstance, fun i => i.val.out,
    fun i => X.factors.count i.val, fun i => i.val.simple_out,
    fun i j hij he => hij (Subtype.ext ((Irr.iso_out ..).mp he)),
    fun i => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp i.property), ?_⟩
  apply (h.factors_inj (Semisimple.pi fun i => i.val.simple_out.semisimple.copies _)).mp
  rw [factors_pi]
  simp_rw [factors_copies, Irr.factors_out]
  have hs := X.factors.toFinset_sum_count_nsmul_eq.symm
  rw [← X.factors.toFinset.sum_attach] at hs
  exact hs

variable {ι : Type} [Finite ι]

theorem embeds_pi (V : ι → FRep k G) (i : ι) : (V i).Embeds (pi V) := by
  classical
  exact ⟨single V i, Pi.single_injective (M := fun i => (V i).V) _⟩

theorem embeds_copies (V : FRep k G) {m : ℕ} (hm : 0 < m) : V.Embeds (V.copies m) :=
  embeds_pi (fun _ : Fin m => V) ⟨0, hm⟩

theorem embeds_of_pi_copies {V : ι → FRep k G} {m : ι → ℕ} (hm : ∀ i, 0 < m i)
    (he : X.Iso (pi fun i => (V i).copies (m i))) (i : ι) : (V i).Embeds X :=
  (embeds_copies _ (hm i)).trans
    ((embeds_pi (fun i => (V i).copies (m i)) i).trans he.symm.embeds)

end OAI.NumberTheory.Langlands.FRep
