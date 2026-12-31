module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Plan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Legal

/-!
Preparing finite schedules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

namespace Plan

variable {f : Frame s} {M : Osc p L} {d : Penalty} {R : Rack s p L} {l : L}
variable (P : Plan f M d l R)

theorem schedule (f : Frame s) (d : Penalty) (hm : M.Valid)
    {stamp : s.ι → Poly p Var} (hs : M.Legal s l stamp)
    (hrack : R.Legal M)
    (t : ℝ) (early : Bool) :
    ∃ P : Plan f M d l R, P.time P.gate = t ∧ P.OrderGate early ∧ P.raw = stamp := by
  obtain ⟨S₀,q,hq,hh,hprod⟩ := hs.witness
  let S₁ := (Set.finite_range fun j : R.I => (R.cell j).time).toFinset
  obtain ⟨S,hS,ht,hl,hr,hc⟩ : ∃ S : Finset ℝ, (S₀ ∪ S₁) ⊆ S ∧ t ∈ S ∧
      (∀ o, (M.port o).lo ∈ S) ∧ (∀ o, (M.port o).hi ∈ S) ∧
      (∀ o, (M.port o).cut ∈ S) := by
    classical
    let X := insert Port.blank (M.dom.image M.port)
    have hX (o) : M.port o ∈ X := by
      by_cases ho : o ∈ M.dom
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ho)
      · rw [(M.outside o ho).1]; exact Finset.mem_insert_self ..
    refine ⟨insert t ((S₀ ∪ S₁) ∪ X.biUnion fun r ↦ {r.lo,r.hi,r.cut}),
      Finset.subset_union_left.trans (Finset.subset_insert ..), Finset.mem_insert_self ..,
      ?_, ?_, ?_⟩
    all_goals
      exact fun o ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨_,hX o, by simp⟩))
  have hj j : (R.cell j).time ∈ S :=
    hS (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨j,rfl⟩))
  -- Two events per time, endpoints on the side chosen by early.
  let a : (↥S ×ₗ Bool) → s.ι → Poly p Var :=
    fun e ↦ if (ofLex e).2 then q (ofLex e).1 else 1
  let Q : Plan f M d l R := {
    valid := hm
    E := ↥S ×ₗ Bool
    time := fun e ↦ (ofLex e).1
    mono := fun _ _ h ↦ Prod.Lex.monotone_fst _ _ h
    gate := toLex (⟨_,ht⟩, !early)
    lo := fun o ↦ toLex (⟨_,hl o⟩, early)
    hi := fun o ↦ toLex (⟨_,hr o⟩, early)
    cut := fun o ↦ toLex (⟨_,hc o⟩, early)
    time_lo := fun _ _ ↦ rfl
    time_hi := fun _ _ ↦ rfl
    time_cut := fun _ _ ↦ rfl
    stamp := a
    tame := fun e ↦ by
      dsimp only [a]
      split
      · exact hq _
      · exact tame_const 1
    here := fun e i ↦ by
      dsimp only [a]
      split
      · exact hh _ i
      · exact Osc.here_one
    assign := fun j => toLex (⟨_,hj j⟩, early)
    time_assign := fun _ => rfl
    legal := hrack
  }
  refine ⟨Q,rfl,?_,?_⟩
  · cases early
    · exact ⟨fun _ _ ho ↦ Prod.Lex.lt_iff.mpr (.inr ⟨Subtype.ext ho,Bool.false_lt_true⟩),
        fun _ ho => Prod.Lex.lt_iff.mpr (.inr ⟨Subtype.ext ho,Bool.false_lt_true⟩)⟩
    · exact ⟨fun _ _ ho ↦ Prod.Lex.lt_iff.mpr (.inr ⟨Subtype.ext ho.symm,Bool.false_lt_true⟩),
        fun _ ho => Prod.Lex.lt_iff.mpr (.inr ⟨Subtype.ext ho.symm,Bool.false_lt_true⟩)⟩
  · funext i
    change ∏ e, a e i = stamp i
    rw [hprod S (Finset.subset_union_left.trans hS) i, ← toLex.prod_comp,Fintype.prod_prod_type]
    simpa [a] using S.prod_attach (fun t ↦ q t i)

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
