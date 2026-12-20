module
public import OAI.NumberTheory.BSD.C06.Ice.Focus
public import Mathlib.Order.CompleteLattice.Basic

/-! Index the two selected axes. -/

public section
namespace OAI.NumberTheory.BSD.C06.Pair.Focus

variable {ι : Type} (f : Focus ι)

@[expose] def pick : Bool → ι
  | false => f.i
  | true => f.j

lemma pick_injective : Function.Injective f.pick := by
  intro a b
  cases a <;> cases b
  · exact fun _ => rfl
  · exact fun h => (f.ne h).elim
  · exact fun h => (f.ne.symm h).elim
  · exact fun _ => rfl

lemma pick_mem (b) : f.pick b ∈ f.pair := by
  cases b
  · exact f.i_mem_pair
  · exact f.j_mem_pair

lemma iSup_pair {L : Type*} [CompleteLattice L] (x : ι → L) :
    (⨆ i : f.pair, x i) = ⨆ b, x (f.pick b) := by
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨i, hi⟩
    rcases f.mem_pair.mp hi with rfl|rfl
    · exact le_iSup_of_le false le_rfl
    · exact le_iSup_of_le true le_rfl
  · exact iSup_le fun b => le_iSup_of_le (⟨_, f.pick_mem b⟩ : f.pair) le_rfl

@[expose] def ofPair (i : Bool → ι) (hi : Function.Injective i) : Focus ι :=
  ⟨i false, i true, hi.ne (by decide)⟩

lemma pick_ofPair (i : Bool → ι) (hi) : (ofPair i hi).pick = i := by
  funext b
  cases b <;> rfl

end OAI.NumberTheory.BSD.C06.Pair.Focus
