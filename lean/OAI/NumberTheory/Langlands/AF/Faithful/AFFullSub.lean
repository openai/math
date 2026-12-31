module

public import OAI.NumberTheory.Langlands.AF.AFPair
public import OAI.NumberTheory.Langlands.AFExact

/-! # A graph criterion for fullness -/

public section

namespace OAI.NumberTheory.Langlands.AF.Faithful

open scoped Ac
open bip

variable {C D : Ac} [Abel C] [Abel D] {F : AF C D} {X Y : C}

theorem exists_of_sub_graph (hf : F.Faithful) (f : Mor (F X) (F Y))
    (S : Sb (bip X Y)) (hs : F.sub S = F.graphSb f) : ∃ g, F.map g = f := by
  let a : Mor S.obj X := S.incl ≫ₐ fst
  let b : Mor S.obj Y := S.incl ≫ₐ snd
  have e : F.map a ≫ₐ f = F.map b := by
    unfold a b
    rw [map_seq, map_seq]
    refine Mor.ext fun z => ?_
    rw [Mor.seq_apply, Mor.seq_apply, Mor.seq_apply]
    apply F.mem_graphSb.mp
    rw [← hs]
    exact ⟨z, rfl⟩
  have ep : (F.map a).Epic := by
    intro x
    have : F.pair x (f x) ∈ F.sub S := hs.symm ▸ F.pair_mem_graphSb.mpr rfl
    obtain ⟨z, ez⟩ := this
    refine ⟨z, ?_⟩
    unfold a
    rw [map_seq, Mor.seq_apply, ez, F.fst_pair]
  have mono : a.Monic := by
    refine Mor.monic_of_cancel fun i j hij => S.incl_monic.cancel.mp ?_
    apply ext_in <;> rw [Mor.seq_assoc, Mor.seq_assoc]
    · exact hij
    · change i ≫ₐ b = j ≫ₐ b
      apply hf
      rw [map_seq, F.map_seq j, ← e, ← Mor.seq_assoc, ← map_seq, hij, map_seq, Mor.seq_assoc]
  obtain ⟨k, _, hk⟩ := mono.isIso (hf.of_map_epic ep)
  exact ⟨k ≫ₐ b, by rw [map_seq, ← e, ← Mor.seq_assoc, ← map_seq, hk, map_aid, Mor.aid_seq]⟩

theorem full_of_sub_surjective (hf : F.Faithful)
    (h : ∀ X, Function.Surjective (F.sub (X := X))) : F.Full := by
  intro X Y f
  obtain ⟨S, hs⟩ := h _ (F.graphSb f)
  exact hf.exists_of_sub_graph f S hs

end OAI.NumberTheory.Langlands.AF.Faithful
