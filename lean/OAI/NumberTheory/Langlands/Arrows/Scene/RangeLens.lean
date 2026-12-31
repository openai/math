module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Lens
import OAI.NumberTheory.Langlands.ArrowSys.ArrowBasic
import OAI.NumberTheory.Langlands.AF.AFProdSb
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Lens constructor from range
-/

public section
namespace OAI.NumberTheory.Langlands.Arrows.Scene

variable {C D : Ac.{0}} [Abel D] [Measured D] {S : Scene C} {a b : ℝ}


theorem exists_lens (hab : a ≤ b) (F : AF C D)
    (r : ∀ X, Sb (F X) → S.P X)
    (test : ∀ {X Y} (f : Mor X Y) (u v),
      (F.map f).push u ≤ v ↔ S.arrow.arr (r X u) f (r Y v))
    (len_sb : ∀ X u, (len D).sb u = rk (r X u) - a * BT.mass (S.P X))
    (bot : ∀ X, r X ⊥ = S.anchor X a)
    (top : ∀ X, r X ⊤ = S.anchor X b)
    (inf : ∀ X u v, r X (u ⊓ v) = r X u ⊓ r X v)
    (sup : ∀ X u v, r X (u ⊔ v) = r X u ⊔ r X v)
    (fst : ∀ X Y u, S.arrow.fst (r (bip X Y) u) ∈ Set.range (r X))
    (ker : ∀ X Y u, S.arrow.ker (r (bip X Y) u) ∈ Set.range (r Y)) :
    ∃ L : S.Lens F a b, ∀ X u, L.read u = r X u := by
  have le {X} {u v} : r X u ≤ r X v ↔ u ≤ v := by
    rw [← S.arrow.arr_id, ← test, F.map_aid, Mor.aid_push]
  refine ⟨⟨hab, fun {_} => r _, le, inf _, sup _, bot, top, len_sb _, test, ?_, ?_, ?_, ?_⟩,
    fun _ _ => rfl⟩
  · intro X Y u v
    rw [← F.prodSb_eq]
    apply le_antisymm
    · rw [ArrowSys.le_pair, ← test, ← test, AF.fst_push_prodSb, AF.snd_push_prodSb]
      exact ⟨le_rfl, le_rfl⟩
    · rw [ArrowSys.pair_le, ← test, ← test, Mor.push_le_iff,
        Mor.push_le_iff, AF.inl_pull_prodSb, AF.inr_pull_prodSb]
      exact ⟨le_rfl, le_rfl⟩
  · intro X Y u
    apply le_antisymm
    · obtain ⟨v, e⟩ := fst X Y u
      rw [← e, le, test, ← ArrowSys.fst_le, e]
    · rw [ArrowSys.fst_le, ← test]
  · intro X Y u
    apply le_antisymm
    · rw [ArrowSys.le_ker, ← test, Mor.push_le_iff]
    · obtain ⟨v, e⟩ := ker X Y u
      rw [← e, le, ← Mor.push_le_iff, test, ← ArrowSys.le_ker, e]
  · intro X Y i u
    apply le_antisymm
    · rw [ArrowSys.le_tr, ← test, ← Mor.seq_push, ← AF.map_seq,
        i.hom_inv, AF.map_aid, Mor.aid_push]
    · rw [ArrowSys.tr_le, ← test]

end OAI.NumberTheory.Langlands.Arrows.Scene
