module

public import OAI.NumberTheory.Langlands.Sb.Prod
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-! Direct sums commute with functorial operations on subobjects. -/

public section

namespace OAI.NumberTheory.Langlands
open scoped Ac
open bip

variable {C D : Ac} [Abel C] [Abel D] {X Y : C}

theorem Sb.le_prod_iff (S : Sb X) (T : Sb Y) (P : Sb (bip X Y)) :
    P ≤ S.prod T ↔ fst.push P ≤ S ∧ snd.push P ≤ T := by
  rw [Mor.push_le_iff, Mor.push_le_iff, ← le_inf_iff]
  rfl

omit [Abel C] in
/-- Direct sum compatibility, given inequalities for projections and injections. -/
theorem AF.push_bipIso (F : AF C D)
    (S : Sb (F X)) (T : Sb (F Y)) (P : Sb (F (bip X Y)))
    (hi : (F.map inl).push S ≤ P) (hj : (F.map inr).push T ≤ P)
    (hf : (F.map fst).push P ≤ S) (hg : (F.map snd).push P ≤ T) :
    (F.bipIso X Y).hom.push P = S.prod T := by
  apply le_antisymm
  · rw [Sb.le_prod_iff, ← Mor.seq_push, ← Mor.seq_push,
      F.bipIso_hom_fst, F.bipIso_hom_snd]
    exact ⟨hf, hg⟩
  · rw [(F.bipIso X Y).push_eq_pull, Sb.prod_le, ← Mor.seq_pull, ← Mor.seq_pull,
      F.bipIso_inl_inv, F.bipIso_inr_inv, ← Mor.push_le_iff, ← Mor.push_le_iff]
    exact ⟨hi, hj⟩

/-- A family of operations on subobjects over `F`, functorial in the sense of respecting
`f.push S ≤ T`, automatically commutes with direct sums. -/
theorem AF.push_bipIso_of_functorial (F : AF C D) (u : ∀ X, Sb X → Sb (F X))
    (h : ∀ {X Y} (f : Mor X Y) {S T}, f.push S ≤ T → (F.map f).push (u X S) ≤ u Y T)
    (S : Sb X) (T : Sb Y) :
    (F.bipIso X Y).hom.push (u _ (S.prod T)) = (u X S).prod (u Y T) := by
  obtain ⟨ha,hb⟩ := Sb.prod_le.mp (show S.prod T ≤ S.prod T from le_rfl)
  exact F.push_bipIso _ _ _ (h _ (Mor.push_le_iff.mpr ha))
    (h _ (Mor.push_le_iff.mpr hb))
    (h _ (Sb.push_fst_prod ..).le) (h _ (Sb.push_snd_prod ..).le)

end OAI.NumberTheory.Langlands

