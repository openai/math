module

public import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus

import OAI.NumberTheory.Langlands.AG.Space.Gamma
import OAI.NumberTheory.Langlands.AG.QC.Sec.Scale

/-! # Avoidance with a globally generated line -/

namespace OAI.NumberTheory.Langlands.AG.QC

open CategoryTheory Space

variable {k : Type} [CommRing k] {K : Type} [Field K] [Algebra k K]
  {X : Space k} {L : Line X}

lemma join_pair [Infinite K] (f : X ⟶ Spec (CommAlgCat.of k K))
    {F : Set X.Pt} (hf : F.Finite) (s t : L.sheaf.Sec)
    (h : F ⊆ s.nonvanishing ∪ t.nonvanishing) :
    ∃ u : L.sheaf.Sec, F ⊆ u.nonvanishing := by
  let u (c : K) := s + t.map ((readFunctions f c).scaleEnd _)
  have ht (p : X.Pt) (hp : p ∈ F) : {c | p ∉ (u c).nonvanishing}.Subsingleton := by
    induction p using Pt.inductionField with
    | @point A _ _ x =>
      have hL := L.isLine.isBundle
      have he := h hp
      rw [Set.mem_union, s.point_mem_nonvanishing_bot hL, t.point_mem_nonvanishing_bot hL] at he
      intro c hc d hd
      have ec := not_ne_iff.mp (mt ((u c).point_mem_nonvanishing_bot hL x).mpr hc)
      have ed := not_ne_iff.mp (mt ((u d).point_mem_nonvanishing_bot hL x).mpr hd)
      simp only [u, Sec.eval_add, Sec.eval_map, Sec.scaleEnd_app] at ec ed
      by_cases hz : t.eval x = 0
      · rw [hz, smul_zero, add_zero] at ec
        exact (he.elim (· ec) (· hz)).elim
      exact (f.app x).hom.injective (smul_left_injective A hz (add_left_cancel (ec.trans ed.symm)))
  obtain ⟨c,hc⟩ := (hf.biUnion (fun p hp => (ht p hp).finite)).exists_notMem
  exact ⟨u c, fun p hp => by_contra fun hn => hc (Set.mem_biUnion hp hn)⟩

public lemma Line.avoid_finite [Infinite K] (f : X ⟶ Spec (CommAlgCat.of k K))
    (h : L.sheaf.Generated) {F : Set X.Pt} (hf : F.Finite) :
    ∃ u : L.sheaf.Sec, F ⊆ u.nonvanishing := by
  induction F, hf using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert p F _ hf ih =>
    obtain ⟨s,hs⟩ := L.generated_iff.mp h p
    obtain ⟨t,ht⟩ := ih
    apply join_pair f (hf.insert p) s t
    exact Set.insert_subset (Or.inl hs) (fun _ hp => Or.inr (ht hp))

end OAI.NumberTheory.Langlands.AG.QC
