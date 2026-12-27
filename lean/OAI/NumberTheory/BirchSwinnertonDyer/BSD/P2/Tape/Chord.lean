module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Knot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Booth.FinalAct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good] [T.Detection] [Neutral X]


private def Closed (T : Tape A) (x : Cut X) (K : Finset (Knot F X)) :=
  ∀ a, T.deficit (T.braid K) (patch K 1) x a = 0

omit [H.Good A] [Neutral X] [Shifts A] in
private lemma loss_inf (S : Subobject X) {d e : Depth A} {L M : Subobject X}
    (h : d.Coprm e) (l : d.down X ≤ L) (m : e.down X ≤ M) :
    dgap S (L ⊓ M) = dgap S L + dgap S M := by
  have z : (S ⊓ L) ⊔ (S ⊓ M) = S := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
    conv_lhs => rw [← h.onSub_sup S]
    exact sup_le_sup (le_inf (d.onSub_le _) ((d.onSub_le_down S).trans l))
      (le_inf (e.onSub_le _) ((e.onSub_le_down S).trans m))
  simp only [dgap_eq]
  have a := dgap_eq (S ⊓ L) (S ⊓ M)
  rw [dgap, z, show (S ⊓ L) ⊓ (S ⊓ M) = S ⊓ (L ⊓ M) by
    rw [inf_inf_inf_comm, inf_idem]] at a
  linarith only [a]

variable {x : Cut X}

omit [T.Detection] in
private lemma Closed.leak {K : Finset (Knot F X)} (k : T.Closed x K) (c : T.Core F x)
    (a) : dirDist (T.Γ a x) (T.braid K a) = fee (patch K 1) x a :=
  sub_eq_zero.mp ((deficit_fee _ _ c a).symm.trans (k a))

private lemma Closed.union [DecidableEq (Knot F X)] (c : T.Core F x) (r : Rational x)
    {K L : Finset (Knot F X)} (k : T.Closed x K) (l : T.Closed x L)
    {d e : Depth A} (h : d.Coprm e)
    (dk : d.down X ≤ patch K 1) (el : e.down X ≤ patch L 1) :
    T.Closed x (K ∪ L) := by
  refine (T.judged_braid _).close (liftCut_patch _ _) c r
    (f := fun a => fee (patch K 1) x a + fee (patch L 1) x a) ?_
    (Eventually.of_forall fun a => ?_)
  · rw [patch_union, loss_inf _ h dk el]
    exact (tendsto_fee (liftCut_patch _ _) r).add (tendsto_fee (liftCut_patch _ _) r)
  · rw [braid_union, dirDist_inf, ← k.leak c, ← l.leak c]
    exact add_le_add le_rfl (dirDist_mono inf_le_left le_rfl)

private lemma close_places (c : T.Core F x) (r : Rational x) (s : ℝ) (hs : 0 ≤ s)
    (D : Finset (Place F)) (K : Finset (Knot F X)) (h : ∀ k ∈ K, k.v ∈ D ∧ k.s ≤ s) :
    T.Closed x K ∧ (∑ v ∈ D, A.shiftAt F v s).down X ≤ patch K 1 := by
  classical
  induction D using Finset.induction_on generalizing K with
  | empty =>
    have : K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by simpa using (h k hk).1
    subst K
    refine ⟨(T.judged_braid ∅).close (liftCut_patch _ _) c r tendsto_const_nhds ?_, by simp⟩
    simp only [patch_empty, braid_empty, dirDist_top, dgap_zero le_top, le_refl]
    exact Eventually.of_forall fun _ => trivial
  | @insert v D hv ih =>
    let i : Booth A F := ⟨v,s,hs⟩
    let L := K.filter fun k => k.v = v
    let M := K.filter fun k => ¬ k.v = v
    have solo := i.exact_braid (T := T) L (fun k hk =>
      let g := Finset.mem_filter.mp hk
      ⟨g.2,(h k g.1).2⟩)
    obtain ⟨m,d⟩ := ih M fun k hk =>
      let g := Finset.mem_filter.mp hk
      ⟨(Finset.mem_insert.mp (h k g.1).1).resolve_left g.2,(h k g.1).2⟩
    have cp : (A.shiftAt F v s).Coprm (∑ u ∈ D, A.shiftAt F u s) :=
      Depth.coprm_sum_right fun u hu => A.shiftAt_coprm F (ne_of_mem_of_not_mem hu hv).symm s s
    rw [← show L ∪ M = K from Finset.filter_union_filter_not_eq _ _]
    refine ⟨Closed.union c r (solo.close (T.judged_braid L) c r) m cp solo.local_le d, ?_⟩
    rw [Finset.sum_insert hv, cp.down_inf, patch_union]
    exact inf_le_inf solo.local_le d

/-- Rank formula with linear pin conditions. -/
theorem Core.size_braid {s : Cut X} (hs : T.Core F s) (rs : Rational s)
    (K : Finset (Knot F X)) (w : ℝ) :
    size (T.Γ w s ⊓ T.braid K w) =
      H0 ((sat s ⊓ patch K 1 : Subobject X) : A.C) w := by
  classical
  obtain ⟨a,ha⟩ := (K.finite_toSet.image Knot.s).bddAbove
  have p := (close_places hs rs (max 0 a) (le_max_left ..) (K.image Knot.v) K
    (fun k hk => ⟨Finset.mem_image_of_mem _ hk,
      (ha (Set.mem_image_of_mem _ hk)).trans (le_max_right ..)⟩)).1 w
  rw [deficit, inf_comm (patch K 1), sub_eq_zero] at p
  exact p.symm

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
