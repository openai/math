module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Read
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Fitting
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Label
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Finset
import Mathlib.Tactic.Linarith

/-!
# Fitting turns the reading property into a test

For every Borel event of the test we bound rank modulo the enlarged
input event. On an independent family of chunks of high total rank the
desired containment is exact on each chunk.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet OAI.NumberTheory.HeckeWeil.AR C08.Approx

private theorem len_chunks {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
    {J : Type} [MeasurableSpace J] [MeasurableSingletonClass J]
    (Q : Label X.End J) (V : J → C.Cut) (h : ∀ j, V j ≤ Q.cut {j}) (s : Finset J) :
    len (s.sup V) = ∑ j ∈ s, len (V j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have le : s.sup V ≤ Q.cut s := Finset.sup_le fun j hj =>
      (h j).trans (Q.cut_mono s.measurableSet (Set.singleton_subset_iff.mpr hj))
    have disj : Disjoint (V i) (s.sup V) :=
      Disjoint.mono (h i) le (Q.cut_disjoint (by simpa))
    rw [Finset.sum_insert hi, Finset.sup_insert, ← ih, ← len_val,
      disj.eq_bot, Cut.len_bot, zero_add]


private theorem chunks {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
    {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (Q : Label X.End J) (V : J → C.Cut) (h : ∀ j, V j ≤ Q.cut {j})
    {ε : ℝ} (mass : (1 - ε) * X.rk ≤ ∑ j, len (V j))
    {O : Set J} {W : C.Cut} (good : ∀ j ∈ O, V j ≤ W) :
    gap (Q.cut O) W ≤ ε * X.rk := by
  have m : MeasurableSet O := .of_discrete
  have le : Finset.univ.sup V ≤ (Q.cut O ⊓ W) ⊔ Q.cut Oᶜ := by
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j ∈ O
    · exact le_sup_of_le_left (le_inf
        ((h j).trans (Q.cut_mono m (by simpa))) (good j hj))
    · exact le_sup_of_le_right ((h j).trans (Q.cut_mono m.compl (by simpa)))
  rw [← len_chunks Q V h] at mass
  have e := len_val (Q.cut O) (Q.cut Oᶜ)
  rw [(Q.cut_disjoint_compl m).eq_bot, Cut.len_bot, Q.cut_sup_compl m, Ob.len_full] at e
  have b := mass.trans (len_mono le)
  rw [gap_eq]
  linarith [len_val (Q.cut O ⊓ W) (Q.cut Oᶜ),
    Cut.len_nonneg (Q.cut O ⊓ W ⊓ Q.cut Oᶜ)]


public theorem readTask [FittingTask] : ReadTask where
  read := by
    intro C _ _ _ _ _ _ char exactComm K _ _ _ _ _ bi ε hε hε'
    obtain ⟨δ, hδ, f⟩ := exactComm K bi ε hε hε'
    refine ⟨δ, hδ, ?_⟩
    intro I _ _ _ _
    obtain ⟨α, hα, g⟩ := f I
    refine ⟨α, hα, ?_⟩
    intro X P k hx hp
    obtain ⟨J, _, _, n, v, S, H, d, hs, hh, mass, comm, comm'⟩ :=
      g X _ k hx P.completeOrthogonal hp
    let : MeasurableSpace J := ⊤
    let : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
    obtain ⟨Q, cover, cent⟩ := FittingTask.decode char d n
    refine ⟨S, H, Q.map v, hs, hh, ?_, ?_⟩
    · have c {Y : C.Ob} (s t : Slot (X * S * (X * S) * H) Y)
          (h : Commute (s.op d) (t.op d)) :
          (s.lab (Q.map v)).Commutes (t.lab (Q.map v)) := by
        intro A B
        obtain ⟨A', hA⟩ := Q.event_map_mem v A
        obtain ⟨B', hB⟩ := Q.event_map_mem v B
        rw [Slot.event_lab, Slot.event_lab, ← hA, ← hB]
        exact cent s _ (cent t _ h.symm B').symm A'
      refine ⟨c _ _ comm, ?_⟩
      rw [TestCol, ← Slot.comp_lab, ← Slot.comp_lab]
      exact c _ _ comm'

    · intro O hO
      rw [Label.cut_map _ (measurable_of_finite v) hO]
      refine chunks Q _ (fun j => ?_) mass ?_
      · exact inf_le_left.trans (cover j)
      · intro j hj
        rw [← P.event_finset, ← Slot.cut_im, Label.arr_event, Label.im_proj]
        refine inf_le_right.trans <| Slot.cut_mono _ (P.cut_mono .of_discrete ?_)
        intro i hi
        exact ⟨v j, hj, (Finset.mem_filter.mp hi).2⟩

end OAI.NumberTheory.BSD.RADCOM.Split
