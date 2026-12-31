module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Test
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Transfer
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Universal model for all tests
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

open Filter

variable {ι C T : Type} [AddCommGroup C] [Lattice C] [Module ℝ C] [Fintype ι]
    {F : Frame ι C} {charge : T → C} {eqs : Set (Word T)} {bits : Prop}

private theorem transfer_win {I : Type} {l : Filter I} {R : I → Type} [∀ i, CommRing (R i)]
    {N : (i : I) → Model C T (R i)} {M : Model C T (Limit l R)}
    (h : Transfer (Photo.id l R) N M) {D : Test ι T bits}
    (x : (i : I) → D.s.index → R i) (hx : ∀ i, (N i).Okay F D (x i))
    (ha : ∃ᶠ i in l, (N i).Active D (x i)) :
    M.Win F D := by
  let y v := Limit.q l R (fun i => x i v)
  have r (v) : (Photo.id l R).Rep (y v) (fun i => x i v) := Photo.rep_id _
  refine ⟨y,⟨?_,?_⟩,?_⟩
  · exact fun v => h.domain (r v) (Eventually.of_forall fun i => (hx i).mem v)
  · intro j
    have t := h.eval r (D.term j)
    rw [h.packet _ _ t, t.eq (Photo.zero _)]
    exact fun g => g.mono fun i => (hx i).kill j
  · intro e
    apply ha
    simp only [Model.Active,not_not]
    rw [eventually_all]
    exact fun v => ((h.slice _ (r v)).eq (Photo.zero _)).mp (e v)

theorem CanTest.universal (h : CanTest F charge eqs bits) :
    ∃ (X : Type) (_ : CommRing X) (M : Model C T X),
      M.Valid F charge eqs bits ∧ ∀ D : Test ι T bits, M.Win F D := by
  let I := Test ι T bits × Finset (Word T)
  let l : Filter I := comap Prod.snd atTop
  let e (i : I) := eqs ∩ (i.2 : Set (Word T))
  choose R inst N hv hw using fun i : I =>
    h i.1 (e i) Set.inter_subset_left (i.2.finite_toSet.inter_of_right _)
  obtain ⟨M,ht⟩ := Transfer.exists_model (P := Photo.id l R) (N := N)
    (fun _ => ⟨_,Photo.rep_id _⟩) (fun _ => .id _)
  refine ⟨_,_,M,ht.valid hv ?_, ?_⟩
  · intro w hw
    have t : Tendsto Prod.snd l atTop := tendsto_comap
    filter_upwards [t.eventually (eventually_ge_atTop {w})] with i hi
    exact ⟨hw,hi (Finset.mem_singleton_self w)⟩
  intro D
  have pick (i : I) : ∃ x, (N i).Okay F D x ∧ (D = i.1 → (N i).Active D x) := by
    by_cases he : D = i.1
    · subst D
      obtain ⟨x,hx,ha⟩ := hw i
      exact ⟨x,hx,fun _ => ha⟩
    · exact ⟨0,(hv i).zero D,fun h => (he h).elim⟩
  choose x hx ha using pick
  apply transfer_win ht x hx
  intro h
  have t : Tendsto (Prod.mk D) atTop l := tendsto_comap_iff.mpr tendsto_id
  obtain ⟨s,hs⟩ := (t.eventually h).exists
  exact hs (ha (D,s) rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
