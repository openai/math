module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.SleeveAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Diorama.Bazaar
import OAI.NumberTheory.Langlands.Meter.Cell
import OAI.NumberTheory.Langlands.Sb.Project

/-!
# Tailored from Ledger
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped Ac

private theorem split_exists {D : Ac} [Abel D] {Z : D} {A B : Sb Z} (h : IsCompl A B) :
    ∃ f, A.incl ≫ₐ f = aid _ ∧ ∀ T : Sb Z, T ≤ B → T.incl ≫ₐ f = 0 := by
  refine ⟨A.lift (A.project B h) (by simp), ?_, ?_⟩
  · refine Mor.ext fun x => ?_
    apply A.incl_monic
    simp
  · intro T hT
    refine Mor.ext fun x => ?_
    apply A.incl_monic
    simpa using hT (T.incl_mem x)

open Mirror Spindle Entangle Var

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] [Tensor C] [Space C]
variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] [Tensor D] [Space D]
variable {I : Type} {M : ModeAlg} {Λ : Type} [MeasurableSpace Λ] [Fintype Λ]
  [MeasurableSingletonClass Λ] {x : I → C} {Z : D}

theorem Tailored.ofValid {U : UFrame I} {τ : BaseToll Λ} {d : Diorama M Λ x Z}
    (h : d.Valid U τ) : Tailored d.s (d.show τ) := by
  classical
  have meas (w : Tree) (S : Set (w.pos → Λ)) :
      MeasurableSet (Prod.fst ⁻¹' S : Set (LeafBox Λ w)) :=
    (Set.toFinite S).measurableSet.preimage measurable_fst
  constructor
  · intro w c p K bid
    refine ⟨bid.1, fun t ht => ?_⟩
    unfold Ticket.degree Ticket.test
    rw [map_list_sum]
    apply List.sum_eq_zero
    simp only [List.map_map,List.mem_map]
    rintro _ ⟨x,hx,rfl⟩
    exact bid.2 t.p x (ht x hx)
  · intro w l
    refine ⟨h.ledger.regular w .one _, fun p y _ => ?_⟩
    change (d.s.d w .one p).deg ((d.l.meter w .one).cell _) _ = 0
    rw [h.ledger.flat]
    rfl
  · intro w K hl
    let m := d.l.meter w .one
    suffices ∀ S : Set (w.pos → Λ), S.Finite → m.cell (Prod.fst ⁻¹' S) ≤ K by
      simpa using this Set.univ (Set.toFinite _)
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty => simp
    | @insert l S _ _ ih =>
      rw [← Set.singleton_union, Set.preimage_union, m.cell_union (meas w _) (meas w _)]
      exact sup_le (hl l) ih
  · intro w l
    let m := d.l.meter w .one
    obtain ⟨f,hf,g⟩ := split_exists (m.cell_isCompl (meas w {l}))
    refine ⟨f,hf,fun k h => g _ (m.cell_mono (meas w {k}) (meas w {l}).compl ?_)⟩
    exact fun y (hk : y.1 = k) (hl : y.1 = l) => h (hl.symm.trans hk)

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
