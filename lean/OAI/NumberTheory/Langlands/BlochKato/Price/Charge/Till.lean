module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Semiring
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler
public import OAI.NumberTheory.Langlands.BlochKato.Price.Soft

/-!
# Full-patch sums
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Charge

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K]
variable {p : Finset I} {C : Pre O K (p : Set I)} (P : Charge C)

lemma ofBill_add (hp : p.Nonempty) (x y) :
    P.ofBill (x+y) = soft (P.width p) (P.ofBill x) (P.ofBill y) := by
  obtain ⟨a, rfl⟩ := C.bill_surjective x
  obtain ⟨b, rfl⟩ := C.bill_surjective y
  rw [← C.bill_pair rfl, ofBill_bill, ofBill_bill, ofBill_bill]
  exact P.pair ⟨hp, subset_rfl⟩ (C.lives_full _) (C.lives_full _)

lemma ofBill_sum (hp : p.Nonempty) {α : Type} [Fintype α] (f : α → C.Doc Unit) :
    P.ofBill (∑ i, f i) = softs (P.width p) (fun i => P.ofBill (f i)) := by
  suffices ∀ n (g : Fin n → C.Doc Unit),
      P.ofBill (∑ i, g i) = softs (P.width p) (fun i => P.ofBill (g i)) by
    let e := (Fintype.equivFin α).symm
    rw [← e.sum_comp f, this]
    exact softs_equiv _ e (fun i => P.ofBill (f i))
  intro n g
  induction n with
  | zero => rw [Fin.sum_univ_zero, map_zero, softs_empty]
  | succ n ih =>
    rw [Fin.sum_univ_succ, P.ofBill_add hp, ih, softs_fin_cons
      (P.width_nonneg ⟨hp, subset_rfl⟩) (fun i => P.ofBill_nn (g i))]

end OAI.NumberTheory.Langlands.BlochKato.Price.Charge
