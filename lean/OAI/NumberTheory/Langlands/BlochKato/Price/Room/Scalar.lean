module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler

/-!
# Testing scalar licenses

An ordinary environment can be evaluated by one flattened ordinary test
(independent of room presentation).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Room

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I} (C : Room k s)

def Spotted : Prop :=
  ∀ x : C.V, ∃ a : Plain k I, a.On s ∧ C.draw a = x

def blot (P : Pencil k I) (z : ℕ → Plain k I) : Plain k I :=
  P.sum fun m p => p.sum fun i u => (z i).sum fun n v => Finsupp.single (m.zip n) (u * v)

omit [IsUltrametricDist k] in
lemma blot_on {P : Pencil k I} (h : P.On s) {z : ℕ → Plain k I} (hz : ∀ i, (z i).On s) :
    (blot P z).On s := by
  intro x hx
  by_contra bad
  apply (Finsupp.mem_support_iff.mp hx)
  simp only [blot, Finsupp.sum_apply]
  simp only [Finsupp.sum]
  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun n hn => ?_
  have ne : m.zip n ≠ x := fun e => bad (e ▸ (h m hm).zip (hz i n hn))
  simp [ne]

lemma h_blot (P : Pencil k I) (z : ℕ → Plain k I) :
    C.h (C.eval P (C.draw ∘ z)) = C.h (C.draw (blot P z)) := by
  have e :
    C.note (fun j : Mark I × Mark I => C.label j.1 (C.mark j.2)) =
    C.note (fun j => C.mark (j.1.zip j.2)) := by
      rw [C.toPre.note_mark_zip Prod.fst Prod.snd]
      exact C.toPre.note_label _ _
  apply C.h_bill_eq
  apply Pre.bill_lin e
  intro T _ _ f g hg
  have he (m n) : f (C.label m (C.mark n)) = g (C.mark (m.zip n)) := hg (m,n)
  rw [Pre.eval]
  conv_lhs => simp only [Function.comp_apply, Pre.draw_apply]
  simp only [blot, Finsupp.sum, Finset.smul_sum, map_sum, map_smul,
    Pre.draw_single, he, smul_smul]

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
