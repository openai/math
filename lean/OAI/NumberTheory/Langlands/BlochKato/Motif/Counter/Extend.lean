module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorEval

/-!
# Extending clear divisors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open ArithmeticIntersections.Packet Slots

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} {S : Space} {A : Slots G J S}
variable [A.DivisorLaws] (h : A.Scene)

omit [A.DivisorLaws] in
private lemma dg [A.DivisorAlgebra] {D E : A.Divisor} (d : D ⊓ E = 0) :
    (D ⊔ E : A.Divisor).deg = D.deg + E.deg := by
  rw [← Divisor.deg_add, ← Divisor.sup_add_inf, d, add_zero]

include h

lemma clear_iff [A.DivisorAlgebra] (D : A.Divisor) (i : J) :
    ClearOf D i ↔ ∀ f, D ⊓ A.slotDivisor (.single i f) = 0 := by
  let : Nonempty J := ⟨i⟩
  constructor
  · intro c f
    obtain ⟨P, w⟩ := Chart.exists_width G J (D.deg + f.mass + 1)
    refine le_antisymm ((h.divisor_le_iff (P := P) (by
      rw [Divisor.deg_zero, w]
      linarith [D.nonneg, f.mass_nonneg])).2 ?_) bot_le
    rw [Divisor.zero_apply, ← c P f (by rw [w]; linarith), ← A.slotDivisor_apply]
    exact le_inf (Divisor.monotone _ inf_le_left) (Divisor.monotone _ inf_le_right)
  · intro c P f hp
    rw [← A.slotDivisor_apply, ← Divisor.inf_apply h, c, Divisor.zero_apply]
    rw [dg (c f), deg_slotDivisor, MP.mass_single]
    exact hp.le

lemma enlarge [Infinite J] {D : A.Divisor} {i : J} (d : ClearOf D i) (z : Profile G) :
    ∃ E : A.Divisor, E.deg = D.deg + z.mass ∧
      (∀ P, E P = D P ⊔ A.slot P (.single i z)) ∧
      ∀ k, i ≠ k → ClearOf D k → ClearOf E k := by
  let := h.divisorAlgebra
  refine ⟨D ⊔ A.slotDivisor (.single i z), ?_, fun P => ?_, fun k hik ck => ?_⟩
  · rw [dg ((clear_iff h D i).mp d z), deg_slotDivisor, MP.mass_single]
  · rw [Divisor.sup_apply _ _ h, slotDivisor_apply]
  · rw [clear_iff h]
    intro f
    have m : Finsupp.single i z ⊓ Finsupp.single k f = 0 := by
      ext j : 1
      rw [Finsupp.inf_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases e : i = j
      · subst j
        rw [Finsupp.single_eq_of_ne hik, inf_eq_right.mpr (by exact bot_le)]
      · rw [Finsupp.single_eq_of_ne (Ne.symm e), inf_eq_left.mpr (by exact bot_le)]
    rw [inf_sup_right, (clear_iff h D k).mp ck f, ← h.mds.slotDivisor_inf, m,
      Divisor.slotDivisor_zero, sup_idem]

lemma blank :
    ∃ D : A.Divisor, D.deg = 0 ∧ (∀ P, D P = (A.obj P).lo) ∧ (∀ i, ClearOf D i) := by
  let := h.divisorAlgebra
  exact ⟨0, Divisor.deg_zero, Divisor.zero_apply, fun i =>
    (clear_iff h 0 i).mpr (fun _ => inf_eq_left.mpr bot_le)⟩

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
