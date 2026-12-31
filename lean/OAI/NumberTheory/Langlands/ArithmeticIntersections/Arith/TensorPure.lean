module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
public import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Exactness after tensoring a sequence ending in a bundle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {X Y Z : R.C}

private theorem swap_apply {A B : R.C} (f : Mor X Y) (g : Mor A B) (x : El (X ⊗ₒ A)) :
    (Y ◁ₐ g) ((f ▷ₐ A) x) = (f ▷ₐ B) ((X ◁ₐ g) x) := by
  rw [← Mor.seq_apply, ← Mor.seq_apply, wr_seq_wl, wl_seq_wr]

theorem short_wr [IsBundle Z] {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g) (A : R.C) :
    ShortExactA (f ▷ₐ A) (g ▷ₐ A) := by
  have hr := R.rightExact_right A h.exact h.epic
  refine ⟨Mor.monic_iff.mpr ?_, hr.1, hr.2⟩
  obtain ⟨B, p, hb, hp⟩ := R.cover' A
  have : IsBundle B := ⟨hb⟩
  let K := p.ker.obj
  let i : Mor K B := p.ker.incl
  have rows (U : R.C) : ExactA (U ◁ₐ i) (U ◁ₐ p) ∧ (U ◁ₐ p).Epic :=
    R.rightExact_left U p.exact_ker hp
  have col : ShortExactA (f ▷ₐ B) (g ▷ₐ B) := R.exact_right B h
  intro x' hx'
  obtain ⟨x, rfl⟩ := (rows X).2 x'
  rw [← swap_apply] at hx'
  obtain ⟨y, hy⟩ := (rows Y).1.exists_of_eq_zero hx'
  have hi : (Z ◁ₐ i).Monic := (R.exact_left Z).map_monic p.ker.incl_monic
  have hz : (g ▷ₐ K) y = 0 := hi (by rw [swap_apply, hy, col.exact.apply_eq_zero]; simp)
  have ck : ExactA (f ▷ₐ K) (g ▷ₐ K) := (R.rightExact_right K h.exact h.epic).1
  obtain ⟨z, hz⟩ := ck.exists_of_eq_zero hz
  have hx : (X ◁ₐ i) z = x := col.monic (by rw [← swap_apply, hz, hy])
  rw [← hx, (rows X).1.apply_eq_zero]

theorem short_wl [IsBundle Z] {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g) (A : R.C) :
    ShortExactA (A ◁ₐ f) (A ◁ₐ g) := by
  have hr := R.rightExact_left A h.exact h.epic
  refine ⟨?_, hr.1, hr.2⟩
  apply Mor.Monic.of_seq (g := (tBraid A Y).hom)
  rw [tBraid_nat]
  exact (tBraid ..).hom_monic.seq (short_wr h A).monic

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
