module

public import Mathlib.Data.Fintype.Lattice

import OAI.NumberTheory.Langlands.SbFactor

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Inserter
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.PowerRetract
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcBasic

/-! A power cylinder is covered by boundedly many plugs. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications

open scoped Ac

variable {B : Bench} {X E : B.N}

private theorem spread {n : ℕ} (h : B.rank E ≤ n) (f : B.Arr X X) :
    ∃ (q : Fin n → B.Arr (tUnit _) E) (g : Fin n → B.Arr (X ⊗ₒ E) X),
      B.A.wr f E = ∑ i, g i ≫ₐ f ≫ₐ plug B X (q i) := by
  obtain ⟨r,t,s⟩ := B.s.exists_tiny f
  obtain ⟨p,q,e,-,s'⟩ := B.power_retract (B.S.bank_top.sdiff t) h
  refine ⟨q, (fun i => B.A.wl _ (p i) ≫ₐ B.F.map (tRUnit X).hom), ?_⟩
  have sum : B.A.wl X (∑ i, p i ≫ₐ q i) = ∑ i, B.A.wl X (p i ≫ₐ q i) :=
    map_sum (AddMonoidHom.mk' _ (B.A.wl_add X)) _ _
  rw [e, Active.wl_aid] at sum
  rw [← Mor.aid_seq (B.A.wr f E), sum, Mor.sum_seq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have c := s.commute (s' i) disjoint_sdiff_self_right
  rw [Active.wl_seq, Mor.seq_assoc, ← c, plug, Mor.seq_assoc,
    ← Mor.seq_assoc _ f, ← B.A.wr_unit]
  simp [Mor.seq_assoc]
  rw [← Mor.seq_assoc (B.F.map _), ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq]

private theorem gather {C : Ac} [Abel C] {x y : C} {ι : Type} [Fintype ι]
    {f : ι → Mor x y} {s : Sb y} (h : ∀ i, (f i).range ≤ s) : (∑ i, f i).range ≤ s := by
  rw [← s.ker_proj, Mor.range_le_ker_iff, Mor.sum_seq]
  exact Finset.sum_eq_zero (fun i _ => Mor.range_le_ker_iff.mp (by rw [s.ker_proj]; exact h i))

theorem plug_cover {H : Heart} {e : B.Eye H} (w : e.Power) (rich : e.Rich)
    {n : ℕ} (h : B.rank E ≤ n) (K : Sb (e.eval X)) :
    ∃ q : Fin n → B.Arr (tUnit _) E,
      w.cyl E K ≤ Finset.univ.sup fun i => (e.map (plug B X (q i))).push K := by
  obtain ⟨f,rfl⟩ := rich.range K
  obtain ⟨q,g,step⟩ := spread h f
  refine ⟨q,?_⟩
  rw [← Mor.push_top, w.cyl_push, w.cyl_top, Mor.push_top, ← e.map_wr]
  erw [step]
  unfold Bench.Eye.map
  rw [AF.map_sum]
  refine gather fun i => le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
  rw [AF.map_seq, AF.map_seq]
  apply (Mor.range_seq_le ..).trans
  rw [Mor.range_seq]
  rw [Mor.push_top]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
