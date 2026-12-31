module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Shortfall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Defect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes.OwesBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi

/-!
# Working with actual leakage
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac

variable {R : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G]
  (k : KernelSource R G) {X : R.C}
  (w : ℝ) (f : Profile G)
  (S : Sb X) (U : Sb ((k.T w).obj ⊗ₒ X))

theorem shortfall_inf :
    k.shortfall w f S U = R.deg U.obj - R.deg (U ⊓ k.cage w f S).obj :=
  sub_eq_sub_iff_add_eq_add.mpr (R.deg_sup_add_deg_inf ..)

theorem shortfall_defect : k.shortfall w f S U = R.deg (k.slotDefect w f S U).obj := by
  rw [shortfall_inf, cage_ker, slotDefect, R.deg_push]

theorem slotDefect_load :
    k.slotDefect w f S U = ((k.slot w f).obj ◁ₐ S.proj).push (k.load w f U) := by
  rw [slotDefect, load, ← Mor.seq_push, wr_seq_wl]

theorem shortfall_load :
    k.shortfall w f S U =
      R.deg (k.load w f U).obj -
        R.deg (k.load w f U ⊓ (tLeft (k.slot w f).obj).sub S).obj := by
  rw [shortfall_defect, slotDefect_load, R.deg_push,
    (R.exact_left _).sub_eq_ker_proj]
  rfl

theorem shortfall_load_chi (h : IsTorsion S.quot) (ν : ℝ) :
    k.shortfall w f S U =
      R.chi ν (k.load w f U).obj -
        R.chi ν (k.load w f U ⊓ (tLeft (k.slot w f).obj).sub S).obj := by
  rw [shortfall_defect, ← R.chi_of_torsion ν (k.slotDefect w f S U).obj,
    slotDefect_load, R.chi_push, (R.exact_left _).sub_eq_ker_proj]
  rfl

theorem shortfall_nonneg (h : IsTorsion S.quot) : 0 ≤ k.shortfall w f S U := by
  rw [shortfall_defect]
  exact R.deg_nonneg _

theorem shortfall_mono (h : IsTorsion S.quot) :
    Monotone (k.shortfall w f S) := by
  simp only [Monotone, shortfall_defect]
  exact fun _ _ hl => R.deg_strictMono.monotone (Mor.push_mono _ hl)

theorem shortfall_le (h : IsTorsion S.quot) :
    k.shortfall w f S U ≤ R.rk (k.slot w f).obj * R.deg S.quot := by
  rw [shortfall_defect]
  refine (R.deg_strictMono.monotone le_top).trans ?_
  rw [R.deg_top, R.deg_tensor, IsTorsion.rk_eq S.quot, mul_zero, add_zero]

theorem owes_shortfall (h : IsTorsion S.quot) (ν : ℝ) :
    R.Owes ν U (k.cage w f S) (k.shortfall w f S U) := by
  rw [shortfall_defect, ← R.chi_of_torsion ν]
  exact k.owes_slotDefect ..

variable {k w S U} [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    {l : Filter (Profile G)}

theorem Fine.obs (h : k.Fine l w S U) (hs : IsTorsion S.quot) (ht : (k.T w).Neutral)
    (hx : NeutralObj X) (hu : NeutralObj U.obj) : k.Obs l w S U :=
  ⟨ht, hx, hu, fun ε he => (h ε he).mono fun _ hf =>
    (k.owes_shortfall _ _ _ _ hs _).mono le_rfl hf⟩

theorem Fine.filter_mono (h : k.Fine l w S U) {l' : Filter (Profile G)} (hl : l' ≤ l) :
    k.Fine l' w S U :=
  fun ε he => (h ε he).filter_mono hl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
