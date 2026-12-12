module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Arrangement
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Overlap
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.SpeedProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.MoreSpeed.holds
open Set RealAPI

theorem mute : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e), b.Subgrid → b.Mute := by
  eventually M =>
  intro _ e b g z ne small i j
  have : Side M := ‡Side.event
  have cheap : Limited (cnorm z) :=
    Limited.one.of_le (by transfer; exact norm_nonneg _) (small.trans (by
      rw [← exp_zero,exp_le_exp, neg_nonpos]
      exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) b.huge_k.nonneg))
  have near : (picture (b.S j.1 j.2) (b.S i.1 i.2) z).Near (r e)
      (couple (b.S j.1 j.2) (b.S i.1 i.2)) := by
    refine Limited.div_huge ?_ b.huge.sqrt
    refine Limited.one.of_abs_le ?_
    have h := ‡beat b j.1 j.2 i.1 i.2
    transfer [small,h]
    rw [← abs_eq_max_neg, abs_of_nonneg dist_nonneg]
    refine ((Vec.MoreSpeed.atA.pair_shear h).2 _).trans ((mul_le_mul_of_nonneg_left small
      (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, Real.exp_le_one_iff]
    push_cast
    linarith [e.fuel.k_one]

  obtain ⟨P,x,y⟩ : ∃ P, i ∈ Icc (south P) (north P) ∧ j ∈ Icc (south P) (north P) := by
    refine ⟨i.1.natAbs + i.2.natAbs + j.1.natAbs + j.2.natAbs, ?_⟩
    simp only [mem_Icc,south,north,Prod.le_def]; omega
  have le := x.1.trans x.2
  obtain ⟨K,bd,w⟩ := Band.exists_holds b.huge ((Limited.ofNat 24).mul (Limited.natCast P))
  have r := ((g.focus P le_rfl le).padSections Bool w).resolved
    ((g.focus P le le_rfl).padSections Bool w)
    (tutti_mono Bool (g.mono le))
  have boxes {z} (l : Limited (cnorm z)) :=
    canvas_box l ⟨g.mono y.1,g.mono y.2⟩ ⟨g.mono x.1,g.mono x.2⟩
  obtain ⟨p,q⟩ := ‡rep (b.sound j) (b.sound i)
  have eq := r.eq_of_near bd (boxes cheap)
    ((canvas_zero ..) ▸ boxes (z := 0) (by simp)) (q z) p near
  exact (play_stack_le (stroke_ne z) _ _).mp eq.le false true ne

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
