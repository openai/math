module

public import OAI.NumberTheory.Langlands.CLaws
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.NumberTheory.Langlands.SbFactor

/-! # Advancing along a cut -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CForm

open CategoryTheory.Langlands Geometry.Langlands
open scoped Ac
open EBT
universe u
variable [GenericSeed.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C}


variable {x y : CForm P}

theorem restrict_le_of {i : Mor Q P} (hi : i.Monic) {j : Mor R P} (hj : j.Monic)
    (e : i.range ≤ j.range) (h : restrict hj x ≤ restrict hj y) :
    restrict hi x ≤ restrict hi y := by
  rw [le_restrict]
  have k : Integral (restrict hi x) x i := (le_restrict hi).mp le_rfl
  suffices Integral (restrict hi x) y (hj.lift i e ≫ₐ j) by rwa [hj.lift_seq] at this
  rw [← integral_restrict (hi := hj)]
  apply Integral.mono _ le_rfl h
  rwa [integral_restrict, hj.lift_seq]

/-- Join with the cut restriction shifted by d. -/
def chip (x : CForm P) (U : Sb P) (d : ℝ) : CForm P :=
  push U.incl (eshift (restrict U.incl_monic x) d) x

theorem chip_le (U : Sb P) (d : ℝ) :
    chip x U d ≤ y ↔ x ≤ y ∧
      restrict U.incl_monic (eshift x d) ≤ restrict U.incl_monic y := by
  rw [restrict_eshift,chip,push_le,and_comm,le_restrict]

theorem le_chip (U : Sb P) (d : ℝ) : x ≤ chip x U d :=
  ((chip_le ..).mp le_rfl).1

theorem chip_range (x : CForm P) {i : Mor Q P} (hi : i.Monic) (d : ℝ) :
    chip x i.range d = push i (eshift (restrict hi x) d) x := by
  refine eq_of_forall_ge_iff fun y ↦ ?_
  rw [chip_le,push_le, ← restrict_eshift, ← le_restrict (hi := hi),and_comm]
  exact and_congr ⟨restrict_le_of _ _ (by simp),
    restrict_le_of _ _ (by simp)⟩ Iff.rfl

theorem chip_eshift (x : CForm P) (c : ℝ) (U : Sb P) (d : ℝ) :
    chip (eshift x c) U d = eshift (chip x U d) c := by
  rw [chip,chip,restrict_eshift,eshift_add,add_comm, ← eshift_add,push_eshift]

open LForm BL

theorem chip_base {A : FB C} (U : Sb (gen C A)) {d : ℝ} (hd : 0 ≤ d) :
    chip (Finish.mk (LForm.base A)) U d =
      Finish.mk (((ofSb (genRed d U)).move d).toForm) := by
  obtain ⟨B,_,i,_,s,rfl⟩ := gen_lift_cut U
  rw [chip_range _ s.mono.gen,restrict_mk,LForm.restrict_base s.mono,
    genRed_range s.mono,ofSb_range hd,toForm_move,toForm_push,toForm_base,
    toForm_move,toForm_base,bmapGen_bd]
  simpa using push_eshift ((gen C).map i) (Finish.mk (LForm.base B))
    (eshift (Finish.mk (LForm.base A)) (-d)) d

end OAI.NumberTheory.Langlands.CForm
