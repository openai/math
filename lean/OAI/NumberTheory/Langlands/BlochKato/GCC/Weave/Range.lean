module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Center
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Ladder.Ends

/-!
# Finite ladders for fundamental labels
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)
open LinearAlgebra.Langlands.Complexif

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {T : SubTor G} {C : T.Chamber}

variable [RootGeometry.{0}] [ConnectedSpace G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem range (hT : T.IsMax) {L : Ladder (strings C) T.coroot V}
    {m v} (d : Ladder.Stage L C.rho m v) : FiniteDimensional ℂ V := by
  classical
  let := Fintype.ofFinite T.W
  let e := ⟪m,C.rho⟫
  apply d.finite C.simple.finite_toSet (e - ∑ _u : T.W, e)
  intro b hb
  have fin := Set.toFinite {u : T.W | L.Has (u.val b)}
  obtain ⟨w,hw,max⟩ := Set.exists_max_image _ (fun u : T.W => ⟪u.val b,C.rho⟫)
    fin ⟨1,hb⟩
  have dom : C.Dominant (w.val b) := by
    refine (C.dominant_iff hT).mpr fun a ha => ?_
    rw [real_inner_comm]
    by_contra! k
    let s : strings C := ⟨_,ha⟩
    have h := d.reflect_neg s hw k
    have g : ⟪T.refl a (w.val b),C.rho⟫ ≤ ⟪w.val b,C.rho⟫ := by
      let r : T.W := ⟨_,hT.refl_mem_W (note_root s)⟩
      refine max (r*w) ?_
      change L.Has (T.refl a (w.val b))
      rw [T.refl_apply,real_inner_comm]
      exact h
    rw [T.refl_apply,inner_sub_left,real_inner_smul_left,← real_inner_comm (T.coroot a)] at g
    linarith [mul_neg_of_neg_of_pos k (C.strict_rho hT a (note_pos s))]
  have bound (u : T.W) : 0 ≤ e - ⟪u.val b,C.rho⟫ := by
    have le := C.coneLE_w hT dom (u*w⁻¹) _ (C.strict_rho hT).dominant
    have eq : (u*w⁻¹).val (w.val b) = u.val b := by
      change ((u*w⁻¹)*w).val b = _
      rw [inv_mul_cancel_right]
    rw [eq] at le
    exact sub_nonneg.mpr (le.trans (d.bound hw))
  have le : e - ⟪b,C.rho⟫ ≤ ∑ u : T.W, (e - ⟪u.val b,C.rho⟫) :=
    Finset.single_le_sum (fun u _ => bound u) (Finset.mem_univ 1)
  rw [Finset.sum_sub_distrib,orbit_height hT,sub_zero] at le
  exact sub_le_comm.mp le

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
