module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Scale
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Center

/-!
# Fundamental label and a lattice multiple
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

open Classical in
theorem label (hT : T.IsMax) (C : T.Chamber) (a : T.h) :
    ∃ m : T.h,
      (∀ b ∈ C.simple, ⟪m,T.coroot b⟫ = if b = a then 1 else 0) ∧
      C.Dominant m ∧ ∃ k : ℕ, 0 < k ∧ (k:ℝ) • m ∈ T.X := by
  obtain ⟨x,h⟩ := dual_coroots hT (fun b : strings C => if b.val = a then 1 else 0)
  have hx (b) (hb : b ∈ C.simple) : ⟪T.coroot b,x⟫ = if b = a then 1 else 0 := h ⟨b,hb⟩
  have dx : C.Dominant x := (C.dominant_iff hT).mpr fun b hb => by
    rw [hx b hb]
    split <;> norm_num
  let := Fintype.ofFinite T.W
  let k := Fintype.card T.W
  let m := x - (k : ℝ)⁻¹ • ∑ u : T.W, u.val x
  have hm (b) (hb : b ∈ C.simple) : ⟪T.coroot b,m⟫ = ⟪T.coroot b,x⟫ := by
    unfold m
    rw [inner_sub_right,inner_smul_right,orbit_flat hT x (C.pos_subset (C.simple_subset hb)),
      mul_zero,sub_zero]
  have pos : 0 < k := Fintype.card_pos
  refine ⟨m,?_,(C.dominant_iff hT).mpr ?_,k,pos,?_⟩
  · intro b hb
    rw [real_inner_comm,hm b hb,hx b hb]
  · intro b hb
    rw [hm b hb]
    exact (C.dominant_iff hT).mp dx b hb
  · have eq : (k : ℝ) • m = ∑ u : T.W, (x - u.val x) := by
      unfold m
      rw [smul_sub,smul_smul,mul_inv_cancel₀ (by positivity),one_smul,
        Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
    rw [eq]
    refine T.X.sum_mem fun u _ => (C.rootLE_w_of_integral hT dx ?_ u).mem_X
    intro b hb
    rw [hx b hb]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
