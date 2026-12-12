module

public import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsCompat
public import OAI.AlgebraicGeometry.ZilberPink.AG.Dimension
import OAI.AlgebraicGeometry.ZilberPink.AG.Locus
import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension

/-!
# Agreement with `OAI.NumberTheory.Transcendence.Groups.zdim`
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open OAI.NumberTheory.Transcendence.Groups

lemma zi_univ_pi_complex (ι : Type) [Finite ι] : ZI (univ : Set (ι → ℂ)) :=
  zi_iff_zIrreducible.mpr zIrreducible_univ_pi_complex

private lemma dimZ_pi_lower (n : ℕ) : n ≤ dimZ (univ : Set (Fin n → ℂ)) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let s : Set (Fin (n+1) → ℂ) := {x | x 0 = 0}
    have c : ZC s := zc_eq (morph_apply 0) (.const _)
    have p : Morph (fun x : Fin (n+1) → ℂ => x ∘ Fin.succ) := .pi fun i => morph_apply i.succ
    have h : n ≤ dimZ s := by
      refine ih.trans ((dimZ_mono ?_).trans (dimZ_image_le p s))
      exact fun x _ => ⟨Fin.cons 0 x, rfl, funext fun i => Fin.cons_succ ..⟩
    refine Nat.succ_le_iff.mpr (h.trans_lt (lt_of_not_ge (fun k => ?_)))
    have e := (zi_univ_pi_complex _).eq_of_dimZ (s := s) ⟨0, rfl⟩ c (subset_univ _) k
    exact one_ne_zero (α := ℂ) (show 1 ∈ s from e.ge trivial)

lemma dimZ_eq_zdim {X : Type} [Var X] [Preaffine X] [GroupsCompat X] (s : Set X) :
    dimZ s = zdim s := by
  have := GroupsCompat.finiteType X
  apply le_antisymm
  · refine dimZ_le_of_rank zdim ?_ ?_
    · exact fun cu iu _ iv => (zi_iff_zIrreducible.mp iv).zdim_lt
        (zc_iff_zClosed.mp cu) iu.nonempty
    · rw [zcl_eq_zClosure]
      exact fun _ _ => zdim_le_of_subset_zClosure
  · rcases s.eq_empty_or_nonempty with rfl | h
    · rw [zdim_empty]; exact Nat.zero_le _
    obtain ⟨f,hf,k⟩ := exists_regular_dense h
    have l := dimZ_image_le (morph_of_regular hf) s
    rw [← dimZ_zcl,zcl_eq_zClosure,k] at l
    exact (dimZ_pi_lower _).trans l

lemma dimZ_univ_pi_complex (ι : Type) [Finite ι] :
    dimZ (univ : Set (ι → ℂ)) = Nat.card ι :=
  (dimZ_eq_zdim _).trans zdim_univ_pi_complex

lemma zi_univ_complex : ZI (univ : Set ℂ) :=
  zi_iff_zIrreducible.mpr zIrreducible_univ_complex

lemma dimZ_univ_complex : dimZ (univ : Set ℂ) = 1 := by
  have i : Imm (fun x : ℂ => fun _ : Unit => x) :=
    .of_comp (morph_apply ()) (.pi fun _ => .id) Imm.id
  have h : Function.Surjective (fun x : ℂ => fun _ : Unit => x) :=
    fun f => ⟨f (),funext fun _ => rfl⟩
  rw [← i.dimZ_image, image_univ, h.range_eq, dimZ_univ_pi_complex]
  simp

end OAI.AlgebraicGeometry.ZilberPink.AG
