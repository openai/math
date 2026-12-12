module

public import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
public import OAI.AlgebraicGeometry.ZilberPink.AG.OpenImm
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim

/-!
# Punctured affine line
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set
open _root_.AlgebraicGeometry

def puncture : Set ℂ := {0}ᶜ

lemma zo_puncture : ZO puncture := zc_singleton.compl

instance : Fact (ZLC puncture) := ⟨zo_puncture.zlc⟩

abbrev Puncture := ↥puncture

lemma smooth_puncture : Smooth (model Puncture).π :=
  zo_puncture.openImm_val.smooth smooth_complex

variable {X : Type} [Var X] {C : Set X}

/-- A closed proper subset of an irreducible curve is finite. -/
lemma finite_curve_inter (hi : ZI C) (hd : dimZ C ≤ 1)
    {S : Set X} (hs : ZC S) (hne : ¬ C ⊆ S) : (C ∩ S).Finite := by
  by_contra h
  rw [← dimZ_eq_zero] at h
  have e := hi.zcl_eq_zcl_of_dimZ (show (C ∩ S).Nonempty by
      by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh, dimZ_empty] at h
      exact h rfl)
    (fun _ h => subset_zcl h.1) (by omega)
  exact hne (subset_zcl.trans (e.ge.trans (zcl_minimal inter_subset_right hs)))

lemma zi_puncture : ZI (univ : Set Puncture) :=
  zo_puncture.openImm_val.zi_preimage zi_univ_complex ⟨⟨1,one_ne_zero⟩,trivial⟩

lemma infinite_puncture : (univ : Set Puncture).Infinite := by
  intro h
  have := h.image (Subtype.val : Puncture → ℂ)
  rw [image_univ,Subtype.range_val] at this
  exact (infinite_univ (α := ℂ)) (by
    rw [← union_compl_self ({0} : Set ℂ)]
    exact (finite_singleton _).union this)

lemma zcl_puncture {S : Set Puncture} (hs : S.Infinite) : zcl S = univ := by
  apply eq_univ_of_univ_subset
  by_contra hn
  have hd : dimZ (univ : Set Puncture) ≤ 1 := by
    rw [dimZ_subtype,← dimZ_univ_complex]
    exact dimZ_mono (subset_univ _)
  exact hs ((finite_curve_inter zi_puncture hd zc_zcl hn).subset
    (subset_inter (subset_univ _) subset_zcl))

end OAI.AlgebraicGeometry.ZilberPink.AG
