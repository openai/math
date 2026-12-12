module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.FixedWeight

/-!
# Hodge inequality for any summand

The usual MHS inequality (e.g. stability), here proved through Plücker.
The height for the induced flag bounds the jump of the Plücker column
from below. Twice this jump bounds top weight from below (argument
adapted directly from Groups.Hodge.Action).
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open FlagInterpolation TPower
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

lemma high {M : MHS I} {v} (hv : IsRationalPoint ℚ v)
    (ne : v ≠ 0) {p : ℤ} (hf : v ∈ M.F p) : v ∉ M.W (2*p-1) := by
  intro hw
  have e : v ∈ M.piece (p,p) := by
    refine inf_le_delignePiece _ _ _ _ ⟨⟨M.opposed.monoW (by dsimp; omega) hw, hf⟩, (mem_conjSub _ _).mpr ?_⟩
    rw [show star v = v from hv Complex.conjAe.toRingEquiv (.rat _)]
    exact hf
  rw [M.W_eq] at hw
  exact ne ((M.internal.proj_same e).symm.trans
    (M.internal.mem_part.mp hw (p,p) (by dsimp; omega)))

lemma ht_le {N} {F G : Tape ℂ I} (h : Fits N F) (g : Fits N G)
    {A} (u : IsUnit A) (m : Maps F G A) : ht F ≤ ht G := by
  rw [← ht_push u h.finite,(h.push u).ht_cuts,g.ht_cuts]
  gcongr
  exact Submodule.finrank_mono (push_le.mpr m _)

omit [DecidableEq I] [Fintype I] in
lemma wedge_minor {R : Type} [CommRing R] (A : Matrix I J R) (i) :
    wedge A.col i = (A.submatrix i id).det :=
  det_transpose _

omit [DecidableEq I] [Fintype I] in
lemma ht_wedge {N} {F : Tape ℂ J} {d : I → ℤ}
    (h : Fits N F) (g : InScale N d)
    {A : Matrix I J ℂ} (m : Maps F (std d) A)
    {i} (ne : wedge A.col i ≠ 0) : ht F ≤ ∑ j, d (i j) := by
  rw [wedge_minor] at ne
  have u := ((A.submatrix i id).isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr ne)
  refine (ht_le h (InScale.fits (d := fun j => d (i j)) (fun _ => g _)) u ?_).trans
    Shows.one.ht.le
  exact fun _ _ hv => mem_std.mpr fun j a => mem_std.mp (m hv) (i j) a

variable {i : FI} {X : AffineSystem i} {e : TensorExpr}

def deck (S : Summand I) (F : Tape ℂ I) : Tape ℂ S.s :=
  pull (post S ℂ) F

lemma deck_fits {N} {F : Tape ℂ I} (h : Fits N F) (S : Summand I) :
    Fits N (deck S F) := h.preimage (post_injective S ℂ)

lemma eval_F_iff (h : X.Good) {s p v} :
    v ∈ ((X.V.fiber s).eval e).F p ↔
      (e.eval (X.V.P s)⁻¹).val *ᵥ v ∈ std (wt e X.grade) p := by
  rw [eval_F_push (h.F s), map_inv, ←mem_glSub, glSub_eq_map]
  rfl

lemma plume_height (h : X.Good) (s) (S : Summand (e.idx X.n)) :
    Int.cast ∘ plume S ∈ ((X.V.fiber s).eval (tensorPowerExpr e S.s.card)).F
      (ht (deck S ((X.V.fiber s).eval e).F)) := by
  rw [eval_F_iff h, cast_plume, chart_eval,
      submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id, tmat_mulVec_wedge, mem_std]
  intro i
  rw [chart_wt]
  let A := (e.eval (X.V.P s)⁻¹).val * post S ℂ
  refine fun lt => of_not_not fun ne => lt.not_ge (ht_wedge (A:=A)
    (deck_fits (fits_eval h s e) S) (inScale_wt h.grade e) ?_ ne)
  intro p v hv
  unfold A
  rw [←mulVec_mulVec, ←eval_F_iff h]
  exact hv

/-- Score condition on minors. -/
def Rings (S : Summand I) (w : I → ℤ) (F : Tape ℂ I) : Prop :=
  ∃ i, (S.incl.submatrix i id).det ≠ 0 ∧ 2 * ht (deck S F) ≤ ∑ j, w (i j)

lemma rings_eval (h : X.Good) (s) (S : Summand (e.idx X.n)) :
    Rings S (wt e X.weight) (((X.V.fiber s).eval e).F) := by
  have a := high (int_column _) (plume_ne S) (plume_height h s S)
  rw [eval_W_std (h.W s), mem_std] at a
  push Not at a
  obtain ⟨i,l,ne⟩ := a
  rw [Pi.neg_apply, chart_wt] at l
  refine ⟨chart S i, ?_, by omega⟩
  rw [← wedge_minor]
  exact Int.cast_ne_zero.mp ne

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
