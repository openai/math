module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Range
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Nonsplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Disjoint
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Simplicity on an odd plane
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology

open Function
open Weight (wt Fr)

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Two-dimensional with odd conjugation. -/
structure OddPlane (X : Rzn V) : Prop where
  dim : finrank ℚ V = 2
  plus : ∃ v, v ≠ 0 ∧ X.rhoC qbarConj (emb ℂ v) = emb ℂ v
  minus : ∃ v, v ≠ 0 ∧ X.rhoC qbarConj (emb ℂ v) = -emb ℂ v

variable {X : Rzn V}

/-- Weight excludes any locally stable rational line. -/
theorem no_line (hx : X.Eligible) {m} (h : RangeWt X (target m) (target m))
    (v : V) (hv : v ≠ 0) :
    ¬ (∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ v) ∈ ℂ ∙ emb ℂ v) := by
  intro hs
  obtain ⟨i,_,hi⟩ := lineC hx v hs
  obtain ⟨fr,hf,hc,he⟩ := ((h (1/4) (by norm_num)).and
    (eventually_cycC.and (Fr.tendsto_g.eventually hi))).exists
  rw [hc] at he
  have w := hf _ (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr he,
    (map_ne_zero_iff _ (emb_injective ℂ)).mpr hv⟩)
  rw [Weight.wt_self_zpow fr.one_lt_q,Int.cast_neg] at w
  exact (clearOf_even m i m le_rfl).not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

private theorem eigen_nonzero (v : V) (hv : v ≠ 0) : emb ℂ v ≠ 0 :=
  (map_ne_zero_iff _ (emb_injective ℂ)).mpr hv

namespace OddPlane

theorem twist (h : OddPlane X) (m : ℤ) : OddPlane (X.twist m) := by
  have hc : cycC qbarConj = -1 := by simp [cycC_apply,cycl₂_qbarConj]
  have hs : (cycC qbarConj)^m = 1 ∨ (cycC qbarConj)^m = -1 := by
    rw [←sq_eq_one_iff,hc, ←zpow_natCast, ←zpow_mul,mul_comm,zpow_mul]
    norm_num
  obtain ⟨d,⟨v,hv,hv'⟩,⟨w,hw,hw'⟩⟩ := h
  rcases hs with e|e
  · exact ⟨d,⟨v,hv,by simp [rhoC_twist,e,hv']⟩,⟨w,hw,by simp [rhoC_twist,e,hw']⟩⟩
  · exact ⟨d,⟨w,hw,by simp [rhoC_twist,e,hw']⟩,⟨v,hv,by simp [rhoC_twist,e,hv']⟩⟩

private theorem span_eq (h : OddPlane X) {p : Submodule ℂ (ℂ ⊗[ℚ] V)} (hp : p ≠ ⊤)
    {v} (hv : v ≠ 0) (hm : v ∈ p) : ℂ ∙ v = p := by
  have := X.finite
  apply Submodule.eq_of_le_of_finrank_le (by rw [Submodule.span_singleton_le_iff_mem]; exact hm)
  have hi := Submodule.finrank_lt hp
  rw [finrank_baseChange,h.dim] at hi
  rw [finrank_span_singleton hv]
  omega

/-- The Galois representation is simple. Indeed an invariant line
would be rational (an eigenspace of conjugation). -/
theorem simple (h : OddPlane X) (hx : X.Global)
    {m} (hw : RangeWt X (target m) (target m)) : Simple X.rhoC := by
  intro p hp
  refine or_iff_not_imp_right.mpr (fun pn => bot_unique (fun x hm => ?_))
  let c := X.rhoC qbarConj
  have hc : c (c x) = x := by
    rw [←End.mul_apply, show c = _ from rfl, ←hx.acts.rhoC_mul trivial trivial,
      qbarConj_mul_qbarConj,rhoC_one]; rfl
  have key (a b : ℂ) (ne : a ≠ b) (v w : V) (hv : v ≠ 0) (hn : w ≠ 0)
      (va : c (emb ℂ v) = a • emb ℂ v) (wb : c (emb ℂ w) = b • emb ℂ w)
      (y) (ym : y ∈ p) (ya : c y = a • y) : y = 0 := by
    have proper : c.eigenspace a ≠ ⊤ := by
      intro he
      have ha : emb ℂ w ∈ c.eigenspace a := he.symm ▸ Submodule.mem_top
      exact ne (smul_left_injective ℂ (eigen_nonzero _ hn)
        ((End.mem_eigenspace_iff.mp ha).symm.trans wb))
    by_contra yn
    have eq : c.eigenspace a = p := (h.span_eq proper yn (End.mem_eigenspace_iff.mpr ya)).symm.trans
      (h.span_eq pn yn ym)
    have vm : emb ℂ v ∈ p := eq ▸ (End.mem_eigenspace_iff.mpr va)
    apply no_line hx.eligible hw v hv
    rw [h.span_eq pn (eigen_nonzero _ hv) vm]
    exact Eventually.of_forall fun g => hp g _ vm
  obtain ⟨v,hv,va⟩ := h.plus
  obtain ⟨w,hn,wb⟩ := h.minus
  have va : c (emb ℂ v) = (1 : ℂ) • emb ℂ v := by simpa using va
  have wb : c (emb ℂ w) = (-1 : ℂ) • emb ℂ w := by simpa using wb
  have e := key 1 (-1) (by norm_num) v w hv hn va wb (x + c x)
    (p.add_mem hm (hp _ _ hm)) (by rw [map_add,hc,one_smul,add_comm])
  exact key (-1) 1 (by norm_num) w v hn hv wb va x hm
    (by simpa using (eq_neg_of_add_eq_zero_right e))

variable {W : Type} [AddCommGroup W] [Module ℚ W] {Y : Rzn W}

theorem apart (h : OddPlane X) (k : OddPlane Y) (hx : X.Global) (hy : Y.Global)
    {m n} (wx : RangeWt X (target m) (target m)) (wy : RangeWt Y (target n) (target n))
    (noiso : m = n → ∀ f : ℂ ⊗[ℚ] V ≃ₗ[ℂ] ℂ ⊗[ℚ] W,
      ¬(∀ g v, f (X.rhoC g v) = Y.rhoC g (f v))) :
    Apart X.rhoC Y.rhoC := by
  have := X.finite
  have := Module.nontrivial_of_finrank_pos
    (show 0 < finrank ℂ (ℂ ⊗[ℚ] V) by rw [finrank_baseChange,h.dim]; decide)
  intro f hf
  by_contra ne
  have inj := (h.simple hx wx).injective hf ne
  have surj := (k.simple hy wy).surjective hf ne
  obtain ⟨fr,w₁,w₂⟩ := ((wx (1/4) (by norm_num)).and (wy (1/4) (by norm_num))).exists
  obtain ⟨z,hz⟩ := (X.rhoC fr.g).exists_eigenvalue
  specialize w₁ z hz
  specialize w₂ z (eigen_inj (hf _) inj hz)
  unfold target at w₁ w₂
  have a : n < m+1 := by exact_mod_cast (show (n : ℝ) < m+1 by linarith)
  have b : m < n+1 := by exact_mod_cast (show (m : ℝ) < n+1 by linarith)
  exact noiso (by omega) (LinearEquiv.ofBijective f ⟨inj,surj⟩) hf

end OddPlane

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
