module

public import OAI.NumberTheory.Beal.Gauss.Generic
public import OAI.NumberTheory.Beal.Gauss.Lift
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Matrix

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ}

section
variable {D : Type} [Fintype D] [DecidableEq D]

private theorem det_row {M : Matrix D D A} (h : IsUnit M.det)
    (d : D) (x : D → A) :
    (M.updateRow d x).det = (∑ k, x k * M⁻¹ k d) * M.det := by
  let c := x ᵥ* M⁻¹
  have hc : ∑ k, c k • M k = x := by
    have h1 : c ᵥ* M = x := by
      unfold c
      rw [vecMul_vecMul, nonsing_inv_mul _ h, vecMul_one]
    exact Eq.trans (funext fun _ => Finset.sum_apply _ _ _) h1
  exact (congrArg (fun y => (M.updateRow d y).det) hc.symm).trans
    (M.det_updateRow_sum d c)

private theorem matrix {S : Set (D → A)} {r : D → ℝ} (hr : ∀ d, 0 < r d)
    {C : ℝ} (hb : ∀ x ∈ S, ∀ d, v (x d) ≤ C)
    (h : ∀ a : D → A, ∀ d c, c < r d * v (a d) → ∃ x ∈ S, c < v (∑ k, x k * a k))
    {t : ℝ} (ht : 1 < t) :
    ∃ M : Matrix D D A, (∀ j, M j ∈ S) ∧ IsUnit M.det ∧
      ∀ d j, r d * v (M⁻¹ d j) ≤ t := by
  have seed (s : Finset D) : ∃ M : Matrix D D A, IsUnit M.det ∧ ∀ j ∈ s, M j ∈ S := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j s _ ih =>
      obtain ⟨M,hd,hrw⟩ := ih
      obtain ⟨d,hn⟩ : ∃ d, M⁻¹ d j ≠ 0 := by
        by_contra! hz
        have e := congrArg (fun m : Matrix D D A => m j j) (mul_nonsing_inv M hd)
        simp [Matrix.mul_apply,hz] at e
      obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d 0 (mul_pos (hr d) (v.pos hn))
      refine ⟨M.updateRow j x, ?_, ?_⟩
      · rw [det_row hd]
        exact (isUnit_iff_ne_zero.mpr (fun e => hpos.ne' (v.eq_zero.mpr e))).mul hd
      · intro k hk
        by_cases e : k = j
        · rw [e, updateRow_self]
          exact hx
        rw [updateRow_ne e]
        exact hrw _ ((Finset.mem_insert.mp hk).resolve_left e)
  let R := (fun M : Matrix D D A => v M.det) '' {M | ∀ j, M j ∈ S}
  have b : BddAbove R :=
    ⟨_, by rintro _ ⟨M,hM,rfl⟩; exact det_le (fun i => hb _ (hM i))⟩
  have hstart : ∃ a ∈ R, 0 < a := by
    obtain ⟨M,hd,hM⟩ := seed Finset.univ
    exact ⟨_,⟨M, fun j => hM j (Finset.mem_univ _),rfl⟩,v.pos hd.ne_zero⟩
  obtain ⟨a,ha,hpos⟩ := hstart
  have hp : 0 < sSup R := hpos.trans_le (le_csSup b ha)
  obtain ⟨_,⟨M,hM,rfl⟩,hm⟩ := exists_lt_of_lt_csSup ⟨a,ha⟩ (div_lt_self hp ht)
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr (fun e =>
    ((div_pos hp ht0).trans hm).ne' (v.eq_zero.mpr e))
  refine ⟨M,hM,hd,fun d j => ?_⟩
  by_contra! ht'
  obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d t ht'
  have hle : v (M.updateRow j x).det ≤ sSup R := by
    apply le_csSup b
    refine ⟨_, ?_, rfl⟩
    intro k
    by_cases e : k = j
    · rw [e,updateRow_self]
      exact hx
    rw [updateRow_ne e]
    exact hM k
  rw [det_row hd, map_mul] at hle
  exact ((div_lt_iff₀' ht0).mp hm).not_ge
    ((mul_le_mul_of_nonneg_right hpos.le (v.nonneg _)).trans hle)

end

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {ν I X : Type} {u : Filter I} {x : I → ν → A} {w : ν → ℝ}

public theorem Orthogonal.interpolate [Finite X] [u.NeBot]
    (h : Orthogonal v u x w) (p : PlanePrice v)
    {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)} (hD : ∀ z, (P z).support ⊆ D)
    {d} (hd : coeff P d ≠ 0)
    {b : ℝ} (hb : Tendsto (fun i => p.real L (MvPolynomial.eval (x i) ∘ P)) u (𝓝 b)) :
    p.real L (coeff P d) + wt d w ≤ b + Flat.width s * Real.log D.card := by
  classical
  let d' : D := ⟨d, coeff_mem hD hd⟩
  let r (k : D) := Real.exp (wt k.val w)
  let row i (k : D) := mon k.val (x i)
  let T i := MvPolynomial.eval (x i) ∘ P
  obtain ⟨C,hC⟩ := (Set.finite_range r).bddAbove
  have he : ∀ᶠ i in u, ∀ k, v (row i k) ≤ C + 1 :=
    eventually_all.mpr fun k => (h.mon_lim k.val).eventually
      (ge_mem_nhds (lt_of_le_of_lt (hC ⟨k,rfl⟩) (lt_add_one C)))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let S := row '' {i | (∀ k, v (row i k) ≤ C + 1) ∧ p.real L (T i) ≤ b + ε/2}
  have hdom : ∀ a : D → A, ∀ d c, c < r d * v (a d) → ∃ y ∈ S, c < v (∑ k, y k * a k) := by
    intro a d c hc
    obtain ⟨i,⟨h1,h2⟩,h3⟩ := ((he.and
      (hb.eventually (ge_mem_nhds (lt_add_of_pos_right b (half_pos hε))))).and
      (h.dom D a d c hc)).exists
    exact ⟨_,⟨i,⟨h1,h2⟩,rfl⟩,h3⟩
  obtain ⟨M,hM,hdet,hinv⟩ := matrix (fun _ => Real.exp_pos _)
    (by rintro _ ⟨i,⟨h1,_⟩,rfl⟩; exact h1) hdom (Real.one_lt_exp_iff.mpr (half_pos hε))
  choose i hi hr using hM
  have recon : coeff P d = ∑ j, M⁻¹ d' j • T (i j) := by
    funext z
    rw [Finset.sum_apply]
    have hm : (fun j => T (i j) z) = M *ᵥ (fun k => (P z).coeff k.val) := by
      funext j
      rw [mulVec, ← hr j]
      exact expand (hD z) (RingHom.id _) _
    change (P z).coeff d = (M⁻¹ *ᵥ (fun j => T (i j) z)) d'
    rw [hm,mulVec_mulVec,nonsing_inv_mul _ hdet,one_mulVec]
  have bound : p.real L (coeff P d) ≤
      (ε/2 - wt d w + (b + ε/2)) + Flat.width s * Real.log (Fintype.card D) := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hd, recon, WithBot.coe_add]
    refine p.val_sum_le hs hL (fun j => ?_)
    rw [p.val_smul, WithBot.coe_add]
    refine add_le_add ?_ ((p.val_le_real _ _).trans (WithBot.coe_le_coe.mpr (hi j).2))
    rw [← logBot_exp, Real.exp_sub]
    exact logBot_mono (v.nonneg _)
      ((le_div_iff₀' (Real.exp_pos _)).mpr (hinv d' j))
  rw [Fintype.card_coe] at bound
  linarith only [bound]

end OAI.NumberTheory.Beal.Gauss
