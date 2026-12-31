module

public import OAI.LinearAlgebra.Langlands.PointedCone.ConeInterior
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import OAI.Combinatorics.Langlands.RatApprox
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Tactic.Module

/-!
# Integral points in algebraic cones

Given an additive monoid `P` in an abelian group `A`, the cone hull of `P`
in `ℝ ⊗[ℤ] A` detects the saturation of `P`.

Also the algebraic interior of *any* cone there is spanned positively by
integral points therein.
-/

noncomputable section

namespace OAI.LinearAlgebra.Langlands.PointedCone
open _root_.PointedCone
open Langlands

open TensorProduct Filter Combinatorics.Langlands

variable {A : Type*} [AddCommGroup A]

/-- Extend integer rounding to tensors modulo eventual equality. -/
private def rnd : ℝ ⊗[ℤ] A →ₗ[ℤ] Germ (atTop : Filter ℕ) A :=
  TensorProduct.lift
    (AddMonoidHom.toIntLinearMap {
      toFun r := AddMonoidHom.toIntLinearMap {
        toFun a := (↑(fun n => scaledInt n r • a))
        map_zero' := by simp; rfl
        map_add' := fun a b => by simp [smul_add]; rfl }
      map_zero' := by ext a; simp; rfl
      map_add' := by
        intro r s
        ext a
        apply Germ.coe_eq.mpr
        filter_upwards [eventually_scaledInt_add r s] with n hn
        exact (congrArg (· • a) hn).trans (add_smul ..) })

private lemma rnd_tmul (r : ℝ) (a : A) :
    rnd (r ⊗ₜ[ℤ] a) = (↑(fun n => scaledInt n r • a)) := TensorProduct.lift.tmul ..


private lemma rnd_mem (P : AddSubmonoid A) {x : ℝ ⊗[ℤ] A}
    (h : x ∈ hull ℝ (((1:ℝ) ⊗ₜ[ℤ] ·) '' P)) :
    ∀ r : ℝ, 0 ≤ r → Germ.LiftPred (· ∈ P) (rnd (r • x)) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    intro r hr
    rw [smul_tmul', smul_eq_mul, mul_one, rnd_tmul, Germ.liftPred_coe]
    filter_upwards [eventually_scaledNat_eq hr] with n hn
    rw [← hn, natCast_zsmul]
    exact P.nsmul_mem ha _
  | zero =>
    intro _ _
    rw [smul_zero, map_zero]
    exact Germ.liftPred_const P.zero_mem
  | add x y _ _ hx hy =>
    intro r hr
    rw [smul_add, map_add]
    exact (Germ.inductionOn₂ _ _
      (p := fun x y => Germ.LiftPred (· ∈ P) x → Germ.LiftPred (· ∈ P) y →
        Germ.LiftPred (· ∈ P) (x + y))
      (fun _ _ hx hy => Germ.liftPred_coe.mpr
        (((Germ.liftPred_coe.mp hx).and (Germ.liftPred_coe.mp hy)).mono
          (fun _ h => P.add_mem h.1 h.2)))) (hx r hr) (hy r hr)
  | smul s x _ hx =>
    intro r hr
    change Germ.LiftPred _ (rnd (r • (s : ℝ) • x))
    rw [smul_smul]
    exact hx _ (mul_nonneg hr s.2)

public lemma one_tmul_mem_hull (P : AddSubmonoid A) (a : A) :
    (1:ℝ) ⊗ₜ[ℤ] a ∈ hull ℝ (((1:ℝ) ⊗ₜ[ℤ] ·) '' P) ↔
      ∃ n : ℕ, 0 < n ∧ n • a ∈ P := by
  constructor
  · intro h
    have h' := rnd_mem P h 1 zero_le_one
    rw [one_smul, rnd_tmul, Germ.liftPred_coe] at h'
    obtain ⟨n, hn⟩ := h'.exists
    exact ⟨n.factorial, n.factorial_pos, by simpa using hn⟩
  · rintro ⟨n, hn, h⟩
    rw [← PointedCone.smul_mem_iff _ (Nat.cast_pos.mpr hn), Nat.cast_smul_eq_nsmul, ← tmul_smul]
    exact Submodule.subset_span ⟨_, h, rfl⟩

private lemma interp {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : ConvexCone ℝ X} {x y : X} {a b c : ℝ}
    (ha : x + a • y ∈ C) (hb : x + b • y ∈ C)
    (hac : a < c) (hcb : c < b) : x + c • y ∈ C := by
  apply (C.smul_mem_iff (sub_pos.mpr (hac.trans hcb))).mp
  have h := C.add_mem (C.smul_mem (sub_pos.mpr hcb) ha)
    (C.smul_mem (sub_pos.mpr hac) hb)
  rwa [show (b-a) • (x + c • y) = (b-c) • (x + a • y) + (c-a) • (x + b • y) by module]

private lemma interp_rat {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : PointedCone ℝ X} {D : ConvexCone ℝ X} {x y : X}
    (h : ∀ q : ℚ, x + (q:ℝ) • y ∈ C.algInterior → x + (q:ℝ) • y ∈ D)
    {r : ℝ} (hr : x + r • y ∈ C.algInterior) :
    x + r • y ∈ D := by
  obtain ⟨a, ha, ha'⟩ := exists_small_mem_algInterior hr (-y)
  obtain ⟨b, hb, hb'⟩ := exists_small_mem_algInterior hr y
  rw [smul_neg, add_assoc, ← sub_eq_add_neg, ← sub_smul] at ha'
  rw [add_assoc, ← add_smul] at hb'
  obtain ⟨s, hs, hs'⟩ := exists_rat_btwn (sub_lt_self r ha)
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn (lt_add_of_pos_right r hb)
  exact interp (h s (interp ha' hr hs hs')) (h t (interp hr hb' ht ht')) hs' ht

/-- To contain the algebraic interior of a cone, it's enough for a convex
cone to contain the integral points in the algebraic interior. -/
public lemma algInterior_le_of_integral {C : PointedCone ℝ (ℝ ⊗[ℤ] A)}
    {D : ConvexCone ℝ (ℝ ⊗[ℤ] A)}
    (h : ∀ a : A, (1:ℝ) ⊗ₜ[ℤ] a ∈ C.algInterior → (1:ℝ) ⊗ₜ[ℤ] a ∈ D) :
    C.algInterior ≤ D := by
  let P (x : ℝ ⊗[ℤ] A) : Prop := ∀ (t : ℝ) (a : A),
    t • x + (1:ℝ) ⊗ₜ[ℤ] a ∈ C.algInterior → t • x + (1:ℝ) ⊗ₜ[ℤ] a ∈ D
  intro z
  suffices ∀ x, P x → P (x+z) by
    have h0 : P 0 := by intro t a; simpa using h a
    simpa using this 0 h0 1 0
  induction z with
  | add y z ihy ihz =>
    intro x hx
    rw [← add_assoc]
    exact ihz _ (ihy _ hx)
  | tmul r b =>
    intro x hx t a
    rw [smul_add, add_right_comm,
      show t • (r ⊗ₜ[ℤ] b) = (t*r) • ((1:ℝ) ⊗ₜ[ℤ] b) by
        rw [smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_one]]
    apply interp_rat
    intro q
    have hq : (0:ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
    have he : (q.den:ℝ) * (q:ℝ) = (q.num:ℝ) := by exact_mod_cast q.den_mul_eq_num
    rw [← C.algInterior.smul_mem_iff hq, ← D.smul_mem_iff hq,
        smul_add, smul_add, add_assoc, smul_smul, smul_smul, he,
        Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul,
        ← tmul_smul, ← tmul_smul, ← tmul_add]
    exact hx _ _

public lemma mem_algInterior_of_integral {C : PointedCone ℝ (ℝ ⊗[ℤ] A)} {x : ℝ ⊗[ℤ] A}
    (h : ∀ a : A, ∃ r : ℝ, 0 < r ∧ r • x + (1:ℝ) ⊗ₜ[ℤ] a ∈ C) :
    x ∈ C.algInterior := by
  intro y
  induction y with
  | add y z ihy ihz =>
    obtain ⟨r, hr, hr'⟩ := ihy
    obtain ⟨s, hs, hs'⟩ := ihz
    exact ⟨r+s, add_pos hr hs, by
      rw [add_smul, add_add_add_comm]
      exact C.add_mem hr' hs'⟩
  | tmul s a =>
    have hp (t : ℝ) (ht : 0 < t) (b : A) :
        ∃ r : ℝ, 0 < r ∧ r • x + t ⊗ₜ[ℤ] b ∈ C := by
      obtain ⟨r, hr, hr'⟩ := h b
      refine ⟨t*r, mul_pos ht hr, ?_⟩
      have := C.smul_mem ht.le hr'
      rwa [smul_add, smul_smul, smul_tmul', smul_eq_mul, mul_one] at this
    rcases lt_trichotomy 0 s with hs | rfl | hs
    · exact hp s hs a
    · simpa using h 0
    · simpa only [tmul_neg, neg_tmul, neg_neg] using hp (-s) (neg_pos.mpr hs) (-a)

end OAI.LinearAlgebra.Langlands.PointedCone
