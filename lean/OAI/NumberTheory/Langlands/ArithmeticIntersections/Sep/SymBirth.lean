module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Pool.Calibrated
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.SymBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Motif

/-!
# Sticky calibration with initial touch and controlled fee transitions
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Sheet
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type}
  {s : Assay F B} {p : B → ℕ+} {S : Sheet F} {A D E A' D' : Row s.C}


variable {P : S.Palette p}

open Assay.Page

namespace Sym

variable (H : S.Sym s p)

lemma one : H.val (base s p 1) = 0 := by
  have h := H.iso ((base s p 1).leftMatch.iso)
  rw [H.mul] at h
  linarith

lemma projected_mul (x : s.Page p A) (y : s.Page p D)
    (π : A.Proj A') (τ : D.Proj D') :
    H.val ((x.mul y).proj (π.mul τ)) = H.val (x.proj π) + H.val (y.proj τ) := by
  obtain ⟨_,h⟩ := proj_mul (x := x) (y := y) π τ
  rw [H.iso (Match.iso (e := .refl _) h), H.mul]

public lemma val_pile (x : s.Page p A) (z : s.Page p D) (n) :
    H.val (x.pile z n).2 = n * H.val x + H.val z := by
  induction n with
  | zero => rw [pile]; simp
  | succ n ih =>
    rw [pile]
    change H.val (x.mul _) = _
    rw [H.mul,ih,Nat.cast_succ]
    ring

lemma small_pile (x : s.Page p A) (z : s.Page p D) (hx : x.Small) (hz : z.Small) (n) :
    (x.pile z n).2.Small := by
  induction n with
  | zero => exact hz
  | succ n ih => exact hx.mul ih

variable {H}

/-- Small-page minimality survives a pointwise improvement to another sheet
that agrees on small-page raw volume. -/
lemma retain (st : H.Against P.vol) {T : Sheet F} {Q : T.Palette p} (K : T.Sym s p)
    (ta : K.Taut Q.vol)
    (eq : ∀ {A} (x : s.Page p A), x.Small → Q.vol x = P.vol x)
    (le : ∀ {A} (x : s.Page p A), x.Small → K.val x ≤ H.val x) :
    K.Against Q.vol ∧ ∀ {A} (x : s.Page p A), x.Small → K.val x = H.val x := by
  constructor
  · refine ⟨ta, ?_⟩
    intro A x hx ε he
    obtain ⟨n,pos,D,z,hz,w⟩ := st.sticky x hx ε he
    refine ⟨n,pos,D,z,hz,?_⟩
    rw [eq _ (small_pile x z hx hz n)]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (le x hx) _) (Nat.cast_nonneg n))
      (le z hz)).trans w
  · intro A x hx
    refine (le _ hx).antisymm (le_of_forall_pos_le_add (fun ε he => ?_))
    obtain ⟨n,pos,D,z,hz,w⟩ := st.sticky x hx ε he
    rw [← eq _ (small_pile x z hx hz n)] at w
    have r := w.trans (ta.dominates _)
    rw [K.val_pile] at r
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < n by exact_mod_cast pos)).mp
    linarith [le z hz]

lemma transition [CharZero F] (sticky : H.Against P.vol)
    {T : Sheet F} (Q : T.Palette p) (fee : ∀ {A D : Row s.C}, A.Proj D → ℝ)
    (refl : ∀ A, fee (.refl A) = 0)
    (mul : ∀ {A D A' D' : Row s.C} (π : A.Proj D) (τ : A'.Proj D'),
      fee (π.mul τ) = fee π + fee τ)
    (eq : ∀ {A} (x : s.Page p A), x.Small → Q.vol x = P.vol x)
    (le : ∀ {A D} (x : s.Page p A), x.Small → ∀ π : A.Proj D,
      Q.vol (x.proj π) ≤ P.vol (x.proj π) + fee π) :
  ∃ K : T.Sym s p, K.Against Q.vol ∧
    (∀ {A} (x : s.Page p A), x.Small → K.val x = H.val x) ∧
    ∀ {A D} (x : s.Page p A), x.Small → ∀ π : A.Proj D,
      K.val (x.proj π) ≤ H.val (x.proj π) + fee π := by
  let R (z : T.Pool s p) a :=
    ∃ A D, ∃ x : s.Page p A, ∃ π : A.Proj D,
      x.Small ∧ z = T.q (x.proj π) ∧ a = H.val (x.proj π) + fee π
  have mark {A} (x : s.Page p A) (hx : x.Small) : R (T.q x) (H.val x) :=
    ⟨_,_,x,.refl _, hx, by rw [proj_refl], by rw [proj_refl,refl,add_zero]⟩
  have m : Calibrator.Marks (Pool.u Q) R := by
    constructor
    · rw [Pool.one_eq,← H.one]
      exact mark _ small_base
    · rintro _ _ _ _ ⟨_,_,x,π,hx,rfl,rfl⟩ ⟨_,_,y,τ,hy,rfl,rfl⟩
      refine ⟨_,_,x.mul y,π.mul τ,hx.mul hy,(Pool.q_proj_mul ..).symm,?_⟩
      rw [mul,H.projected_mul]
      exact add_add_add_comm ..
    · rintro _ _ ⟨_,_,x,π,hx,rfl,rfl⟩
      exact (le x hx π).trans (add_le_add_left (sticky.dominates _) _)
  obtain ⟨K,ta,t⟩ := Pool.extend m (fun A => ⟨_,_,mark (base s p A) small_base,rfl⟩)
  obtain ⟨st,h⟩ := retain sticky K ta eq (fun x hx => t x _ (mark x hx))
  exact ⟨K,st,h,fun x hx π => t _ _ ⟨_,_,x,π,hx,rfl,rfl⟩⟩

end Sym


variable [CharZero F]
open Assay

lemma initial (P : S.Palette p) {Q : B → Row s.C} (X : ∀ b, s.Page p (Q b))
    (same : ∀ b, (Q b).Same (s.bath b)) (small : ∀ b, (X b).Small) :
    ∃ H : S.Sym s p, H.Against P.vol ∧ ∀ b, H.val (X b) = P.vol (X b) := by
  let M (K) := (sample X same K).motif s
  let R (z : S.Pool s p) (v : ℝ) :=
    ∃ A, ∃ x : s.Page p A, z = S.q x ∧ v = P.vol x ∧ x.Small ∧ ∀ K, (M K).Sorted K x
  have bath b : R (S.q (X b)) (P.vol (X b)) :=
    ⟨_,X b,rfl,rfl,small b,fun K => sample_sorted ..⟩
  have bare {A : Row s.C} (h : s.Bare A.grade) : R (Pool.O A) 0 :=
    ⟨_,base s p A,rfl,(P.vol_base_bare h).symm,small_base,
      fun _ => Samples.sorted_base _ _ h⟩
  have mark : Calibrator.Marks (Pool.u P) R := by
    constructor
    · exact bare s.bare_one
    · rintro _ _ _ _ ⟨_,x,rfl,rfl,hx,fx⟩ ⟨_,y,rfl,rfl,hy,fy⟩
      refine ⟨_,x.mul y,rfl,?_,hx.mul hy, fun K => (fx K).mul (fy K)⟩
      apply tendsto_nhds_unique ((P.tendsto_vol x).add (P.tendsto_vol y))
      exact (P.tendsto_vol (x.mul y)).congr (fun K => (fx K).raw_mul (fy K) (P.law K) P.layout)
    · rintro _ _ ⟨_,_,rfl,rfl,_⟩
      exact le_refl _
  have cov : ∀ g, ∃ z v, R z v ∧ z.grade = g := by
    refine s.generate ?_ ?_ ?_ ?_
    · exact ⟨_,_,mark.one,rfl⟩
    · exact ⟨_,_,bare s.bare_reg,rfl⟩
    · exact fun b => ⟨_,_,bath b,(same b).grade_eq⟩
    · rintro _ _ ⟨_,_,r,rfl⟩ ⟨_,_,t,rfl⟩
      exact ⟨_,_,mark.mul r t,Pool.grade_mul ..⟩
  obtain ⟨H,st,m⟩ := Pool.extend_sticky mark (fun _ => cov _) (by
    rintro _ _ ⟨_,_,rfl,rfl,h,_⟩
    exact ⟨_,_,h,rfl⟩)
  exact ⟨H,st,fun b => (m _ _ (bath b)).antisymm (st.dominates _)⟩

end Sheet

/-- Sticky calibrated shuffle volumes. -/
public theorem symAPI : SymAPI where
  first _ _ _ _ P := Sheet.initial P
  step := Sheet.Sym.transition

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
