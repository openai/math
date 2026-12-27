module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Flake
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate


open scoped Real

/-- Completed Dirichlet series on the right. -/
def HasDirichlet (Λ : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ᶠ s : ℝ in atTop,
    HasSum (fun d : ℕ =>
      (2*π : ℂ)^(-(s : ℂ)) * Complex.Gamma s * a d / (d : ℂ)^(s : ℂ)) (Λ s)

/-- (L'(-t)) via completion. -/
def rear (Λ : ℂ → ℂ) (t : ℕ) : ℂ :=
  (-1)^t * t.factorial / (2*π : ℂ)^t * Λ (-t)

variable {D : ℕ} {ι : Type*}

structure Sails (P Q : ι → Tile D → ℚ) : Prop where
  zero_left (i) : P i 0 = 0
  zero_right (i) : Q i 0 = 0
  free (i : ι) (T U) : P i T ≠ 0 → Q i U ≠ 0 → box T U ≠ 0

/-- Reflection label diag(-1,1). -/
def frostJ (D : ℕ) : Label D :=
  ⟨!![-1,0;0,1], !![-1,0;0,1], by simp [one_fin_two], by simp [one_fin_two]⟩

variable [Fintype ι]

/-- Chart table of weighted packet, parity projection on each tile. -/
def gust (n : ℕ) (P Q : ι → Tile D → ℚ)
    (w : ι → Label D → ℂ) : ChartTable D :=
  fun M v t => ∑ i, w i M * mount M (polarize (n+1) (P i)) v *
                           mount M (polarize (n+1) (Q i)) t


/-- Packet tracks a given L-function. -/
structure Tracks [NeZero D] (n : ℕ) (P Q : ι → Tile D → ℚ)
    (w : ι → Label D → ℂ) (K : Label D → ℂ → ℂ) (Λ : ℂ → ℂ) : Prop
    extends Sails P Q where
  cov (i M) (g : Step D) : w i (M * incl D g) = w i M
  entire : Differentiable ℂ Λ
  radial : ∃ a, HasDirichlet Λ a ∧ ∀ d : ℕ, 0 < d → Swell (gust n P Q w) K a d

/-! ## Flicks -/
def flick (b : Bool) : ℤ := if b then -1 else 1

@[simp] lemma frostJ_val (D : ℕ) : (frostJ D).val = !![-1,0;0,1] := rfl

@[simp] lemma frostJ_det (D : ℕ) : (frostJ D).val.det = -1 := by simp [det_fin_two]

@[simp] lemma frostJ_inv (D : ℕ) : (frostJ D)⁻¹ = frostJ D := Units.ext rfl

@[simp] lemma frostJ_mul (D : ℕ) : frostJ D * frostJ D = 1 :=
  by simpa using inv_mul_cancel (frostJ D)

lemma flick_sq (b) : flick b ^ 2 = 1 := by cases b <;> simp [flick]

lemma mount_flick (m) (M : Label D) (c : Tile D → ℚ) (v) :
    mount M (polarize m c) v =
      ∑ b : Bool, (flick b : ℂ)^m / 2 * mount M c (flick b • v) := by
  simp [mount_polarize, flick]
  ring

lemma gust_flick (n : ℕ) (P Q : ι → Tile D → ℚ) (w)
    (M : Label D) (v t) :
    gust n P Q w M v t =
      ∑ b, ∑ c, ((flick b : ℂ)*flick c)^(n+1) / 4 *
        ∑ i, w i M * (mount M (P i) (flick b • v) * mount M (Q i) (flick c • t)) := by
  simp_rw [gust, mount_flick, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_pow]; ring

lemma gust_dot (n : ℕ) (P Q : ι → Tile D) (w)
    (M : Label D) (v t) :
    gust n (fun i => dot (P i)) (fun i => dot (Q i)) w M v t =
      ∑ b, ∑ c, ((flick b : ℂ)*flick c)^(n+1) / 4 *
        ∑ i, if display M (P i) = flick b • v ∧ display M (Q i) = flick c • t
              then w i M else 0 := by
  rw [gust_flick]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => ?_)
  rw [mount_dot,mount_dot,ite_and]; split_ifs <;> simp

omit [Fintype ι] in
lemma sails_dot {P Q : ι → Tile D} (h : ∀ i, box (P i) (Q i) ≠ 0) :
    Sails (fun i => dot (P i)) (fun i => dot (Q i)) where
  zero_left i := dot_else (fun e => h i (by simp [← e]))
  zero_right i := dot_else (fun e => h i (by simp [← e]))
  free i T U ht hu := by
    simp [dot] at ht hu
    subst T U
    exact h i

omit [Fintype ι] in
lemma sails_bean {P Q : ι → Tile D} {c d : ℕ} (n)
    (h : ∀ i, box (c • P i) (d • Q i) ≠ 0) :
    Sails (fun i => bean n c (P i)) (fun i => bean n d (Q i)) where
  zero_left i := bean_at_zero (fun e => h i (by rw [e]; simp)) n
  zero_right i := bean_at_zero (fun e => h i (by rw [e]; simp)) n
  free i T U ht hu eq := by
    obtain ⟨a,ea⟩ : ∃ a : ZMod D, c • P i = a • T := by
      rcases bean_support ht with rfl|rfl
      · exact ⟨c, by simp only [Nat.cast_smul_eq_nsmul]⟩
      · exact ⟨1, by rw [one_smul]⟩
    obtain ⟨b,eb⟩ : ∃ b : ZMod D, d • Q i = b • U := by
      rcases bean_support hu with rfl|rfl
      · exact ⟨d, by simp only [Nat.cast_smul_eq_nsmul]⟩
      · exact ⟨1, by rw [one_smul]⟩
    exact h i (by rw [ea,eb, box_smul_left,box_smul_right,eq,mul_zero,mul_zero])

variable {n : ℕ} {P Q : ι → Tile D → ℚ} {w : ι → Label D → ℂ}
  {K : Label D → ℂ → ℂ} {Λ : ℂ → ℂ}

lemma Sails.support (s : Sails P Q) (M : Label D) (v t : Tile D) (hz : box v t = 0) :
    gust n P Q w M v t = 0 := by
  rw [gust_flick]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_)
  simp only [mount_def,mul_eq_zero,Rat.cast_eq_zero]
  by_contra! h
  apply s.free i _ _ h.1 h.2
  rw [display_def,display_def, box_vecMul, ← Int.cast_smul_eq_zsmul (ZMod D),
    ← Int.cast_smul_eq_zsmul (ZMod D), box_smul_left, box_smul_right, hz]
  simp

lemma negOne_pow_self {R : Type*} [CommRing R] (m : ℕ) :
    (-1 : R)^m * (-1)^m = 1 := by rw [← mul_pow]; simp

lemma mount_sign (m) (M : Label D) (c : Tile D → ℚ) (v) :
    mount M (polarize m c) (-v) = (-1)^m * mount M (polarize m c) v := by
  rw [mount_polarize, mount_polarize, neg_neg, ← mul_div_assoc, mul_add, ← mul_assoc,
    negOne_pow_self]
  ring

variable [NeZero D]

lemma Tracks.blows (s : Tracks n P Q w K Λ) : Blows n (gust n P Q w) where
  cov M g v t := by simp [gust, mount_cov, s.cov]
  neg_left M v t := by
    simp_rw [gust, mount_sign, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  neg_right M v t := by
    simp_rw [gust, mount_sign, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  support := s.toSails.support


lemma Tracks.wind (s : Tracks n P Q w K Λ) :
    ∃ a, HasDirichlet Λ a ∧ Wind n (gust n P Q w) K a :=
  let ⟨a, ad, ar⟩ := s.radial
  ⟨a, ad, s.blows, ar⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
