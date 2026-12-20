module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Trace

/-!

# Resizing and residual

After pure trace refinement, not only is the optimizer RMS bounded
for resized Gaussians, the residual tends to zero. This stronger use
of the sharp estimate simplifies our final deterministic selection.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ}

/-! ## Off-center slopes -/

theorem Room.off_cs {R : Room} (a b : R.F) :
    a ⬝ b - ⟪R.proj a, R.proj b⟫ ≤ R.off a * R.off b := by
  have h := R.cs4 a (R.embed (R.proj a)) b (R.embed (R.proj b))
  rw [embedR, dot_embed, dot_embed, proj_embed, sub_add_cancel] at h
  exact h

section

variable {A : Arena κ} [A.Valid]

namespace Arena

variable (A) (h : A.Grade)

/-- Off-center part of d. -/
def rem (y : (A.room h).F) : A.T →ₗ[ℝ] ℝ where
  toFun X := A.d h y X - ⟪A.g h X, (A.room h).proj y⟫
  map_add' _ _ := by rw [map_add, map_add, inner_add_left, add_sub_add_comm]
  map_smul' _ _ := by rw [map_smul, map_smul, real_inner_smul_left, smul_sub]; rfl

omit [A.Valid] in
theorem rem_eq (y X) : A.rem h y X = A.d h y X - ⟪A.g h X, (A.room h).proj y⟫ := rfl

def core (X : A.T) := (A.room h).off (A.G h X)

omit [A.Valid] in
theorem core_nn (X) : 0 ≤ A.core h X := off_nn _

variable {X Y : A.T}

theorem rem_le (hX : A.good X) (y) :
    A.rem h y X ≤ A.core h X * (A.room h).off y := by
  rw [rem_eq, ← A.proj_G h hX]
  exact (sub_le_sub (A.d_le _ hX _) le_rfl).trans (off_cs ..)

theorem rem_G (hX : A.good X) : A.rem h (A.G h X) X = A.core h X ^ 2 := by
  rw [rem_eq, d_G _ _ hX, ← proj_G _ _ hX, real_inner_self_eq_norm_sq, core, off_sq]

theorem core_add (hX : A.good X) (hY : A.good Y) :
    A.core h (X+Y) ≤ A.core h X + A.core h Y := by
  apply cancel_sq (add_nonneg (A.core_nn ..) (A.core_nn ..))
  rw [← rem_G _ _ (good_add hX hY), map_add, add_mul]
  exact add_le_add (A.rem_le _ hX _) (A.rem_le _ hY _)

theorem core_smul {t : ℝ} (hX : A.good X) (ht : 0 ≤ t) :
    A.core h (t • X) = t * A.core h X := by
  unfold core off
  rw [G_smul _ _ hX ht, proj_scale ht, embed_scale ht, dist_scale ht]

end Arena

namespace Plan

variable {m : ℕ} (p : Plan A m)

theorem dist_center (i z) : dist (p.G i z) (p.center i z) = p.R.off (p.G i z) := by
  rw [off, proj_G]; rfl

theorem residual_nn (i) : 0 ≤ p.residual i :=
  ann2 _ (by fun_prop)

theorem residual_le (i) :
    κ i / 2 * p.residual i ≤ (1 + κ i / 2) *
      (Real.sqrt (p.residual i) * A.core p.h (p.T i)) +
        (‖A.g p.h (p.T i)‖ ^ 2 - A.b p.h (p.T i) (p.T i)) := by
  have hd :
      avg (gauss _) (fun z => A.G p.h (p.T i) ⬝ p.G i z) - ‖A.g p.h (p.T i)‖ ^ 2 ≤
        Real.sqrt (p.residual i) * A.core p.h (p.T i) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs =>
      rhs; rhs; rw [← p.avg_g]
    rw [← avg_const_inner, ← avg_sub]
    unfold residual
    exact acs_const _ (A.core_nn ..) fun z => by
      rw [dist_center, mul_comm, ← p.proj_G, ← A.proj_G _ (p.good_T _)]
      exact off_cs ..
  have hs : κ i / 2 * p.GG i + A.e (p.T i) (p.T i) ≤
      (1 + κ i / 2) * avg (gauss _) (fun z => A.G p.h (p.T i) ⬝ p.G i z) :=
    Arena.Valid.sharp p.h i p.L
  rw [p.b_T, kij_self]
  have hk : 0 ≤ 1 + κ i / 2 := by have := k_pos (A := A) i; positivity
  linear_combination hs + (1 + κ i / 2) * hd + (κ i / 2) * p.residual_eq i

theorem resize_slope (a b i) :
    ‖A.G p.h ((p.resize a b).T i)‖ ≤
      a^2 * ‖p.flag (i,false)‖ + b^2 * ‖p.flag (i,true)‖ := by
  unfold flag
  rw [p.resize_T, ← A.norm_G_smul _ (p.good_axis _) (sq_nonneg a),
    ← A.norm_G_smul _ (p.good_axis _) (sq_nonneg b)]
  exact A.norm_G_add _ (good_smul (sq_nonneg _) (p.good_axis _))
    (good_smul (sq_nonneg _) (p.good_axis _))

theorem resize_core (a b i) :
    A.core p.h ((p.resize a b).T i) ≤
      a^2 * p.R.off (p.flag (i,false)) + b^2 * p.R.off (p.flag (i,true)) := by
  change _ ≤ a^2 * A.core p.h (p.axis _) + b^2 * A.core p.h (p.axis _)
  rw [p.resize_T, ← A.core_smul _ (p.good_axis _) (sq_nonneg a),
    ← A.core_smul _ (p.good_axis _) (sq_nonneg b)]
  exact A.core_add _ (good_smul (sq_nonneg _) (p.good_axis _))
    (good_smul (sq_nonneg _) (p.good_axis _))

def traceGap (i) :=
  ‖A.g p.h (p.T i)‖ ^ 2 - A.b p.h (p.T i) (p.T i)

omit [A.Valid] in
theorem resize_gap (a b i) :
    (p.resize a b).traceGap i =
      a^2 * (a^2 * p.axisGram (i,false) (i,false) + b^2 * p.axisGram (i,false) (i,true)) +
      b^2 * (a^2 * p.axisGram (i,true) (i,false) + b^2 * p.axisGram (i,true) (i,true)) := by
  have h : (p.resize a b).h = p.h := rfl
  rw [traceGap, ← real_inner_self_eq_norm_sq, p.resize_T, h]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    smul_eq_mul, axisGram, row]
  ring

end Plan

end

namespace Ready

variable {A : ℕ → Arena κ} [∀ n, (A n).Valid] {u : Line}
  {m : ℕ → ℕ} {p : Plans A m}
  (h : Ready u p)

include h

theorem resize_GG {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) (i) :
    u.g (fun n => ((p n).resize a b).GG i) ≼ 1 := by
  refine GG_bound u _ _ ?_ (h.resize_e ha hb i i)
  refine u.bdd_of_le (fun _ => nn _) (fun n => (p n).resize_slope a b i) ?_
  gtrop u [h.flag (i,false), h.flag (i,true)]

theorem resize_residual (a b i) :
    u.g (fun n => ((p n).resize a b).residual i) ≺ 1 := by
  have hc : u.g (fun n => (A n).core (p n).h (((p n).resize a b).T i)) ≺ 1 := by
    apply u.small (fun n => (A n).core_nn ..)
    gtrop u [fun n => (p n).resize_core a b i, h.off (i,false), h.off (i,true)]
  have hg : u.g (fun n => ((p n).resize a b).traceGap i) ≺ 1 := by
    gtrop u [fun n => (p n).resize_gap a b i,
      h.axisGram (i,false) (i,false), h.axisGram (i,false) (i,true),
      h.axisGram (i,true) (i,false), h.axisGram (i,true) (i,true)]
  gtrop u [fun n => ((p n).resize a b).residual_le i,
    fun n => ((p n).resize a b).residual_nn i,
    k_pos (A := A 0) i, hc, hg] with [Plan.traceGap]

end Ready

end OAI.NumberTheory.BSD.RADCOM.Frames
