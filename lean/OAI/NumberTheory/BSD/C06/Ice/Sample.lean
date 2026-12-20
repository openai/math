module

public import OAI.NumberTheory.BSD.C06.Ice.Numbers
public import OAI.NumberTheory.BSD.C06.Ice.Adjust
import OAI.NumberTheory.BSD.C06.Pair.Row
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.C13.CashRat

/-!
# The ice widths

`path n` uses a vertical ray and a horizontal tilt. At n=N,
after the normalization substitution for the instance,
it is V + W. Here we give the width formulas, positivity,
strict and weak domination for goodness and for pushing,
and readiness criteria for relevant diagonals.

The number 16 throughout is the focused diagonal base width,
in units t (or dy or dz depending on normalization).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2

noncomputable section
namespace OAI.NumberTheory.BSD.C06.Ice.Test
open Pair FMat
open scoped ComplexOrder BSD.CashRat

public section

variable {ι : Type} (T : Test ι) (x : T.Trial)

section

@[expose] def v : MarkRow := T.f.dir T.S.y Complex.I
@[expose] def w : MarkRow := T.f.dir T.S.z Complex.I

lemma v_good : GoodRowIn T.S.y.scope .M T.v := T.f.dir_I_good _
lemma w_good : GoodRowIn T.S.z.scope .M T.w := T.f.dir_I_good _

/-- Normalized unfocused-plus-focused widths before rescaling. -/
@[expose] def aa (u : ℚ) : ι → ℚ := T.f.edit T.a (u*T.t) (u*T.t)
@[expose] def bb (u : ℚ) : ι → ℚ := T.f.edit T.b (u*T.t) (u*T.t)

lemma aa_pos {u} (hu : 0 < u) (i) : 0 < T.aa u i :=
  T.f.edit_pos _ T.a_pos (mul_pos hu T.t_pos) (mul_pos hu T.t_pos) i

lemma bb_pos {u} (hu : 0 < u) (i) : 0 < T.bb u i :=
  T.f.edit_pos _ T.b_pos (mul_pos hu T.t_pos) (mul_pos hu T.t_pos) i

/-- Widths after rescaling (allow asymmetric focus). -/
@[expose] def Y (u v : ℚ) : ι → ℚ := T.f.edit T.ay (u*T.dy) (v*T.dy)
@[expose] def Z (u v : ℚ) : ι → ℚ := T.f.edit (T.bz x) (u*T.dz x) (v*T.dz x)

lemma smul_aa (u) : T.s • T.aa u = T.Y u u := by
  rw [aa, Focus.smul_edit, mul_left_comm T.s u]
  rfl

lemma smul_bb (u) : (x.r*T.s) • T.bb u = T.Z x u u := by
  rw [bb, Focus.smul_edit, mul_left_comm (x.r*T.s) u]
  rfl

lemma Y_pos {u v} (hu : 0 < u) (hv : 0 < v) (i) : 0 < T.Y u v i :=
  T.f.edit_pos _ T.ay_pos (mul_pos hu T.dy_pos) (mul_pos hv T.dy_pos) i

lemma Z_pos {u v} (hu : 0 < u) (hv : 0 < v) (i) : 0 < T.Z x u v i :=
  T.f.edit_pos _ (T.bz_pos x) (mul_pos hu (T.dz_pos x)) (mul_pos hv (T.dz_pos x)) i

lemma ready_small :
    Ready T.δ T.f.pair ((3/4 : ℚ) • T.aa 16) ((3/4 : ℚ) • T.bb 16) where
  left i := mul_pos (by cash only) (T.aa_pos (by cash only) i)
  right i := mul_pos (by cash only) (T.bb_pos (by cash only) i)
  fits i hi := by
    simp only [Pi.smul_apply, smul_eq_mul, aa, bb]
    have h : (3 : ℝ) * T.δ ≤ ((3/4 * (16*T.t) : ℚ) : ℝ) := by cash only unfold [t]
    rcases T.f.mem_pair.mp hi with rfl|rfl <;>
      simp only [Focus.edit_i, Focus.edit_j] <;> exact T.small.fits h h

lemma ready_base : Ready T.δ T.f.pair (T.aa 16) (T.bb 16) :=
  T.ready_small.mono le_rfl
    (fun i => mul_le_of_le_one_left (T.aa_pos (by cash only) i).le (by cash only))
    (fun i => mul_le_of_le_one_left (T.bb_pos (by cash only) i).le (by cash only))

lemma ready {u v} (hu : 16 ≤ u) (hv : 16 ≤ v) :
    Ready T.δ T.f.pair (T.aa u) (T.bb v) := by
  have u' := mul_le_mul_of_nonneg_right hu T.t_pos.le
  have v' := mul_le_mul_of_nonneg_right hv T.t_pos.le
  exact T.ready_base.mono le_rfl (T.f.edit_le_edit u' u') (T.f.edit_le_edit v' v')

end

/-! ## Path and actual widths -/

/-- Normalized path (both directions increasing, `n` unscaled). -/
def path (n : ℚ) : Width :=
  T.f.ray T.S.y Complex.I T.a (16*T.t) (n/4*T.t) +
  T.f.tilt T.S.z Complex.I T.b (16*T.t) (4*n*T.t)

/-- Vertical width used for actual lengths and crossings. -/
def V : Width :=
  T.f.ray T.S.y Complex.I T.ay (16*T.dy) (N/4*T.dy)

/-- Horizontal width used for actual lengths. -/
def W : Width :=
  T.f.tilt T.S.z Complex.I (T.bz x) (16*T.dz x) (4*N*T.dz x)

lemma path_eq (n : ℚ) :
    T.path n = T.path 0 +
      ((n : ℝ) / 4 * T.t) • outer T.v + (4 * (n : ℝ) * T.t) • outer T.w := by
  have ht := T.f.tilt_add T.S.z Complex.I T.b (16*T.t) 0 (4*n*T.t)
  rw [zero_add] at ht
  unfold path v w
  rw [Focus.ray_eq, Focus.ray_eq, ht]
  rw [zero_div, zero_mul, Rat.cast_zero, zero_smul, add_zero]
  rw [mul_zero, zero_mul]
  push_cast
  abel

lemma V_eq :
    T.V = T.S.y.diag (T.Y 16 16) + ((N : ℝ) / 4 * T.dy) • outer T.v := by
  rw [V, Focus.ray_eq]
  push_cast
  rfl

lemma W_eq :
    pullW (T.f.shear T.S.z Complex.I) (T.S.z.diag (T.Z x 48 (32 + 4*N))) = T.W x := by
  rw [W, ← Focus.pull_tilt, Z,
    show (48:ℚ) * T.dz x = 3 * (16*T.dz x) by cash only,
    show (32 + 4*N : ℚ) * T.dz x = 2*(16*T.dz x) + 4*N*T.dz x by cash only]

lemma base_le_path {n : ℚ} (hn : 0 ≤ n) :
    T.S.diag (T.aa 16) (T.bb 16) ≤ T.path n := by
  unfold path
  have ht := T.t_pos
  refine add_le_add (T.f.diag_le_ray _ _ (by positivity)) ?_
  refine le_trans ?_ (T.f.ray_le_tilt _ _ Complex.normSq_I (by positivity))
  exact T.f.diag_le_ray _ _ (by positivity)

lemma base_le_V : T.S.y.diag (T.Y 16 16) ≤ T.V := by
  have h := T.dy_pos
  exact T.f.diag_le_ray _ _ (by positivity)

lemma base_le_W_more :
    T.S.z.diag (T.Z x 16 16) + (4 * (N : ℝ) * T.dz x) • outer T.w ≤ T.W x := by
  have h := T.dz_pos x
  refine le_trans ?_ (T.f.ray_le_tilt T.S.z (T.bz x) Complex.normSq_I (d := 16*T.dz x)
    (t := 4*N*T.dz x) (by positivity))
  rw [Focus.ray_eq]
  push_cast
  exact le_rfl

lemma base_le_W : T.S.z.diag (T.Z x 16 16) ≤ T.W x := by
  have h := T.dz_pos x
  refine le_trans ?_ (T.f.ray_le_tilt T.S.z (T.bz x) Complex.normSq_I (d := 16*T.dz x)
    (t := 4*N*T.dz x) (by positivity))
  exact T.f.diag_le_ray _ _ (by positivity)

section
variable [Fintype ι]

lemma Y_volume (u v : ℚ) :
    x.B.m * (∏ i, (T.Y u v i : ℝ)) = T.yUnit x * u * v := by
  rw [Y, T.prod_edit, yUnit]
  cash only

lemma Z_volume (u v : ℚ) :
    (∏ i, (T.Z x u v i : ℝ)) = T.zUnit x * u * v := by
  rw [Z, T.prod_edit, zUnit]
  cash only

end

lemma pull_path :
    pullW (normalizer T.S x) (T.path N) = T.V + T.W x := by
  unfold path
  rw [pullW_split]
  · rw [Focus.smul_ray, ← Rat.cast_mul, Focus.smul_tilt]
    rw [mul_left_comm T.s 16, mul_left_comm T.s (N/4 : ℚ),
      mul_left_comm (x.r*T.s) 16, mul_left_comm (x.r*T.s) (4*N : ℚ)]
    rfl
  · rw [Focus.ray_eq]
    exact (T.S.y.diag_in _).add (T.v_good.outer.2.smul _)
  · rw [Focus.tilt_eq]
    exact (T.S.z.diag_in _).add (T.w_good.outer.2.smul _)

/-! ## Small fallback diagonal

Used to be able to move by a PD increment even though we will estimate
via PSD increments.
-/

/-- Three quarters of the vertical base diagonal, strictly within it. -/
@[expose] def smallY : ι → ℚ := (3/4 : ℚ) • T.Y 16 16

/-- Three quarters of the horizontal base diagonal, strictly within it. -/
@[expose] def smallZ : ι → ℚ := (3/4 : ℚ) • T.Z x 16 16

lemma smul_small_aa :
    T.s • ((3/4 : ℚ) • T.aa 16) = T.smallY := by
  rw [smul_comm, T.smul_aa]; rfl

lemma smul_small_bb :
    (x.r*T.s) • ((3/4 : ℚ) • T.bb 16) = T.smallZ x := by
  rw [smul_comm, T.smul_bb]; rfl

lemma smallY_pos (i) : 0 < T.smallY i :=
  mul_pos (by cash only) (T.Y_pos (by cash only) (by cash only) i)

lemma smallZ_pos (i) : 0 < T.smallZ x i :=
  mul_pos (by cash only) (T.Z_pos x (by cash only) (by cash only) i)

lemma fits_smallY : T.dy < T.smallY T.f.j := by
  simp only [smallY, Pi.smul_apply, smul_eq_mul, Y, Focus.edit_j]
  cash only [T.dy_pos]

lemma fits_smallZ {i} (hi : i ∈ T.f.pair) : T.dz x < T.smallZ x i := by
  rcases T.f.mem_pair.mp hi with rfl|rfl <;>
    simp only [smallZ, Pi.smul_apply, smul_eq_mul, Z, Focus.edit_i, Focus.edit_j] <;>
    cash only [T.dz_pos x]

private lemma slack {J : Scope} {A B : Width}
    (hA : A.PD J) (hB : B.In J) (hab : A ≤ B) :
    (B - (((3/4 : ℚ) : ℝ)) • A).PD J := by
  refine (hA.smul (show (0 : ℝ) < 1/4 by cash only)).mono (hB.sub (hA.supp.smul _)) ?_
  rwa [le_sub_iff_add_le, ← add_smul, show (1 : ℝ)/4 + ((3/4 : ℚ) : ℝ) = 1 by cash only, one_smul]

lemma base_le_W_sub :
    T.S.z.diag (T.Z x 16 16) ≤ T.W x - ((2 : ℝ)*T.dz x) • outer T.w := by
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl ?_) (T.base_le_W_more x)
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (by cash only [N_real, T.dz_pos x]) (outer_nonneg _)

/-! ## Wide diagonal

The vertical width here gives exact tiles of depth dy with multiplicity N.
-/

private lemma n_ge : (1000 : ℚ) ≤ N := by
  exact_mod_cast (show (1000 : ℝ) ≤ N by cash only [N_real])

@[expose] def topY : ι → ℚ := T.Y N N
@[expose] def topZ : ι → ℚ := T.Z x (10*N) (10*N)

lemma topY_pos (i) : 0 < T.topY i := by
  have h : (0 : ℚ) < N := by cash only [n_ge]
  exact T.Y_pos h h i

lemma topZ_pos (i) : 0 < T.topZ x i := by
  have h : (0 : ℚ) < 10*N := by cash only [n_ge]
  exact T.Z_pos x h h i

lemma ready_top : Ready T.δ T.f.pair (T.aa N) (T.bb (10*N)) :=
  T.ready (by cash only [n_ge]) (by cash only [n_ge])

lemma topY_pair {i} (hi : i ∈ T.f.pair) : T.topY i = N * T.dy := by
  rcases T.f.mem_pair.mp hi with rfl|rfl <;>
    simp only [topY, Y, Focus.edit_i, Focus.edit_j]

lemma topZ_pair {i} (hi : i ∈ T.f.pair) : T.topZ x i = (10*N) * T.dz x := by
  rcases T.f.mem_pair.mp hi with rfl|rfl <;>
    simp only [topZ, Z, Focus.edit_i, Focus.edit_j]

lemma V_le_top : T.V ≤ T.S.y.diag T.topY := by
  have h := T.dy_pos
  unfold V
  refine (T.f.ray_le_diag _ _ Complex.normSq_I (by positivity)).trans (T.S.y.diag_mono ?_)
  have hh : 16*T.dy + 2*(N/4*T.dy) ≤ N*T.dy := by cash only [h, n_ge]
  exact T.f.edit_le_edit hh hh

lemma W_le_top : T.W x ≤ T.S.z.diag (T.topZ x) := by
  have h := T.dz_pos x
  unfold W
  refine (T.f.tilt_le_diag _ _ Complex.normSq_I (by positivity) (by positivity)).trans
    (T.S.z.diag_mono ?_)
  exact T.f.edit_le_edit (by cash only [h, n_ge]) (by cash only [h, n_ge])

lemma path_le_diag {n : ℚ} (hn : 0 ≤ n) (hn' : n ≤ 1) :
    T.path n ≤ T.S.diag (T.aa 20) (T.bb 160) := by
  have h := T.t_pos
  unfold path Span.diag
  apply add_le_add
  · refine (T.f.ray_le_diag _ _ Complex.normSq_I (by positivity)).trans (T.S.y.diag_mono ?_)
    have hh : 16*T.t + 2*(n/4*T.t) ≤ 20*T.t := by cash only [h, hn']
    exact T.f.edit_le_edit hh hh
  · refine (T.f.tilt_le_diag _ _ Complex.normSq_I (by positivity) (by positivity)).trans
      (T.S.z.diag_mono ?_)
    exact T.f.edit_le_edit (by cash only [h, hn']) (by cash only [h, hn'])

/-- Final normalized width. -/
@[expose] def target : Width :=
  T.S.diag (T.f.edit T.a (1/2) (1/2)) (T.f.edit T.b (1/2) (1/2))

lemma path_le_target : T.path 0 ≤ T.target := by
  have h : 20 * T.t ≤ 1/2 := by cash only [T.t_pos, T.t_small]
  exact (T.path_le_diag le_rfl zero_le_one).trans (T.S.diag_mono
    (T.f.edit_le_edit h h) (T.f.edit_le_edit T.t_small T.t_small))

/-! ## Strict margins -/

lemma path_good (n : ℚ) : GoodWidthIn T.S.scope (T.path n) :=
  ((T.f.ray_good _ _ _ _ T.v_good).mono T.S.y_sub).add
    ((T.f.tilt_good _ _ _ _ T.w_good).mono T.S.z_sub)

lemma V_good : GoodWidthIn T.S.y.scope T.V := T.f.ray_good _ _ _ _ T.v_good

lemma W_good : GoodWidthIn T.S.z.scope (T.W x) := T.f.tilt_good _ _ _ _ T.w_good

lemma V_pd : T.V.PD T.S.y.scope :=
  (T.S.y.diag_pd (T.Y_pos (by cash only) (by cash only))).mono T.V_good.2 T.base_le_V

lemma W_pd : (T.W x).PD T.S.z.scope :=
  (T.S.z.diag_pd (T.Z_pos x (by cash only) (by cash only))).mono
    (T.W_good x).2 (T.base_le_W x)

lemma V_margin : (T.V - T.S.y.diag T.smallY).PD T.S.y.scope := by
  rw [smallY, T.S.y.diag_smul]
  exact slack (T.S.y.diag_pd (T.Y_pos (by cash only) (by cash only))) T.V_good.2 T.base_le_V

lemma W_margin : (T.W x - T.S.z.diag (T.smallZ x)).PD T.S.z.scope := by
  rw [smallZ, T.S.z.diag_smul]
  exact slack (T.S.z.diag_pd (T.Z_pos x (by cash only) (by cash only)))
    (T.W_good x).2 (T.base_le_W x)

lemma margin :
    (T.V + T.W x - T.S.diag T.smallY (T.smallZ x)).PD T.S.scope := by
  rw [Span.diag, add_sub_add_comm]
  exact T.V_margin.add_union (T.W_margin x)

lemma W_sub_pd :
    (T.W x - ((2 : ℝ)*T.dz x) • outer T.w).PD T.S.z.scope :=
  (T.S.z.diag_pd (T.Z_pos x (by cash only) (by cash only))).mono
    ((T.W_good x).2.sub (T.w_good.outer.2.smul _)) (T.base_le_W_sub x)

end
end OAI.NumberTheory.BSD.C06.Ice.Test
