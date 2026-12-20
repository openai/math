module

public import OAI.NumberTheory.BSD.C05.Var.Call.Closure
public import OAI.NumberTheory.BSD.C05.Var.Border.Paint
public import OAI.NumberTheory.BSD.C05.Frame.Bench
public import OAI.NumberTheory.BSD.C05.Initial.PermForm
public import OAI.NumberTheory.BSD.C05.Gauss.Cov
import OAI.NumberTheory.BSD.C05.Initial.Install
import OAI.NumberTheory.BSD.C05.Initial.Bilin
import OAI.NumberTheory.BSD.C05.Flags.Width
import OAI.NumberTheory.BSD.C05.Frame.Basic

/-!
# Framed canvases

The frame instance on a canvas whose slopes are permutation forms.
The comparison flags are simply the lane flags; the charge and Euler
errors vanish, and the trace optimizer is zero.
-/


@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C05.Variation.Canvas

open Paints

variable {P : Paint} (A : Canvas P)

theorem len_lane (i : A.Lane) : len (A.cut (A.piece {i})) = A.w i := by
  simpa only [Finset.coe_singleton, Finset.sum_singleton] using A.len_piece {i}

private theorem piece_sum (s : Set A.Lane) :
    ⨆ i ∈ s, A.cut (A.piece {i}) = A.cut (A.piece s) := by
  classical
  have e : s.toFinset.sup (fun i => ({i} : Set A.Lane)) = s := by
    rw [Finset.sup_eq_iSup]
    ext
    simp
  have h := congrArg (fun t => A.cut (A.piece t)) e
  simp only [map_finset_sup] at h
  rw [← h, Finset.sup_eq_iSup]
  simp only [Set.mem_toFinset, Function.comp_apply]

/-- Lane blocks as a direct decomposition. -/
def blocks : Blocks A.L A.Lane where
  block i := A.cut (A.piece {i})
  cover := by simpa [A.piece_univ] using A.piece_sum Set.univ
  mass := by simp only [A.len_lane, A.mass_eq]

theorem blocks_block (i) : A.blocks.block i = A.cut (A.piece {i}) := rfl

theorem blocks_weight (i) : len (A.blocks.block i) = A.w i := A.len_lane i

theorem blocks_mask (s) : A.blocks.mask s = A.cut (A.piece s) :=
  A.piece_sum _

theorem weight_nonneg : 0 ≤ A.w := fun i => (A.w_pos i).le

theorem size_flag (v) :
    size (A.blocks.flag v) = wnorm A.w v := by
  apply (sq_eq_sq₀ (size_nonneg _) (wnorm_nonneg ..)).mp
  rw [A.blocks.size_flag_sq, wnorm_sq_eq_sum A.weight_nonneg]
  simp only [A.blocks_weight]

theorem dist_flag (v v') : dist (A.blocks.flag v) (A.blocks.flag v') = wnorm A.w (v - v') :=
  (A.blocks.dist_flag ..).trans (A.size_flag _)

theorem flag_smul {a : ℝ} (ha : 0 ≤ a) (v) :
    A.blocks.flag (a • v) = dil a (A.blocks.flag v) :=
  A.blocks.flag_smul v ha

theorem tail_flag (v) (t : ℝ) :
    len (HeckeWeil.AR.cut (A.blocks.flag v) t) = ∑ i, if t ≤ v i then A.w i else 0 := by
  rw [A.blocks.cut_flag, A.blocks_mask, ← Finset.sum_filter, ← A.len_piece,
    Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]

namespace Closure

variable {A : Canvas.{1} P} (c : A.Closure)

theorem block_reg (i) : c.D.reg (A.blocks.block i) := c.close.reg _

private theorem d_exact_piece (s) :
    c.D.d (A.cut (A.piece s)) = A.d (A.piece s) := by
  have le (U) : A.d U ≤ c.D.d (A.cut U) := c.close.le U
  have reg (U) : c.D.reg (A.cut U) := c.close.reg U
  have top : A.d ⊤ = c.D.d ⊤ := c.close.top
  refine le_antisymm ?_ (le _)
  suffices c.D.d (A.cut (A.piece s)) + A.d (A.piece sᶜ) ≤ A.d (A.piece s) + A.d (A.piece sᶜ) from
    le_of_add_le_add_right this
  refine (add_le_add le_rfl (le _)).trans ((c.D.supermod (reg _) (reg _)).trans_eq ?_)
  rw [← map_inf, ← map_sup, ← A.d_split, ← map_inf, ← map_sup]
  simp [A.piece_empty,A.piece_univ,A.d_bot, top]

theorem d_block (i) : c.D.d (A.blocks.block i) = A.w i • A.g i := by
  rw [A.blocks_block, c.d_exact_piece]
  simpa only [Finset.coe_singleton, Finset.sum_singleton] using A.d_piece {i}

theorem d_top : c.D.d ⊤ = ∑ i, A.w i • A.g i :=
  c.close.top.symm.trans A.d_top

theorem simple_flag (v) : c.D.Simple (A.blocks.flag v) :=
  c.D.simple_flag A.blocks v c.block_reg

theorem spread_flag (v) :
    c.D.spread (A.blocks.flag v) = ∑ i, (v i * A.w i) • A.g i := by
  rw [c.D.spread_flag A.blocks v c.block_reg (by simp only [c.d_block, c.d_top])]
  simp only [c.d_block, smul_smul]

theorem d_dot_nonpos {X : P.Swatch} (hX : 0 ≤ X) (h : ∀ i, X ⬝ₘ A.g i ≤ 0) (u) :
    X ⬝ₘ c.D.d u ≤ 0 := by
  by_cases hu : c.D.reg u
  · obtain ⟨p,hp⟩ := c.close.recover hu
    exact le_of_tendsto (P.tendsto_dot tendsto_const_nhds hp.d)
      (.of_forall fun i => A.d_dot_nonpos hX h (p i))
  · rw [c.D.d_eq_zero hu, Paint.dot_zero_right]

end Closure
end OAI.NumberTheory.BSD.C05.Variation.Canvas

namespace OAI.NumberTheory.BSD.C05.Initial

open Variation Paints

abbrev probe (ι : Type) := fun (_ : Bool) => ι ⊕ ι

structure FrameSpec (ι : Type) [Fintype ι] (A : Canvas.{1} (Paint.pair (probe ι))) where
  close : A.Closure
  mass : total A.L = 1
  perm : A.Lane → Equiv.Perm ι
  slope : ∀ i b, A.g i b = Sep.permForm (perm i)

structure Framed where
  ι : Type
  [fin : Fintype ι]
  [ne : Nonempty ι]
  A : Canvas.{1} (Paint.pair (probe ι))
  spec : FrameSpec ι A

attribute [instance] Framed.fin Framed.ne


open GFrame

def link (ι : Type) : Pair ι →ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun z := Sum.elim z.1 z.2
  map_add' := by intros; ext a; cases a <;> rfl
  map_smul' := by intros; ext a; cases a <;> rfl

theorem link_stdPair {ι : Type} [DecidableEq ι] (i : ι ⊕ ι) :
    link ι (stdPair i) = Pi.single i 1 := by
  ext j
  cases i <;> cases j <;> simp [link, stdPair, Pi.single_apply]

abbrev tone (ι : Type) [Fintype ι] := Paint.pair (probe ι)

def wave {ι : Type} [Fintype ι] (b : Bool) (z : Pair ι) : (tone ι).Swatch :=
  (tone ι).probe b (link ι z)

private theorem sum_outer_single (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ i : ι, Herm.outer (Pi.single i (1 : ℝ)) = 1 := by
  apply Herm.mat_injective
  rw [Herm.mat_sum, Herm.mat_one]
  simp only [Herm.mat_outer, star_trivial]
  ext
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply]

theorem sum_wave (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ b : Bool, ∑ i : ι ⊕ ι, wave b (stdPair i) = 1 := by
  apply funext
  intro b
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · simp only [Finset.sum_apply, wave, Paint.probe_self, link_stdPair, sum_outer_single]
    rfl
  · intro b' _ h
    simp [wave, h.symm]
  · simp

namespace FrameSpec

variable {ι : Type} [Fintype ι] {A : Canvas.{1} (Paint.pair (probe ι))} (f : FrameSpec ι A)

include f in
theorem trace_g (i : A.Lane) : 1 ⬝ₘ A.g i = 0 := by
  rw [Paint.dot_one_left]
  simp only [f.slope, Sep.trace_permForm, Finset.sum_const_zero]

theorem trace_d (u) : 1 ⬝ₘ f.close.D.d u ≤ 0 :=
  f.close.d_dot_nonpos (Paint.one_nonneg _) (fun i => (f.trace_g i).le) u

theorem trace_top : 1 ⬝ₘ f.close.D.d ⊤ = 0 := by
  rw [f.close.d_top, Paint.dot_sum_right]
  simp only [Paint.dot_smul_right, f.trace_g, mul_zero, Finset.sum_const_zero]

theorem trace_spread {x} (hx : f.close.D.Regular x) : 1 ⬝ₘ f.close.D.spread x ≤ 0 := by
  rw [f.close.D.dot_spread hx.int]
  apply MeasureTheory.integral_nonpos
  intro t
  simp [layer, f.trace_top, f.trace_d]


def chordB : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (A.Lane → ℝ) where
  toFun x := LinearMap.pi fun i => Sep.permBilin (f.perm i) x
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

def score (z : Pair ι) : A.Lane → ℝ := f.chordB z.1 z.2

def joint (z u : Pair ι) : A.Lane → ℝ :=
  (2 : ℝ)⁻¹ • (f.chordB z.1 u.2 + f.chordB u.1 z.2)

private theorem quad_uncurry {ι κ : Type}
    (m : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    Quad (fun z : Pair ι => m z.1 z.2) :=
  Quad.bilin m (LinearMap.fst ℝ (ι → ℝ) (ι → ℝ)) (LinearMap.snd ℝ (ι → ℝ) (ι → ℝ))

theorem quad_score : Quad f.score :=
  quad_uncurry f.chordB

theorem quad_link (b : Bool) (z : Pair ι) (i) :
    (A.g i b).quad (link ι z) = f.score z i := by
  rw [f.slope, Sep.quad_permForm]
  rfl

theorem wave_g (b : Bool) (z : Pair ι) (i) : wave b z ⬝ₘ A.g i = f.score z i :=
  ((tone ι).probe_dot ..).trans (f.quad_link ..)

theorem mix_g (b : Bool) (z u : Pair ι) (i) :
    (tone ι).mix b (link ι z) (link ι u) ⬝ₘ A.g i = f.joint z u i := by
  rw [Paint.mix_dot, f.slope, Sep.dot_permForm, div_eq_inv_mul]
  rfl

theorem spread_wave (v) (b : Bool) (z : Pair ι) :
    wave b z ⬝ₘ f.close.D.spread (A.blocks.flag v) = wdot A.w (f.score z) v := by
  rw [f.close.spread_flag, Paint.dot_sum_right, wdot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Paint.dot_smul_right, f.wave_g, mul_assoc, mul_comm (v i)]


theorem euler_wave (b c : Bool) (z u : Pair ι) :
    A.euler (wave b z) (wave c u) =
      wdot A.w (f.score z) (f.score u) -
      if b = c then wdot A.w (f.joint z u) (f.joint z u) else 0 := by
  rw [Canvas.euler, Biform.sum_apply]
  split_ifs with h
  · subst c
    rw [wdot, wdot, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Biform.smul_apply, wave, wave, Paint.price_probe, f.mix_g,
      ← wave, ← wave, f.wave_g, f.wave_g]
    have hk : (tone ι).k b = 1 := rfl
    rw [hk, one_mul, mul_sub, pow_two, ← mul_assoc, ← mul_assoc]
  · rw [sub_zero, wdot]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Biform.smul_apply, wave, wave, Paint.price_probe_of_ne _ _ h,
      ← wave, ← wave, f.wave_g, f.wave_g, ← mul_assoc]

theorem opt_trace : f.close.D.opt (bare 1) = 0 := by
  suffices f.close.D.Maximizer (bare 1) 0 from this.eq_opt.symm
  apply f.close.D.maximizer_of_support (bare_nonneg (Paint.one_nonneg _))
    f.close.D.regular_zero
  · intro x hx
    rw [MatrixDegree.eval_bare, pair_zero_left]
    exact f.trace_spread hx.regular
  · simp

end FrameSpec

namespace Framed

variable (F : Framed)

@[implicit_reducible] def bench : Bench where
  P := tone F.ι
  L := F.A.L
  d := F.spec.close.D
  e := F.A.euler
  closed := F.spec.close.close.closed
  ei := F.spec.close.ei
  ι := F.ι
  Lane := F.A.Lane
  w := F.A.w
  w_nonneg := F.A.weight_nonneg
  w_sum := F.A.mass_eq.symm.trans F.spec.mass
  block := id
  block_injective := Function.injective_id
  true_one := rfl
  p := F.A.blocks.flag
  ok_p v := (F.spec.close.simple_flag v).regular
  size_p := F.A.size_flag
  dist_p_le v v' := (F.A.dist_flag v v').le
  p_smul := F.A.flag_smul
  Z _ := link F.ι
  cxy := F.spec.chordB
  r _ := F.spec.score
  quad_r _ := F.spec.quad_score
  lower b z v := (F.spec.spread_wave v b z).ge

theorem c_eq (b : Bool) (z : Pair F.ι) (i : F.A.Lane) :
    F.bench.c z i = (F.A.g i b).quad (F.bench.Z b z) :=
  (F.spec.quad_link b z i).symm

theorem p_tail (v : F.A.Lane → ℝ) (t : ℝ) :
    len (cut (F.bench.p v) t) = ∑ i, if t ≤ v i then F.A.w i else 0 :=
  F.A.tail_flag v t

theorem kappa (b : Bool) : F.bench.κ b = 1 := rfl

theorem errR (b z) : F.bench.errR b z = 0 :=
  sub_self (F.bench.c z)

theorem errE (b b' z u) : F.bench.errE b b' z u = 0 := by
  apply sub_eq_zero.mpr
  rw [wnorm_sq F.bench.w_nonneg, Bench.k, F.kappa, ite_mul, one_mul, zero_mul]
  exact F.spec.euler_wave b b' z u

theorem second (i) :
    av (base F.bench.ι) (fun z => F.bench.c z i ^ 2) = 1 :=
  Sep.av_permBilin_sq (F.spec.perm i)

theorem K : F.bench.K = 1 := by
  classical
  have h : F.bench.K = ∑ b, F.bench.trace b := by simp [Bench.K, add_comm]
  rw [h]
  simp only [F.bench.trace_eq_sum]
  exact sum_wave F.ι

theorem opt : F.bench.toStudio.G F.bench.K = 0 := by
  rw [F.K]
  exact F.spec.opt_trace

open Filter

theorem inputs (G : ℕ → Framed)
    (h : ∃ δ > 0, ∃ C > 0, ∀ ε > 0, ∀ᶠ n in atTop, (G n).bench.HasOpening δ C ε) :
    Inputs (fun n => (G n).bench) where
  params := ⟨1, fun n => (G n).kappa _⟩
  approx := {
    errR := by
      intros
      simp [errR]
    errE := by
      intros
      simp [errE]
  }
  second := .of_forall fun n i => ((G n).second i).trans_le (by norm_num)
  slope := by simp [opt]
  gap := h

end Framed
end OAI.NumberTheory.BSD.C05.Initial
