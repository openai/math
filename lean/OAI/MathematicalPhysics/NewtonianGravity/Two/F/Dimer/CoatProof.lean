module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Spec

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.CoatSite
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

noncomputable section

open Ul
open scoped Gauge Pair

local notation "std" => Ul.std

namespace Scene.Modulation

variable [World]

open scoped ContDiff Real

@[ultra] def sin (x : Ul ℝ) := std Real.sin x
@[ultra] def cos (x : Ul ℝ) := std Real.cos x
@[ultra] def trace (A : Mat) : Ul ℝ := uclm (std Pair.tr) A

/-! ## Angle and intertwiner -/

variable {S : Scene} (h : S.Valid)

local notation "δ" => S.s Focus.precision
local notation "W" => S.s coupling
local notation "α" => (S.θ / 8)
local notation "τ" => S.s (2 * hRate)
local notation "σ" => S.s (10 * hRate)
local notation "sθ" => sin S.θ

include h

theorem finiteAngle : un S.θ ≼⟦⊥⟧ 1 := by
  have hp : 0 ≤ S.θ := le_trans (by transfer; positivity) h.angle.1
  rw [un_real, abs_of_nonneg hp]
  exact ((⊥ : Gauge (Ul ℝ)).of_le hp h.angle.2).trans (by grade [])

omit h in
theorem sinSize : sθ ≼⟦S.g⟧ 1 := by
  apply S.g.of_abs_le
  transfer
  rw [abs_one]
  exact Real.abs_sin_le_one _

theorem sinRange : sθ ≼⟦S.g⟧ S.s 0 := by grade h.focus.small [sinSize (S := S)]

theorem sinLower : S.s hRate ≼⟦S.g⟧ sθ := by
  apply S.g.of_abs_le
  rw [abs_of_pos (S.s.pos _)]
  exact h.sin

theorem traceError :
    trace (refMat S) / 2 - cos S.θ ≼⟦S.g⟧ δ := by
  have e := vlinear Pair.tr (ref_data h).2
  rw [uclm_sub_input] at e
  change un (trace _ - trace _) ≼⟦S.g⟧ δ at e
  rw [show trace (rot S.θ) = 2 * cos S.θ by transfer; exact Pair.tr_rot _] at e
  pgrade h.focus.small [e]

theorem sample {z : Ul ℝ} (hz : z ≼⟦S.g⟧ σ) :
    cos (S.θ + z) - (cos S.θ + z * (-sθ)) ≼⟦S.g⟧ σ ^ 2 := by
  have hc : Good S.g ⊤ cos S.θ 1 :=
    (Good.finite (k := ⊤) Real.contDiff_cos (finiteAngle h)).gauge bot_le
  have e := hc.taylor_one le_top (v := z) (by pgrade h.focus.small [hz])
  rw [show ud cos S.θ z = z * (-sθ) by
        unfold cos; transfer; rw [(Real.hasDerivAt_cos _).hasFDerivAt.fderiv]; rfl,
      un_le, un_real] at e
  exact e.trans (by grade h.focus.small [hz])

omit h in
theorem sign_of_error {g : Gauge (Ul ℝ)} {a b c : Ul ℝ} (hc : 0 ≤ c)
    (he : c - (b - a) ≺⟦g⟧ c) : a ≤ b := by
  have lt := he.abs_lt
  rw [abs_of_nonneg hc] at lt
  exact sub_nonneg.mp (sub_lt_self_iff _ |>.mp ((le_abs_self _).trans_lt lt)).le

omit h in
theorem bracket (θ v b : Ul ℝ) (h₁ : cos (θ + v) ≤ b) (h₂ : b ≤ cos (θ + -v)) :
    ∃ z, |z| ≤ |v| ∧ cos (θ + z) = b := by
  transfer [h₁, h₂]
  generalize θ.rep _ = q
  intro lo hi
  obtain ⟨z, hz, e⟩ := intermediate_value_uIcc
    (Real.continuous_cos.comp (continuous_const (y := q) |>.add continuous_id')).continuousOn
    (Set.Icc_subset_uIcc ⟨lo, hi⟩)
  refine ⟨z, abs_le.mpr ⟨?_, ?_⟩, e⟩
  · exact (le_min (neg_abs_le _) (neg_le_neg (le_abs_self _))).trans hz.1
  · exact hz.2.trans (max_le (le_abs_self _) (neg_le_abs _))

/-- Match trace exactly, using the sine lower bound and sampling both sides. -/
theorem angle :
    ∃ φ, φ - S.θ ≼⟦S.g⟧ σ ∧ trace (rot φ) = trace (refMat S) := by
  have hp : σ * sθ ≼⟦S.g⟧ σ := by grade h.focus.small [sinSize (S := S)]
  have hm : -(σ * sθ) ≼⟦S.g⟧ σ := by grade h.focus.small [hp]
  have hc : 0 ≤ σ * sθ ^ 2 := mul_nonneg (S.s.pos _).le (sq_nonneg _)
  obtain ⟨z, hz, e⟩ := bracket S.θ (σ * sθ) (trace (refMat S) / 2)
    (sign_of_error (g := S.g) hc (by
      grade h.focus.small varying (sinRange h) (sinLower h) [sample h hp, traceError h]))
    (sign_of_error (g := S.g) hc (by
      grade h.focus.small varying (sinRange h) (sinLower h) [sample h hm, traceError h]))
  refine ⟨S.θ + z, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (S.g.of_abs_le hz).trans hp
  · rw [show trace (rot (S.θ + z)) = 2 * cos (S.θ + z) by transfer; exact Pair.tr_rot _, e]
    grade []

omit h [World] in
theorem intertwine (A : Pair.End) (φ : ℝ) (hd : A.det = 1)
    (ht : Pair.tr (Pair.rot φ) = Pair.tr A) :
    A * ((A - Pair.rot (-φ)) * Pair.J) =
    ((A - Pair.rot (-φ)) * Pair.J) * Pair.rot φ := by
  rw [← mul_assoc, mul_assoc _ Pair.J, Pair.J_rot_comm, ← mul_assoc _ (Pair.rot φ),
      ← Pair.adj_rot]
  congr 1
  rw [mul_sub, sub_mul, Pair.adj_mul_cancel (Pair.det_rot _),
      Pair.adj_eq, mul_sub, mul_smul_comm, mul_one,
      ht, ← sq, Pair.cayley_hamilton, hd, one_smul]
  rw [sub_right_comm, sub_sub_cancel]

omit h in
theorem central (θ : Ul ℝ) :
    (rot θ - rot (-θ)) * std Pair.J = (-(2 * sin θ)) • (1 : Mat) := by
  transfer
  rw [Pair.rot, Pair.rot, Real.cos_neg, Real.sin_neg,
      add_sub_add_left_eq_sub, neg_smul, sub_neg_eq_add, ← add_smul, ← two_mul,
      smul_mul_assoc, Pair.J_mul_J, smul_neg, neg_smul]

theorem rotate_close {φ : Ul ℝ} (hf : φ - S.θ ≼⟦S.g⟧ σ) :
    un (rot φ - rot S.θ) ≼⟦S.g⟧ σ := by
  have G : Good S.g ⊤ rot S.θ 1 :=
    (Good.finite (k := ⊤) Pair.contDiff_rot (finiteAngle h)).gauge bot_le
  have hw := un_le.mpr hf
  have lt : σ ≺⟦S.g⟧ 1 := by grade h.focus.small []
  exact (G.lip le_top (hw.trans_lt lt)).trans (scaled (.refl ..) hw)

theorem proto_frame {φ : Ul ℝ} (hf : φ - S.θ ≼⟦S.g⟧ σ)
    (ht : trace (rot φ) = trace (refMat S)) :
    ∃ F : Mat, refMat S * F = F * rot φ ∧ un (F - 1) ≼⟦S.g⟧ τ := by
  refine ⟨(-(2 * sθ))⁻¹ • ((refMat S - rot (-φ)) * std Pair.J), ?_, ?_⟩
  · rw [smul_mul, mul_smul']
    exact congrArg _ (by transfer [(ref_data h).1, ht]; exact intertwine _ _)
  · have eb := vlinear Pair.adj (vsymm (rotate_close h hf))
    rw [uclm_sub_input, ← cof, ← cof, cof_rot, cof_rot] at eb
    have ec : un ((refMat S - rot (-φ)) - (rot S.θ - rot (-S.θ))) ≼⟦S.g⟧ σ := by
      rw [sub_sub_sub_comm, sub_eq_add_neg (refMat S - _), neg_sub]
      exact vadd ((ref_data h).2.trans (by grade h.focus.small [])) eb
    have bound := vright ec (vstd Pair.J)
    rw [sub_mul, central] at bound
    have endEq (u : Ul ℝ) (F : Mat) (hn : u ≠ 0) :
        u⁻¹ • F - 1 = u⁻¹ • (F - u • (1 : Mat)) := by
      rw [smul_sub, ← mul_smul, inv_mul_cancel₀ hn, one_smul]
    rw [endEq _ _ (by grade h.focus.small varying (sinRange h) (sinLower h) [])]
    refine (vsmul ..).trans ?_
    grade h.focus.small varying (sinRange h) (sinLower h) [bound]

omit h in
theorem root_error (x : Ul ℝ) (hx : 0 ≤ x) : |sqrt x - 1| ≤ |x - 1| := by
  transfer [hx]
  generalize x.rep _ = a
  intro he
  apply le_trans (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ |Real.sqrt a + 1| from
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_abs_self _)))
  rw [← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt he, one_pow]

theorem normalize_det {F : Mat} (he : un (F - 1) ≼⟦S.g⟧ τ) :
    ∃ z : Ul ℝ, det (z • F) = 1 ∧ un (z • F - 1) ≼⟦S.g⟧ τ := by
  have G : Good S.g ⊤ det 1 1 := by
    rw [show (1 : Mat) = std 1 by transfer; rfl]
    exact Good.std Pair.contDiff_det.contDiffAt
  have lt : τ ≺⟦S.g⟧ 1 := by grade h.focus.small []
  have hd := (G.lip le_top (he.trans_lt lt)).trans (scaled (.refl ..) he)
  rw [show det 1 = 1 by transfer; exact Pair.det_one, un_le] at hd
  have pos : 0 < det F := by
    have e := (hd.trans_lt lt).abs_lt
    rw [abs_one, abs_lt, lt_sub_iff_add_lt, neg_add_cancel] at e
    exact e.1
  have hr := (S.g.of_abs_le (root_error _ pos.le)).trans hd
  refine ⟨(sqrt (det F))⁻¹, ?_, ?_⟩
  · transfer [pos]
    intro hp
    rw [Pair.det_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · refine vclose (y := F) ?_ he
    rw [show ∀ z : Ul ℝ, z • F - F = (z - 1) • F by intro; rw [sub_smul, one_smul]]
    exact (vsmul ..).trans (scaled' (by grade h.focus.small [hr])
      (vbound (he.trans lt.le) vone))

/-- Exact normalization at the reference. -/
structure Centered (S : Scene) (φ : Ul ℝ) (F : Mat) : Prop where
  unit : det F = 1
  small : un (F - 1) ≼⟦S.g⟧ S.s (2 * hRate)
  close : φ - S.θ ≼⟦S.g⟧ S.s (2 * hRate)
  conj : cof F * refMat S * F = rot φ

theorem normalize : ∃ φ F, Centered S φ F := by
  obtain ⟨φ, ha, ht⟩ := angle h
  obtain ⟨F, he, hd⟩ := proto_frame h ha ht
  obtain ⟨z, hu, hq⟩ := normalize_det h hd
  refine ⟨φ, z • F, hu, hq, ha.trans (by grade h.focus.small []), ?_⟩
  rw [mul_assoc, mul_smul', he, ← smul_mul, ← mul_assoc]
  rw [show cof (z • F) * (z • F) = 1 by transfer [hu]; exact Pair.adj_mul_cancel, one_mul]

/-! ## The squeeze -/

def squeeze (t : ℝ) : Pair.End := Pair.mat (Real.exp t) 0 0 (Real.exp (-t))

/-- State-dependent correction to the normalizing frame. -/
def shear (θ t : ℝ) : Pair.End :=
  Pair.rot (θ / 8) * squeeze t * Pair.rot (-(θ / 8))

omit h [World] in
theorem squeeze_zero : squeeze 0 = 1 := by
  rw [squeeze, neg_zero, Real.exp_zero, ← Pair.one_eq_mat]

omit h [World] in
theorem squeeze_smooth : ContDiff ℝ ∞ squeeze :=
  Pair.cols.contDiff.comp ((Real.contDiff_exp.prodMk contDiff_const).prodMk
    (contDiff_const.prodMk (Real.contDiff_exp.comp contDiff_id.neg)))

omit h [World] in
theorem squeeze_fderiv (v : ℝ) : fderiv ℝ squeeze 0 v = v • mirror := by
  have h₁ := (Real.hasDerivAt_exp 0).hasFDerivAt
  have h₂ := ((hasDerivAt_id' (0 : ℝ)).neg.exp).hasFDerivAt
  have hz : HasFDerivAt (fun _ : ℝ => (0 : ℝ)) (0 : ℝ →L[ℝ] ℝ) 0 :=
    hasFDerivAt_const _ _
  have hd := Pair.cols.hasFDerivAt.comp _ ((h₁.prodMk hz).prodMk (hz.prodMk h₂))
  refine (DFunLike.congr_fun hd.fderiv v).trans ?_
  change Pair.mat (v * _) 0 0 (v * (Real.exp (-0) * -1)) = _
  rw [mirror_eq, Pair.smul_mat, neg_zero, Real.exp_zero, one_mul, mul_zero]

theorem squeeze_wave {t : Ul ℝ} (ht : t ≼⟦S.g⟧ W) :
    Wave S.g δ W (std squeeze t) 1 1 (t • J) := by
  have hg : Good S.g ⊤ (std squeeze) 0 1 := by
    rw [show (0 : Ul ℝ) = std 0 by transfer; rfl]
    exact Good.std squeeze_smooth.contDiffAt
  have hs : Step S.g δ W t 0 0 t := by
    rw [Step.iff]; pgrade h.focus.small [ht]
  have hw := hs.map hg (fine h) (gap h) (.refl ..)
  rw [show ud (std squeeze) 0 t = t • J by transfer; exact squeeze_fderiv _,
      show std squeeze 0 = (1 : Mat) by transfer; exact squeeze_zero,
      one_mul] at hw
  exact ⟨hw, vone, by transfer; exact Pair.det_one⟩

theorem shear_wave {t : Ul ℝ} (ht : t ≼⟦S.g⟧ W) :
    Wave S.g δ W (std shear S.θ t) 1 1 (t • dir (2 * α)) := by
  have hd := (fine h).le
  have hw := gap h
  have e := ((Wave.spin α).mul (squeeze_wave h ht) hd hw).mul (Wave.spin (-α)) hd hw
  rw [zero_mul, zero_add, mul_zero, add_zero, mul_one, ← rot_add, add_neg_cancel,
      rot_zero, mul_smul', smul_mul, ← dir, dir_rot, sub_neg_eq_add, ← two_mul] at e
  rw [show std shear S.θ t = rot α * std squeeze t * rot (-α) by transfer; rfl]
  exact e

/-! ## Cancellation and nonvanishing -/

def phase (S : Scene) : Ul ℝ := S.θ / 2 + std (π / 2)

def factor (S : Scene) : Ul ℝ := (2 * cos (S.θ / 4)) * (2 * sin (S.θ / 2))

/-- Signed strength of the modulation. -/
def strength (S : Scene) : Ul ℝ := L S * factor S

omit h in
theorem cancellation :
    (-dir (-(2 * α)) + (-dir (2 * α) + dir (6 * α))) + dir (S.θ + 2 * α) =
    factor S • dir (phase S) := by
  have sym (x : Ul ℝ) :
      dir (x + -(2 * α)) + dir (x + 2 * α) = (2 * cos (S.θ / 4)) • dir x := by
    rw [dir, dir, rot_add, rot_add, ← add_mul, ← mul_add]
    have e (y : Ul ℝ) : rot (-y) + rot y = (2 * cos y) • (1 : Mat) := by
      transfer
      rw [Pair.rot, Pair.rot, Real.cos_neg, Real.sin_neg, neg_smul,
        add_add_add_comm, neg_add_cancel, add_zero, ← add_smul, ← two_mul]
    rw [e, mul_smul', smul_mul, mul_one, dir, show 2 * α = S.θ / 4 by grade []]
  have zero := sym 0
  rw [zero_add, zero_add] at zero
  have diff (x : Ul ℝ) :
      dir (x + x) - dir (x + -x) = (2 * sin x) • dir (x + std (π / 2)) := by
    have e : rot x - rot (-x) = (2 * sin x) • rot (std (π / 2)) := by
      transfer
      rw [Pair.rot_pi_div_two, Pair.rot, Pair.rot, Real.cos_neg, Real.sin_neg,
          add_sub_add_left_eq_sub, neg_smul, sub_neg_eq_add, ← add_smul, ← two_mul]
    rw [dir, dir, rot_add, rot_add, ← sub_mul, ← mul_sub, e, mul_smul', smul_mul,
      ← rot_add, dir]
  have pos := diff (S.θ / 2)
  rw [add_neg_cancel, show S.θ / 2 + S.θ / 2 = S.θ by grade []] at pos
  rw [← add_assoc (-dir _), ← neg_add, zero, add_assoc,
    show 6 * α = S.θ + -(2 * α) by grade [], sym, add_comm, ← sub_eq_add_neg,
    ← smul_sub, pos, ← mul_smul]
  rfl

omit h in
theorem compact_unit {K : Set ℝ} {f : ℝ → ℝ} {x : Ul ℝ}
    (hk : IsCompact K) (hf : ContinuousOn f K)
    (hp : ∀ x ∈ K, f x ≠ 0) (hx : x ∈ std K) : std f x ≍⟦⊥⟧ 1 := by
  constructor
  · obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hf
    obtain ⟨n, hn⟩ := exists_nat_ge C
    apply Gauge.bot_le_iff.mpr
    refine ⟨n, ?_⟩
    rw [abs_one, mul_one]
    transfer [hx]
    exact fun he => (hC _ he).trans hn
  · obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hf.inv₀ hp)
    obtain ⟨n, hn⟩ := exists_nat_ge C
    apply Gauge.bot_le_iff.mpr
    refine ⟨n, ?_⟩
    rw [abs_one]
    transfer [hx]
    intro he
    rw [← div_le_iff₀ (abs_pos.mpr (hp _ he)), one_div, ← abs_inv]
    exact (hC _ he).trans hn

theorem factor_size : factor S ≍⟦S.g⟧ 1 := by
  let f (q : ℝ) := 2 * Real.cos (q / 4) * (2 * Real.sin (q / 2))
  have hf : Continuous f :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const _))).mul
      (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const _)))
  have hp : ∀ q ∈ Set.Icc (π / 2) (3 * π / 2), f q ≠ 0 := by
    rintro q ⟨hl, hr⟩
    have hπ := Real.pi_pos
    refine (mul_pos (mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩))
      (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_))).ne'
    all_goals linarith
  have hx : S.θ ∈ std (Set.Icc (π / 2) (3 * π / 2)) := by transfer [h.angle]; exact id
  have e := compact_unit isCompact_Icc hf.continuousOn hp hx
  rw [show factor S = std f S.θ by unfold factor; transfer; rfl]
  exact ⟨e.1.mono bot_le, e.2.mono bot_le⟩

theorem strength_rate : strength S ≍⟦S.g⟧ W := by
  grade h.focus.small [L_rate h, factor_size h] unfolding [strength]

variable {x y z : Ul State} {X Z : Ul ℝ}

@[ultra] def shifted (θ l X Z : Ul ℝ) (B : Mat) : Mat :=
  std shear θ (-(l * Z)) * B * std shear θ (l * X)

@[ultra] def dressed (θ l : Ul ℝ) (F : Mat) (X Z : Ul ℝ) (B : Mat) : Mat :=
  cof F * shifted θ l X Z B * F

theorem shifted_wave (hx : Track S x X) (hy : Track S y X) (hz : Track S z Z) :
    Wave S.g δ W (shifted S.θ (L S) X Z (pairMat S x y z))
      (refMat S) (rot S.θ) ((strength S * X) • dir (phase S)) := by
  have hxw := shear_wave h (scaled' (L_rate h).1 hx.value)
  have hzw := shear_wave h (t := -(L S * Z)) (by grade h.focus.small [L_rate h, hz.value])
  have e := (hzw.mul (dimer_wave h hx hy hz) (fine h).le (gap h)).mul hxw
    (fine h).le (gap h)
  simp only [mul_one, one_mul] at e
  rw [smul_mul, mul_smul', dir_rot, rot_dir, show 2 * α - S.θ = -(6 * α) by grade [],
      neg_smul, neg_add_cancel_left, ← smul_add, cancellation, ← mul_smul,
      mul_right_comm] at e
  exact e

theorem dressed_error {φ : Ul ℝ} {F : Mat} (hc : Centered S φ F)
    (hx : Track S x X) (hy : Track S y X) (hz : Track S z Z) :
    un (dressed S.θ (L S) F X Z (pairMat S x y z) -
      (rot φ + (strength S * X) • dir (phase S))) ≼⟦S.g⟧ τ * W := by
  have hf : Wave S.g τ W F F 1 0 := Wave.const vone hc.small hc.unit
  have hu := hf.cofactor
  rw [show cof 1 = 1 by transfer; exact Pair.adj_one,
      show cof 0 = 0 by transfer; exact map_zero _] at hu
  have lt : τ ≼⟦S.g⟧ 1 := by grade h.focus.small []
  have lw : δ ≼⟦S.g⟧ τ := by grade h.focus.small []
  have gw := (gap h).trans lw
  have e := (hu.mul ((shifted_wave h hx hy hz).weaken lw) lt gw).mul hf lt gw
  rw [hc.conj] at e
  simp only [mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add] at e
  exact e.err

theorem frame_finite {φ : Ul ℝ} {F : Mat} (hc : Centered S φ F) : un F ≼⟦⊥⟧ 1 := by
  have lt : τ ≺⟦S.g⟧ 1 := by grade h.focus.small []
  exact vbound ((hc.small.trans_lt lt).mono bot_le).le vone

theorem scale_finite : un (L S) ≼⟦⊥⟧ 1 := by
  have lt : un (L S) ≺⟦S.g⟧ 1 := by pgrade h.focus.small [L_rate h]
  exact (lt.mono bot_le).le

end Scene.Modulation
end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

noncomputable section

open Symp
open scoped ContDiff FastNormed FastBox Pair

namespace Scene.Modulation

/-! ### Spatial symplectic squeeze -/

def readX (x : State) : ℝ := 2 * x.1.1

def clasp (l : ℝ) (x : StateN) : StateN :=
  (((x.1.1.1, x.1.1.2 - 2 * l * (x.2.1 * x.2.2)), x.1.2),
   (Real.exp (l * readX x.1) * x.2.1, Real.exp (-(l * readX x.1)) * x.2.2))

def spin (a : ℝ) (x : StateN) : StateN := (x.1, Pair.rot a x.2)

def wrap (θ l : ℝ) : StateN → StateN :=
  spin (θ / 8) ∘ clasp l ∘ spin (-(θ / 8))

section Wrap

variable (θ l : ℝ)

theorem areaN_apply (x y : StateN) :
    areaN x y = area x.1 y.1 + Pair.area x.2 y.2 := rfl

theorem area_apply (x y : State) :
    area x y = Pair.area x.1 y.1 + Pair.area x.2 y.2 := rfl

theorem clasp_cd : ContDiff ℝ ∞ (fun p : ℝ × StateN => clasp p.1 p.2) := by
  unfold clasp readX; cd

theorem clasp_fderiv (x v : StateN) :
    fderiv ℝ (clasp l) x v =
      (((v.1.1.1, v.1.1.2 - 2 * l * (x.2.1 * v.2.2 + v.2.1 * x.2.2)), v.1.2),
       (Real.exp (l * readX x.1) * (v.2.1 + (l * readX v.1) * x.2.1),
        Real.exp (-(l * readX x.1)) * (v.2.2 - (l * readX v.1) * x.2.2))) := by
  unfold clasp readX
  fd
  vector

theorem exp_pair (a : ℝ) : Real.exp a * Real.exp (-a) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
theorem clasp_preserves (x : StateN) : Preserves areaN areaN (fderiv ℝ (clasp l) x) := by
  intro v w
  rw [clasp_fderiv, clasp_fderiv]
  simp only [areaN_apply, area_apply, Pair.area_apply, readX]
  vector [exp_pair (l * (2 * x.1.1.1))]

theorem clasp_inv (x : StateN) : clasp (-l) (clasp l x) = x := by
  simp only [clasp, readX, neg_mul, neg_neg]
  vector [exp_pair (l * (2 * x.1.1.1))]

theorem clasp_zero (x : State) : clasp l (x, 0) = (x, 0) := by simp [clasp]

theorem clasp_reflect (x : StateN) :
    clasp l (x.1, -x.2) = ((clasp l x).1, -(clasp l x).2) := by simp [clasp]

theorem clasp_normal (z : State) (v : StateN) :
    (fderiv ℝ (clasp l) (z, 0) v).2 = squeeze (l * readX z) v.2 := by
  rw [clasp_fderiv, squeeze, Pair.mat_apply]
  simp

theorem spin_cd : ContDiff ℝ ∞ (fun p : ℝ × StateN => spin p.1 p.2) := by
  unfold spin
  cd [Pair.contDiff_rot (n := ∞)]

theorem spin_fderiv (x v : StateN) :
    fderiv ℝ (spin θ) x v = spin θ v := by unfold spin; fd

theorem spin_form (u v : StateN) : areaN (spin θ u) (spin θ v) = areaN u v := by
  simp only [spin, areaN_apply, Pair.area_map, Pair.det_rot, one_mul]

theorem spin_zero (x : State) : spin θ (x, 0) = (x, 0) := by simp [spin]

theorem spin_reflect (x : StateN) :
    spin θ (x.1, -x.2) = ((spin θ x).1, -(spin θ x).2) := by simp [spin]

theorem spin_inv (x : StateN) : spin (-θ) (spin θ x) = x := by
  simp only [spin]
  rw [← Pair.mul_apply_pair, ← Pair.rot_add, neg_add_cancel, Pair.rot_zero]
  rfl

theorem wrap_cd : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × StateN => wrap p.1.1 p.1.2 p.2) := by
  unfold wrap
  cd [clasp_cd, spin_cd]

theorem wrap_fderiv (x v : StateN) :
    fderiv ℝ (wrap θ l) x v =
    spin (θ / 8) (fderiv ℝ (clasp l) (spin (-(θ / 8)) x) (spin (-(θ / 8)) v)) := by
  have hs (a : ℝ) : Differentiable ℝ (spin a) := by cd [spin_cd]
  have hc : Differentiable ℝ (clasp l) := by cd [clasp_cd]
  unfold wrap
  rw [fderiv_comp _ (hs _ _) (hc.comp (hs _) _), fderiv_comp _ (hc _) (hs _ _)]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, spin_fderiv, spin_fderiv]

theorem wrap_diff : Differentiable ℝ (wrap θ l) := by cd [wrap_cd]

theorem wrap_preserves (x : StateN) : Preserves areaN areaN (fderiv ℝ (wrap θ l) x) := by
  intro u v
  rw [wrap_fderiv, wrap_fderiv, spin_form, clasp_preserves, spin_form]

theorem wrap_zero (x : State) : wrap θ l (x, 0) = (x, 0) := by
  simp only [wrap, Function.comp_apply, spin_zero, clasp_zero]

theorem wrap_reflect (x : StateN) :
    wrap θ l (x.1, -x.2) = ((wrap θ l x).1, -(wrap θ l x).2) := by
  unfold wrap
  simp only [Function.comp_apply]
  rw [spin_reflect, clasp_reflect, spin_reflect]

theorem wrap_inv (x : StateN) : wrap θ (-l) (wrap θ l x) = x := by
  simp only [wrap, Function.comp_apply]
  rw [spin_inv, clasp_inv]
  simpa only [neg_neg] using spin_inv (-(θ / 8)) x

theorem wrap_normal (x : State) (v : StateN) :
    (fderiv ℝ (wrap θ l) (x, 0) v).2 = shear θ (l * readX x) v.2 := by
  rw [wrap_fderiv, spin_zero, spin]
  dsimp only
  rw [clasp_normal]
  rfl

end Wrap

/-! ### Global chart -/

abbrev Controls := (ℝ × ℝ) × Pair.End

local notation "plane" => Complex.equivRealProdCLM

def k : ℝ := Real.sqrt (1 / 8)
theorem k_sq : k ^ 2 = 1 / 8 := Real.sq_sqrt (by positivity)
theorem k_ne : k ≠ 0 := by unfold k; positivity

section Chart

variable (e : PC 2 ≃ State)

def put (c : Controls) (x : PC 3) : StateN :=
  wrap c.1.1 c.1.2
    (e (pcSplit x).1, k • c.2 (plane (pcSplit x).2))

def off (c : Controls) (x : StateN) : PC 3 :=
  let y := wrap c.1.1 (-c.1.2) x
  pcSplit.symm (e.symm y.1, (plane).symm (k⁻¹ • Pair.adj c.2 y.2))

theorem put_cd (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (fun p : Controls × PC 3 => put e p.1 p.2) := by
  unfold put
  cd [wrap_cd, he]

theorem off_cd (he : ContDiff ℝ ∞ e.symm) :
    ContDiff ℝ ∞ (fun p : Controls × StateN => off e p.1 p.2) := by
  unfold off
  cd [wrap_cd, he]

variable (θ l : ℝ) (F : Pair.End)
local notation "c" => ((θ, l), F)

theorem left (hd : F.det = 1) (x : PC 3) :
    off e c (put e c x) = x := by
  simp only [off, put, wrap_inv, Equiv.symm_apply_apply]
  rw [map_smul (Pair.adj F), inv_smul_smul₀ k_ne, ← Pair.mul_apply_pair, Pair.adj_mul_cancel hd]
  simp only [one_apply_eq_self, ContinuousLinearEquiv.symm_apply_apply, Prod.mk.eta]

theorem right (hd : F.det = 1) (x : StateN) :
    put e c (off e c x) = x := by
  simp only [put, off, ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [map_smul, smul_inv_smul₀ k_ne, ← Pair.mul_apply_pair, Pair.mul_adj_cancel hd]
  simpa only [one_apply_eq_self, Prod.mk.eta, neg_neg] using wrap_inv θ (-l) x

theorem put_planar (x : PC 2) : put e c (pcUp x) = (e x, 0) := by
  simp only [put, pcSplit_up, map_zero, smul_zero, wrap_zero]

theorem put_reflect (x : PC 3) :
    put e c (pcRefl x) = ((put e c x).1, -(put e c x).2) := by
  simp only [put, pcSplit_refl, map_neg, smul_neg]
  exact wrap_reflect θ l (_, _)

theorem std_split (v w : PC 3) :
    std 3 v w = std 2 (pcSplit v).1 (pcSplit w).1 +
      Pair.area (plane (pcSplit v).2) (plane (pcSplit w).2) := by
  rw [Pair.area_apply, Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_apply]
  rw [← std_join, pcJoin_split, pcJoin_split]

theorem put_preserves (hc : IsChart (std 2) area e (1 / 8)) (hd : F.det = 1) (x : PC 3) :
    Preserves ((1 / 8 : ℝ) • std 3) areaN (fderiv ℝ (put e c) x) := by
  intro v w
  unfold put
  fd [hc.analytic, wrap_diff θ l]
  rw [wrap_preserves, areaN_apply]
  dsimp only
  rw [hc.preserves, map_smul, map_smul]
  simp only [smul_apply, smul_eq_mul]
  rw [Pair.area_map, hd, one_mul, ← mul_assoc k, ← sq, k_sq, ← mul_add, ← std_split]

/-- Change normal pair conventions. -/
def complexify : Pair.End →L[ℝ] ℂ →L[ℝ] ℂ :=
  ((plane).symm.arrowCongr (plane).symm).toContinuousLinearMap

theorem complexify_apply (A : Pair.End) (v : ℂ) :
    complexify A v = (plane).symm (A (plane v)) := rfl

/-- Normal matrix of the dressed map, computed on the plane. -/
theorem normal_formula {p : PC 2} {z : State} {f : StateN → StateN} {B : Pair.End}
    (hd : DifferentiableAt ℝ f (e p, 0)) (hz : f (e p, 0) = (z, 0))
    (hn : ∀ v, (fderiv ℝ f (e p, 0) v).2 = B v.2) :
    D.normal (off e c ∘ f ∘ put e c) p =
    complexify (Pair.adj F *
      (shear θ (-(l * readX z)) * B * shear θ (l * readX (e p))) * F) := by
  simp only [D.normal, Function.comp_apply, off, put, pcSplit_join,
    ContinuousLinearEquiv.apply_symm_apply]
  refine ContinuousLinearMap.ext fun v => ?_
  fd [wrap_diff θ l, wrap_diff θ (-l), hd]
  all_goals rw [map_zero, map_zero, smul_zero, wrap_zero]
  rw [hz, wrap_normal, hn, wrap_normal, neg_mul]
  dsimp only
  rw [map_smul (shear θ (l * _)), map_smul B, map_smul (shear θ (-_)), map_smul (Pair.adj F),
    inv_smul_smul₀ k_ne]
  simp only [complexify_apply, Pair.mul_apply_pair]

end Chart

/-! ### Phase and the lead term -/

open scoped ComplexConjugate

def cis (x : ℝ) := Complex.exp (x * Complex.I)

theorem cis_sub (x y : ℝ) : cis y * cis (x - y) = cis x := by
  rw [cis, cis, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel, cis]

theorem complexify_rot (φ : ℝ) (v : ℂ) :
    complexify (Pair.rot φ) v = cis φ * v := by
  rw [complexify_apply, Pair.rot_apply, Complex.equivRealProdCLM_apply,
      cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  change (⟨_, _⟩ : ℂ) = _
  vector

theorem complexify_dir (φ : ℝ) (v : ℂ) :
    complexify (Pair.rot φ * mirror) v = cis φ * conj v := by
  rw [← complexify_rot, complexify_apply, Pair.mul_apply_pair, complexify_apply]
  rfl

section Recipe

variable (e : PC 2 ≃ State) (c : Controls) (φ u ψ : ℝ)

def recipe : Coat where
  put := put e c
  off := off e c
  θ := φ
  ε := |u|
  a := (u / |u|) • cis (ψ - φ)

theorem lead_formula (p : PC 2) (hu : u ≠ 0) :
    (recipe e c φ u ψ).lead p =
      complexify (Pair.rot φ + (u * D.obsX p) • (Pair.rot ψ * mirror)) := by
  rw [map_add, map_smul]
  refine ContinuousLinearMap.ext fun v => ?_
  change cis φ * (v + (|u| * D.obsX p) • (((u / |u|) • cis (ψ - φ)) * conj v)) =
         complexify (Pair.rot φ) v + (u * D.obsX p) • complexify (Pair.rot ψ * mirror) v
  rw [complexify_rot, complexify_dir]
  rw [mul_add, smul_mul_assoc, ← mul_smul, mul_smul_comm, ← mul_assoc, cis_sub]
  rw [mul_right_comm |u|, mul_div_cancel₀ _ (abs_ne_zero.mpr hu)]

theorem recipe_valid {m b : ℝ} (hc : Conjugacy m b e)
    (hd : c.2.det = 1) (hu : u ≠ 0) : (recipe e c φ u ψ).Valid e := by
  constructor
  all_goals simp only [recipe]
  · cd [put_cd e (hc.chart.analytic.of_le le_top)]
  · cd [off_cd e (hc.smooth_inv.of_le le_top)]
  · exact left e c.1.1 c.1.2 c.2 hd
  · exact right e c.1.1 c.1.2 c.2 hd
  · exact put_preserves e c.1.1 c.1.2 c.2 hc.chart hd
  · exact put_planar e c.1.1 c.1.2 c.2
  · exact put_reflect e c.1.1 c.1.2 c.2
  · rw [norm_smul, cis, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_div,
      abs_abs, div_self (abs_ne_zero.mpr hu)]
  · exact abs_pos.mpr hu

end Recipe

/-! ### Final estimates -/

open Ul
open scoped Gauge

local notation "std" => Ul.std

variable [World]

theorem family {P E F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → E → F) (hf : ContDiff ℝ ∞ (fun q : P × E => f q.1 q.2))
    {p : Ul P} (hp : un p ≼⟦⊥⟧ 1) {x : Ul E} (hx : un x ≼⟦⊥⟧ 1) :
    Good ⊥ ⊤ (std f p) x 1 := by
  have e : (std f p : Ul E → Ul F) =
      fun y => std (fun q : P × E => f q.1 q.2) (pair p y) := by
    funext y
    transfer
    rfl
  rw [e]
  have hw : Good ⊥ ⊤ (fun y => pair p y) x 1 :=
    ((Good.const p).mono hp).pair (Good.id hx)
  let : ProperSpace (P × E) := FiniteDimensional.proper_real _
  exact hw.post (Good.finite hf hw.val) le_top

variable {S : Scene} (h : S.Valid)

@[ultra] def controls (S : Scene) (F : Mat) : Ul Controls :=
  pair (pair S.θ (L S)) F

@[ultra] def sewn (S : Scene) (φ : Ul ℝ) (F : Mat) : Ul Coat :=
  std (recipe S.e) (controls S F) φ (strength S) (phase S)

variable {φ : Ul ℝ} {F : Mat}

theorem sewn_ε : std Coat.ε (sewn S φ F) = |strength S| := by transfer; rfl

theorem sewn_normal {p : Ul (PC 2)} {z : Ul State} {f : Ul (StateN → StateN)} {B : Mat}
    (hd : std (DifferentiableAt ℝ (E := StateN) (F := StateN)) f (pair (std (⇑S.e) p) 0))
    (hz : f (pair (std (⇑S.e) p) 0) = pair z 0)
    (hn : ∀ v, (ud f (pair (std (⇑S.e) p) 0) v).snd = uclm B v.snd) :
    std D.normal (std Coat.conj (sewn S φ F) f) p =
      uclm (std complexify)
        (dressed S.θ (L S) F (obs (std (⇑S.e) p)) (obs z) B) := by
  transfer [hd, hz, hn]
  intro hd' hz' hn'
  simp only [Coat.conj, recipe]
  exact normal_formula _ _ _ _ hd' hz' hn'

include h

theorem strength_ne : strength S ≠ 0 := by grade h.focus.small [strength_rate h]

theorem sewn_lead (p : Ul (PC 2)) :
    std Coat.lead (sewn S φ F) p =
      uclm (std complexify)
        (rot φ + (strength S * obs (std (⇑S.e) p)) • dir (phase S)) := by
  have e : obs (std (⇑S.e) p) = std D.obsX p := by transfer; exact h.conj.scalar _
  rw [e]
  transfer [strength_ne h]
  exact lead_formula _ _ _ _ _ _

theorem sewn_error (hc : Centered S φ F) {p : Ul (PC 2)} (hp : un p ≼⟦⊥⟧ 1)
    {f : Ul (StateN → StateN)} (hm : S.HasMatrix f (std (⇑S.e) p)) :
    un (std D.normal (std Coat.conj (sewn S φ F) f) p - std Coat.lead (sewn S φ F) p)
      ≼⟦S.g⟧ std Coat.ε (sewn S φ F) * S.s (2 * hRate) := by
  obtain ⟨hd, y, z, hy, hz, he, hf, hn⟩ := hm
  let : ProperSpace (PC 2) := FiniteDimensional.proper_real _
  have hx := (Good.finite (k := ⊤) (h.conj.chart.analytic.of_le le_top) hp).val
  have tx := Track.self h (hx.mono bot_le)
  have ty := tx.across h (hy.mono bot_le) he
  have tz := Track.self h (hz.mono bot_le)
  rw [sewn_normal hd hf hn, sewn_lead h, sewn_ε, ← uclm_sub_input]
  refine vlinear _ ((dressed_error h hc tx ty tz).trans ?_)
  grade h.focus.small [strength_rate h]

theorem controls_finite (hc : Centered S φ F) : un (controls S F) ≼⟦⊥⟧ 1 := by
  pgrade [finiteAngle h, scale_finite h, frame_finite h hc] unfolding [controls]

theorem sewn_coated (hc : Centered S φ F) : S.Coated (sewn S φ F) where
  valid := by
    transfer [hc.unit, strength_ne h]
    intro hf hu
    apply recipe_valid _ _ _ _ _ h.conj
    · exact hf
    · exact hu
  put := by
    intro x hx
    rw [show std Coat.put (sewn S φ F) = std (put S.e) (controls S F) by transfer; rfl]
    exact family _ (put_cd _ (h.conj.chart.analytic.of_le le_top)) (controls_finite h hc) hx
  off := by
    intro x hx
    rw [show std Coat.off (sewn S φ F) = std (off S.e) (controls S F) by transfer; rfl]
    exact family _ (off_cd _ (h.conj.smooth_inv.of_le le_top)) (controls_finite h hc) hx
  angle := by
    rw [show std Coat.θ (sewn S φ F) = φ by transfer; rfl]
    exact hc.close
  size := by rw [sewn_ε]; grade h.focus.small [strength_rate h]
  error _ _ hp hm := sewn_error h hc hp hm

end Scene.Modulation

open Scene.Modulation in
public theorem coatSpec : CoatSpec := by
  intro _ S h
  obtain ⟨φ, F, hc⟩ := normalize h
  exact ⟨_, sewn_coated h hc⟩

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
