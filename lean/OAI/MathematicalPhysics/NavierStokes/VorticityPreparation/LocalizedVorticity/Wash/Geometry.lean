module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Register
public import OAI.Analysis.VectorCalculus.Basic
public import OAI.Analysis.Calculus.JetBounds.Interpolation
public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.Analysis.VectorCalculus.Volume
public import OAI.Tactic.TinyLinarith.SmallLinearGoals
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Wash scales, lattice geometry, and dock alignment

We use `tiny_linarith` for affine geometry and `pay` for estimates
with power slack.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Filter _root_.MeasureTheory Metric
open scoped Analysis.NormEstimates.FastNormed FastVector

namespace VorticityPreparation.LocalizedVorticity.Wash

/-- Number of cycles. -/
def steps (N : ℝ) : ℕ := ⌈N ^ (0.01 : ℝ)⌉₊

/-- Unit for exponential leakage estimates. -/
def dust (N : ℝ) : ℝ := Real.exp (-(N ^ (0.0098 : ℝ)))

/-- Preimage error radius (larger than kernel radius). -/
abbrev D (N : ℝ) : ℝ := N ^ (0.05 : ℝ)

/-- Basin contraction factor. -/
abbrev q (N : ℝ) : ℝ := N ^ (-1000 : ℝ)

class Big (N : ℝ) : Prop where
  huge : 0 < N ∧ 2 ≤ N ^ (0.000001 : ℝ)
  read : readCost ≤ N
  chi : |chiNorm⁻¹| ≤ N
  trim_le : Bog.totalCost ≤ N ^ (0.01 : ℝ)
  interp : ∃ n : ℕ, (6 : ℝ) ≤ 1e-120 * n ∧ interpCost 2 ^ n ≤ N

theorem big_eventually : ∀ᶠ N in atTop, Big N := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((6 : ℝ) / 1e-120)
  have hn' := (div_lt_iff₀' (by pay)).mp hn
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by pay : (0 : ℝ) < 0.000001)).eventually_ge_atTop 2,
    eventually_ge_atTop readCost,
    eventually_ge_atTop |chiNorm⁻¹|,
    (tendsto_rpow_atTop (by pay : (0 : ℝ) < 0.01)).eventually_ge_atTop Bog.totalCost,
    eventually_ge_atTop (interpCost 2 ^ n)] with N h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1, h2⟩, h3, h4, h5, n, hn'.le, h6⟩

section
variable (N : ℝ) [Big N]

theorem big : 0 < N ∧ 2 ≤ N ^ (0.000001 : ℝ) := Big.huge

theorem large : 1024 ≤ N := by pay [big N]

theorem pos : 0 < N := (big N).1

theorem Dsmall : D N ≤ N / 1024 := by pay [big N]

theorem dust_small : dust N ≤ N ^ (-1000000 : ℝ) := by
  rw [dust, Real.rpow_def_of_pos (pos N) (-1000000), Real.exp_le_exp, mul_neg, neg_le_neg_iff]
  have h := Real.log_le_rpow_div (pos N).le (show (0 : ℝ) < 0.001 by pay)
  pay [big N, h]

theorem leak_small :
    Real.exp (-(N ^ (0.03 : ℝ))) ≤ dust N ^ 100 := by
  rw [dust, ← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
  pay [big N]

theorem half_small : (1 / 2 : ℝ) ^ steps N ≤ dust N ^ 100 := by
  rw [dust, ← Real.exp_nat_mul, one_div, ← Real.exp_log (by pay : (0 : ℝ) < 2),
    ← Real.exp_neg, ← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, mul_neg, neg_le_neg_iff]
  have h : (1 : ℝ) / 2 ≤ Real.log 2 := by
    tiny_linarith only [Real.one_sub_inv_le_log_of_pos (by pay : (0 : ℝ) < 2)]
  have k : N ^ (0.01 : ℝ) ≤ steps N := Nat.le_ceil _
  pay [big N, h, k]

theorem steps_pos : 0 < steps N :=
  (Nat.ceil_pos).mpr (by pay [big N])

@[scoped trop_rule pay] theorem steps_le : (steps N : ℝ) ≤ N :=
  (Nat.ceil_lt_add_one (by pay [big N])).le.trans (by pay [big N])

@[scoped trop_rule pay] theorem dust_bound :
    Tropical.Trop.Trigger (dust N) (0 < dust N ∧ dust N ≤ N ^ (-1000000 : ℝ)) :=
  ⟨Real.exp_pos _, dust_small N⟩

omit [Big N] in
theorem integral_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : R3) {r : ℝ} (hr : 0 ≤ r) (B : ℝ) (hB : 0 ≤ B) {f : R3 → E}
    (h : ∀ x, f x ≠ 0 → ‖x - v‖ ≤ r ∧ ‖f x‖ ≤ B) :
    ‖∫ x, f x‖ ≤ B * (r ^ 3 * 6) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall v r)]
  · refine norm_integral_closedBall_le hr (fun x _ => ?_)
    by_cases hx : f x = 0
    · simpa only [hx, norm_zero]
    · exact (h x hx).2
  · exact fun x hx => not_not.mp fun hn => hx <|
      mem_closedBall.mpr ((dist_eq_norm_sub ..).trans_le (h x hn).1)

/-- Coarse integral on a patch. -/
theorem integral_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : R3) (B : ℝ) (hB : 0 ≤ B) {f : R3 → E}
    (h : ∀ x, f x ≠ 0 → ‖x - v‖ ≤ N ^ 3 ∧ ‖f x‖ ≤ B) :
    ‖∫ x, f x‖ ≤ N ^ 10 * B :=
  (integral_bound v (by pay [big N]) B hB h).trans (by pay [big N, hB])

end

/-! ## Geometry -/

theorem coord (x y : R3) (i : Fin 3) :
    |x i - y i| ≤ ‖x - y‖ :=
  PiLp.norm_apply_le (x - y) i

namespace Grid
variable {P a b : ℝ}

theorem zero (P : ℝ) : Grid P 0 := ⟨0, by simp⟩

theorem one (P : ℝ) : Grid P P := ⟨1, by simp⟩

theorem add (ha : Grid P a) (hb : Grid P b) : Grid P (a + b) := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  exact ⟨k + l, by rw [Int.cast_add, mul_add]⟩

theorem sub (ha : Grid P a) (hb : Grid P b) : Grid P (a - b) := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  exact ⟨k - l, by rw [Int.cast_sub, mul_sub]⟩

theorem of_double (h : Grid (2 * P) a) : Grid P a := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨2 * k, ?_⟩
  rw [mul_comm 2 P, mul_assoc, Int.cast_mul, Int.cast_ofNat]

theorem half (h : Grid (4 * P) a) : Grid (2 * P) a :=
  Grid.of_double (by rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num])

theorem gap_zero (ha : Grid P a) (h : a ≠ 0) : P ≤ |a| := by
  obtain ⟨k, rfl⟩ := ha
  have hk : k ≠ 0 := by rintro rfl; simp at h
  have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  pay [hk']

theorem gap (ha : Grid P a) (hb : Grid P b) (h : a ≠ b) : P ≤ |a - b| :=
  (ha.sub hb).gap_zero (sub_ne_zero.mpr h)

theorem eq (ha : Grid P a) (hb : Grid P b) (h : |a - b| < P) : a = b :=
  not_not.mp fun hn => (ha.gap hb hn).not_gt h

noncomputable def nearest (P x : ℝ) := P * round (x / P)

theorem near_grid (P x : ℝ) : Grid P (nearest P x) := ⟨_, rfl⟩

theorem near (h : 0 < P) (x : ℝ) : |x - nearest P x| ≤ P / 2 := by
  unfold nearest
  have k : |(x - P * round (x / P)) / P| ≤ 1 / 2 := by
    rw [sub_div, mul_div_cancel_left₀ _ h.ne']
    exact abs_sub_round _
  pay [k, h]

end Grid

def Cube (N : ℝ) (v : R3) : Set R3 := {x | ∀ i, |x i - v i| ≤ 3 * N / 4}

variable {N : ℝ} {v w x : R3}

theorem sink_zero (N : ℝ) : WashSink N 0 :=
  ⟨⟨fun _ => Grid.zero N⟩, fun _ _ => Grid.zero _⟩

theorem cube_of_norm (hx : ‖x - v‖ ≤ 3 * N / 4) : x ∈ Cube N v :=
  fun i => (coord _ _ i).trans hx

theorem cube_norm (hx : x ∈ Cube N v) : ‖x - v‖ ≤ 3 * N := by
  refine (norm_le_three_mul _ (show ∀ i, ‖(x - v) i‖ ≤ 3 * N / 4 from hx)).trans ?_
  tiny_linarith only [hx 0, abs_nonneg (x 0 - v 0)]

section
variable [Big N]

theorem cube_cover (N : ℝ) [Big N] (x : R3) :
    ∃ v, LatticePoint N v ∧ x ∈ Cube N v :=
  ⟨WithLp.toLp 2 (fun i => Grid.nearest N (x i)),
    ⟨fun i => Grid.near_grid ..⟩,
    fun i => (Grid.near (pos N) _).trans (by tiny_linarith only [pos N])⟩

/-- A point separated from a given grid coordinate lies in a cube
associated with *another* grid coordinate (even in the overlap). -/
theorem cube_other (i : Fin 3) (h : N / 3 ≤ |x i - v i|) :
    ∃ w, LatticePoint N w ∧ x ∈ Cube N w ∧ w i ≠ v i := by
  have : ∃ y, |x i - y| ≤ N / 4 ∧ N / 2 < |y - v i| := by
    rcases le_abs.mp h with h | h
    · refine ⟨x i + N / 4, abs_le.mpr ⟨?_, ?_⟩, lt_abs.mpr (.inl ?_)⟩
        <;> tiny_linarith only [h, pos N]
    · refine ⟨x i - N / 4, abs_le.mpr ⟨?_, ?_⟩, lt_abs.mpr (.inr ?_)⟩
        <;> tiny_linarith only [h, pos N]
  obtain ⟨y, hy, hy'⟩ := this
  let z j := if j = i then y else x j
  let w := WithLp.toLp 2 (fun j => Grid.nearest N (z j))
  have hz (j) : |x j - z j| ≤ N / 4 := by
    unfold z
    split
    · next e => exact e ▸ hy
    · rw [sub_self, abs_zero]
      pay [pos N]
  have hw (j) : |z j - w j| ≤ N / 2 := Grid.near (pos N) _
  refine ⟨w, ⟨fun _ => Grid.near_grid ..⟩, fun j =>
    (abs_sub_le _ (z j) _).trans (by tiny_linarith only [hz j, hw j]), fun he => ?_⟩
  apply hy'.not_ge
  simpa only [z, ite_true, he] using hw i

theorem cube_eq (hv : LatticePoint N v) (hw : LatticePoint N w) (hx : x ∈ Cube N v)
    (hx' : ‖x - w‖ ≤ N / 8) : w = v := by
  ext i
  refine (hw.grid i).eq (hv.grid i) ((abs_sub_le _ (x i) _).trans_lt ?_)
  rw [abs_sub_comm (w i)]
  tiny_linarith only [hx i, coord x w i, hx', pos N]

end

/-! ## Docks -/

def offsetX (N : ℝ) : Dock → ℝ
  | .center | .erase => 0
  | .left => -N / 5
  | .right => N / 5
  | .leftFace => -N / 2
  | .rightFace => N / 2

variable {b d : Dock}

theorem offset_vec (N : ℝ) (hd : d ≠ .erase) :
    d.offset N = offsetX N d • unitVec 0 := by
  cases d
  · exact (zero_smul ℝ _).symm
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (hd rfl).elim

theorem offset_ax (N : ℝ) (hd : d ≠ .erase) :
    d.offset N 0 = offsetX N d := by
  simp [offset_vec N hd]

theorem offset_tr (N : ℝ) (hd : d ≠ .erase) {i : Fin 3} (hi : i ≠ 0) :
    d.offset N i = 0 := by
  simp [offset_vec N hd, hi]

private def code : Dock → ℤ
  | .center => 0
  | .left => -2
  | .right => 2
  | .leftFace => -5
  | .rightFace => 5
  | .erase => 6

private theorem code_inj : Function.Injective code := by
  intro d b
  cases d <;> cases b <;> decide

private theorem code_eq (N : ℝ) (hd : d ≠ .erase) :
    offsetX N d = N / 10 * code d := by
  cases d
  case erase => exact (hd rfl).elim
  all_goals
    simp only [code, offsetX, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]
    tiny_linarith only

theorem keeps_ne (h : b ∈ d.keeps) : b ≠ .erase := by
  rintro rfl
  cases d <;> exact (by decide : ¬ _) h

theorem own (hd : d ≠ .erase) : d ∈ d.keeps := by
  cases d
  case erase => exact (hd rfl).elim
  all_goals decide

theorem keeps_other (h : b ∈ d.keeps) (hne : b ≠ d) :
    d = .leftFace ∧ b = .rightFace ∨ d = .rightFace ∧ b = .leftFace := by
  revert h hne
  cases d <;> cases b <;> decide

private theorem offsetX_gap (N : ℝ) (h : b ∈ d.keeps) :
    Grid N (offsetX N d - offsetX N b) := by
  by_cases hne : b = d
  · rw [hne, sub_self]; exact Grid.zero N
  rcases keeps_other h hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨-1, by rw [offsetX, offsetX, Int.cast_neg, Int.cast_one]; tiny_linarith only⟩
  · exact ⟨1, by rw [offsetX, offsetX, Int.cast_one]; tiny_linarith only⟩

variable {a : R3}

theorem keeps_sink (h : b ∈ d.keeps) (ha : WashSink N (a - d.offset N)) :
    WashSink N (a - b.offset N) := by
  have hb := keeps_ne h
  have hd : d ≠ .erase := by
    rintro rfl
    exact Finset.notMem_empty _ h
  have tr {i : Fin 3} (hi : i ≠ 0) :
      (a - b.offset N) i = (a - d.offset N) i := by
    rw [PiLp.sub_apply, PiLp.sub_apply, offset_tr N hb hi, offset_tr N hd hi]
  refine ⟨⟨fun i => ?_⟩, ?_⟩
  · by_cases hi : i = 0
    · subst i
      rw [show (a - b.offset N) 0 = (a - d.offset N) 0 + (offsetX N d - offsetX N b) by
        rw [PiLp.sub_apply, PiLp.sub_apply, offset_ax N hd, offset_ax N hb]
        tiny_linarith only]
      exact (ha.grid _).add (offsetX_gap _ h)
    · rw [tr hi]
      exact ha.grid _
  · intro i hi
    rw [tr hi]
    exact ha.transverse i hi

variable [Big N]

theorem offset_gap (hb : b ≠ .erase) (hd : d ≠ .erase) (hne : b ≠ d) :
    N / 10 ≤ ‖b.offset N - d.offset N‖ := by
  refine le_trans ?_ (coord _ _ 0)
  rw [offset_ax N hb, offset_ax N hd, code_eq N hb, code_eq N hd]
  refine Grid.gap ⟨_, rfl⟩ ⟨_, rfl⟩ (fun h => hne (code_inj (Int.cast_injective (α := ℝ) ?_)))
  exact mul_left_cancel₀ (by pay [pos N]) h

theorem offsetX_lower (N : ℝ) [Big N] (d : Dock) : -N / 2 ≤ offsetX N d := by
  cases d <;> rw [offsetX] <;> tiny_linarith only [pos N]

theorem offsetX_upper (N : ℝ) [Big N] (hd : d ≠ .rightFace) : offsetX N d ≤ N / 5 := by
  cases d
  case rightFace => exact (hd rfl).elim
  all_goals rw [offsetX] <;> tiny_linarith only [pos N]

theorem offset_le (N : ℝ) [Big N] (hd : d ≠ .erase) : ‖d.offset N‖ ≤ N / 2 := by
  rw [offset_vec N hd, norm_smul, norm_unitVec, mul_one]
  refine abs_le.mpr ⟨by tiny_linarith only [offsetX_lower N d], ?_⟩
  by_cases h : d = .rightFace
  · subst d; exact le_rfl
  · tiny_linarith only [offsetX_upper N h, pos N]

private theorem pick (hd : d ≠ .erase) {t : ℝ} (ht : |t| ≤ 49 * N / 64) :
    ∃ b ∈ d.keeps, |t - offsetX N b| < N := by
  by_cases h : d = .leftFace ∨ d = .rightFace
  · rcases le_total t 0 with ht' | ht'
    · refine ⟨.leftFace, by rcases h with rfl | rfl <;> decide, ?_⟩
      rw [offsetX]
      exact abs_lt.mpr (by constructor <;> tiny_linarith only [pos N, ht', abs_le.mp ht])
    · refine ⟨.rightFace, by rcases h with rfl | rfl <;> decide, ?_⟩
      rw [offsetX]
      exact abs_lt.mpr (by constructor <;> tiny_linarith only [pos N, ht', abs_le.mp ht])
  · refine ⟨d, own hd, ?_⟩
    have lo : -N / 5 ≤ offsetX N d := by
      cases d
      case leftFace => exact (h (.inl rfl)).elim
      all_goals rw [offsetX] <;> tiny_linarith only [pos N]
    have hi := offsetX_upper N (d := d) (fun he => h (.inr he))
    exact abs_lt.mpr (by constructor <;> tiny_linarith only [pos N, lo, hi, abs_le.mp ht])

private theorem erase (ha : WashSink N (a - Dock.erase.offset N)) :
    LatticePoint N a ∧ ¬ WashSink N a := by
  have hx (i : Fin 3) :
      a i = (a - Dock.erase.offset N) i + (if i = 1 then N else 0) := by
    simp only [PiLp.sub_apply, Dock.offset, PiLp.smul_apply, unitVec_apply, smul_eq_mul]
    split
    · rw [mul_one, sub_add_cancel]
    · rw [mul_zero, sub_add_cancel]
  refine ⟨⟨fun i => ?_⟩, fun hs => ?_⟩
  · rw [hx i]
    refine (ha.grid _).add ?_
    split
    · exact Grid.one N
    · exact Grid.zero N
  · have e : a 1 - (a - Dock.erase.offset N) 1 = N := by
      have := hx 1
      rw [ite_eq_left rfl] at this
      tiny_linarith only [this]
    have hg := (hs.transverse 1 (by decide)).sub (ha.transverse 1 (by decide))
    rw [e] at hg
    have := hg.gap_zero (pos N).ne'
    pay [this, pos N]

/-- If the input can touch this cube then either it's for erasure at
this point (inactive), or it aligns with a kept output at this point. -/
theorem align (ha : WashSink N (a - d.offset N)) (hv : LatticePoint N v)
    (hx : x ∈ Cube N v) (hx' : ‖x - a‖ ≤ N / 64) :
    (a = v ∧ ¬ WashSink N v) ∨ ∃ b ∈ d.keeps, v = a - b.offset N := by
  by_cases hd : d = .erase
  · subst d
    obtain ⟨ha', hn⟩ := erase ha
    have e := cube_eq hv ha' hx (by pay [hx', pos N])
    exact .inl ⟨e, e ▸ hn⟩
  have sep (i : Fin 3) : |a i - v i| ≤ 49 * N / 64 := by
    refine (abs_sub_le _ (x i) _).trans ?_
    rw [abs_sub_comm (a i)]
    tiny_linarith only [hx i, coord x a i, hx']
  obtain ⟨b, hb, h⟩ := pick hd (sep 0)
  refine .inr ⟨b, hb, ?_⟩
  symm
  ext i
  refine ((keeps_sink hb ha).grid i).eq (hv.grid i) ?_
  rw [PiLp.sub_apply]
  by_cases hi : i = 0
  · subst i
    rw [offset_ax N (keeps_ne hb), sub_right_comm]
    exact h
  · rw [offset_tr N (keeps_ne hb) hi, sub_zero]
    tiny_linarith only [sep i, pos N]

end VorticityPreparation.LocalizedVorticity.Wash

end

end OAI.MathematicalPhysics.NavierStokes
