module
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU.MatrixBit

/-!
# A three-shear chart near 1
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open Filter Topology MatU
open scoped _root_.Matrix

abbrev Bit := Fin 2
abbrev BitGate := MatU Bit

namespace Chart

/-- Rational orthogonal reflection with nonzero entries. -/
def mirror : BitGate :=
  MatU.ofIso !![3/5,4/5;4/5,-3/5] (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,map_ofNat])

theorem mirror_unit : mirror.Unitary := .ofIso _ _

private theorem mirror_inv : mirror⁻¹ = mirror := by
  apply Eq.symm
  apply eq_inv_of_mul_eq_one_left
  exact MatU.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mat_mul,mirror,mat_one])

def slash (z) := mirror * high z * mirror⁻¹

private theorem slash_mat (z) :
    (slash z).mat = !![1+12/25*z,-(9/25*z);16/25*z,1-12/25*z] := by
  simp only [slash,mirror_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat_mul,mirror] <;> ring

def tint (u : BitGate) := Complex.log u.det / 2

def white (u : BitGate) : BitGate := scalar _ (expU (-tint u)) * u

def mid (u : BitGate) := (25/12)*(1 - (white u).mat 1 1)

def start (u : BitGate) :=
  ((white u).mat 0 1 + 9/25 * mid u) / (white u).mat 1 1

def last (u : BitGate) :=
  ((white u).mat 1 0 - 16/25 * mid u) / (white u).mat 1 1

def Good (u : BitGate) := u.det ∈ Complex.slitPlane ∧ (white u).mat 1 1 ≠ 0

@[simp] theorem tint_one : tint 1 = 0 := by simp [tint]
@[simp] theorem white_one : white 1 = 1 := by simp [white]
@[simp] theorem mid_one : mid 1 = 0 := by simp [mid,mat_one]
@[simp] theorem start_one : start 1 = 0 := by simp [start,mat_one]
@[simp] theorem last_one : last 1 = 0 := by simp [last,mat_one]

private theorem det_white (u : BitGate) : (white u).det = 1 := by
  simp only [white, tint,det_mul,det_scalar,val_expU]
  rw [show Nat.card Bit = 2 by simp [Bit],Complex.exp_neg,inv_pow,sq,
    ← Complex.exp_add,add_halves,Complex.exp_log u.det_ne,
    inv_mul_cancel₀ u.det_ne]

private theorem uniq {u v : BitGate} (hu : u.mat 1 1 ≠ 0) (e : u.det = v.det)
    (b : u.mat 0 1 = v.mat 0 1) (c : u.mat 1 0 = v.mat 1 0)
    (d : u.mat 1 1 = v.mat 1 1) : u = v := by
  rw [det_eq,det_eq,Matrix.det_fin_two,Matrix.det_fin_two,b,c,← d] at e
  have := mul_right_cancel₀ hu (sub_left_inj.mp e)
  apply MatU.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem factor {u} (hu : Good u) :
    u = scalar _ (expU (tint u)) *
      (high (start u) * slash (mid u) * low (last u)) := by
  have nz := hu.2
  have k : 1 - 12/25*mid u = (white u).mat 1 1 := by unfold mid; ring
  have e : white u = high (start u) * slash (mid u) * low (last u) := by
    apply uniq nz (by simp only [det_white,det_mul,det_high,det_low]; simp [slash])
    all_goals simp [mat_mul,slash_mat,k]
    · unfold start
      field_simp
      ring
    · unfold last
      field_simp
      ring
  rw [← e, white,← mul_assoc, ← scalar_mul,← expU_add]
  simp

structure Tiny (a : ℝ) (u : BitGate) : Prop where
  good : Good u
  tint_le : ‖tint u‖ ≤ a
  start_le : ‖start u‖ ≤ a
  mid_le : ‖mid u‖ ≤ a
  last_le : ‖last u‖ ≤ a

theorem tiny {a : ℝ} (ha : 0 < a) : ∃ δ : ℝ, 0 < δ ∧
    ∀ u : BitGate, dist u 1 ≤ δ → Tiny a u := by
  suffices h : ∀ᶠ u : BitGate in 𝓝 1, Tiny a u from
    (Metric.nhds_basis_closedBall.mem_iff.mp h).imp (fun _ e =>
      ⟨e.1,fun _ hu => e.2 hu⟩)
  have s : (1 : BitGate).det ∈ Complex.slitPlane := by simp
  have nz : (white 1).mat 1 1 ≠ 0 := by simp [mat_one]
  have t : ContinuousAt tint 1 :=
    (continuous_det.continuousAt.clog s).div_const _
  have w : ContinuousAt white 1 := by unfold white; fun_prop
  have g (i j) : ContinuousAt (fun u => (white u).mat i j) 1 := by fun_prop
  have m : ContinuousAt mid 1 := by unfold mid; fun_prop
  have l : ContinuousAt start 1 := ((g ..).add (continuousAt_const.mul m)).div (g ..) nz
  have r : ContinuousAt last 1 := ((g ..).sub (continuousAt_const.mul m)).div (g ..) nz
  have k {f : BitGate → ℂ} (hf : ContinuousAt f 1) (e : f 1 = 0) :
      ∀ᶠ u in 𝓝 1, ‖f u‖ ≤ a :=
    hf.norm.eventually (ge_mem_nhds (by simpa [e]))
  filter_upwards [continuous_det.continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds s),
    (g 1 1).eventually_ne nz,
    k t tint_one,k m mid_one,k l start_one,k r last_one] with u s' nz' tt mm ll rr
  exact ⟨⟨s',nz'⟩,tt,ll,mm,rr⟩

theorem hol {v : ℂ → BitGate} {z}
    (h : ∀ i j, DifferentiableAt ℂ (fun w => (v w).mat i j) z)
    (g : Good (v z)) :
    DifferentiableAt ℂ (fun w => tint (v w)) z ∧
    DifferentiableAt ℂ (fun w => start (v w)) z ∧
    DifferentiableAt ℂ (fun w => mid (v w)) z ∧
    DifferentiableAt ℂ (fun w => last (v w)) z := by
  have d : DifferentiableAt ℂ (fun w => (v w).det) z := by
    simp only [det_eq,Matrix.det_fin_two]
    fun_prop
  have t : DifferentiableAt ℂ (fun w => tint (v w)) z :=
    (d.clog g.1).div_const _
  have a (i j) : DifferentiableAt ℂ (fun w => (white (v w)).mat i j) z := by
    simp [white]
    fun_prop
  have m : DifferentiableAt ℂ (fun w => mid (v w)) z := by unfold mid; fun_prop
  have nz := g.2
  refine ⟨t,?_,m,?_⟩
  · unfold start; fun_prop
  · unfold last; fun_prop

open Metric

structure Strip (R M : ℝ) (f : ℂ → ℂ) : Prop where
  diff : ∀ z, ‖z‖ < R → DifferentiableAt ℂ f z
  norm : ∀ z, ‖z‖ < R → ‖f z‖ ≤ M

variable {R M : ℝ} {f : ℂ → ℂ}

namespace Strip

private theorem onBall (h : Strip R M f) : DifferentiableOn ℂ f (ball 0 R) :=
  fun z hz => (h.diff z (mem_ball_zero_iff.mp hz)).differentiableWithinAt

private theorem maps (h : Strip R M f) : Set.MapsTo f (ball 0 R) (closedBall (f 0) (2*M)) :=
  fun z hz => by
    have l := mem_ball_zero_iff.mp hz
    have p : 0 < R := (norm_nonneg _).trans_lt l
    rw [mem_closedBall,_root_.dist_eq_norm,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (h.norm z l) (h.norm 0 (by simpa)))

theorem dist_le (h : Strip R M f) (z) (hz : ‖z‖ < R) :
    dist (f z) (f 0) ≤ (2*M/R)*‖z‖ := by
  simpa using Complex.dist_le_div_mul_dist_of_mapsTo_ball h.onBall h.maps
    (mem_ball_zero_iff.mpr hz)

/-- First Taylor coefficient plus remainder: same bounds after
one uniform scaling on the argument-factor. -/
theorem step (h : Strip R M f) (p : 0 < R) :
    ∃ g, Strip R M g ∧ ∀ z : ℂ,
      f z = f 0 + (↑(2/R : ℝ)*z)*g z := by
  have d := (Complex.differentiableOn_dslope (ball_mem_nhds (0:ℂ) p)).mpr h.onBall
  refine ⟨fun z => dslope f 0 z / (↑(2/R : ℝ)), ⟨fun z hz => ?_,fun z hz => ?_⟩,
    fun z => ?_⟩
  · exact (d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))).div_const _
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      div_le_iff₀ (by positivity)]
    exact (Complex.norm_dslope_le_div_of_mapsTo_ball h.onBall h.maps
      (mem_ball_zero_iff.mpr hz)).trans_eq (by ring)
  · have e := sub_smul_dslope f 0 z
    rw [sub_zero,smul_eq_mul] at e
    have : (↑(2/R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 2/R ≠ 0 by positivity)
    field_simp
    linear_combination -e

end Strip

structure Rooted (R : ℝ) (f : ℂ → ℂ) : Prop extends Strip R 1 f where
  zero : f 0 = 0

structure Scent (R : ℝ) (v : ℂ → BitGate) : Prop where
  good : ∀ z, ‖z‖ < R → Good (v z)
  tint_strip : Rooted R (tint ∘ v)
  start_strip : Rooted R (start ∘ v)
  mid_strip : Rooted R (mid ∘ v)
  last_strip : Rooted R (last ∘ v)

theorem scent {C : ℝ} (p : 0 < C) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : ℂ → BitGate, v 0 = 1 →
      (∀ i j, Strip C⁻¹ C (fun z => (v z).mat i j)) → Scent R v := by
  obtain ⟨δ,hδ,k⟩ := tiny zero_lt_one
  let R := min C⁻¹ (δ/(2*C/C⁻¹))
  refine ⟨R, by unfold R; positivity,fun v e t => ?_⟩
  have l (z) (hz : ‖z‖ < R) : Tiny 1 (v z) := by
    apply k
    rw [← e,MatU.dist_le_iff _ _ hδ.le]
    intro i j
    obtain ⟨h,h'⟩ := lt_min_iff.mp hz
    rw [← _root_.dist_eq_norm]
    exact ((t i j).dist_le z h).trans ((lt_div_iff₀' (by positivity)).mp h').le
  have d (z) (hz : ‖z‖ < R) := hol
    (fun i j => (t i j).diff z (hz.trans_le (min_le_left ..))) (l z hz).good
  exact ⟨fun z h => (l z h).good,
    ⟨⟨fun z h => (d z h).1,fun z h => (l z h).tint_le⟩,by simp [e]⟩,
    ⟨⟨fun z h => (d z h).2.1,fun z h => (l z h).start_le⟩,by simp [e]⟩,
    ⟨⟨fun z h => (d z h).2.2.1,fun z h => (l z h).mid_le⟩,by simp [e]⟩,
    ⟨⟨fun z h => (d z h).2.2.2,fun z h => (l z h).last_le⟩,by simp [e]⟩⟩

end Chart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
