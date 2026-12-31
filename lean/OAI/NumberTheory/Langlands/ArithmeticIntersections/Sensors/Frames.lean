module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Query
public import OAI.NumberTheory.Langlands.Fr.TwinBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.FoldAPI
import OAI.NumberTheory.Langlands.Fr.Bridge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# One-column folded frames for a band
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real
open LatticeModifications Period Fr ArithmeticShtukas.Pulse Matrix _root_.Filter

abbrev chart (p : ℕ) [Fact p.Prime] := GL Unit ℚ_[p]

variable (p : ℕ) [Fact p.Prime]

abbrev precision (b : ℕ) : chart p := uniform p Unit ^ b

abbrev Dig (b : ℕ) : ALab finiteKit := .ofFinite (Rel 1 (precision p b))

abbrev Band.single (I : Band) := Sheet.single () I.lo I.hi

namespace Fold

abbrev frame (I : Band) := I.single.path p 1 1 1

abbrev Ready (I : Band) (t : ℝ) (b : ℕ) :=
  Bounds 1 (precision p b) (frame p I) t

variable [FoldAPI p] {I J : Band}

lemma inside (I : Band) : Inside 1 (frame p I) :=
  ⟨(trivialLaws ..).step _, (trivialLaws ..).upper _⟩

lemma eventually (I : Band) (t : ℝ) : ∀ᶠ b in atTop, Ready p I t b := by
  simpa only [mul_one] using (inside p I).eventually t

lemma rate (h : 0 ≤ I.len) : Fr.rate 1 (frame p I) = I.len :=
  ((trivialLaws ..).rate _).trans ((Sheet.total_single ..).trans (max_eq_left h))

lemma sub (h : J ≤ I) (t) : SubTo t (frame p I) (frame p J) :=
  (trivialLaws ..).ordered (Sheet.count_single_mono h.1 h.2) _

lemma short {b : ℕ} (h : I.len ≤ b * log p) :
    Ready p I (log p * exp I.lo) b := by
  have := (trivialLaws p Unit).short () h
  rw [mul_one] at this
  exact this

variable [Fr.API p] [Digit.ShellAPI]

lemma splice {K : Band} (hi : 0 ≤ I.len) (hj : 0 ≤ J.len)
    (hm : I.hi = J.lo) (hl : K.lo = I.lo) (hr : K.hi = J.hi) :
    Splice 1 (frame p I) (frame p J) (frame p K) := by
  have add : K.len = I.len + J.len := by unfold Band.len; linarith
  refine ⟨?_, sub _ ⟨hl.le, ?_⟩, sub _ ⟨?_, hr.ge⟩, ?_⟩
  · rw [rate _ hi, rate _ hj, rate _ (by linarith), add]
  · rw [hm, hr]; exact sub_nonneg.mp hj
  · rw [hl, ← hm]; exact sub_nonneg.mp hi
  · have sep (r i) : I.single.count r i = 0 ∨ J.single.count r i = 0 := by
      rw [Band.single, Band.single, Sheet.count_single, Sheet.count_single]
      by_cases e : r ≤ I.hi
      · exact .inr (ite_eq_right (fun h => not_lt.mpr e (hm ▸ h.2.1)))
      · exact .inl (ite_eq_right (fun h => e h.2.2))
    obtain ⟨C, hC⟩ := (trivialLaws p Unit).separated _ _ sep
    refine ⟨C, fun t ht => ?_⟩
    obtain ⟨_,bi,bj⟩ := ((eventually p I t).and (eventually p J t)).exists
    rw [twin_cost bi bj ht]
    exact hC _ _ ht bi bj

open _root_.MeasureTheory

lemma rebate (h : 0 ≤ J.len) (s : J.len ≤ log p)
    (l : I.lo ≤ J.lo - log p) (r : J.hi - log p ≤ I.hi)
    {t : ℝ} (ht : 0 ≤ t) (high : log p * exp (J.hi - log p) ≤ t) :
    log p / p * J.volume ≤ twin 1 (frame p I) (frame p J) t := by
  obtain ⟨_,bi,bj⟩ := ((eventually p I t).and (eventually p J t)).exists
  rw [twin_cost bi bj ht]
  refine le_trans (le_of_eq ?_) ((trivialLaws p Unit).collision I.single () s high bi bj)
  have vi : J.volume = ∫ x in J.lo..J.hi, exp x := (integral_exp ..).symm
  rw [vi, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (sub_nonneg.mp h)]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro x hx
  have c : 0 < I.single.count (x - log p) () :=
    (Sheet.count_single_pos ..).mpr
      ⟨rfl, lt_of_le_of_lt l (sub_lt_sub_right hx.1 _), (sub_le_sub_right hx.2 _).trans r⟩
  refine Eq.trans ?_ (ite_eq_left c).symm
  change _ = log p * exp (x - log p)
  have hp := (Fact.out : p.Prime).pos
  rw [exp_sub, exp_log (by positivity)]
  ring

omit [Fr.API p] [Digit.ShellAPI] in
lemma lag (h : 0 ≤ I.len) (n : ℕ) (lo : J.lo = I.lo)
    (hi : J.hi = I.hi + n * log p) {t : ℝ}
    (ht : t ≤ log p * exp I.hi) :
    SubTo t (fun u => rat (precision p n) * frame p I u) (frame p J) := by
  have hn : 0 ≤ log p := (Digit.logP_pos p).le
  induction n generalizing J with
  | zero =>
    simpa only [precision, pow_zero, map_one, one_mul] using
      (sub p (I := I) (J := J) ⟨lo.ge, by simp [hi]⟩ t)
  | succ n ih =>
    let K : Band := ⟨I.lo, I.hi + n * log p⟩
    have kh : I.hi ≤ K.hi := le_add_of_nonneg_right (by positivity)
    have s := (trivialLaws p Unit).last () ((sub_nonneg.mp h).trans kh)
    have fj : J = ⟨I.lo, K.hi + log p⟩ := by
      conv_lhs => rw [show J = ⟨J.lo,J.hi⟩ from rfl, lo, hi]
      simp only [Nat.cast_succ, K]; congr 1; ring
    have tk := ht.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr kh) hn)
    intro u hu
    dsimp only
    rw [fj, precision, pow_succ', map_mul, mul_assoc]
    exact ((ih (J := K) rfl rfl u hu).left _).trans (s.mono tk u hu)

end Fold

def multiplier (b : ℕ) (z : ℤ_[p]) : Dig p b →+ Dig p b where
  toFun x := z • (show Rel 1 (precision p b) from x)
  map_add' x y := smul_add z (show Rel 1 (precision p b) from x) y
  map_zero' := show z • (0 : Rel 1 (precision p b)) = _ from smul_zero z

abbrev Fold.shell (b : ℕ) (I : Band) (t : ℝ) := path 1 (precision p b) (Fold.frame p I) t

lemma prec_mulVec (n : ℕ) (x : Unit → ℚ_[p]) :
    (precision p n).val *ᵥ x = (p : ℚ_[p])^n • x := by
  rw [precision, Units.val_pow_eq_pow_val, uniform_val, ← Nat.cast_pow,
    Matrix.natCast_mulVec, Nat.cast_pow]

namespace Fold

lemma send [Fr.API p] {I J : Band} {n : ℕ} {t : ℝ}
    (h : SubTo t (fun u => rat (precision p n) * frame p I u) (frame p J))
    (z : ℤ_[p]) (b : ℕ) {u : ℝ} (hu : u ∈ Digit.slit p) :
    Digit.project (multiplier p b ((p : ℤ_[p]) ^ n * z)) (shell p b I t) u ≤
      shell p b J t u := by
  let a := algebraMap ℚ_[p] (FrameC p) (z : ℚ_[p])
  apply raw_map_le ((z : ℚ_[p]) • (precision p n).val)
  · intro v
    refine ⟨_ • v, ?_, (map_smul _ ((p : ℤ_[p]) ^ n * z) v).symm⟩
    rw [Matrix.smul_mulVec, prec_mulVec, ← mul_smul]
    change (((p : ℤ_[p]) ^ n * z : ℤ_[p]) : ℚ_[p]) • v.val = _
    push_cast
    rw [mul_comm]
  · have e :
        ((z : ℚ_[p]) • (precision p n).val).map (algebraMap _ (FrameC p)) =
        a • (rat (precision p n)).val := by
      ext i j
      exact map_mul (algebraMap ℚ_[p] (FrameC p)) (z : ℚ_[p]) ((precision p n).val i j)
    rw [e, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    exact fun i j => (isInt_padic z.norm_le_one).mul (h u hu i j)

end Fold

lemma mem_lat_prec (b : ℕ) (v : Unit → ℚ_[p]) :
    v ∈ lat (precision p b) ↔ ‖v‖ ≤ 1 / (p : ℝ) ^ b := by
  rw [mem_lat]
  obtain ⟨x,rfl⟩ := (lin (precision p b)).surjective v
  rw [LinearEquiv.symm_apply_apply, lin_apply, prec_mulVec, norm_smul, norm_pow,
    Padic.norm_p, inv_pow]
  have hp := (Fact.out : p.Prime).pos
  rw [div_eq_inv_mul]
  exact (mul_le_mul_iff_right₀ (by positivity)).symm

lemma norm_unit (v : Unit → ℚ_[p]) : ‖v‖ = ‖v ()‖ := by
  simpa only [show (fun _ : Unit => v ()) = v from rfl] using
    (pi_norm_const (ι := Unit) (v ()))

lemma mem_lat_one (v : Unit → ℚ_[p]) :
    v ∈ lat (1 : chart p) ↔ ‖v ()‖ ≤ 1 := by
  simpa [precision, norm_unit] using mem_lat_prec p 0 v

def tone : ℤ_[p] →ₗ[ℤ_[p]] lat (1 : chart p) where
  toFun z := ⟨fun _ => z, (mem_lat_one ..).mpr z.norm_le_one⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma tone_onto : Function.Surjective (tone p) := fun x =>
  ⟨⟨x.val (), (mem_lat_one ..).mp x.property⟩, Subtype.ext (by ext ⟨⟩; rfl)⟩

def tick (b : ℕ) : ℤ_[p] →+ Dig p b :=
  ((digit 1 (precision p b)).comp (tone p)).toAddMonoidHom

lemma tick_onto (b) : Function.Surjective (tick p b) :=
  (Submodule.mkQ_surjective _).comp (tone_onto p)

lemma tick_mul (b : ℕ) (z x : ℤ_[p]) :
    tick p b (z * x) = multiplier p b z (tick p b x) :=
  map_smul ((digit 1 (precision p b)).comp (tone p)) z x

lemma tick_zero (b) (x : ℤ_[p]) :
    tick p b x = 0 ↔ ‖x‖ ≤ 1 / (p : ℝ) ^ b := by
  change digit _ _ (tone p x) = 0 ↔ _
  rw [digit, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  change (tone p x).val ∈ lat _ ↔ _
  rw [mem_lat_prec, norm_unit]
  rfl

lemma tick_eq (b) (x y : ℤ_[p]) :
    tick p b x = tick p b y ↔ ‖x - y‖ ≤ 1 / (p : ℝ) ^ b := by
  rw [← tick_zero, map_sub, sub_eq_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
