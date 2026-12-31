module

public import OAI.Analysis.AsymptoticField.Magnitude
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real and complex Colombeau scalars
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

variable [Scale]

abbrev cOfReal : 𝓡 →+* 𝓒 := algebraMap 𝓡 𝓒

instance : Coe 𝓡 𝓒 := ⟨algebraMap 𝓡 𝓒⟩

def cI : 𝓒 := fixed Complex.I

@[simp] theorem cOfReal_apply (x : 𝓡) : cOfReal x = (x : 𝓒) := rfl

theorem Represents.ofReal {x : RepresentativeSequence ℝ} {z : 𝓡} (hx : Represents x z) :
    Represents (fun i => (x i : ℂ)) (z : 𝓒) := by
  change Represents _ ((algebraMap 𝓡 𝓒) z)
  rw [Algebra.algebraMap_eq_smul_one]
  apply (hx.smul (Represents.one (𝕜 := ℂ))).congr
  exact holds_of_all fun _ => (Algebra.algebraMap_eq_smul_one _).symm

theorem represents_cI : Represents (fun _ => Complex.I) cI := represents_fixed _

/-! ### Conjugation -/

-- Separate bases: cheaper to unify 'star' here than through
-- projections with the full ring mixin.
instance : Star 𝓡 := ⟨id⟩

instance : StarRing 𝓡 where
  star_involutive _ := rfl
  star_add _ _ := rfl
  star_mul _ _ := mul_comm _ _

instance : TrivialStar 𝓡 := ⟨fun _ => rfl⟩

@[no_expose]
private def conjMap : 𝓒 →L[𝓡] 𝓒 :=
  actCLM _ _ (fixed (Complex.conjCLE : ℂ →L[ℝ] ℂ))

@[no_expose]
instance : Star 𝓒 := ⟨conjMap⟩

theorem Represents.star {x : RepresentativeSequence ℂ} {z : 𝓒} (hx : Represents x z) :
    Represents (fun i => star (x i)) (star z) :=
  (represents_fixed (Complex.conjCLE : ℂ →L[ℝ] ℂ)).actCLM _ hx

instance : StarRing 𝓒 where
  star_involutive := by
    intro z
    have h := represents_reprSeq z
    exact h.star.star.eq_pt h fun _ => star_star _
  star_add := by exact map_add conjMap
  star_mul := by
    intro z w
    have hz := represents_reprSeq z
    have hw := represents_reprSeq w
    exact (hz.mul hw).star.eq_pt (hw.star.mul hz.star) fun _ => star_mul ..

instance : NormedStarGroup 𝓒 := by
  refine ⟨fun z => ?_⟩
  have hz := represents_reprSeq z
  exact hz.star.norm_le_norm_of_ev hz (holds_of_all fun _ => (norm_star _).le)

instance : StarModule 𝓡 𝓒 := by
  exact ⟨fun _ _ => map_smul conjMap ..⟩

/-! ### Components -/

@[no_expose]
def cre : 𝓒 →L[𝓡] 𝓡 :=
  actCLM _ _ (fixed Complex.reCLM)

@[no_expose]
def cim : 𝓒 →L[𝓡] 𝓡 :=
  actCLM _ _ (fixed Complex.imCLM)

theorem Represents.cre {x : RepresentativeSequence ℂ} {z : 𝓒} (hx : Represents x z) :
    Represents (fun i => (x i).re) (cre z) :=
  (represents_fixed Complex.reCLM).actCLM _ hx

theorem Represents.cim {x : RepresentativeSequence ℂ} {z : 𝓒} (hx : Represents x z) :
    Represents (fun i => (x i).im) (cim z) :=
  (represents_fixed Complex.imCLM).actCLM _ hx

theorem cre_add_cim (z : 𝓒) : (cre z : 𝓒) + cim z * cI = z := by
  have h := represents_reprSeq z
  exact (h.cre.ofReal.add (h.cim.ofReal.mul represents_cI)).eq_pt h fun _ => Complex.re_add_im _

theorem cext {z w : 𝓒} (hr : cre z = cre w) (hi : cim z = cim w) : z = w := by
  calc
    _ = _ := (cre_add_cim z).symm
    _ = w := by rw [hr, hi, cre_add_cim]

@[simp] theorem cre_ofReal (x : 𝓡) : cre x = x :=
  (represents_reprSeq x).ofReal.cre.eq (represents_reprSeq x)

@[simp] theorem cim_ofReal (x : 𝓡) : cim x = 0 :=
  (represents_reprSeq x).ofReal.cim.eq Represents.zero

@[simp] theorem cre_cI : cre cI = 0 := represents_cI.cre.eq Represents.zero
@[simp] theorem cim_cI : cim cI = 1 := represents_cI.cim.eq Represents.one

@[simp] theorem cI_mul_cI : cI * cI = -1 :=
  (represents_cI.mul represents_cI).eq_pt Represents.one.neg fun _ => Complex.I_mul_I

@[simp] theorem cI_sq : cI ^ 2 = -1 := by rw [pow_two, cI_mul_cI]

@[simp] theorem cre_one : cre 1 = 1 := Represents.one.cre.eq Represents.one
@[simp] theorem cim_one : cim 1 = 0 := Represents.one.cim.eq Represents.zero

theorem cre_mul (z w : 𝓒) : cre (z * w) = cre z * cre w - cim z * cim w := by
  have a := represents_reprSeq z
  have b := represents_reprSeq w
  exact (a.mul b).cre.eq_pt ((a.cre.mul b.cre).sub (a.cim.mul b.cim)) fun _ => Complex.mul_re ..

theorem cim_mul (z w : 𝓒) : cim (z * w) = cre z * cim w + cim z * cre w := by
  have a := represents_reprSeq z
  have b := represents_reprSeq w
  exact (a.mul b).cim.eq_pt ((a.cre.mul b.cim).add (a.cim.mul b.cre)) fun _ => Complex.mul_im ..

@[simp] theorem cre_star (z : 𝓒) : cre (star z) = cre z :=
  (represents_reprSeq z).star.cre.eq (represents_reprSeq z).cre

@[simp] theorem cim_star (z : 𝓒) : cim (star z) = -cim z :=
  (represents_reprSeq z).star.cim.eq (represents_reprSeq z).cim.neg

@[simp] theorem star_cI : star cI = -cI := by apply cext <;> simp

theorem star_eq_iff {z : 𝓒} : star z = z ↔ cim z = 0 := by
  constructor
  · intro h
    have H := congrArg cim h
    rw [cim_star] at H
    linarith
  · intro h
    apply cext <;> simp [h]

theorem ofReal_fixed (x : ℝ) : (fixed x : 𝓡) = (fixed (x : ℂ) : 𝓒) :=
  (represents_fixed x).ofReal.eq (represents_fixed _)

theorem ofReal_cre {z : 𝓒} (h : star z = z) : (cre z : 𝓒) = z := by
  simpa only [star_eq_iff.mp h, map_zero, zero_mul, add_zero] using cre_add_cim z

@[simp] theorem star_ofReal (x : 𝓡) : star (x : 𝓒) = x := star_eq_iff.mpr (cim_ofReal x)

theorem two_cre (z : 𝓒) : (2 : 𝓒) * cre z = z + star z := by
  rw [two_mul]
  apply cext
  · rw [map_add, map_add, cre_ofReal, cre_star]
  · rw [map_add, map_add, cim_ofReal, cim_star, add_zero, add_neg_cancel]

theorem cre_eq_half (z : 𝓒) : (cre z : 𝓒) = (z + star z) / 2 := by
  rw [eq_div_iff two_ne_zero, mul_comm, two_cre]

/-!
### Modulus on Colombeau complex scalars

We distinguish `‖z‖` (ultrametric norm, in ℝ) and `cabs z` (in 𝓡).
For example in disc radii for complex-time continuation (Paper III,
Section RW and Section RY), keeping *constants* is essential.
-/

/-- Complex magnitude. Typed `cmag` for the complex API. -/
def cabs (z : 𝓒) : 𝓡 := cmag z

theorem Represents.cabs {x : RepresentativeSequence ℂ} {z : 𝓒} (hx : Represents x z) :
    Represents (fun i => ‖x i‖) (cabs z) := hx.cmag

theorem ni_cabs : NearlyInternal cabs := ni_cmag

theorem cabs_nonneg (z : 𝓒) : 0 ≤ cabs z := cmag_nonneg z

@[simp] theorem cabs_fixed (z : ℂ) : cabs (fixed z) = fixed ‖z‖ :=
  (represents_fixed z).cabs.eq (represents_fixed _)

@[simp] theorem cabs_zero : cabs 0 = 0 := cmag_zero

@[simp] theorem cabs_one : cabs 1 = 1 := by
  simpa using cabs_fixed 1

@[simp] theorem cabs_cI : cabs cI = 1 := by
  simp [cI]

@[simp] theorem norm_cabs (z : 𝓒) : ‖cabs z‖ = ‖z‖ := norm_cmag z

@[simp] theorem cabs_eq_zero {z : 𝓒} : cabs z = 0 ↔ z = 0 := cmag_eq_zero

theorem cabs_pos {z : 𝓒} : 0 < cabs z ↔ z ≠ 0 := cmag_pos

@[simp] theorem cabs_neg (z : 𝓒) : cabs (-z) = cabs z := cmag_neg z

@[simp] theorem cabs_star (z : 𝓒) : cabs (star z) = cabs z :=
  Represents.eq_pt (represents_reprSeq z).star.cabs (represents_reprSeq z).cabs (fun _ => norm_star _)

theorem cabs_add_le (z w : 𝓒) : cabs (z + w) ≤ cabs z + cabs w := cmag_add_le z w

theorem cabs_sub_le (z w : 𝓒) : cabs (z - w) ≤ cabs z + cabs w := cmag_sub_le _ _

theorem cabs_sub_comm (z w : 𝓒) : cabs (z - w) = cabs (w - z) := by
  rw [← cabs_neg, neg_sub]

theorem abs_cabs_sub_cabs_le (z w : 𝓒) : |cabs z - cabs w| ≤ cabs (z - w) :=
  ((represents_reprSeq z).cabs.sub (represents_reprSeq w).cabs).abs.le
    ((represents_reprSeq z).sub (represents_reprSeq w)).cabs
      (.of_forall fun _ => abs_norm_sub_norm_le _ _)

@[simp] theorem cabs_mul (z w : 𝓒) : cabs (z * w) = cabs z * cabs w :=
  Represents.eq_pt ((represents_reprSeq z).mul (represents_reprSeq w)).cabs
    ((represents_reprSeq z).cabs.mul (represents_reprSeq w).cabs) (fun _ => norm_mul _ _)

@[simp] theorem cabs_pow (z : 𝓒) (n : ℕ) : cabs (z ^ n) = cabs z ^ n := by
  induction n <;> simp_all only [pow_zero, pow_succ, cabs_one, cabs_mul]

@[simp] theorem cabs_inv (z : 𝓒) : cabs z⁻¹ = (cabs z)⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  · apply eq_inv_of_mul_eq_one_left
    rw [← cabs_mul, inv_mul_cancel₀ hz, cabs_one]

@[simp] theorem cabs_div (z w : 𝓒) : cabs (z / w) = cabs z / cabs w := by
  rw [div_eq_mul_inv, cabs_mul, cabs_inv, div_eq_mul_inv]

@[simp] theorem cabs_ofReal (x : 𝓡) : cabs (x : 𝓒) = |x| :=
  Represents.eq_pt (represents_reprSeq x).ofReal.cabs
    (represents_reprSeq x).abs (fun _ => Complex.norm_real _)

theorem cabs_of_nonneg {x : 𝓡} (hx : 0 ≤ x) : cabs (x : 𝓒) = x :=
  (cabs_ofReal x).trans (abs_of_nonneg hx)

@[simp] theorem cabs_smul (a : 𝓡) (z : 𝓒) : cabs (a • z) = |a| * cabs z := cmag_smul a z

theorem cabs_ofNat (n : ℕ) [n.AtLeastTwo] : cabs ofNat(n) = ofNat(n) := by
  simpa only [map_ofNat] using cabs_of_nonneg (show 0 ≤ (ofNat(n) : 𝓡) from Nat.cast_nonneg _)

theorem abs_cre_le_cabs (z : 𝓒) : |cre z| ≤ cabs z :=
  (represents_reprSeq z).cre.abs.le (represents_reprSeq z).cabs
    (.of_forall fun _ => Complex.abs_re_le_norm _)

theorem abs_cim_le_cabs (z : 𝓒) : |cim z| ≤ cabs z :=
  (represents_reprSeq z).cim.abs.le (represents_reprSeq z).cabs
    (.of_forall fun _ => Complex.abs_im_le_norm _)

theorem cabs_sq (z : 𝓒) : cabs z ^ 2 = cre z ^ 2 + cim z ^ 2 := by
  have hx := represents_reprSeq z
  exact Represents.eq_pt (hx.cabs.pow _) ((hx.cre.pow _).add (hx.cim.pow _)) fun i => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

theorem mul_star_eq_cabs_sq (z : 𝓒) : z * star z = (cabs z : 𝓒) ^ 2 := by
  have hx := represents_reprSeq z
  exact (hx.mul hx.star).eq_pt (hx.cabs.ofReal.pow 2) fun _ => by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _

/-! ### Tropical norms -/

@[simp] theorem norm_cI : ‖cI‖ = 1 := norm_fixed Complex.I_ne_zero

theorem norm_cre_le (z : 𝓒) : ‖cre z‖ ≤ ‖z‖ :=
  (norm_le_of_abs_le (abs_cre_le_cabs z)).trans_eq (norm_cabs z)

theorem norm_cim_le (z : 𝓒) : ‖cim z‖ ≤ ‖z‖ :=
  (norm_le_of_abs_le (abs_cim_le_cabs z)).trans_eq (norm_cabs z)

theorem norm_eq_max (z : 𝓒) : ‖z‖ = max ‖cre z‖ ‖cim z‖ := by
  apply le_antisymm _ (max_le (norm_cre_le z) (norm_cim_le z))
  have h := IsUltrametricDist.norm_add_le_max (cre z : 𝓒) (cim z * cI)
  rwa [cre_add_cim, norm_mul, norm_cI, mul_one, norm_algebraMap', norm_algebraMap'] at h

theorem cre_unit_pos {z : 𝓒} (h : ‖z - 1‖ < 1) : 0 < cre z := by
  have e := (norm_cre_le (z - 1)).trans_lt h
  rw [map_sub, cre_one] at e
  exact col_pos zero_le_one (e.trans_eq norm_one.symm)

/-! ### Imaginary exponential -/

/-- Imaginary exponential. -/
def wave (x : 𝓡) : 𝓒 :=
  DCol.lift (fun i => Complex.exp ((reprSeq x i : ℂ) * Complex.I))

theorem Represents.wave {x : RepresentativeSequence ℝ} {z : 𝓡} (hx : Represents x z) :
    Represents (fun i => Complex.exp ((x i : ℂ) * Complex.I)) (wave z) := by
  have hz := represents_reprSeq z
  apply (DCol.represents_lift ?_).congr_rapid
  · apply (hx.rapid_sub hz).mono
    refine holds_of_all fun i => ?_
    simp only [Pi.sub_apply]
    generalize x i = u, reprSeq z i = v
    conv_lhs =>
      rw [← sub_add_cancel u v, Complex.ofReal_add, add_mul, Complex.exp_add,
        ← sub_one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  · exact (PolyGrowth.const (1 : ℝ)).mono (holds_of_all fun _ => by simp)

theorem cabs_wave (x : 𝓡) : cabs (wave x) = 1 :=
  (represents_reprSeq x).wave.cabs.eq_pt Represents.one fun _ => Complex.norm_exp_ofReal_mul_I _

@[simp] theorem norm_wave (x : 𝓡) : ‖wave x‖ = 1 := by
  rw [← norm_cabs, cabs_wave, norm_one]

@[simp] theorem wave_ne_zero (x : 𝓡) : wave x ≠ 0 := by simp [← norm_pos_iff]

@[simp] theorem wave_zero : wave 0 = 1 :=
  Represents.zero.wave.eq_pt Represents.one fun _ => by simp

theorem wave_add (x y : 𝓡) : wave (x + y) = wave x * wave y := by
  have a := represents_reprSeq x
  have b := represents_reprSeq y
  exact (a.add b).wave.eq_pt (a.wave.mul b.wave) fun _ => by simp [add_mul, Complex.exp_add]

theorem wave_neg (x : 𝓡) : wave (-x) = (wave x)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← wave_add, add_neg_cancel, wave_zero]

theorem wave_sub (x y : 𝓡) : wave (x - y) = wave x / wave y := by
  rw [sub_eq_add_neg, wave_add, wave_neg, div_eq_mul_inv]

theorem star_wave (x : 𝓡) : star (wave x) = wave (-x) := by
  have a := represents_reprSeq x
  exact a.wave.star.eq_pt a.neg.wave fun _ => by simp [← Complex.exp_conj]

theorem wave_fixed (x : ℝ) : wave (fixed x) = fixed (Complex.exp (x * Complex.I)) :=
  (represents_fixed x).wave.eq (represents_fixed _)

theorem wave_nat_mul (θ : 𝓡) (n : ℕ) : wave (n * θ) = wave θ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, wave_add, ih, pow_succ]

end AsymptoticField

end

end OAI.Analysis
