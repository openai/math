module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Radio
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Chant

/-!
# Common lemmas and setup for the every-center proof
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim

open Choir Matrix Set Filter
open scoped Topology
open Abelian
open scoped ContDiff

variable {I : Type} [Fintype I] (X : I → Voice)

namespace Center

/-! ## Arithmetic and spectral matrices -/

open Recovery

abbrev N (R : ℝ) := Moment.d R (L R)

abbrev u (R : ℝ) := Moment.u R (L R)

def dial : ℝ := Real.sqrt (6 * Moment.Q)

def shift (R : ℝ) (i j : Fin (N R)) :=
  6 * L R + u R i - u R j

structure Shape (R : ℝ) (F : ℝ → ℂ) : Prop where
  zero (t : ℝ) : L R < |t| → F t = 0
  envelope : Moment.Envelope R 1 1 1 F

def probe (R Y : ℝ) (F : ℝ → ℂ) (i j : Fin (N R)) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I*Y*t) / (dial * L R) * F (t - shift R i j)

/-- Full matrix on the arithmetic side, using all prime powers. -/
def orchestra (R Y : ℝ) (F : ℝ → ℂ) (a : I → ℂ) : Sq (N R) :=
  Matrix.of fun i j =>
    ∑ᶠ k, atom q (tone X a) k * probe R Y F i j (time q k)

/-! ### Seam for the arithmetic estimates -/

/-- A plays the role of the truncated/arithmetic-core matrix A,
incorporating just the primes in a suitable range and keeping the
central pieces of their diagonal patterns. `trim` refers only to
passing to this core, not to trimming singular values. `project`
goes from a matrix to an array reading off contributions expected
from individual primes. -/
structure Ready (K H ε η t : ℝ) {R : ℝ} (Y : ℝ) (F : ℝ → ℂ)
    (A : (I → ℂ) → Sq (N R)) (project : Sq (N R) → Table) : Prop where
  small (a) : h X a ≤ H → hs (A a) ≤ 2*H
  fourth (a) : h X a ≤ H → Real.sqrt (hs (A a * (A a)ᴴ)) ≤ K * hs (A a)
  trim (a) : h X a ≤ H → hs (orchestra X R Y F a - A a) ≤ t
  table {a} : h X a ≤ H → ∀ M, hs (M - A a) ≤ η →
    errSq R (project M) (truth X a) < ε^2
  pair {a a'} : h X a ≤ H → h X a' ≤ H →
    ∀ M M', hs (M - A a) ≤ η → hs (M' - A a') ≤ η →
      ‖paired R (project M) (project M') - pairing X a a'‖ < ε

/-- A projection mechanism works at accuracy ε with tolerance η;
in particular η works as R→∞ while trimming error t goes to zero. -/
structure Score : Prop where
  total : Tendsto (fun R => ∑ p ∈ primes R, weight R p) atTop (𝓝 1)
  read :
    ∃ K : ℝ, 1 ≤ K ∧
      ∃ project : (R : ℝ) → ℝ → (ℝ → ℂ) → Sq (N R) → Table,
        ∀ {I : Type} [Fintype I] (X : I → Voice) {H ε : ℝ},
          1 ≤ H → 0 < ε →
          ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t →
            ∀ᶠ R in atTop, ∀ Y F, Shape R F →
              ∃ A, Ready X K H ε η t Y F A (project R Y F)

/-! ### Seam for tapering -/

abbrev Row (R : ℝ) := ℂ → Fin (N R) → ℂ

def column (R Y : ℝ) (z : ℂ) (i : Fin (N R)) : ℂ :=
  Complex.exp (u R i * (z - Complex.I*Y))

def kernel {R : ℝ} (Y : ℝ) (row : Row R) (z : ℂ) : Sq (N R) :=
  vecMulVec (column R Y z) (row z)

/-- Matrix read from the spectrum with no noise, at the true residues. -/
def exactMatrix {R : ℝ} (Y : ℝ) (row : Row R) (ρ : ℂ → ℂ) : Sq (N R) :=
  ∑' z, ρ z • kernel Y row z

structure Focus (C H t B R Y : ℝ) (F : ℝ → ℂ) (row : Row R) : Prop where
  shape : Shape R F
  test (i j : Fin (N R)) :
    Test (window B R Y) (C/(R*L R)) (C/R) (fun z => kernel Y row z i j)
  row_le (z) : z ∈ window B R Y → ∀ j, ‖row z j‖ ≤ C/(R*L R)
  error (a) : h X a ≤ H →
    nuclear (exactMatrix Y row (mix X a) - orchestra X R Y F a) ≤ t

def Mass (H C B R Y : ℝ) : Prop :=
  ∀ a, h X a ≤ H →
    ∀ s : Finset ℂ, (s : Set ℂ) ⊆ window B R Y →
      ∑ z ∈ s, ‖mix X a z‖ ≤ C * (R*L R) * Real.exp (2*beta R Y)

/-- Existence of shape function F and tapered kernel (specified by row)
bringing the full arithmetic and spectral window matrices close. -/
structure Tapered : Prop where
  mass {I : Type} [Fintype I] (X : I → Voice) {H B : ℝ} :
    1 ≤ H → 1 ≤ B →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R in atTop, ∀ Y, Mass X H C B R Y
  localize :
    ∃ F : ℝ → ℝ → ℂ, ∃ row : ℝ → (R : ℝ) → ℝ → Row R, ∃ C : ℝ, 1 ≤ C ∧
      ∀ {I : Type} [Fintype I] (X : I → Voice) {H t : ℝ},
        1 ≤ H → 0 < t →
        ∀ᶠ B in atTop,
          ∀ᶠ R in atTop, ∀ Y, Eligible R Y →
            Focus X C H t B R Y (F R) (row B R Y)

end Center

/-! ## Boxes and the explicit formula -/

lemma compact_box (d w y : ℝ) : IsCompact (box d w y) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have : box d w y = e ⁻¹' (Icc (-d) 0 ×ˢ Icc (y-w) (y+w)) := by
    ext z
    change ((_ ∧ _) ∧ |z.im - y| ≤ w) ↔ ((_ ∧ _) ∧ y-w ≤ z.im ∧ z.im ≤ y+w)
    apply and_congr Iff.rfl
    rw [abs_le]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  rw [this, e.isCompact_preimage]
  exact isCompact_Icc.prod isCompact_Icc

lemma mix_compact (a) (E : Set ℂ) (hE : IsCompact E) :
    (E ∩ Function.support (mix X a)).Finite :=
  (mix_cloud X a).discrete E hE

lemma mix_left (a) (z) : mix X a z ≠ 0 → z.re ≤ 0 :=
  (mix_cloud X a).left z

lemma atom_tone (a) (k) : atom q (tone X a) k =
    ∑ i, a i * atom q (tones (X i).D) k := by
  simp only [atom, tone, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma mix_pulse (a) (φ : ℝ → ℂ) (sm : ContDiff ℝ ∞ φ)
    (c : HasCompactSupport φ) (supp : tsupport φ ⊆ Ioi 0) :
    HasSum (fun z => mix X a z * lap φ z)
      (∑ᶠ k, atom q (tone X a) k * φ (time q k)) := by
  simp_rw [mix, atom_tone, Finset.sum_mul]
  rw [finsum_sum_comm]
  · refine hasSum_sum ?_
    intro i _
    simp_rw [mul_assoc, ← mul_finsum]
    have r := ((BSD.Sonar.explicit_formula (X i).A (X i).av).2 _ (X i).idem).2 _ (X i).proj
    exact ((r.2.2 _ (X i).marks).2 φ sm c supp).mul_left _
  · exact fun i _ => (BSD.Sonar.band ℚ).finite_response c _

namespace Center

open Recovery

/-! ## Scales -/

lemma compact_window (B R Y : ℝ) : IsCompact (window B R Y) := compact_box _ _ _

lemma band_finite (R : ℝ) : (band R).Finite := by
  refine ((BSD.Sonar.band ℚ).finite_q (Real.exp (6*L R+L R/2))).subset ?_
  intro p hp
  have hp' : (0 : ℝ) < q p := by exact_mod_cast (BSD.Sonar.band ℚ).q_pos p
  exact (Real.log_le_iff_le_exp hp').mp
    ((sub_le_iff_le_add').mp (abs_le.mp hp).2)

lemma primes_eq (R : ℝ) : (↑(primes R) : Set (FinitePrime ℚ)) = band R := by
  simp [primes, band_finite]

lemma mem_primes {R : ℝ} {p} : p ∈ primes R ↔ |Real.log (q p) - 6*L R| ≤ L R/2 := by
  rw [← Finset.mem_coe, primes_eq]
  rfl

def Wide (R : ℝ) : Prop := Real.exp 100 ≤ R

lemma eventually_wide : ∀ᶠ R in atTop, Wide R := eventually_ge_atTop _

lemma tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.atTop_div_const (by norm_num)

namespace Wide

variable {R : ℝ} (hw : Wide R) (Y : ℝ)

include hw

lemma Rpos : 0 < R := (Real.exp_pos _).trans_le hw

lemma logR : 100 ≤ Real.log R := (Real.le_log_iff_exp_le hw.Rpos).mpr hw

lemma logRpos : 0 < Real.log R := (by norm_num : (0 : ℝ) < 100).trans_le hw.logR

lemma one_le_L : 1 ≤ L R := by unfold L; linarith [hw.logR]

lemma Lpos : 0 < L R := zero_lt_one.trans_le hw.one_le_L

lemma scale : Moment.Scale R (L R) where
  len := hw.one_le_L
  rad := by rw [L, mul_div_cancel₀ _ (by norm_num), Real.exp_log hw.Rpos]

lemma logR_le : Real.log R ≤ m R Y :=
  Real.log_le_log hw.Rpos (le_add_of_nonneg_left (by positivity))

lemma mpos : 0 < m R Y := hw.logRpos.trans_le (hw.logR_le Y)

lemma one_le_beta : 1 ≤ beta R Y :=
  le_add_of_nonneg_right <|
    Real.log_nonneg ((one_le_div hw.logRpos).mpr (hw.logR_le Y))

lemma beta_pos : 0 < beta R Y := zero_lt_one.trans_le (hw.one_le_beta Y)

lemma beta_le : beta R Y ≤ m R Y / Real.log R := by
  unfold beta
  linarith [Real.log_le_sub_one_of_pos (div_pos (hw.mpos Y) hw.logRpos)]

lemma exp_beta : Real.exp (beta R Y) = Real.exp 1 * (m R Y / Real.log R) := by
  rw [beta, Real.exp_add, Real.exp_log (div_pos (hw.mpos Y) hw.logRpos)]

lemma depth_pos {B : ℝ} (hB : 1 ≤ B) : 0 < depth B R Y :=
  div_pos (mul_pos (zero_lt_one.trans_le hB) (hw.beta_pos Y)) hw.logRpos

lemma L_depth (B : ℝ) : L R * depth B R Y = B * beta R Y / 100 := by
  have := hw.logRpos.ne'
  unfold L depth
  field_simp

lemma weight_pos (p) : 0 < weight R p := by
  have : (1 : ℝ) < q p := by exact_mod_cast (BSD.Sonar.band ℚ).two_le p
  exact div_pos (Real.log_pos this) (mul_pos hw.Lpos (zero_lt_one.trans this))

lemma time_range {t : ℝ} {i j} (ht : |t - shift R i j| ≤ L R) :
    t ∈ Icc (4*L R) (8*L R) := by
  have hi : u R i ∈ Icc 0 (L R) := hw.scale.u_mem i
  have hj : u R j ∈ Icc 0 (L R) := hw.scale.u_mem j
  rw [abs_le, shift] at ht
  constructor
  · linarith [hi.1, hj.2]
  · linarith [hi.2, hj.1]

lemma probe_range {F} (hF : Shape R F) (i j) :
    tsupport (probe R Y F i j) ⊆ Icc (4*L R) (8*L R) :=
  closure_minimal (fun t ht => hw.time_range (i := i) (j := j) <|
    le_of_not_gt fun hn => ht <| by rw [probe, hF.zero _ hn, mul_zero]) isClosed_Icc

end Wide

end Center
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim
