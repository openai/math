module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkyForms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Fine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleConv
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
public import OAI.Analysis.Langlands.ConvBasic
import OAI.NumberTheory.Langlands.CompactFourierBasic

/-!
# Spectral arrays of signals and profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

open Analysis.Langlands

open Multiplicative
open scoped Frobenius Matrix Real Topology ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h}

/-- Sample array. -/
def hat (F : TimeGroup G → ℂ) : Grid G :=
  fun p ↦ sample F p.1 p.2

variable {F H : TimeGroup G → ℂ}

lemma mild_hat (h : IsSignal F) : Mild (hat F) :=
  ⟨fun X ↦ _ * √X.dim, fun _ ↦ norm_sample_le h.integrable _ _⟩

@[simp] lemma hat_zero : hat (G := G) 0 = 0 := funext fun _ ↦ sample_zero ..

lemma hat_add (h : IsSignal F) (k : IsSignal H) : hat (F+H) = hat F + hat H :=
  funext fun _ ↦ sample_add h.integrable k.integrable _ _

lemma hat_smul (c : ℂ) : hat (c • F) = c • hat F :=
  funext fun _ ↦ sample_smul _ _ _ _

lemma spectralEnergy_eq_Q (s : SpecSky E S h) (F : TimeGroup G → ℂ) :
    spectralEnergy s.M F = s.Q (hat F) := by
  rw [spectralEnergy_eq, Q, ← ENNReal.tsum_mul_left]
  refine Eq.trans ?_ (ENNReal.tsum_prod (f := fun X t ↦ ENNReal.ofReal (s.term (hat F) (X,t)))).symm
  refine tsum_congr fun X ↦ ?_
  rw [(s.pure X).lintegral, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  simp [term, ENNReal.ofReal_mul (s.wt_nonneg _), hat]
  symm
  rw [wt, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 1/(4*π) by positivity)]
  have hfin : (s.M X) {t} ≠ ⊤ := (isCompact_singleton.measure_lt_top).ne
  simp [mul_assoc, Measure.real, hfin]

variable {u : ℝ → ℂ}

lemma hat_sep (hu : Integrable u) (g : C(G,ℂ)) (X : UDual G) (t : ℝ) :
    hat (sep u g) (X,t) = angFT u t • X.fourier g :=
  sample_sep hu (integrable_haarProb_continuous g.continuous) _ _

lemma hat_poly (hu : Integrable u) (X : UDual G) (A) (t) :
    hat (sep u (X.poly A)) (X,t) = angFT u t • A := by
  rw [hat_sep hu, X.fourier_poly]

lemma hat_poly_ne (hu : Integrable u) (X : UDual G) (A) (p : StarIndex G) (hp : p.1 ≠ X) :
    hat (sep u (X.poly A)) p = 0 := by
  rcases p with ⟨Y,t⟩
  rw [hat_sep hu, UDual.fourier_poly_ne _ hp, smul_zero]

lemma Fine.fast [T2Space G] (k : Fine F) (s : SpecSky E S h) : s.Fast (hat F) := by
  induction k with
  | zero => rw [hat_zero]; exact s.fast_zero
  | add h k i j => rw [hat_add h.signal k.signal]; exact i.add j
  | poly hu hc X A =>
    have hi := hu.continuous.integrable_of_hasCompactSupport (μ := volume) hc
    refine fast_mode X (mild_hat (poly hu hc X A).signal) (hat_poly_ne hi X A) ?_
    simp_rw [hat_poly hi]
    exact (integrable_angFT_of_hasCompactSupport hu hc).smul_const A

lemma L_hat_poly (s : SpecSky E S h) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (X : UDual G) (A) :
    s.L (hat (sep u (X.poly A))) =
      X.poly A 1 / (4 * (π:ℂ)) * ∫ t, angFT u t ∂s.M X := by
  have hi := hu.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  rw [L_mode X (hat_poly_ne hi X A)]
  all_goals simp only [hat_poly hi, Matrix.trace_smul, smul_eq_mul]
  · change _ • (∫ t, angFT u t * A.trace ∂s.M X) = _
    rw [integral_mul_const]
    simp [UDual.poly_apply]
    ring
  · exact (integrable_angFT_of_hasCompactSupport (μ := s.M X) hu hc).mul_const A.trace

lemma hat_corr [SecondCountableTopology G] (h : IsSignal F) (k : IsSignal H) :
    hat (mulCorr (kappa G) F H) = hat H * star (hat F) := by
  funext p
  rw [mulCorr_eq_mulConv, hat, sample_mulConv h.conj_inv.integrable k.integrable,
    sample_conj_inv h.integrable]
  rfl

def slide {α : Type*} (d : ℝ) (F : TimeGroup G → α) : TimeGroup G → α :=
  fun z ↦ F ((ofAdd (-d),1) * z)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma Fine.slid (h : Fine F) (d) : Fine (slide d F) :=
  h.left _

omit [CompactSpace G] in
lemma signal_slide (h : IsSignal F) (d) : IsSignal (slide d F) :=
  h.comp_homeomorph (Homeomorph.mulLeft _)

set_option backward.isDefEq.respectTransparency.types false in
lemma hat_slide (h : IsSignal F) (d p) :
    hat (slide d F) p = timeChar p.2 (ofAdd d) • hat F p := by
  unfold slide
  rw [hat, sample_mul_left h.integrable]
  simp [TimeMode.ρ_apply, timeChar_inv, hat]

def color : Profile G →+ (TimeGroup G → ℂ) where
  toFun f := fun z ↦ f z
  map_zero' := by ext1; simp
  map_add' f g := by ext1; simp

omit [CompactSpace G] [IsTopologicalGroup G] [Group G] [BorelSpace G] in
lemma color_signal (f : Profile G) : IsSignal (color f) :=
  f.isSignal.map Complex.continuous_ofReal (by simp)

def spec : Profile G →+ Grid G where
  toFun f := hat (color f)
  map_zero' := by simp
  map_add' f g := by rw [map_add, hat_add (color_signal _) (color_signal _)]

lemma mild_spec (f : Profile G) : Mild (spec f) :=
  mild_hat (color_signal f)

def roll (d : ℝ) : Profile G →+ Profile G where
  toFun f := f.left (ofAdd d, 1)
  map_zero' := Profile.ext fun _ ↦ rfl
  map_add' _ _ := Profile.ext fun _ ↦ rfl

def Bright (f : Profile G) : Prop := Fine (color f)

omit [CompactSpace G] in
lemma coe_roll (d) (f : Profile G) : (roll d f).toFun = slide d f := by
  funext z
  change f ((ofAdd d,1)⁻¹ * z) = f (_ * z)
  rw [show ((ofAdd d,1) : TimeGroup G)⁻¹ = (ofAdd (-d),1) by ext <;> simp]

omit [CompactSpace G] in
lemma color_roll (d) (f : Profile G) : color (roll d f) = slide d (color f) := by
  funext z
  change (↑((roll d f).toFun z) : ℂ) = _
  rw [coe_roll]
  rfl

lemma spec_roll (d) (f : Profile G) (p) :
    spec (roll d f) p = timeChar p.2 (ofAdd d) • spec f p := by
  change hat (color _) _ = _
  rw [color_roll, hat_slide (color_signal _)]
  rfl

omit [CompactSpace G] in
@[simp] lemma roll_zero (f : Profile G) : roll 0 f = f := by
  apply Profile.coe_injective
  rw [coe_roll]
  funext z
  simp only [slide, neg_zero, ofAdd_zero, Prod.mk_one_one, one_mul]

variable {f g : Profile G}

omit [CompactSpace G] in
lemma Bright.rolled (hf : Bright f) (d) : Bright (roll d f) := by
  rw [Bright, color_roll]
  exact Fine.slid hf d

section
omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

omit [Group G] in
lemma color_smul (c : ℝ≥0) (f : Profile G) :
    color (c • f) = (c:ℂ) • color f := by
  funext z
  change (↑((c:ℝ) * f z) : ℂ) = (c:ℂ) * (f z:ℂ)
  simp

lemma Bright.zero : Bright (0:Profile G) := by rw [Bright, map_zero]; exact Fine.zero

lemma Bright.add (hf : Bright f) (hg : Bright g) : Bright (f+g) := by
  rw [Bright, map_add]; exact Fine.add hf hg

lemma Bright.smul (hf : Bright f) (c : ℝ≥0) : Bright (c • f) := by
  rw [Bright, color_smul]; exact Fine.smul hf _

end

lemma spec_smul (c : ℝ≥0) (f : Profile G) : spec (c • f) = (c:ℝ) • spec f := by
  change hat _ = _ • hat _
  rw [color_smul, hat_smul]
  simp

lemma Bright.fast [T2Space G] (hf : Bright f) (s : SpecSky E S h) :
    s.Fast (spec f) := Fine.fast hf s

variable [SecondCountableTopology G]

/-- Profile convolution. -/
def stir : Profile G →+ Profile G →+ Profile G where
  toFun f :=
    { toFun := fun g ↦ ⟨_, f.isSignal.mulConv g.isSignal (μ := kappa G),
        mulConv_nonneg _ f.nonneg g.nonneg⟩
      map_zero' := Profile.coe_injective (mulConv_zero _ _)
      map_add' g h := Profile.coe_injective (mulConv_add f.isSignal g.isSignal h.isSignal) }
  map_zero' := AddMonoidHom.ext fun _ ↦ Profile.coe_injective (zero_mulConv _ _)
  map_add' f g := AddMonoidHom.ext fun h ↦
    Profile.coe_injective (add_mulConv f.isSignal g.isSignal h.isSignal)

lemma coe_stir (f g : Profile G) : (stir f g).toFun = mulConv (kappa G) f g := rfl

lemma spec_stir (f g : Profile G) : spec (stir f g) = spec g * spec f :=
  funext fun _ ↦ sample_mulConv_real f.integrable g.integrable _ _

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [SecondCountableTopology G] in
lemma color_apply (f : Profile G) (z) : color f z = f z := rfl

lemma color_stir (f g : Profile G) :
    color (stir f g) = mulConv (kappa G) (color f) (color g) := by
  funext z
  simp [color_apply, coe_stir, mulConv, ← integral_complex_ofReal]

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [MeasurableSpace G]
    [TopologicalSpace G] [SecondCountableTopology G] in
lemma slide_eq {α : Type*} (d) (F : TimeGroup G → α) :
    slide d F = fun z ↦ F (z * (ofAdd (-d),1)) := by
  funext z
  rw [slide, show (ofAdd (-d),1) * z = z * (ofAdd (-d),1) by
    apply Prod.ext
    · exact mul_comm _ _
    · simp]

lemma stir_roll (f g : Profile G) (d e) :
    stir (roll d f) (roll e g) = roll (d+e) (stir f g) := by
  apply Profile.coe_injective
  rw [coe_stir, coe_roll, coe_roll, coe_roll, coe_stir, slide_eq e]
  unfold slide
  funext z
  rw [← mulConv_mul_right, ← mulConv_mul_left]
  congr 1
  apply Prod.ext
  · simp; ac_rfl
  · simp

variable [T2Space G]

lemma Bright.stir_left (hf : Bright f) (g) : Bright (stir f g) := by
  rw [Bright, color_stir]; exact Fine.conv_left hf (color_signal g)

lemma Bright.stir_right (hg : Bright g) (f) : Bright (stir f g) := by
  rw [Bright, color_stir]; exact Fine.conv hg (color_signal f)

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
