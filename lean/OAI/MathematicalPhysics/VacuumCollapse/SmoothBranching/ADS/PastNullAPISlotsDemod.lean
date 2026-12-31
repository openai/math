module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsLamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors

/-!
# Calculus for speaking through a moving packet frame

For diagonalization (ADS Xray) we specify a relation between

* a spacetime field and
* amplitudes on the labels of a moving frame, depending also
  on time (the "mail").

We want time averages of quadratic products. After splitting by
sign, we require the field to be recovered by synthesis **and**
the amplitudes by analysis, to sufficient accuracy. We also
require some temporal regularity of the amplitudes. Together with
the propagation properties of the frame, this will allow resolving
even the temporal modulation of the field.

Here also are the interfaces for estimates with this calculus.
In particular:

* an annular spacetime operator acts by its symbol at the
  instantaneous root;
* paired fields on a strip can be computed diagonally, with a
  half-power gain on the error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Micro Ultra RM Front Action MeasureTheory Set
open scoped Matrix Real

namespace Front.Rake

abbrev site (r : Rake) (t : ℝ) (s : Sense) (j : Fin r.n) : ESU :=
  (t, r.pos t s j)

/-- Full covector at a frame label, in frame components. -/
def cov [StagePt] (r : Rake) (t : ℝ) (s : Sense) (j : Fin r.n) : V 4 :=
  rootCov (solderMetric (bothSolder pump (r.site t s j))) s (r.freq t s j)

end Front.Rake

namespace Null

/-- Window used for demodulation and pairing. -/
def dTime (R tc : ℝ) : Set ℝ := {t | |t - tc| ≤ 0.001 * R}

theorem isCompact_dTime (R tc : ℝ) : IsCompact (dTime R tc) := by
  rw [show dTime R tc = Metric.closedBall tc (0.001 * R) from rfl]
  exact isCompact_closedBall ..

/-- Enlarged window, for ray estimates. -/
def dWide (R tc : ℝ) : Set ℝ := {t | |t - tc| ≤ 0.003 * R}

theorem dTime_sub {R tc : ℝ} : dTime R tc ⊆ dWide R tc := by
  intro t ht
  change |t - tc| ≤ _ at ht ⊢
  linarith only [ht, abs_nonneg (t - tc)]

/-- Elementary estimates on moving labels, including the full covector. -/
structure GoodLabels [StagePt] (p R tc : ℝ) (r : Rake) : Prop
    extends r.Structured p R tc where
  speed (t t' : ℝ) (s j) :
    rad ((r.pos t s j).1 - (r.pos t' s j).1) ≤ 2 * |t - t'|
  pos_lip (t t' : ℝ) (s j) :
    dist (r.pos t s j) (r.pos t' s j) ≤ 2 * |t - t'|
  cov_neg (t : ℝ) (s j) : r.cov t (-s) j = -r.cov t s j
  time_cmp (t : ℝ) (s j) :
    -(s.val * r.cov t s j 0) ∈ Icc (0.9 * rad (r.freq t s j)) (1.1 * rad (r.freq t s j))
  cov_cmp (t : ℝ) (s j) : rad (r.cov t s j) ∈ Icc (rad (r.freq t s j)) (2 * rad (r.freq t s j))
  freq_lip {t t' : ℝ} (ht : |t - t'| ≤ 1) (s j) :
    rad (r.freq t s j - r.freq t' s j) ≤ 0.01 * rad (r.freq t s j) * |t - t'|
  cov_lip {t t' : ℝ} (ht : |t - t'| ≤ 1) (s j) :
    rad (r.cov t s j - r.cov t' s j) ≤ rad (r.freq t s j) * |t - t'|
  cov_cont (s j) : Continuous (fun t => r.cov t s j)

  freq_ne (t : ℝ) (s j) : r.freq t s j ≠ 0
  cov_ne (t : ℝ) (s j) : r.cov t s j ≠ 0
  cov_band {t : ℝ} (ht : t ∈ dWide R tc) (s j) :
    rad (r.cov t s j) ∈ Icc (p / 2 ^ 44) (2 ^ 46 * p)

class LabelAPI [Request] [Design] [Scene] [RakeData] [Stage] : Prop where
  labels {p R : Hy ℝ} (h : RakeScale p R) (tc : Hy ℝ) :
    Ev (GoodLabels p R tc (rake p R tc))

/-! ## Definitions of demodulation -/

abbrev Mail [RakePt] (p R tc : ℝ) (I : Type) :=
  ℝ → Sense → Fin (rake p R tc).n → Arr I

variable {I J : Type}

section
variable [RakePt] {p R tc : ℝ}

namespace Mail

def flat (b : Mail p R tc I) (t : ℝ) (s : Sense) :
    Arr (Fin (rake p R tc).n × I) :=
  fun j => b t s j.1 j.2

/-- ℓ² size of the amplitudes at one time and one sign. -/
def size (b : Mail p R tc I) (t : ℝ) (s : Sense) : ℝ :=
  wnorm 1 (b.flat t s)

/-- L² mass on the strip, summing over signs. -/
def mass (b : Mail p R tc I) : ℝ :=
  ∑ s, lpNorm (fun t => b.size t s) 2 (volume.restrict (dTime R tc))

/-- Cost of a time difference, on the overlap with a translated strip. -/
def jump (b : Mail p R tc I) (s : Sense) (d : ℝ) : ℝ :=
  lpNorm (fun t => wnorm 1 (b.flat (t + d) s - b.flat t s)) 2
    (volume.restrict {t : ℝ | t ∈ dTime R tc ∧ t + d ∈ dTime R tc})

variable [Period]

/-- Error for synthesis, in strip L². -/
def synthesis (b : Mail p R tc I) (x : CField I) (s : Sense) : ℝ :=
  lpNorm (fun t => wnorm 1
    (atTime x t - ((rake p R tc).readFiber t (fun _ => s))† (b.flat t s))) 2
    (volume.restrict (dTime R tc))

/-- Error for analysis. -/
def analysis (b : Mail p R tc I) (x : CField I) (s : Sense) : ℝ :=
  lpNorm (fun t => wnorm 1
    ((rake p R tc).readFiber t (fun _ => s) (atTime x t) - b.flat t s)) 2
    (volume.restrict (dTime R tc))

end Mail
end

abbrev HMail [RakeData] (p R tc : Hy ℝ) (I : Type) :=
  [UIdx] → Mail p R tc I

section
variable [Request] [Design] [Scene] [RakeData] [Fintype I]

/-- A branch for one sign. -/
structure DBranch (p R tc A : Hy ℝ) (x : Hy (CField I)) (b : HMail p R tc I)
    (s : Sense) : Prop where
  lit : Ev (Lit x)
  slice (t : Hy ℝ) : wnorm 1 (atTime x t) ≲[faint] A
  synthesis : b.synthesis x s ≲[faint] A / √p
  analysis : b.analysis x s ≲[faint] A / √p

/-- A field speaking through the frame at scale `p` with cost `A`.

* Global slice bound and mail bounds on the window.
* The field splits into two branches (for the two signs), where
  each branch can be both synthesized and analyzed, to the
  prescribed accuracy in L² on the window.

The mail is assigned independently of any split; a split need not
be unique. All bounds have subpower loss.
-/
structure Demod (p R tc A : Hy ℝ) (x : Hy (CField I)) (b : HMail p R tc I) : Prop where
  scale : RakeScale p R
  lit : Ev (Lit x)
  slice (t : Hy ℝ) : wnorm 1 (atTime x t) ≲[faint] A
  cont : Ev (ContinuousOn b (dTime R tc))

  size {t : Hy ℝ} (ht : Ev (t ∈ dTime R tc)) (s : Sense) :
    b.size t s ≲[faint] A
  jump (s : Sense) (d : Hy ℝ) :
    b.jump s d ≲[faint] A * √|d|
  branches : ∃ u v : Hy (CField I), Ev (x = u + v) ∧
    DBranch p R tc A u b .pos ∧ DBranch p R tc A v b .neg

end

/-- Strip restriction of the L² norm. -/
def dStrip [Period] (R tc : ℝ) (x : CField I) : ℝ :=
  lpNorm (fun t => wnorm 1 (atTime x t)) 2 (volume.restrict (dTime R tc))

/-- Strip restriction of the L² pairing of spatial slices. -/
def dPair [Period] (R tc : ℝ) (x y : CField I) : ℂ :=
  ∫ t in dTime R tc, pair (atTime x t) (atTime y t)

def DSupp [Period] (R tc : ℝ) (x : CField I) : Prop :=
  ∀ z, toFn x z ≠ 0 → arc z.1 tc ≤ 0.001 * R

section
variable [RakePt] {p R tc : ℝ} [Fintype I]

def dRead (b c : Mail p R tc I) : ℂ :=
  ∫ t in dTime R tc, ∑ s, ∑ j, star (b t s j) ⬝ᵥ c t s j

def dReadBi (b c : Mail p R tc I) : ℂ :=
  ∫ t in dTime R tc, ∑ s, ∑ j, b t s j ⬝ᵥ c t (-s) j

variable [StagePt]

/-- The mail is supported in a band (inside the strip). -/
def Mail.OnBand (b : Mail p R tc I) (w : ℝ) : Prop :=
  ∀ t ∈ dTime R tc, ∀ s j, b t s j ≠ 0 →
    rad ((rake p R tc).cov t s j) ∈ Icc (w / 2) (2 * w)

/-- Acting by a symbol on the amplitudes. -/
def carry (a : ESU → V 4 → Matrix J I ℂ) (b : Mail p R tc I) : Mail p R tc J :=
  fun t s j => a ((rake p R tc).site t s j) ((rake p R tc).cov t s j) *ᵥ b t s j

theorem Mail.OnBand.carry {b : Mail p R tc I} {w : ℝ} (h : b.OnBand w)
    (a : ESU → V 4 → Matrix J I ℂ) : (carry a b).OnBand w :=
  fun t ht s j hne => h t ht s j (fun hz => hne (by rw [Null.carry, hz, Matrix.mulVec_zero]))

end

open scoped Matrix.Norms.Elementwise

variable [Request] [Design] [Scene] [RakeData] [Stage]

section
variable [Fintype I] [Fintype J]

/-- Matrix multiplier with Lipschitz bound (in units of the window scale). -/
structure PatchLip (R C : Hy ℝ) (f : Hy (ESU → Matrix J I ℂ)) : Prop where
  per : Ev (Per f)
  bound (z : Hy ESU) : ‖f z‖ ≲[faint] C
  lip (y z : Hy ESU) : ‖f y - f z‖ ≲[faint] C * dist y z / R

end

class DemodAPI : Prop where
  mono {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    {A' : Hy ℝ} (h : A ≲[faint] A') :
    Demod p R tc A' x b

  congr {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    {y : Hy (CField I)} {c : HMail p R tc I}
    (he : Ev (x = y)) (hb : Ev (EqOn b c (dTime R tc))) :
    Demod p R tc A y c

  add {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    {y : Hy (CField I)} {c : HMail p R tc I} (hy : Demod p R tc A y c) :
    Demod p R tc A (x + y) (b + c)

  sub {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    {y : Hy (CField I)} {c : HMail p R tc I} (hy : Demod p R tc A y c) :
    Demod p R tc A (x - y) (b - c)

  smul {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    (c : Hy ℂ) : Demod p R tc (‖c‖ * A) (c • x) (c • b)

  of_small {I : Type} [Fintype I] {p R tc A : Hy ℝ} {x : Hy (CField I)}
    (h : RakeScale p R) (hl : Ev (Lit x))
    (hs : ∀ t : Hy ℝ, wnorm 1 (atTime x t) ≲[faint] A)
    (hd : dStrip R tc x ≲[faint] A / √p) :
    Demod p R tc A x 0

  bound {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b) :
    dStrip R tc x ≲[faint] b.mass + |A| / √p

  small {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    (hb : Ev (EqOn b 0 (dTime R tc))) :
    dStrip R tc x ≲[faint] A / √p

  bar {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b) :
    Demod p R tc A (barOp x) (fun t s j => star (b t (-s) j))

  multiplier {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    {J : Type} [Fintype J] {C : Hy ℝ} {f : Hy (ESU → Matrix J I ℂ)}
    (h : PatchLip R C f) :
    Demod p R tc (C * A) (matrixOp f x) (carry (fun z _ => f z) b)

  snap {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    {J : Type} [Fintype J] {q r C : Hy ℝ} {O : Hy (COp I J)} {a : Hy (Page.cyl.Sym I J)}
    (h : Snap .cyl faint C q r 128 1 O a)
    (hC : Ev (0 ≤ C)) (hq : Ev (1 ≤ q)) (hr : Ev (1 ≤ r)) (hrq : r ≲[faint] q)
    (hpq : p ≲[faint] q) :
    Demod p R tc ((1 + r * R) * C * A) (O x) (carry (fun z ξ => a z (q⁻¹ • ξ)) b)

  /-- Pairing on the window, in terms of the two sets of amplitudes. -/
  pair_est {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    {B : Hy ℝ} {y : Hy (CField I)} {c : HMail p R tc I} (hy : Demod p R tc B y c) :
    ‖dPair R tc x y - dRead b c‖ ≲[faint] A * B * √(R / p)

  pair_bi {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    {B : Hy ℝ} {y : Hy (CField I)} {c : HMail p R tc I} (hy : Demod p R tc B y c) :
    ‖dPair R tc (barOp x) y - dReadBi b c‖ ≲[faint] A * B * √(R / p)

  /-- Off-diagonal case (different frames, with frequency gap). -/
  pair_gap {I : Type} [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    {q B : Hy ℝ} {y : Hy (CField I)} {c : HMail q R tc I} (hy : Demod q R tc B y c)
    (hb : Ev (b.OnBand p)) (hc : Ev (c.OnBand q))
    (gap : Ev (8 * p ≤ q ∨ 8 * q ≤ p)) :
    (‖dPair R tc x y‖ ≲[faint] A * B * √(R / min p q)) ∧
      (‖dPair R tc (barOp x) y‖ ≲[faint] A * B * √(R / min p q))

namespace Demod
export DemodAPI (mono congr add sub smul of_small bound small bar multiplier snap
  pair_est pair_bi pair_gap)
end Demod

end Null

namespace Null

variable {I J : Type} [Fintype I] [Fintype J] [Period] [BaseAPI] [TimeAPI]
  {x y : CField I}

namespace Lit

theorem slice_pair (hx : Lit x) (hy : Lit y) (t : ℝ) :
    pair (atTime x t) (atTime y t) =
      ∫ q, star (toFn x (t,q)) ⬝ᵥ toFn y (t,q) ∂area3 :=
  (hx.slice t).pair_eq (hy.slice t)

theorem continuous_slice_pair (hx : Lit x) (hy : Lit y) :
    Continuous fun t => pair (atTime x t) (atTime y t) := by
  have hc : Continuous (Function.uncurry fun t q =>
      star (toFn x (t,q)) ⬝ᵥ toFn y (t,q)) :=
    hx.cont.star.dotProduct hy.cont
  simp_rw [hx.slice_pair hy]
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := area3) hc isCompact_univ

theorem continuous_slice (hx : Lit x) :
    Continuous fun t => wnorm 1 (atTime x t) := by
  apply (Complex.continuous_re.comp (hx.continuous_slice_pair hx)).sqrt.congr
  intro t
  simp only [Function.comp_apply, (hx.slice t).fits.pair_self, Complex.ofReal_re,
    Real.sqrt_sq (wnorm_nonneg ..)]

theorem per_slice_pair (hx : Lit x) (hy : Lit y) :
    Function.Periodic (fun t => pair (atTime x t) (atTime y t)) Period.len := by
  intro t
  have he (w : CField I) (q : S3) : toFn w (t + Period.len,q) = toFn w (t,q) :=
    toFn_per w (t,q)
  simp only [hx.slice_pair hy, he]

theorem dPair_self (hx : Lit x) (R tc : ℝ) :
    dPair R tc x x = ↑(dStrip R tc x ^ 2) := by
  simp only [dPair, dStrip, (hx.slice _).fits.pair_self,
    integral_complex_ofReal]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hx.continuous_slice.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (wnorm_nonneg ..),
    Real.rpow_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

private theorem pair_center (hx : Lit x) (hy : Lit y) (tc : ℝ) :
    pair x y = ∫ t in Ioo (tc - Period.len / 2) (tc + Period.len / 2),
      pair (atTime x t) (atTime y t) := by
  rw [pair_eq_atTime_one hx.fits hy.fits, ← time_integral (hx.per_slice_pair hy)
    ((memLp_timeVol (hx.continuous_slice_pair hy)).integrable le_rfl) (tc - Period.len / 2),
    intervalIntegral.integral_of_le (le_add_of_nonneg_right Period.len_pos.le),
    integral_Ioc_eq_integral_Ioo,
    show tc - Period.len / 2 + Period.len = tc + Period.len / 2 by ring]

omit [BaseAPI] [TimeAPI] in
private theorem dTime_sub_center {R tc : ℝ} (hR : R ≤ 1) :
    dTime R tc ⊆ Ioo (tc - Period.len / 2) (tc + Period.len / 2) := by
  have h : 0.001 * R < Period.len / 2 := by
    rw [Period.len]
    linarith only [hR, Period.valid,
      mul_le_mul_of_nonneg_right Real.two_le_pi Period.rad_pos.le]
  intro t ht
  have h' : |t - tc| < Period.len / 2 := lt_of_le_of_lt ht h
  rw [abs_sub_lt_iff] at h'
  exact ⟨sub_lt_comm.mp h'.2, sub_lt_iff_lt_add'.mp h'.1⟩

theorem dPair_eq (hx : Lit x) (hy : Lit y) {R tc : ℝ} (hR : R ≤ 1)
    (hs : DSupp R tc x ∨ DSupp R tc y) : dPair R tc x y = pair x y := by
  symm
  rw [hx.pair_center hy tc]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo (dTime_sub_center hR)
  rintro t ⟨hin,hout⟩
  have ht : |t - tc| < Period.len / 2 :=
    abs_sub_lt_iff.mpr ⟨sub_lt_iff_lt_add'.mpr hin.2, sub_lt_comm.mp hin.1⟩
  have hz (z : CField I) (h : DSupp R tc z) (q : S3) : toFn z (t,q) = 0 := by
    by_contra hn
    apply hout
    change |t - tc| ≤ _
    simpa only [arc, fold_self ht] using h (t,q) hn
  rw [hx.slice_pair hy]
  rcases hs with h | h
  · simp only [hz x h, star_zero, zero_dotProduct, integral_zero]
  · simp only [hz y h, dotProduct_zero, integral_zero]

end Lit

omit [BaseAPI] [TimeAPI] [Fintype I] in
theorem dStrip_nonneg (R tc : ℝ) (x : CField I) : 0 ≤ dStrip R tc x := lpNorm_nonneg

theorem Lit.dStrip_eq (hx : Lit x) {R tc : ℝ} (hR : R ≤ 1) (hs : DSupp R tc x) :
    dStrip R tc x = wnorm 1 x := by
  apply (sq_eq_sq₀ (dStrip_nonneg ..) (wnorm_nonneg ..)).mp
  apply Complex.ofReal_injective
  rw [← hx.dPair_self, hx.dPair_eq hx hR (.inl hs), hx.fits.pair_self]

theorem Lit.dStrip_sq (hx : Lit x) (R tc : ℝ) :
    dStrip R tc x ^ 2 = ∫ t in dTime R tc, wnorm 1 (atTime x t) ^ 2 := by
  apply Complex.ofReal_injective
  rw [← hx.dPair_self, dPair]
  simp only [(hx.slice _).fits.pair_self, integral_complex_ofReal]

theorem Lit.dStrip_le (hx : Lit x) {R tc : ℝ} (hR : R ≤ 1) :
    dStrip R tc x ≤ wnorm 1 x := by
  apply (sq_le_sq₀ (dStrip_nonneg ..) (wnorm_nonneg ..)).mp
  have hw := hx.pair_center hx tc
  simp only [hx.fits.pair_self, (hx.slice _).fits.pair_self, integral_complex_ofReal,
    Complex.ofReal_inj] at hw
  rw [hw, hx.dStrip_sq]
  exact setIntegral_mono_set
    ((hx.continuous_slice.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (.of_forall fun _ => sq_nonneg _)
    (.of_forall (fun _ h => Lit.dTime_sub_center hR h))

omit [TimeAPI] in
theorem Lit.bar (hx : Lit x) : Lit (barOp x) :=
  ⟨hx.rep.bar.fits, by rw [funext (toFn_barOp hx.fits)]; exact hx.cont.star⟩

omit [TimeAPI] in
theorem DSupp.bar {R tc : ℝ} (hs : DSupp R tc x) (hx : Lit x) :
    DSupp R tc (barOp x) :=
  fun z h => hs z fun e => h (by rw [toFn_barOp hx.fits, e, star_zero])

theorem Lit.slice_pair_bi (hx : Lit x) (hy : Lit y) (t : ℝ) :
    pair (atTime (barOp x) t) (atTime y t) =
      ∫ q, toFn x (t,q) ⬝ᵥ toFn y (t,q) ∂area3 := by
  rw [hx.bar.slice_pair hy]
  simp only [toFn_barOp hx.fits, star_star]

end Null

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
