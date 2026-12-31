module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Pulse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCarvePayload
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDensity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Kernel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Device -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcAttain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSlopeParam -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Detector pulse gain extraction ([V] K6.3–4)

Use the quartet kernel from the device formula to build inputs
for the controller. Given local polarization data (Stereo pairs) in a
neighborhood of the detector and a time of interest, we produce
pulses with near rank-one effect on angular phase profiles (`tune`).
Its strength can be set freely; it has a universal sign; we can
approach it with only subpower expenses. Here and throughout, the
operator is tested in *weak form on a fixed normed space* whose
elements are read as angular profiles via a given functional field.

* `mixed`, `Channel.Shell.mixed_gap`: mixed divided differences and
  rectangle geometry. These handle the singular denominator uniformly.
* `Scene.effect`: start with smooth light (plane amplitude) at
  all times and angles, circular and of fixed intensity locally.
  Inserting an angular window, obtain a smooth time-dependent pulse
  operator as a Banach-valued integral.
* `Aperture`: a two-spot window. The quartet law picks up material
  from the spots on resonance. Upper bound for total mass;
  lower bound for difference-channel cross mass.
* `Image.promising`: analysis at shrinking widths δ. The leading gain
  scales like δ⁶ times cross mass. Obtain its coefficient and control
  errors first on individual quartets; then integrate to the required
  rank-one asymptotic for the pulse operator.
* `Scene.aim`: time modulation. Thus one can produce ordinary
  time-localized pulses of the desired effect to arbitrary accuracy.
* `Scene.exists_realized`, `Scene.pulse_of_window`: extend the local
  Stereo data and make such a scene whose pulses really can be obtained
  using given input polarizations with profile coefficients.
* `Scene.tune`: by saturation, infinitesimally short pulses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
noncomputable section

-- begin internal

section
open scoped Est
open ER Set Filter Topology MeasureTheory
open scoped Real Accelerate FastAdditive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Help typeclass inference here, in particular on nested spaces of
-- operators; as with Accelerate, give a preferred instance path via
-- NormedAddCommGroup.

set_option maxSynthPendingDepth 3
local instance (priority := 2000) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance (priority := 2000) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance

/-! ### Mixed divided differences -/

/-- Divided difference on one edge (from `a-r` to `a`). -/
def chord (f : X 3 → E) (r a : X 3) : X 3 →L[ℝ] E :=
  slopeMap f (a, -r)

def mixed (f : X 3 → E) (z : X 3 × X 3 × X 3) : X 3 →L[ℝ] X 3 →L[ℝ] E :=
  chord (chord f z.2.2) z.2.1 z.1

section
variable [CompleteSpace E] {f : X 3 → E}

lemma chord_zero : chord f 0 = fderiv ℝ f := by
  funext a
  simp [chord, slopeMap_zero]

lemma chord_eq (hf : ∀ a, CAt 1 f a) (r a) :
    chord f r a r = f a - f (a - r) := by
  have h := slopeMap_apply (f := f) (x := a) (u := -r) fun _ _ => hf _
  rw [map_neg] at h
  exact neg_inj.mp (by simpa [chord, sub_eq_add_neg] using h)

lemma chord_reg (hf : ∀ a, CAt 3 f a) z :
    CAt 2 (Function.uncurry (chord f)) z := by
  have h : CAt 2 (slopeMap f) (z.2, -z.1) :=
    contDiffAt_slopeMap fun _ _ => hf _
  exact h.comp z (f := fun w : X 3 × X 3 => (w.2, -w.1)) (by fun_prop)

lemma mixed_reg (hf : ∀ a, CAt 3 f a) z : CAt 1 (mixed f) z := by
  let shift : X 3 × X 3 × X 3 → X 3 × X 3 × X 3 := fun z => (z.2.2, z.1, -z.2.1)
  have h : CAt 1 (fun w => slopeMap (chord f w.1) w.2) (shift z) :=
    contDiffAt_slopeMap_param fun _ _ => chord_reg hf _
  exact h.comp z (f := shift) (by unfold shift; fun_prop)

lemma mixed_eq (hf : ∀ a, CAt 3 f a) (a y r) :
    mixed f (a, y, r) y r = (f a - f (a - r)) - (f (a - y) - f (a - y - r)) := by
  have hf₁ a : CAt 1 f a := (hf a).lower (by norm_num)
  have hc x : CAt 1 (chord f r) x :=
    ((chord_reg hf (r, x)).lower (by norm_num)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  change chord (chord f r) y a y r = _
  rw [chord_eq hc, sub_apply, chord_eq hf₁, chord_eq hf₁]

lemma mixed_test (s : Detector) : mixed f (s.d, 0, 0) s.b s.c = s.test f := by
  change chord (chord f 0) 0 s.d s.b s.c = _
  rw [chord_zero, chord_zero, Detector.test, iteratedFDeriv_two_apply]
  rfl

end

/-! ### Rectangle geometry

Write the signed gap at a resonant quartet as a mixed second
difference. At edge vectors Y,R (orthogonal by sphericity), the
singular denominator is controlled by R for minus, and by the
diagonal Y+R for plus.
-/

namespace Quad

abbrev a (q : Quad) : X 3 := q.l.1
abbrev b (q : Quad) : X 3 := q.l.2
abbrev c (q : Quad) : X 3 := q.r.1
abbrev d (q : Quad) : X 3 := q.r.2
def Y (q : Quad) := q.a - q.c

lemma back (q : Quad) : q.a - q.Y = q.c := sub_sub_cancel _ _

end Quad

namespace Channel

def side : Channel → Quad → Dir
  | plus, q => q.r.2
  | minus, q => q.l.2

def opposite : Channel → Quad → Dir
  | plus, q => q.l.2
  | minus, q => q.r.2

def R (i : Channel) (q : Quad) := q.a - (i.side q).val

lemma back (i : Channel) (q : Quad) : q.a - i.R q = (i.side q).val :=
  sub_sub_cancel _ _

-- Normalized by the denominator scale.

def normal (i : Channel) (q : Quad) := (sep q.l)⁻¹ • i.R q
def other (q : Quad) := (sep q.l)⁻¹ • q.Y

namespace Shell
variable {i : Channel} {q : Quad}

lemma denom_eq (h : i.Shell q) : i.denom q.w = -i.sign * sep q.l ^ 2 :=
  h.left ▸ denom_mom _ _

lemma positive (h : i.Shell q) : 0 < sep q.l := by
  refine lt_of_le_of_ne (len_nonneg _) fun e => ?_
  change 0 = sep q.l at e
  obtain ⟨h₁, h₂⟩ := h.radius
  have hx := h.denom_eq
  rw [← e] at hx
  cases i <;> norm_num [denom, k] at hx
  · nlinarith
  · simp [hx] at h₁

lemma corner (h : i.Shell q) : q.c - i.R q = (i.opposite q).val := by
  have e : q.a + i.sign • q.b = q.c + i.sign • q.d :=
    neg_inj.mp (h.left.trans h.right.symm)
  cases i
  · change q.c - (q.a - q.d) = q.b
    simp only [sign, one_smul] at e
    rw [sub_eq_iff_eq_add, ← add_sub_assoc, add_comm, e]
    abel
  · change q.c - (q.a - q.b) = q.d
    simp only [sign, neg_one_smul, ← sub_eq_add_neg] at e
    rw [e, sub_sub_cancel]

lemma bisect {x y : X 3} (hx : len x = 1) (hy : len (x - y) = 1) :
    x ⬝ᵥ y = len y ^ 2 / 2 := by
  have e : len (x - y) ^ 2 = len x ^ 2 := by rw [hx, hy]
  simp only [len_sq_dot, sub_dotProduct, dotProduct_sub, dotProduct_comm y x] at *
  linarith

lemma perpendicular (h : i.Shell q) : q.Y ⬝ᵥ i.R q = 0 := by
  rw [Quad.Y, sub_dotProduct,
    bisect (len_dir q.l.1) (by rw [back, len_dir]),
    bisect (len_dir q.r.1) (by rw [h.corner, len_dir]), sub_self]

lemma diagonal (h : plus.Shell q) :
    len q.Y ^ 2 + len (plus.R q) ^ 2 = sep q.l ^ 2 := by
  have he : q.a - q.b = q.Y + plus.R q := by
    have e : q.c - plus.R q = q.b := h.corner
    rw [Quad.Y, ← e]
    abel
  change _ = len (q.a - q.b) ^ 2
  rw [he]
  simp only [len_sq_dot, add_dotProduct, dotProduct_add,
    dotProduct_comm _ q.Y, h.perpendicular]
  ring

lemma mixed_gap (h : i.Shell q) [CompleteSpace E] {f : X 3 → E}
    (hf : ∀ x, CAt 3 f x) :
    mixed f (q.a, q.Y, i.R q) q.Y (i.R q) = i.gap f q := by
  rw [mixed_eq hf, q.back, back, h.corner]
  cases i <;> simp only [gap, phase, sign, one_smul, neg_one_smul,
    side, opposite, Quad.a, Quad.c] <;> abel

lemma unit_bound (h : i.Shell q) {x : X 3} (hx : len x ≤ sep q.l) : ‖(sep q.l)⁻¹ • x‖ ≤ 1 := by
  apply (norm_le_len _).trans
  rwa [len_smul, abs_inv, abs_of_pos h.positive, inv_mul_le_iff₀ h.positive, mul_one]

lemma normal_bound (h : i.Shell q) : ‖i.normal q‖ ≤ 1 := by
  unfold normal
  apply h.unit_bound
  cases i
  · nlinarith [h.diagonal, h.positive]
  · exact le_rfl

lemma other_bound (h : plus.Shell q) : ‖other q‖ ≤ 1 := by
  unfold other
  apply h.unit_bound
  nlinarith [h.diagonal, h.positive]

lemma normal_unit (h : minus.Shell q) : len (minus.normal q) = 1 := by
  rw [normal, len_smul, abs_inv, abs_of_pos h.positive]
  exact inv_mul_cancel₀ h.positive.ne'

lemma normal_perp (h : i.Shell q) : q.Y ⬝ᵥ i.normal q = 0 := by
  rw [normal, dotProduct_smul, h.perpendicular, smul_zero]

lemma tangent (h : minus.Shell q) : q.a ⬝ᵥ minus.normal q = len (minus.R q) / 2 := by
  rw [normal, dotProduct_smul,
    bisect (len_dir q.l.1) (by rw [back, len_dir]), smul_eq_mul]
  change (sep q.l)⁻¹ * (sep q.l ^ 2 / 2) = sep q.l / 2
  have := h.positive
  field_simp

end Shell
end Channel

section Abstract
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Smooth operator

Consider smooth metric data `g`, incident light `H`; fixed detector `s`
and target time `t₀`. Package with test data in an abstract `Scene`.
We work over Banach spaces: `read` is the test field, with a continuous
bilinear form for pairing it against itself. Ultimately this field will
take values in functionals on a normed space; the pairing outputs the
bilinear form that is their tensor product.

The operator `effect` is built as in the device formula with an angular
mask B inserted as a scalar multiplier of the light. In its integral
formula `slope` (the gap divided by separation) has absorbed the singular
denominator; the `numerator` is smooth. This gives integrability and
smooth dependence on time. Evaluating on two tests (here, more generally,
scalarizing compatibly with the pairing) recovers the device formula.
-/

structure Scene (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  s : Detector
  t₀ : ℝ
  g : ℝ → Ten ℝ
  H : ℝ → X 3 → Ten ℂ
  read : X 3 → E
  pair : E →L[ℝ] E →L[ℝ] F
  good : s.Good
  tem t : Temporal (unpack (g t))
  metric : COn ⊤ g univ
  smooth : COn ⊤ (Function.uncurry H) univ
  reg : COn 3 read univ
  lit : ∀ᶠ x in 𝓝 (t₀, s.d), x.2 ∈ shell 3 → Lit (g x.1) x.2 (H x.1 x.2)

open Channel

abbrev FourPoints := (X 3 × X 3) × (X 3 × X 3)

def Quad.points (q : Quad) : FourPoints := ((q.a, q.b), (q.c, q.d))

namespace Scene
variable (S : Scene E F)

def outer (x : E) : F := S.pair x x

lemma outer_scale (x : E) (r : ℝ) : S.outer (r • x) = r ^ 2 • S.outer x := by
  unfold outer
  rw [map_smul, map_smul, smul_apply, smul_smul, sq]

def ray (t : ℝ) (d : X 3) := light (S.g t) d (S.H t d)

def numerator (i : Channel) (t : ℝ) (p : FourPoints) : ℝ :=
  let a := S.ray t p.1.1
  let b := S.ray t p.1.2
  let c := S.ray t p.2.1
  let d := S.ray t p.2.2
  len (p.1.1 - p.1.2) ^ 2 * i.soft (S.g t) a b c d + i.sign * i.hard (S.g t) a b c d

def response (i : Channel) (q : Quad) :=
  mixed S.read (q.a, q.Y, i.R q)

def slope (i : Channel) (q : Quad) : E :=
  S.response i q q.Y (i.normal q)

def flash (i : Channel) (t : ℝ) (q : Quad) : F :=
  S.numerator i t q.points • S.outer (S.slope i q)

def field (B : Dir → ℝ) (i : Channel) (t : ℝ) (q : Quad) : F :=
  patch B B q • S.flash i t q

def stream (B : Dir → ℝ) (i : Channel) : ℝ → F :=
  fun t => ∫ q, S.field B i t q ∂i.quart

def effect (B : Dir → ℝ) : ℝ → F :=
  fun t => ∑ i, i.mult • factor • S.stream B i t

lemma numerator_reg (i : Channel) x :
    CAt ⊤ (Function.uncurry (S.numerator i)) x := by
  have hg : CAt ⊤ (fun z => S.g z.1) x :=
    CAt.thenPost contDiffAt_fst (S.metric _ trivial)
  have h {d : ℝ × FourPoints → X 3} (hd : CAt ⊤ d x) :
      CAt ⊤ (fun z => S.ray z.1 (d z)) x :=
    light_reg hg (S.tem _) hd ((S.smooth _ trivial).comp _ (contDiffAt_fst.prodMk hd))
  have ha := h (d := fun z => z.2.1.1) (by est)
  have hb := h (d := fun z => z.2.1.2) (by est)
  have hc := h (d := fun z => z.2.2.1) (by est)
  have hd := h (d := fun z => z.2.2.2) (by est)
  have hl : CAt ⊤ (fun z => len (z.2.1.1 - z.2.1.2)^2) x := by
    simp only [len_sq_dot]
    unfold dotProduct
    est
  exact (hl.mul (i.soft_reg hg (S.tem _) ha hb hc hd)).add
    (contDiffAt_const.mul (i.hard_reg hg (S.tem _) ha hb hc hd))

lemma compact_lift [CompleteSpace E]
    {Q Z Y : Type} [MeasurableSpace Q] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ : Measure Q} [IsFiniteMeasure μ]
    {A : Set Z} (hA : IsCompact A) {p : Q → Z} (hp : Measurable p)
    (hs : ∀ᵐ q ∂μ, p q ∈ A) {b : Z → Y} (hb : Continuous b)
    {f : ℝ → Y → E} (hf : ∀ x, CAt ⊤ (Function.uncurry f) x) (t : ℝ) :
    Integrable (fun q => f t (b (p q))) μ ∧ CAt ⊤ (fun t => ∫ q, f t (b (p q)) ∂μ) t := by
  borelize Y
  have hm := hb.measurable.comp hp
  let ν := μ.map (b ∘ p)
  have hν : ∀ᵐ y ∂ν, y ∈ b '' A :=
    (ae_map_iff hm.aemeasurable (hA.image hb).measurableSet).mpr
      (hs.mono fun q h => ⟨p q, h, rfl⟩)
  have hj t : IntJet ⊤ ν f t :=
    intJet_compact_measure (hA.image hb) hν fun _ _ => hf _
  have hi t : Integrable (f t) ν := (hj t).int [] le_top
  refine ⟨(hi t).comp_measurable hm, ?_⟩
  have eq : (fun t => ∫ y, f t y ∂ν) = (fun t => ∫ q, f t (b (p q)) ∂μ) :=
    funext fun t => integral_map hm.aemeasurable (hi t).aestronglyMeasurable
  rw [← eq]
  exact (hj t).reg

section
variable [CompleteSpace E] [CompleteSpace F]

-- Enlarge the quartet space to treat the normalized edge as independent.
-- Thus all non-smooth dependencies are via a time-independent map into
-- a compact set. We can integrate against the fixed pushforward measure.

lemma stream_reg {B} (hB : Continuous B) (i : Channel) t :
    Integrable (S.field B i t) i.quart ∧ CAt ⊤ (S.stream B i) t := by
  let p (q : Quad) := (q, i.normal q)
  let b (z : Quad × X 3) :=
    (z.1.points, patch B B z.1, S.outer (S.response i z.1 z.1.Y z.2))
  let f t (z : FourPoints × ℝ × F) := z.2.1 • S.numerator i t z.1 • z.2.2
  have hR : Continuous i.R := by
    cases i <;> unfold R Quad.a side Quad.l Quad.r <;> fun_prop
  refine compact_lift (p := p) (b := b) (f := f) (μ := i.quart)
    (((isCompact_closedBall (0 : X 3) 2).prod isCompact_univ).prod
      (isCompact_closedBall (0 : X 3) 1)) ?_ ?_ ?_ ?_ t
  · unfold p normal sep Quad.l
    fun_prop
  · exact i.ae_shell.mono fun q h =>
      ⟨⟨mem_closedBall_zero_iff.mpr ((norm_le_len _).trans h.radius.2.le), trivial⟩,
        mem_closedBall_zero_iff.mpr h.normal_bound⟩
  · have hm : Continuous (mixed S.read) := continuous_iff_continuousAt.mpr fun _ =>
      (mixed_reg (fun _ => S.reg _ trivial) _).continuousAt
    have ho : Continuous S.outer := S.pair.continuous.clm_apply continuous_id
    unfold b response patch doublet Quad.Y Quad.points Quad.a Quad.b Quad.c Quad.d Quad.l Quad.r
    fun_prop
  · intro x
    have hn : CAt ⊤ (fun y => S.numerator i y.1 y.2.1) x :=
      (S.numerator_reg i _).comp x
        (f := fun y : ℝ × FourPoints × ℝ × F => (y.1, y.2.1))
        (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    exact contDiffAt_snd.snd.fst.smul (hn.smul contDiffAt_snd.snd.snd)

lemma effect_reg {B} (hB : Continuous B) : COn ⊤ (S.effect B) univ :=
  fun t _ => .sum fun i _ => ((S.stream_reg hB i t).2.const_smul factor).const_smul i.mult

end

variable {i : Channel} {q : Quad}

lemma slope_gap [CompleteSpace E] (h : i.Shell q) :
    S.slope i q = (sep q.l)⁻¹ • i.gap S.read q := by
  rw [slope, response, normal, map_smul,
    h.mixed_gap (fun _ => S.reg _ trivial)]

lemma slope_other : S.slope i q = S.response i q (other q) (i.R q) := by
  rw [slope, normal, other, map_smul, map_smul]; rfl

lemma numerator_eq (h : i.Shell q) t :
    S.numerator i t q.points = sep q.l ^ 2 *
      i.weak (S.g t) (dawn (S.g t) (S.H t)) q := by
  suffices ∀ a b, sep q.l ^ 2 * a + i.sign * b =
      sep q.l ^ 2 * (a - b / i.denom q.w) from this _ _
  intro a b
  rw [h.denom_eq]
  have := h.positive
  cases i <;> simp only [sign] <;> field_simp <;> ring

section Test
variable [CompleteSpace E] (x y : E →L[ℝ] ℝ) (L : F →L[ℝ] ℝ)
  (hL : ∀ z, L (S.outer z) = x z * y z)

lemma slope_apply (h : i.Shell q) :
    x (S.slope i q) = (sep q.l)⁻¹ * i.gap (x ∘ S.read) q := by
  rw [S.slope_gap h, map_smul]
  simp [gap, phase, smul_eq_mul]

include hL
lemma field_test (h : i.Shell q) t (B : Dir → ℝ) {H : Low.Amp}
    (hH : ∀ d : Dir, H d = B d • S.H t d) :
    L (S.field B i t q) =
      fee (S.g t) (dawn (S.g t) H) (x ∘ S.read) (y ∘ S.read) i q := by
  rw [field, flash, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hL]
  rw [S.slope_apply x h, S.slope_apply y h, S.numerator_eq h, fee,
    dawn_scale _ _ _ _ hH, i.weak_scale]
  have := h.positive
  field_simp

lemma effect_test [CompleteSpace F] {B : Dir → ℝ} (hB : Continuous B)
    (t : ℝ) {H : Low.Amp} (hH : ∀ d : Dir, H d = B d • S.H t d) :
    L (S.effect B t) = law (S.g t) H (x ∘ S.read) (y ∘ S.read) := by
  rw [effect, law, tally, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, stream, ← L.integral_comp_comm (S.stream_reg hB i t).1,
    smul_eq_mul, smul_eq_mul,
    integral_congr_ae (i.ae_shell.mono fun q h => S.field_test x y L hL h t B hH)]

end Test

def target := S.outer (S.s.test S.read)

end Scene

/-! ### Two-spot aperture

The two-spot masking function (`both`) will qualify as a `Window`:
a smooth multiplier localized to the detector at width δ.
The spot centers are separated by δ along the detector b direction;
their radius λ is δ^8. Each spot has mass proportional to radius squared
(height law; for convenience we use a bump slightly hollowed at its
center). Total quartet mass through the aperture is at most order λ^4.
For the difference channel with a pair in one spot and the other pair
in the other spot (the cross portion), we also have a sufficient lower
bound of order λ^5. Here we rely on Fourier patch estimates.
-/

structure Window (s : Detector) (δ : ℝ) (W : X 3 → ℝ) : Prop where
  smooth : COn ⊤ W univ
  loc d : W d ≠ 0 → len (d - s.d) ≤ δ

def restrictDir (W : X 3 → ℝ) (d : Dir) := W d

namespace Aperture

def spot (r : ℝ) (u d : X 3) :=
  dutyBase (1 - 2 * len (d - u)^2 / r^2) ^ 4

def cap (r : ℝ) (u : X 3) := restrictDir (spot r u)

lemma spot_nonneg (r u d) : 0 ≤ spot r u d := by unfold spot; positivity

lemma spot_le (r u d) : spot r u d ≤ 1 :=
  pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

lemma spot_loc {r u d} (hr : 0 < r) (hd : spot r u d ≠ 0) :
    len (d - u) ≤ r := by
  by_contra! gt
  apply hd
  rw [spot, dutyBase_zero, zero_pow (by decide)]
  apply lt_of_lt_of_le _ (neg_le_abs _)
  rw [neg_sub, lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  nlinarith

lemma spot_reg (r u d) : CAt ⊤ (spot r u) d := by
  unfold spot
  simp only [len_sq_dot, dotProduct]
  est
  exact dutyBase_smooth.contDiffAt

lemma cap_cont (r u) : Continuous (cap r u) :=
  (continuous_iff_continuousAt.mpr fun _ => (spot_reg r u _).continuousAt).comp
    continuous_subtype_val

def kernelWeight := 2 * π * dutyMass / 4

lemma kernelWeight_pos : 0 < kernelWeight :=
  div_pos (mul_pos (by positivity) dutyMass_pos) (by norm_num)

lemma cap_mass {u : X 3} (hu : u ∈ shell 3) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∫ d, cap r u d ∂solid = kernelWeight * r^2 := by
  let c := 4 / r^2
  have hc : 1 < c := by
    unfold c
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  let f t := dutyBase t ^ 4
  let g t := f (c * t + (1 - c))
  have hg : Continuous g :=
    (dutyBase_smooth.continuous.pow 4).comp (by fun_prop)
  have e d : cap r u d = g (u ⬝ᵥ d.val) := by
    change f _ = f _
    apply congrArg f
    rw [len_sq_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm d.val u,
      ← len_sq_dot d.val, ← len_sq_dot u, len_of_mem_shell hu, len_dir]
    unfold c
    ring
  have hg' : Continuous (fun d => g (u ⬝ᵥ d)) := hg.comp (by fun_prop)
  simp_rw [e]
  rw [← integral_map solid_val.measurable.aemeasurable hg'.aestronglyMeasurable, solid_val.map_eq,
    integral_height hu ((hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  unfold g
  rw [intervalIntegral.integral_comp_mul_add f (by linarith),
    show c * 1 + (1 - c) = 1 by ring,
    intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · change _ * (c⁻¹ * dutyMass) = _
    unfold c kernelWeight
    rw [inv_div]
    ring
  · intro t ht
    unfold f
    rw [dutyBase_zero, zero_pow (by decide)]
    by_contra! he
    exact ht ⟨by linarith [(abs_le.mp he).1], (abs_le.mp he).2⟩

def radius (δ : ℝ) := δ ^ 8

def pole (s : Detector) (δ α : ℝ) :=
  Real.sqrt (1 - δ^2/4) • s.d + (α * δ/2) • s.b

def seed (s : Detector) (δ α : ℝ) := cap (radius δ) (pole s δ α)

def both (s : Detector) (δ : ℝ) :=
  spot (radius δ) (pole s δ 1) + spot (radius δ) (pole s δ (-1))

def mask (s : Detector) (δ : ℝ) := restrictDir (both s δ)

lemma seed_nonneg (s δ α d) : 0 ≤ seed s δ α d := spot_nonneg ..

lemma mask_nonneg (s δ d) : 0 ≤ mask s δ d :=
  add_nonneg (seed_nonneg s δ 1 d) (seed_nonneg s δ (-1) d)

lemma mask_le (s δ d) : mask s δ d ≤ 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  exact add_le_add (spot_le ..) (spot_le ..)

lemma seed_cont (s δ α) : Continuous (seed s δ α) := cap_cont _ _

lemma mask_cont (s δ) : Continuous (mask s δ) :=
  (seed_cont s δ 1).add (seed_cont s δ (-1))

lemma pole_sub (s δ α) : pole s δ α - pole s δ (-α) = (α * δ) • s.b := by
  unfold pole
  module

structure Tiny (s : Detector) (δ : ℝ) : Prop where
  good : s.Good
  pos : 0 < δ
  small : δ ≤ 1/8

variable {s : Detector} {δ α : ℝ}

namespace Tiny

lemma radius_pos (h : Tiny s δ) : 0 < radius δ :=
  pow_pos h.pos _

lemma radius_le (h : Tiny s δ) : radius δ ≤ δ / 8 := by
  apply (pow_le_pow_of_le_one h.pos.le (by linarith [h.small]) (m := 2)
    (n := 8) (by decide)).trans
  nlinarith [h.pos, h.small]

lemma pole_unit (h : Tiny s δ) (ha : |α| = 1) : pole s δ α ∈ shell 3 := by
  rw [mem_shell, ← sq_eq_sq₀ (len_nonneg _) zero_le_one, len_sq_dot]
  simp only [pole, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_comm s.b s.d, h.good.db, smul_eq_mul, ← len_sq_dot,
    len_of_mem_shell h.good.b, len_of_mem_shell h.good.d]
  have hroot := Real.sq_sqrt (show 0 ≤ 1 - δ^2/4 by nlinarith [h.pos, h.small])
  have ha2 : α ^ 2 = 1 := by rw [← sq_abs, ha, one_pow]
  linear_combination hroot + δ^2/4 * ha2

lemma pole_dist (h : Tiny s δ) (ha : |α| = 1) :
    len (pole s δ α - s.d) ≤ δ * 3 / 4 := by
  apply (sq_le_sq₀ (len_nonneg _) (by have := h.pos; positivity)).mp
  rw [len_sq_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dot_of_mem_shell (h.pole_unit ha), dot_of_mem_shell h.good.d,
    dotProduct_comm (pole s δ α), pole, dotProduct_add, dotProduct_smul, dotProduct_smul,
    h.good.db, dot_of_mem_shell h.good.d, smul_zero, add_zero, smul_eq_mul, mul_one]
  have : 1 - δ^2/4 ≤ Real.sqrt (1 - δ^2/4) :=
    Real.le_sqrt_self_iff.mpr (sub_le_self _ (by positivity))
  linarith only [this, sq_nonneg δ]

lemma choose (h : Tiny s δ) {d} (hd : both s δ d ≠ 0) :
    ∃ α, |α| = 1 ∧ len (d - pole s δ α) ≤ radius δ := by
  by_cases he : spot (radius δ) (pole s δ 1) d = 0
  · refine ⟨-1, by norm_num, spot_loc h.radius_pos ?_⟩
    simpa [both, he] using hd
  · exact ⟨1, abs_one, spot_loc h.radius_pos he⟩

lemma loc (h : Tiny s δ) {d} (hd : both s δ d ≠ 0) : len (d - s.d) ≤ δ := by
  obtain ⟨α, ha, he⟩ := h.choose hd
  rw [← sub_add_sub_cancel d (pole s δ α) s.d]
  apply (len_add_le _ _).trans
  linarith [h.pole_dist ha, h.radius_le, h.pos]

lemma window (h : Tiny s δ) : Window s δ (both s δ) :=
  ⟨fun _ _ => (spot_reg _ _ _).add (spot_reg _ _ _), fun _ => h.loc⟩

lemma long_pair (h : Tiny s δ) (ha : |α| = 1)
    {d e} (hd : len (d - pole s δ α) ≤ radius δ)
    (he : len (e - pole s δ (-α)) ≤ radius δ) :
    δ/2 < len (d - e) ∧ len (d - e - (α * δ) • s.b) ≤ 2 * radius δ := by
  have eq : len (d - e - (α * δ) • s.b) ≤ 2 * radius δ := by
    rw [← pole_sub, sub_sub_sub_comm]
    exact (len_sub_le _ _).trans (by linarith)
  refine ⟨?_, eq⟩
  have l := len_sub_le (d - e) (d - e - (α * δ) • s.b)
  rw [sub_sub_cancel, len_smul, len_of_mem_shell h.good.b, abs_mul, ha,
    abs_of_pos h.pos] at l
  linarith [h.radius_le, h.pos]

lemma alternatives (h : Tiny s δ) {d e}
    (hd : both s δ d ≠ 0) (he : both s δ e ≠ 0) :
    (len (d - e) ≤ δ/2 ∧ len (d - e) ≤ 2 * radius δ) ∨
    (δ/2 < len (d - e) ∧ ∃ α, |α| = 1 ∧
      len (d - e - (α * δ) • s.b) ≤ 2 * radius δ) := by
  obtain ⟨α, ha, hx⟩ := h.choose hd
  obtain ⟨β, hb, hy⟩ := h.choose he
  rcases abs_eq_abs.mp (hb.trans ha.symm) with h' | h' <;> subst β
  · have l := len_sub_le (d - pole s δ α) (e - pole s δ α)
    rw [sub_sub_sub_cancel_right] at l
    left; constructor <;> linarith [h.radius_le, h.pos]
  · obtain ⟨hlt, hlen⟩ := h.long_pair ha hx hy
    exact .inr ⟨hlt, α, ha, hlen⟩

lemma seed_mass (h : Tiny s δ) (ha : |α| = 1) :
    ∫ d, seed s δ α d ∂solid = kernelWeight * (radius δ)^2 :=
  cap_mass (h.pole_unit ha) h.radius_pos (by linarith [h.radius_le, h.small])

lemma total (h : Tiny s δ) :
    ∫ d, mask s δ d ∂solid = 2 * (kernelWeight * (radius δ)^2) := by
  have hi α : Integrable (seed s δ α) solid :=
    (seed_cont _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  change ∫ d, seed s δ 1 d + seed s δ (-1) d ∂solid = _
  rw [integral_add (hi _) (hi _), h.seed_mass abs_one,
    h.seed_mass (by norm_num), two_mul]

end Tiny

def allFour (s δ) := patch (mask s δ) (mask s δ)

def Cross (i : Channel) (δ : ℝ) (q : Quad) := i = minus ∧ δ/2 < len q.Y

def marked (s δ i) := {q | Cross i δ q}.indicator (allFour s δ)

def totalMass (s : Detector) (δ : ℝ) (i : Channel) :=
  ∫ q, allFour s δ q ∂i.quart

def crossMass (s : Detector) (δ : ℝ) (i : Channel) :=
  ∫ q, marked s δ i q ∂i.quart

lemma all_nonneg (s δ q) : 0 ≤ allFour s δ q :=
  mul_nonneg (mul_nonneg (mask_nonneg ..) (mask_nonneg ..))
    (mul_nonneg (mask_nonneg ..) (mask_nonneg ..))

lemma all_int (s δ) (i : Channel) : Integrable (allFour s δ) i.quart :=
  i.patch_int (mask_cont ..) (mask_cont ..)

lemma marked_nonneg (s δ i q) : 0 ≤ marked s δ i q :=
  indicator_nonneg (fun _ _ => all_nonneg ..) q

lemma marked_hit {i q} (h : Cross i δ q) : marked s δ i q = allFour s δ q :=
  by simp [marked, h]

lemma marked_miss {i q} (h : ¬Cross i δ q) : marked s δ i q = 0 :=
  by simp [marked, h]

lemma marked_int (s δ i) : Integrable (marked s δ i) i.quart := by
  have hc : Continuous Quad.Y := by
    unfold Quad.Y Quad.a Quad.c Quad.l Quad.r
    fun_prop
  exact (all_int ..).indicator (MeasurableSet.const _ |>.inter
    (measurableSet_lt measurable_const (continuous_len.comp hc).measurable))

def ceiling := (2 * π * 2^2) * (2 * kernelWeight)^2

lemma Tiny.upper (h : Tiny s δ) (i : Channel) :
    totalMass s δ i ≤ ceiling * (radius δ)^4 := by
  have hc (d e : Dir) (hd : mask s δ d ≠ 0) (he : mask s δ e ≠ 0) :
      1 ≤ len (d.val + e.val) := by
    have l := len_sub_le (d.val + e.val) ((d.val - s.d) + (e.val - s.d))
    rw [← add_sub_add_comm, sub_sub_cancel, ← two_smul ℝ, len_smul,
      len_of_mem_shell h.good.d, two_smul, add_sub_add_comm] at l
    norm_num at l
    linarith [len_add_le (d.val - s.d) (e.val - s.d), h.loc hd, h.loc he, h.small]
  refine (i.patch_le (mask_cont ..) (mask_nonneg _ _) (mask_le _ _) hc).trans_eq ?_
  rw [h.total, ceiling]; ring

def baseMass := (kernelWeight/2)^4 / 8^3 / factor

lemma base_pos : 0 < baseMass := by
  unfold baseMass
  have := kernelWeight_pos
  have := factor_pos
  positivity

lemma Tiny.lower (h : Tiny s δ) :
    baseMass * (radius δ)^5 ≤ crossMass s δ minus := by
  let A := seed s δ 1
  let B := seed s δ (-1)
  have hA d : 0 ≤ A d := seed_nonneg ..
  have hB d : 0 ≤ B d := seed_nonneg ..
  have hA' d : A d ≤ mask s δ d := le_add_of_nonneg_right (hB d)
  have hB' d : B d ≤ mask s δ d := le_add_of_nonneg_left (hA d)
  have loc α (d : Dir) (hd : seed s δ α d ≠ 0) :
      len (d.val - pole s δ α) ≤ radius δ := spot_loc h.radius_pos hd
  have he q : patch A B q ≤ marked s δ minus q := by
    by_cases hz : patch A B q = 0
    · rw [hz]; exact marked_nonneg ..
    simp only [patch, doublet, mul_ne_zero_iff] at hz
    have hc : Cross minus δ q :=
      ⟨rfl, (h.long_pair abs_one (loc 1 _ hz.1.1) (loc (-1) _ hz.2.1)).1⟩
    rw [marked_hit hc]
    unfold allFour patch doublet
    exact mul_le_mul
      (mul_le_mul (hA' _) (hA' _) (hA _) (mask_nonneg ..))
      (mul_le_mul (hB' _) (hB' _) (hB _) (mask_nonneg ..))
      (mul_nonneg (hB _) (hB _))
      (mul_nonneg (mask_nonneg ..) (mask_nonneg ..))
  have hi := integral_mono (minus.patch_int (seed_cont ..) (seed_cont ..))
    (marked_int ..) he
  have hlo := patch_lower (seed_cont ..) (seed_cont ..) hA hB h.radius_pos (loc 1) (loc (-1))
  rw [h.seed_mass abs_one, h.seed_mass (by norm_num)] at hlo
  apply le_trans _ hi
  rw [baseMass, div_mul_eq_mul_div, div_le_iff₀ factor_pos, mul_comm _ factor]
  refine le_trans (le_of_eq ?_) hlo
  have := h.radius_pos
  field_simp

lemma Tiny.crossMass_pos (h : Tiny s δ) : 0 < crossMass s δ minus :=
  (mul_pos base_pos (pow_pos h.radius_pos _)).trans_le h.lower

end Aperture

/-! ### Through the aperture

Work at a positive infinitesimal width δ, the reciprocal of a `Scale`.
Examine a single quartet near the detector — a `Hit`.
Rectangle edges are either short (on the δ^8 scale) or `Long` (δ scale
and nearly along detector b). They are perpendicular; so if Y is long,
R is short. For minus channel with Y long — `Cross` — the unit normal
along R is then nearly along detector c, giving the geometry
needed to recover `Detector.test`.
-/

namespace Image
open HasIntegral.Extensions
open scoped BdRewrite Dominance VDom

lemma frame {s : Detector} (h : s.Good) (x : X 3) :
    (s.d ⬝ᵥ x) • s.d + (s.b ⬝ᵥ x) • s.b + (s.c ⬝ᵥ x) • s.c = x := by
  let S : X 3 →ₗ[ℝ] X 3 := {
    toFun := fun a => a 0 • s.d + a 1 • s.b + a 2 • s.c
    map_add' := by intro a b; simp only [Pi.add_apply]; module
    map_smul' := by intro c a; simp; module }
  let P (y : X 3) := ![s.d ⬝ᵥ y, s.b ⬝ᵥ y, s.c ⬝ᵥ y]
  have e : Function.LeftInverse P S := by
    intro a
    funext i
    fin_cases i <;> simp [P, S, dotProduct_add, dotProduct_smul,
      dot_of_mem_shell h.d, dot_of_mem_shell h.b, dot_of_mem_shell h.c,
      dotProduct_comm s.c s.b, dotProduct_comm s.c s.d, dotProduct_comm s.b s.d, h.db, h.dc, h.bc]
  change S (P x) = x
  obtain ⟨a, rfl⟩ := S.surjective_of_injective e.injective x
  rw [e]

open Scene Aperture

variable {K : Scale}

omit [NormedSpace ℝ E] in
lemma cv {x : ℋ E} {a} (hx : K.Bd (-1) (x - a)) : Cv x a :=
  cv_const.perturb_bd hx (by norm_num)

def width (K : Scale) : ℋ ℝ := K.val⁻¹

lemma width_mag (K : Scale) : K.Mag (-1) (width K) := by
  unfold width; dominance

lemma width_pos (K : Scale) : Ev (0 < width K) := by
  unfold width; dominance

lemma width_lt (K : Scale) {r : ℝ} (hr : 0 < r) : Ev (width K < r) := by
  dominance only [width_mag K, hr]

lemma tiny {s : Detector} (hs : s.Good) (K : Scale) : Ev (Tiny s (width K)) := by
  evt [width_pos K, width_lt K (r := 1 / 8) (by norm_num)] with h₁ h₂
  exact ⟨hs, h₁, h₂.le⟩

/-- A long edge is directed along the detector's first test direction. -/
structure Long (K : Scale) (s : Detector) (y : ℋ (X 3)) (l : ℋ ℝ) : Prop where
  abs : Ev (|l| = width K)
  points : K.Bd (-8) (y - l • s.b)

namespace Long

variable {s : Detector} {y z : ℋ (X 3)} {l : ℋ ℝ}

lemma mag (h : Long K s y l) : K.Mag (-1) l := by
  dominance only [h.abs, width_mag K]

lemma size (h : Long K s y l) : K.Bd (-1) y := by
  vdom [h.points, h.mag]

lemma perp (h : Long K s y l) (hz : K.Bd 0 z)
    (hp : Ev (y ⬝ᵥ z = 0)) : K.Bd (-7) (s.b ⬝ᵥ z) := by
  have he : K.Bd (-8) ((l • s.b) ⬝ᵥ z) := by
    bdrew [← h.points] only [hz]
    exact Scale.Bd.zero.congr (hp.mono fun e => e.symm)
  simp only [smul_dotProduct, smul_eq_mul] at he
  dominance only [he, h.mag]

lemma not_perpendicular (h : Long K s y l) (hs : s.Good)
    {l' : ℋ ℝ} (h' : Long K s z l') (hp : Ev (y ⬝ᵥ z = 0)) : False := by
  have he := h.perp (h'.size.mono (by norm_num)) hp
  bdrew [h'.points] only [] at he
  simp only [dotProduct_smul, dot_of_mem_shell hs.b, smul_eq_mul, mul_one] at he
  dominance only [he, h'.mag]

lemma fourth (h : Long K s y l) (hs : s.Good) :
    K.Bd (-8) (len y ^ 4 - width K ^ 4) := by
  have he : Ev (((l • s.b) ⬝ᵥ (l • s.b)) ^ 2 = width K ^ 4) := by
    evt [h.abs] with e
    rw [← len_sq_dot, len_smul, len_of_mem_shell hs.b, mul_one, e, ← pow_mul]
  simp only [show 4 = 2 * 2 by decide, pow_mul, len_sq_dot]
  bdrew [h.points] only [h.mag, h.size]
  apply Scale.Bd.zero.congr
  evt [he] with e
  rw [e]; ring

end Long

def Seen (K : Scale) (s : Detector) (x : ℋ (X 3)) : Prop :=
  Ev (both s (width K) x ≠ 0)

variable {s : Detector}

lemma Seen.near {x : ℋ (X 3)} (h : Seen K s x) (hs : s.Good) :
    K.Bd (-1) (x - s.d) := by
  have he : Ev (‖x - s.d‖ ≤ width K) := by
    evt [show Ev _ from h, tiny hs K] with hx ht
    exact (norm_le_len _).trans (ht.loc hx)
  dominance only [he, width_mag K]

lemma split_edge {x y : ℋ (X 3)} (hx : Seen K s x) (hy : Seen K s y) (hs : s.Good) :
    (Ev (len (x - y) ≤ width K / 2) ∧ K.Bd (-8) (x - y)) ∨
    (Ev (width K / 2 < len (x - y)) ∧ ∃ l : ℋ ℝ, Long K s (x - y) l) := by
  unfold Seen at *
  have he := ((tiny hs K).and (hx.and hy)).mono fun h => h.1.alternatives h.2.1 h.2.2
  rw [Ev.or_iff, Ev.and_iff, Ev.and_iff, Ev.exists_iff] at he
  have short {z : ℋ (X 3)} (hz : Ev (len z ≤ 2 * radius (width K))) : K.Bd (-8) z := by
    have hz' := hz.mono fun h => (norm_le_len _).trans h
    unfold radius at hz'
    dominance only [hz', width_mag K]
  rcases he with ⟨he, hb⟩ | ⟨he, α, hα⟩
  · exact .inl ⟨he, short hb⟩
  · obtain ⟨habs, hb⟩ := Ev.and_iff.mp hα
    refine .inr ⟨he, α * width K, ?_, short hb⟩
    evt [habs, width_pos K] with e hp
    rw [abs_mul, e, one_mul, abs_of_pos hp]

structure Hit (S : Scene E F) (K : Scale) (i : Channel) (t : ℋ ℝ) (q : ℋ Quad) : Prop where
  time : K.Bd (-1) (t - S.t₀)
  shell : Ev (i.Shell q)
  a : Seen K S.s q.a
  b : Seen K S.s q.b
  c : Seen K S.s q.c
  d : Seen K S.s q.d

namespace Hit
variable {S : Scene E F} {i : Channel} {t : ℋ ℝ} {q : ℋ Quad}

lemma side_seen (h : Hit S K i t q) : Seen K S.s (i.side q).val := by
  cases i
  · exact h.d
  · exact h.b

lemma y_size (h : Hit S K i t q) : K.Bd (-1) q.Y := by
  unfold Quad.Y
  vdom [h.a.near S.good, h.c.near S.good]

lemma r_size (h : Hit S K i t q) : K.Bd (-1) (i.R q) := by
  unfold R
  vdom [h.a.near S.good, h.side_seen.near S.good]

lemma r_short (h : Hit S K i t q) {l : ℋ ℝ} (hy : Long K S.s q.Y l) :
    K.Bd (-8) (i.R q) := by
  rcases split_edge h.a h.side_seen S.good with h' | ⟨_, _, h'⟩
  · exact h'.2
  · exact False.elim (hy.not_perpendicular S.good h' (h.shell.mono fun h => h.perpendicular))

lemma normal_size (h : Hit S K i t q) : K.Bd 0 (i.normal q) := by
  dominance only [h.shell.mono fun h => h.normal_bound]

lemma project (h : Hit S K minus t q) {l : ℋ ℝ} (hy : Long K S.s q.Y l) :
    ∃ u : ℋ ℝ, K.Bd 0 u ∧ K.Bd (-1) (u^2 - 1) ∧
      K.Bd (-1) (minus.normal q - u • S.s.c) := by
  let n : ℋ (X 3) := minus.normal q
  let u : ℋ ℝ := S.s.c ⬝ᵥ n
  have hn : K.Bd 0 n := h.normal_size
  have hu : K.Bd 0 u := by unfold u; est; norm_num
  have hd : K.Bd (-1) (S.s.d ⬝ᵥ n) := by
    bdrew [← h.a.near S.good] only [hn]
    have he : Ev (q.a ⬝ᵥ n = len (minus.R q) / 2) := h.shell.mono fun h => h.tangent
    dominance only [he, h.r_size.len]
  have hb := hy.perp hn (h.shell.mono fun h => h.normal_perp)
  have hm : K.Bd (-1) (n - u • S.s.c) := by
    have he : Ev (n - u • S.s.c =
        (S.s.d ⬝ᵥ n) • S.s.d + (S.s.b ⬝ᵥ n) • S.s.b) :=
      Ev.all (sub_eq_iff_eq_add.mpr (frame S.good n).symm)
    dominance only [he, hd, hb]
  refine ⟨u, hu, ?_, hm⟩
  have he (v : ℝ) : v^2 = (v • S.s.c) ⬝ᵥ (v • S.s.c) := by
    rw [smul_dotProduct, dotProduct_smul, dot_of_mem_shell S.good.c,
      smul_eq_mul, smul_eq_mul]; ring
  simp only [he]
  bdrew [← hm] only [hu, hn]
  apply Scale.Bd.zero.congr
  evt [h.shell] with hs
  unfold n
  rw [← len_sq_dot, hs.normal_unit, one_pow, sub_self]

/-! ### Pointwise main term and errors

Thus on cross quartets, after factoring out the bumps, we get the
product of

* the leading numerator `-δ^4 / 8`, by `hard_lit` on the short-edge
  diagonal;
* leading outer square of slope: `δ^2 • target`.

Hence we get minus a `chip` of the target form, up to power saving.
Off cross, we get a much stronger bound: the slope is small like δ^8,
since we can absorb the denominator in one edge leaving a short one.
-/

def chip (S : Scene E F) (δ : ℝ) := (δ ^ 6 / 8) • S.target

lemma outer_size (S : Scene E F) {x : ℋ E} {p} (hx : K.Bd p x) : K.Bd (p+p) (S.outer x) := by
  simpa only [outer, zero_add] using ((K.const_bd S.pair).clm_apply hx).clm_apply hx

lemma points_cv (h : Hit S K i t q) :
    Cv (t, q.points) (S.t₀, ((S.s.d, S.s.d), (S.s.d, S.s.d))) :=
  (cv h.time).prodMk_nhds (((cv (h.a.near S.good)).prodMk_nhds
    (cv (h.b.near S.good))).prodMk_nhds
      ((cv (h.c.near S.good)).prodMk_nhds (cv (h.d.near S.good))))

lemma numerator_size (h : Hit S K i t q) : K.Bd 0 (S.numerator i t q.points) := by
  have he : ordinary.Dom (S.numerator i t q.points) 1 :=
    (h.points_cv.post (S.numerator_reg i _).continuousAt).dom
  dominance only [he]

lemma numerator_cross (h : Hit S K minus t q) {l : ℋ ℝ} (hy : Long K S.s q.Y l) :
    K.Bd (-8) (S.numerator minus t q.points - -(width K ^ 4 / 8)) := by
  let z : ℋ FourPoints := ((q.a, q.a), (q.c, q.c))
  have ha := cv (h.a.near S.good)
  have hc := cv (h.c.near S.good)
  have ht := cv h.time
  have hd : K.Bd (-8) ((t, q.points) - (t, z)) := by
    apply Scale.Bd.congr (x := (0, ((0, -minus.R q), (0, -minus.R q))))
    · have hp : K.Bd (-8) ((0 : X 3), -minus.R q) :=
        Scale.Bd.zero.prodMk (h.r_short hy).neg
      exact Scale.Bd.zero.prodMk (hp.prodMk hp)
    evt [h.shell] with hs
    have he : q.c - minus.R q = q.d := hs.corner
    have he' : q.a - minus.R q = q.b := minus.back _
    simp [Quad.points, z, ← he, ← he']
  have h₁ : K.Bd (-8) (S.numerator minus t q.points - S.numerator minus t z) :=
    hd.post_cv ((S.numerator_reg minus _).lower le_top) h.points_cv
      (ht.prodMk_nhds ((ha.prodMk_nhds ha).prodMk_nhds (hc.prodMk_nhds hc)))
  have h₂ : Ev (S.numerator minus t z = -(len q.Y ^ 4 / 8)) := by
    evt [(ht.prodMk_nhds ha).eventually S.lit,
      (ht.prodMk_nhds hc).eventually S.lit] with ha hc
    have he := hard_lit (S.tem _) q.l.1.property q.r.1.property
      (ha q.l.1.property) (hc q.r.1.property)
    simpa [numerator, z, sign, Scene.ray, Quad.Y] using he
  vdom [h₁, h₂, hy.fourth S.good]

variable [CompleteSpace E]

lemma response_near (h : Hit S K i t q) :
    K.Bd (-1) (S.response i q - mixed S.read (S.s.d, 0, 0)) := by
  have hx : K.Bd (-1) ((q.a, q.Y, i.R q) - (S.s.d, 0, 0)) := by
    simp only [Prod.mk_sub_mk, sub_zero]
    exact Scale.Bd.prodMk (h.a.near S.good) (.prodMk h.y_size h.r_size)
  exact hx.post_cv (mixed_reg (fun _ => S.reg _ trivial) _) (cv hx) cv_const

lemma response_size (h : Hit S K i t q) : K.Bd 0 (S.response i q) := by
  vdom [h.response_near]

lemma slope_size (h : Hit S K i t q) : K.Bd (-1) (S.slope i q) := by
  unfold Scene.slope
  est [h.response_size, h.y_size, h.normal_size]
  norm_num

lemma outer_cross (h : Hit S K minus t q) {l : ℋ ℝ} (hy : Long K S.s q.Y l) :
    K.Bd (-3) (S.outer (S.slope minus q) - width K ^ 2 • S.target) := by
  let z := S.s.test S.read
  obtain ⟨u, hu, hu₂, hn⟩ := h.project hy
  have he : K.Bd (-2) (S.slope minus q - (l * u) • z) := by
    unfold Scene.slope
    bdrew [h.response_near, hy.points, hn] only
      [h.response_size, h.y_size, h.normal_size, hy.mag, hu]
    simp only [map_smul, smul_apply, mixed_test, smul_smul, mul_comm, z, sub_self]
    exact .zero
  have hout : K.Bd (-3) (S.outer (S.slope minus q) - S.outer ((l * u) • z)) := by
    change K.Bd (-3) (S.pair _ _ - S.pair _ _)
    bdrew [he] only [h.slope_size, hy.mag, hu]
    simp only [sub_self]
    exact .zero
  simp only [outer_scale, mul_pow] at hout
  bdrew [hu₂] only [hy.mag] at hout
  exact hout.congr (hy.abs.mono fun e => by rw [← e, sq_abs, mul_one]; rfl)

lemma main (h : Hit S K minus t q) {l : ℋ ℝ} (hy : Long K S.s q.Y l) :
    K.Bd (-7) (S.flash minus t q + chip S (width K)) := by
  have hp := width_mag K
  have hn := h.numerator_cross hy
  have hn' : K.Bd (-4) (S.numerator minus t q.points) := by
    bdrew [hn] only []
    dominance only [hp]
  unfold flash
  bdrew [hn, h.outer_cross hy] only [hp, hn', outer_size S h.slope_size]
  apply Scale.Bd.zero.congr
  evt []
  rw [chip, smul_smul, ← add_smul, show _ + width K ^ 6 / 8 = 0 by ring, zero_smul]

omit [CompleteSpace E] in
lemma minor (h : Hit S K i t q) (hy : K.Bd (-8) (S.slope i q)) :
    K.Bd (-16) (S.flash i t q) := by
  unfold flash
  dominance only [h.numerator_size, outer_size S hy]

lemma minor_short (h : Hit S K i t q) (hy : K.Bd (-8) q.Y) :
    K.Bd (-16) (S.flash i t q) := by
  apply h.minor
  unfold Scene.slope
  est [h.response_size, h.normal_size]
  norm_num

lemma minor_plus (h : Hit S K plus t q) {l : ℋ ℝ} (hy : Long K S.s q.Y l) :
    K.Bd (-16) (S.flash plus t q) := by
  have ho : K.Bd 0 (other q) := by
    dominance only [h.shell.mono fun h => h.other_bound]
  apply h.minor
  simp only [slope_other]
  est [h.response_size, h.r_short hy]
  norm_num

lemma dichotomy (h : Hit S K i t q) :
    (Ev (Cross i (width K) q) ∧ K.Bd (-7) (S.flash i t q + chip S (width K))) ∨
    (Ev (¬ Cross i (width K) q) ∧ K.Bd (-16) (S.flash i t q)) := by
  rcases split_edge h.a h.c S.good with ⟨hlt, hy⟩ | ⟨hlt, _, hy⟩
  · exact .inr ⟨hlt.mono (fun h c => h.not_gt c.2), h.minor_short hy⟩
  · cases i
    · exact .inr ⟨Ev.all (fun c => plus.noConfusion c.1), h.minor_plus hy⟩
    · exact .inl ⟨hlt.mono (fun h => ⟨rfl, h⟩), h.main hy⟩

end Hit

open Hit

/-! ### Integrating the error

We keep both terms in the budget for errors: the total mass through the
aperture times a high power of width, and the nominated difference-channel
cross mass times a power just one better than the desired sixth power.
-/

def priceTag (S : Scene E F) (δ : ℝ) (i : Channel) (q : Quad) :=
  allFour S.s δ q * δ^16 + marked S.s δ i q * δ^7

def loss (S : Scene E F) (δ : ℝ) (i : Channel) (t : ℝ) (q : Quad) :=
  allFour S.s δ q • S.flash i t q + marked S.s δ i q • chip S δ

variable {S : Scene E F} {t : ℋ ℝ}

variable [CompleteSpace E] in
lemma single (ht : K.Bd (-1) (t - S.t₀))
    {i : Channel} {q : ℋ Quad} (hq : Ev (i.Shell q)) :
    K.g.Dom (loss S (width K) i t q) (priceTag S (width K) i q) := by
  let a : ℋ ℝ := allFour S.s (width K) q
  let m : ℋ ℝ := marked S.s (width K) i q
  by_cases ha : Ev (a = 0)
  · apply Gauge.Dom.zero.congr
    unfold a at ha
    evt [ha] with e
    simp [loss, e, marked, Set.indicator]
  have hit : Hit S K i t q := by
    have he := Ev.not_iff.mpr ha
    simp only [a, allFour, patch, doublet, ← ne_eq, mul_ne_zero_iff, Ev.and_iff] at he
    exact ⟨ht, hq, he.1.1, he.1.2, he.2.1, he.2.2⟩
  have ha0 : Ev (0 ≤ a) := Ev.all (all_nonneg ..)
  have hm0 : Ev (0 ≤ m) := Ev.all (marked_nonneg ..)
  change K.g.Dom (a • S.flash i t q + m • chip S (width K)) (a * width K ^ 16 + m * width K ^ 7)
  rcases hit.dichotomy with ⟨hc, hb⟩ | ⟨hc, hb⟩
  · apply Gauge.Dom.congr (x := m • (S.flash i t q + chip S (width K)))
    · dominance only [hb, width_mag K, width_pos K, ha0, hm0]
    evt [hc] with h
    unfold m a
    rw [marked_hit h, smul_add]
  · have hm : Ev (m = 0) := hc.mono fun h => marked_miss h
    dominance only [hb, hm, ha0, width_mag K, width_pos K]

lemma dom_integral {Q : Type} [MeasurableSpace Q] [Nonempty Q]
    {μ : Measure Q} {P : Q → Prop} (hp : ∀ᵐ q ∂μ, P q) {G : Gauge}
    {f : ℋ (Q → E)} {x : ℋ E} (hf : Ev (HasIntegral μ f x))
    {g : ℋ (Q → ℝ)} {a : ℋ ℝ} (hg : Ev (HasIntegral μ g a))
    (hn : Ev (∀ q, 0 ≤ g q))
    (h : ∀ q : ℋ Q, Ev (P q) → G.Dom (f q) (g q)) :
    G.Dom x a := by
  obtain ⟨c, hc, he⟩ := Gauge.Dom.uniform (p := P) (x := f) (a := g) h
  apply hc.apply
  evt [hf, hg, hn, he] with hf hg hn he
  rw [← hf.eq, abs_of_nonneg (hg.eq ▸ integral_nonneg hn), ← smul_eq_mul, ← (hg.smul c).eq]
  apply norm_integral_le_of_norm_le (hg.smul c).int
  exact hp.mono fun q hq => (he.2 q hq).trans_eq (by rw [abs_of_nonneg (hn q)]; rfl)

lemma cross_plus (s δ) : crossMass s δ plus = 0 := by
  simp [crossMass, marked, Cross]

def deficit (S : Scene E F) (δ : ℝ) (i : Channel) (t : ℝ) :=
  S.stream (mask S.s δ) i t + crossMass S.s δ i • chip S δ

variable [CompleteSpace E] [CompleteSpace F] in
lemma loss_total (S : Scene E F) (δ i t) :
    HasIntegral i.quart (loss S δ i t) (deficit S δ i t) :=
  (S.stream_reg (mask_cont ..) i t).1.hasIntegral.add
    ((marked_int ..).hasIntegral.smul_right _)

lemma tag_total (S : Scene E F) (δ i) :
    HasIntegral i.quart (priceTag S δ i)
      (totalMass S.s δ i * δ^16 + crossMass S.s δ i * δ^7) :=
  ((all_int ..).hasIntegral.smul_right _).add
    ((marked_int ..).hasIntegral.smul_right _)

lemma total_price {s : Detector} (hs : s.Good) (K : Scale) (i : Channel) :
    K.Bd (-32) (totalMass s (width K) i) := by
  have he : Ev (|totalMass s (width K) i| ≤ ceiling * (width K ^ 8)^4) := by
    evt [tiny hs K] with h
    rw [abs_of_nonneg (show 0 ≤ totalMass s (width K) i from integral_nonneg (all_nonneg _ _))]
    exact h.upper i
  dominance only [he, width_mag K]

lemma cross_price {s : Detector} (hs : s.Good) (K : Scale) :
    K.Lo (-40) (crossMass s (width K) minus) := by
  have he : Ev (baseMass * (width K ^ 8)^5 ≤ crossMass s (width K) minus) :=
    (tiny hs K).mono fun h => h.lower
  dominance only [he, width_mag K, base_pos]

variable [CompleteSpace E] [CompleteSpace F] in
lemma total (ht : K.Bd (-1) (t - S.t₀)) (i : Channel) :
    K.g.Dom (deficit S (width K) i t) (crossMass S.s (width K) minus * width K ^ 7) := by
  have hn : Ev (∀ q, 0 ≤ priceTag S (width K) i q) :=
    (width_pos K).mono fun h q =>
      add_nonneg (mul_nonneg (all_nonneg ..) (pow_nonneg h.le _))
        (mul_nonneg (marked_nonneg ..) (pow_nonneg h.le _))
  apply Gauge.Dom.trans (dom_integral i.ae_shell
    (f := loss S (width K) i t) (g := priceTag S (width K) i)
    (Ev.all (loss_total ..)) (Ev.all (tag_total ..)) hn (fun _ => single ht))
  have hm : K.g.Dom (crossMass S.s (width K) i) (crossMass S.s (width K) minus) := by
    cases i
    · simp only [cross_plus]; exact Gauge.Dom.zero
    · exact Gauge.Dom.refl
  dominance only [hm, cross_price S.good K, total_price S.good K i, width_mag K]

def gainSize (S : Scene E F) (δ : ℝ) :=
  factor * (crossMass S.s δ minus * (δ ^ 6 / 8))

lemma gain_pos {δ} (h : Tiny S.s δ) : 0 < gainSize S δ :=
  mul_pos factor_pos (mul_pos h.crossMass_pos (div_pos (pow_pos h.pos _) (by norm_num)))

lemma assemble (S : Scene E F) (δ t) :
    S.effect (mask S.s δ) t + gainSize S δ • S.target =
      (2 : ℝ) • factor • deficit S δ plus t + factor • deficit S δ minus t := by
  have e : Finset.univ = {plus, minus} := by decide
  rw [effect, e, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [mult, deficit, cross_plus, chip, gainSize]
  module

variable [CompleteSpace E] [CompleteSpace F]

lemma complete (ht : K.Bd (-1) (t - S.t₀)) :
    K.Bd (-1) ((gainSize S (width K))⁻¹ • S.effect (mask S.s (width K)) t + S.target) := by
  let m : ℋ ℝ := gainSize S (width K)
  have hb : K.Bd (-1) (m⁻¹ • ((2 : ℝ) • factor • deficit S (width K) plus t +
      factor • deficit S (width K) minus t)) := by
    unfold m gainSize
    dominance only [total ht plus, total ht minus, cross_price S.good K, width_mag K, factor_pos]
  apply hb.congr
  evt [tiny S.good K] with h
  unfold m
  rw [← assemble, smul_add, inv_smul_smul₀ (gain_pos h).ne']

lemma promising (K : Scale) (S : Scene E F) (η : ℝ) (hp : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
    ∃ W, Window S.s δ W ∧ ∃ m : ℝ, 0 < m ∧ ∀ t, |t - S.t₀| ≤ δ →
      ‖m⁻¹ • S.effect (restrictDir W) t + S.target‖ < η := by
  have he : Ev (∀ t, |t - S.t₀| ≤ width K →
      ‖(gainSize S (width K))⁻¹ • S.effect (mask S.s (width K)) t + S.target‖ < η) := by
    rw [Ev.forall_iff]
    intro t
    rw [Ev.imp_iff]
    intro ht
    have hb : K.Bd (-1) (t - S.t₀) := by dominance only [ht, width_mag K]
    dominance only [hp, complete hb]
  apply Ev.const_iff.mp
  evt [he, tiny S.good K, width_lt K hp] with he h hw
  exact ⟨_, h.pos, hw, _, h.window, _, gain_pos h, he⟩

end Image

/-! ### Duty cycle -/

/-- A prescription of angular window and scalar modulation in time,
both localized to width δ. -/
structure Show (s : Detector) (t₀ : ℝ) where
  δ : ℝ
  W : X 3 → ℝ
  h : ℝ → ℝ
  pos : 0 < δ
  window : Window s δ W
  reg t : CAt ⊤ h t
  loc t : h t ≠ 0 → |t - t₀| ≤ δ

lemma Window.continuous {s δ W} (h : Window s δ W) : Continuous (restrictDir W) :=
  (continuous_iff_continuousAt.mpr fun _ => (h.smooth _ trivial).continuousAt).comp
    continuous_subtype_val

namespace Scene
variable (S : Scene E F)

def act (z : Show S.s S.t₀) : ℝ → F :=
  fun t => z.h t ^ 4 • S.effect (restrictDir z.W) t

lemma act_out (z : Show S.s S.t₀) t (ht : z.δ < |t - S.t₀|) : S.act z t = 0 := by
  have hz : z.h t = 0 := Classical.byContradiction fun hn => ht.not_ge (z.loc _ hn)
  simp [act, hz]

def Aim (a ε δ : ℝ) (L : ℝ → F) : Prop :=
  δ < ε ∧ ∀ t, ‖δ • L t + (a * duty ((t - S.t₀) / δ)) • S.target‖ < ε

lemma Aim.mono {S : Scene E F} {a ε δ L ε'} (h : S.Aim a ε δ L) (he : ε ≤ ε') : S.Aim a ε' δ L :=
  ⟨h.1.trans_le he, fun t => (h.2 t).trans_le he⟩

variable [CompleteSpace E] [CompleteSpace F]

lemma act_smooth (z : Show S.s S.t₀) : COn ⊤ (S.act z) univ :=
  fun t _ => ((z.reg t).pow 4).smul (S.effect_reg z.window.continuous _ trivial)

-- Use fourth roots to get the gain right after quartic scaling.

lemma aim (K : Scale) {a ε} (ha : 0 < a) (hε : 0 < ε) :
    ∃ z : Show S.s S.t₀, S.Aim a ε z.δ (S.act z) := by
  have hm := dutyMass_pos
  let η := min ε (ε / (a * (1 / dutyMass)))
  obtain ⟨δ, hd, hdη, W, hW, m, hp, hclose⟩ := Image.promising K S η (by unfold η; positivity)
  let c := a / (δ * m * dutyMass)
  let h t := c ^ ((↑(4 : ℕ) : ℝ)⁻¹) * dutyBase ((t - S.t₀) / δ)
  have rh : COn ⊤ h univ :=
    fun t _ => contDiffAt_const.mul (dutyBase_smooth.contDiffAt.comp t
      ((contDiffAt_id.sub contDiffAt_const).div_const _))
  have lh t (ht : h t ≠ 0) : |t - S.t₀| ≤ δ := by
    by_contra! gt
    apply ht
    unfold h
    rw [dutyBase_zero, mul_zero]
    rwa [abs_div, abs_of_pos hd, lt_div_iff₀ hd, one_mul]
  refine ⟨⟨δ, W, h, hd, hW, fun t => rh t trivial, lh⟩, hdη.trans_le (min_le_left ..), ?_⟩
  intro t
  let D := duty ((t - S.t₀) / δ)
  have he : δ * h t ^ 4 = a * D * m⁻¹ := by
    unfold h D duty
    rw [mul_pow, Real.rpow_inv_natCast_pow (by unfold c; positivity) (by decide)]
    unfold c
    field_simp
  change ‖δ • h t ^ 4 • S.effect (restrictDir W) t + (a * D) • S.target‖ < ε
  rw [smul_smul, he, ← smul_smul, ← smul_add _ _ (target S), norm_smul,
    Real.norm_of_nonneg (mul_nonneg ha.le (duty_nonneg _))]
  by_cases ht : h t = 0
  · have hz : a * D = 0 :=
      (mul_eq_zero.mp (by rw [← he, ht]; simp)).resolve_right (inv_ne_zero hp.ne')
    rwa [hz, zero_mul]
  have hD : D ≤ 1 / dutyMass := by
    unfold D duty
    gcongr
    exact pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD ha.le) (norm_nonneg _)) ?_
  rw [mul_comm, ← lt_div_iff₀ (by positivity)]
  exact (hclose t (lh t ht)).trans_le (min_le_right ..)

end Scene

end Abstract

/-! ### Realization

Now specialize: the field takes values in functionals on E, the output
in bilinear forms on E. We want our effect through an actual pulse.
Our input data — metric, columns, and test field — are specified locally
around the detector. We make a `Realized` scene: in particular, the light
germ is produced by a given profile acting on the column data.
Then to obtain pulses from the prescriptions above, it suffices to
localize the profile.
-/

open Channel

abbrev Functl (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Bilin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] Functl E
abbrev FormScene (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Scene (Functl E) (Bilin E)

namespace Scene
open scoped ER.PolyRel.Tactic

structure Realized (S : FormScene E) (g : ℝ → Ten ℝ) (v : Columns)
    (ev : X 3 → Functl E) (u₀ : Profile) : Prop where
  outer (z : Functl E) : S.outer z = z.smulRight z
  smooth : COn ⊤ u₀ univ
  metric : g =ᶠ[𝓝 S.t₀] S.g
  read : ev =ᶠ[𝓝 S.s.d] S.read
  inc : ∀ᶠ x in 𝓝 (S.t₀, S.s.d), x.2 ∈ shell 3 →
    incident v u₀ x.1 x.2 = S.H x.1 x.2

-- Combine the two input columns with relative factor i;
-- the volume knob fixes the normalization of the circular light.

open ER.Raw
open scoped ComplexConjugate

abbrev Duo := Fin 2 → Ten ℝ

def power (g : Ten ℝ) (v : Duo) := deWitt (invTen g) (v 0) (v 0)

def volumeKnob (g : Ten ℝ) (v : Duo) : ℂ :=
  (Complex.I / (2 * π))⁻¹ * ↑((Real.sqrt (power g v))⁻¹)

def complexify (w : Ten ℝ) : Ten ℂ := fun i => w i

def castLight (g : Ten ℝ) (v : Duo) : Ten ℂ :=
  volumeKnob g v • (complexify (v 0) + Complex.I • complexify (v 1))

lemma power_pos {g v d} (hv : Carve.Stereo g d v) : 0 < power g v := by
  obtain ⟨c, hc, he⟩ := hv.pair
  simpa only [power, he, ite_true] using hc

lemma cast_lit {g v d} (hv : Carve.Stereo g (Mat.skyQ (unpack g) d) v) :
    Lit g d (castLight g v) := by
  let w i := complexify (v i)
  have wc i : Czero g d (w i) := by
    have h j : Complex.ofReal (symC (invTen g) (Mat.skyQ (unpack g) d) (v i) j) =
        symC (cup g) (cq g d) (w i) j := by
      polygraph Complex.ofRealHom
    funext j
    rw [← h, hv.lorenz]
    simp
  obtain ⟨c, hc, he⟩ := hv.pair
  have dw i j : deWitt (cup g) (w i) (w j) = ↑(if i = j then c else 0) := by
    rw [← he]
    symm
    polygraph Complex.ofRealHom
  have dd (x y : ℂ) :
      deWitt (cup g) (w 0 + x • w 1) (w 0 + y • w 1) = (1 + x*y) * c := by
    rw [Form.deWitt_add, deWitt_comm, deWitt_comm _ _ (y • w 1)]
    simp only [Form.deWitt_add, Form.deWitt_smul, Form.deWitt_smul_left, dw]
    norm_num
    ring
  constructor
  · refine Circular.smul ⟨(wc 0).add ((wc 1).smul _), ?_⟩ _
    rw [dd, ← sq, Complex.I_sq]
    simp
  · have hp : power g v = c := by simp [power, he]
    have ne : Complex.I / (2 * π) ≠ 0 :=
      div_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num)
        (by exact_mod_cast Real.pi_ne_zero))
    have ws i : star (w i) = w i := funext fun _ => Complex.conj_ofReal _
    apply Complex.ofReal_injective
    rw [intensity_eq, lamp, castLight, volumeKnob, hp, smul_smul, mul_inv_cancel_left₀ ne,
      star_smul, star_add, star_smul, ws, ws, Form.deWitt_smul_left, Form.deWitt_smul, dd]
    rw [show star Complex.I = -Complex.I from Complex.conj_I, neg_mul, ← sq, Complex.I_sq,
      show star (↑((Real.sqrt c)⁻¹) : ℂ) = _ from Complex.conj_ofReal _]
    rw [show (1 : ℂ) + - -1 = 2 by norm_num]
    norm_cast
    have : 0 < Real.sqrt c := by positivity
    field_simp
    rw [Real.sq_sqrt hc.le]

-- The resulting light and the profile coefficients producing it.

def setting (g : Ten ℝ) (v : Duo) :=
  (castLight g v, volumeKnob g v • ![1, Complex.I])

lemma setting_reg {g : E → Ten ℝ} {v : E → Duo} {x : E}
    (hg : CAt ⊤ g x) (ht : Temporal (unpack (g x)))
    (hv : CAt ⊤ v x) (hp : 0 < power (g x) (v x)) :
    CAt ⊤ (fun x => setting (g x) (v x)) x := by
  have hi : CAt ⊤ (fun x => invTen (g x)) x := (background_reg hg ht).snd
  have hw : CAt ⊤ (fun x => power (g x) (v x)) x := by
    unfold power
    polysmooth
  have hs : CAt ⊤ (fun x => (Real.sqrt (power (g x) (v x)))⁻¹) x :=
    (hw.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
  unfold setting castLight volumeKnob complexify
  est

lemma clamp [FiniteDimensional ℝ E] {x : E} {A : Set E} (h : A ∈ 𝓝 x) :
    ∃ f : E → E, (∀ y, CAt ⊤ f y) ∧ (∀ y, f y ∈ A) ∧ f =ᶠ[𝓝 x] id := by
  obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump x := ⟨r/2, r, by positivity, by linarith⟩
  refine ⟨fun y => b y • (y - x) + x, ?_, ?_, ?_⟩
  · intro y
    exact (b.contDiffAt.smul (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
  · intro y
    apply hrA
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    by_cases hy : b y = 0
    · simpa [hy] using hr
    have hy' : y ∈ Metric.ball x b.rOut := b.support_eq ▸ hy
    rw [norm_smul, Real.norm_of_nonneg b.nonneg, ← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg b.le_one) hy'
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp [hy]

section
variable [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞} {x : E} {f : E → F}

lemma extend_in {P : F → Prop} (h : ∀ᶠ y in 𝓝 x, P (f y) ∧ CAt k f y) :
    ∃ v, COn k v univ ∧ f =ᶠ[𝓝 x] v ∧ ∀ y, P (v y) := by
  obtain ⟨c, hc, r, e⟩ := clamp h
  exact ⟨f ∘ c, fun y _ => (r y).2.comp y ((hc y).lower le_top),
    e.symm.fun_comp f, fun y => (r y).1⟩

lemma extend_germ (h : ∀ᶠ y in 𝓝 x, CAt k f y) :
    ∃ v, COn k v univ ∧ f =ᶠ[𝓝 x] v := by
  obtain ⟨v, hv, e, _⟩ := extend_in (P := fun _ => True) (h.mono fun _ hy => ⟨trivial, hy⟩)
  exact ⟨v, hv, e⟩

end

lemma exists_realized (t₀ : ℝ)
    {s : Detector} (hs : s.Good)
    {g : ℝ → Ten ℝ} (hg : ∀ᶠ t in 𝓝 t₀, Temporal (unpack (g t)) ∧ CAt ⊤ g t)
    {v : Columns} (hv : ∀ᶠ x in 𝓝 (X.cons t₀ s.d), X.tail x ∈ shell 3 →
      CAt ⊤ v x ∧ Carve.Stereo (g (x 0)) (Mat.skyQ (unpack (g (x 0))) (X.tail x)) (v x))
    {ev : X 3 → Functl E} (he : CAt 3 ev s.d) :
    ∃ (S : FormScene E) (u₀ : Profile), S.s = s ∧ S.t₀ = t₀ ∧ S.Realized g v ev u₀ := by
  let p := (t₀, s.d)
  -- Column input is good only at the sphere; work on a neighborhood.
  let toShell (x : ℝ × X 3) := X.cons x.1 (ang x.2)
  have hr {x} (hne : x.2 ≠ 0) : CAt ⊤ toShell x := by
    unfold toShell
    est
    exact contDiffAt_ang hne
  have ne := ne_zero_of_mem_shell hs.d
  have hc : Tendsto toShell (𝓝 p) (𝓝 (X.cons t₀ s.d)) := by
    simpa [toShell, p, ang_of_mem hs.d] using (hr (x := p) ne).continuousAt.tendsto
  let v₀ (x : ℝ × X 3) := setting (g x.1) (v (toShell x))
  have r : ∀ᶠ x in 𝓝 p,
      CAt ⊤ v₀ x ∧ (x.2 ∈ shell 3 → Lit (g x.1) x.2 (v₀ x).1) := by
    filter_upwards [continuousAt_fst.eventually hg, hc.eventually hv,
      continuousAt_snd.eventually (eventually_ne_nhds ne)] with x ht hx hn
    simp only [toShell, X.tail_cons, X.cons_zero, ang_mem hn, true_implies] at hx
    constructor
    · exact setting_reg (CAt.thenPost contDiffAt_fst ht.2) ht.1
        (CAt.thenPost (hr hn) hx.1) (power_pos hx.2)
    · intro hd
      exact cast_lit (by rw [← ang_of_mem hd]; exact hx.2)
  -- Extend germs independently. Only the metric requires a range constraint.
  obtain ⟨V, rv, e⟩ := extend_germ (r.mono fun _ h => h.1)
  obtain ⟨G, rg, eg, ht⟩ := extend_in (P := fun x => Temporal (unpack x)) hg
  obtain ⟨read, re, ee⟩ := extend_germ (CAt.ev_nat (n := 3) he)
  let S : FormScene E := {
    s, t₀, g := G, H := fun t d => (V (t, d)).1, read
    pair := ContinuousLinearMap.smulRightL ℝ E (Functl E)
    good := hs, tem := ht, metric := rg
    smooth x h := (rv x h).fst
    reg := re
    lit := by
      filter_upwards [r, e, continuousAt_fst.eventually eg] with x hr hx ht hd
      rw [← ht, ← show _ = V (x.1, x.2) from hx]
      exact hr.2 hd }
  let u : Profile := fun x => (V (x 0, X.tail x)).2
  refine ⟨S, u, rfl, rfl, fun _ => rfl, ?_, eg, ee, ?_⟩
  · exact fun x _ => CAt.thenPost (by est) (rv _ trivial).snd
  · refine e.mono fun x hx hd => ?_
    change incident v u x.1 x.2 = (V x).1
    simp only [incident, Fin.sum_univ_two, u, X.cons_zero, X.tail_cons,
      Prod.mk.eta, ← hx, v₀, toShell, ang_of_mem hd]
    unfold setting castLight complexify
    simp [smul_add, smul_smul]

end Scene

/-! ### From localization to tuning -/

namespace Scene
open scoped Sat.Tactic
variable (S : FormScene E)

lemma effect_apply (hs : ∀ z, S.outer z = z.smulRight z)
    {B : Dir → ℝ} (hB : Continuous B)
    (t : ℝ) {H : Low.Amp} (hH : ∀ d : Dir, H d = B d • S.H t d) x y :
    S.effect B t x y = law (S.g t) H (S.read · x) (S.read · y) := by
  exact S.effect_test
    (ContinuousLinearMap.apply ℝ ℝ x)
    (ContinuousLinearMap.apply ℝ ℝ y)
    ((ContinuousLinearMap.apply ℝ ℝ y).comp (ContinuousLinearMap.apply ℝ (Functl E) x))
    (fun z => by rw [hs]; rfl)
    hB t hH

lemma circular_zero (g d) : Circular g d 0 := by
  constructor
  · simpa [Czero] using symC_smul (h := 0) (cup g) (cq g d) 0
  · simpa using Form.deWitt_smul_left (cup g) 0 0 0

variable {g : ℝ → Ten ℝ} {v : Columns} {ev : X 3 → Functl E} {u₀ : Profile}

-- With the local input data from a realized scene, multiplying both
-- the profile and the light by window and time modulation (narrow
-- enough) gives a genuine pulse. The device law for this pulse
-- only uses data where local agreement holds or where the input
-- (and thus output) vanishes.

lemma pulse_of_window (r : S.Realized g v ev u₀) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : Show S.s S.t₀, z.δ < R →
      ∃ u, Pulse g S.t₀ S.s v ev z.δ u (S.act z) := by
  obtain ⟨R, hR, hnear⟩ := Metric.eventually_nhds_iff.mp <|
    ((continuousAt_fst (p := (S.t₀, S.s.d))).eventually r.metric).and
      (((continuousAt_snd (p := (S.t₀, S.s.d))).eventually r.read).and
        (r.inc.and S.lit))
  refine ⟨R, hR, ?_⟩
  rintro ⟨δ, W, h, pos, hW, rh, lh⟩ hd
  change δ < R at hd
  let u : Profile := fun x => h (x 0) • W (X.tail x) • u₀ x
  let V (t : ℝ) (d : X 3) := W d • incident v u₀ t d
  have hv t : incident v u t = h t • V t := by
    funext d j
    simp [incident, V, u, mul_assoc]
  have ht {t} (hn : h t ≠ 0) : dist t S.t₀ < R :=
    (lh t hn).trans_lt hd
  have hg {t} (hn : h t ≠ 0) : g t = S.g t :=
    (hnear (y := (t, S.s.d)) (by simpa [Prod.dist_eq, hR] using ht hn)).1
  have hb {t d} (hn : h t ≠ 0) (hw : W d ≠ 0) :
      dist (t, d) (S.t₀, S.s.d) < R :=
    max_lt (ht hn) (((norm_le_len _).trans (hW.loc d hw)).trans_lt hd)
  have he {t d} (hn : h t ≠ 0) (hs : d ∈ shell 3) :
      V t d = W d • S.H t d := by
    unfold V
    by_cases hw : W d = 0
    · simp [hw]
    · rw [(hnear (hb hn hw)).2.2.1 hs]
  refine ⟨u, ?_, ?_, ?_, S.act_smooth _, S.act_out _, ?_⟩
  · intro x _
    unfold u
    est [hW.smooth (X.tail x) trivial, r.smooth x trivial]
  · intro x hu
    exact ⟨lh _ (fun e => hu (by simp [u, e])), hW.loc _ (fun e => hu (by simp [u, e]))⟩
  · intro t d hs
    rw [hv, Pi.smul_apply]
    by_cases hn : h t = 0
    · rw [hn, zero_smul]
      exact circular_zero _ _
    rw [hg hn, he hn hs]
    by_cases hw : W d = 0
    · rw [hw, zero_smul, smul_zero]
      exact circular_zero _ _
    have hi := ((hnear (hb hn hw)).2.2.2 hs).circular
    simpa using (hi.smul (W d)).smul (h t)
  · intro t x y
    change h t ^ 4 * S.effect _ t x y = law _ _ _ _
    rw [hv, law_smul]
    by_cases hn : h t = 0
    · simp [hn]
    rw [hg hn, S.effect_apply r.outer hW.continuous t (H := V t) (fun d => he hn d.property)]
    have he' z d (_ : d ∈ shell 3) (hne : V t d ≠ 0) :
        S.read d z = ev d z := by
      have hw : W d ≠ 0 := fun e => hne (by simp [V, e])
      rw [(hnear (hb hn hw)).2.1]
    exact congrArg _ <| law_congr _ (fun _ _ => rfl) (he' x) (he' y)

abbrev Attempt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ × Profile × Forms E

-- Diagonalize: an ordinary attempt can approach the target to arbitrary
-- accuracy (Q) while already meeting our global controls (P) because
-- of compact support.

lemma tune (r : S.Realized g v ev u₀)
    (K : Scale) {a} (ha : 0 < a) :
    ∃ (δ : ℋ ℝ) (u : ℋ Profile) (L : ℋ (Forms E)), Tuned K g S.t₀ S.s v ev a δ u L := by
  obtain ⟨R, hR, pulse⟩ := S.pulse_of_window r
  let P (w : ℋ (Attempt E)) :=
    Ev (0 < w.1) ∧ Ev (Pulse g S.t₀ S.s v ev w.1 w.2.1 w.2.2) ∧
    K.Mag 0 w.1 ∧
    (∀ x : ℋ (X 4), K.g.Sym ⊤ w.2.1 x 1 1) ∧
    (∀ t : ℋ ℝ, K.g.Sym ⊤ w.2.2 t 1 1)
  let Q ε (w : ℋ (Attempt E)) := Ev (S.Aim a ε w.1 w.2.2)
  have hfin ε (hε : 0 < ε) : ∃ w, P w ∧ Q ε w := by
    obtain ⟨z, aim⟩ := S.aim K ha (ε := min R ε) (lt_min hR hε)
    obtain ⟨u, hu⟩ := pulse z (aim.1.trans_le (min_le_left ..))
    refine ⟨(z.δ, u, S.act z), ⟨Ev.all z.pos, Ev.all hu, K.const_mag z.pos.ne', ?_, ?_⟩,
      Ev.all (aim.mono (min_le_right ..))⟩
    · have hc : Continuous (fun x : ℝ × X 3 => X.cons x.1 x.2) := by fun_prop
      refine K.g.sym_of_compactSupport ?_
        (contDiff_iff_contDiffAt.mpr fun x => hu.profile x trivial)
      refine HasCompactSupport.of_support_subset_isCompact (((isCompact_closedBall S.t₀ z.δ).prod
        (isCompact_closedBall S.s.d z.δ)).image hc) ?_
      intro x hx
      obtain ⟨ht, hr⟩ := hu.loc x hx
      exact ⟨(x 0, X.tail x), ⟨ht, (norm_le_len _).trans hr⟩, X.cons_tail x⟩
    · refine K.g.sym_of_compactSupport ?_
        (contDiff_iff_contDiffAt.mpr fun x => hu.smooth x trivial)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall S.t₀ z.δ) ?_
      intro t ht
      exact le_of_not_gt fun h => ht (hu.duration t h)
  have hp : Sat P := by unfold P; sati
  have hq ε : Sat (Q ε) := by unfold Q; sati
  have mono : Monotone Q := fun _ _ e _ h => Ev.mono h fun t => t.mono e
  obtain ⟨w, ⟨h₀, hu, hm, hs, hL⟩, he⟩ := hp.compact_eps hq mono hfin
  unfold Q at he
  refine ⟨w.1, w.2.1, w.2.2, hu, h₀, ?_, hm, hs, hL, ?_⟩
  · exact fun ε hp => (he ε hp).mono fun h => h.1
  · have eq : S.s.test ev = S.s.test S.read := by
      rw [Detector.test, (r.read.iteratedFDeriv ℝ 2).eq_of_nhds]
      rfl
    rw [eq, ← r.outer]
    exact fun ε hp => (he ε hp).mono fun h => h.2

end Scene

end

-- end internal

public section

open ER Set Filter Topology

theorem device_smul (g : Ten ℝ) (h : ℝ) (H : X 3 → Ten ℂ) (y z : X 3 → ℝ) :
    device g (h • H) y z = h ^ 4 * device g H y z := /-impl-/
  law_smul g h H y z

theorem device_congr (g : Ten ℝ)
    {H H' : X 3 → Ten ℂ} {y z y' z' : X 3 → ℝ}
    (h : EqOn H H' (shell 3))
    (hy : ∀ d ∈ shell 3, H d ≠ 0 → y d = y' d)
    (hz : ∀ d ∈ shell 3, H d ≠ 0 → z d = z' d) :
    device g H y z = device g H' y' z' := /-impl-/
  law_congr g h hy hz

/-- Production of pulses on the desired tests, with short duty and
near rank-one effect (see `Tuned`). -/
theorem tune (K : Scale) (t₀ : ℝ)
    {s : Detector} (hs : s.Good)
    {g : ℝ → Ten ℝ} (hg : ∀ᶠ t in 𝓝 t₀, Temporal (unpack (g t)) ∧ CAt ⊤ g t)
    {v : Columns} (hv : ∀ᶠ x in 𝓝 (X.cons t₀ s.d), X.tail x ∈ shell 3 →
      CAt ⊤ v x ∧ Carve.Stereo (g (x 0)) (Mat.skyQ (unpack (g (x 0))) (X.tail x)) (v x))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ev : X 3 → E →L[ℝ] ℝ} (he : CAt 3 ev s.d)
    {a : ℝ} (ha : 0 < a) :
    ∃ (δ : ℋ ℝ) (u : ℋ Profile) (L : ℋ (Forms E)), Tuned K g t₀ s v ev a δ u L := /-impl-/ by
  obtain ⟨S, u₀, rfl, rfl, r⟩ := Scene.exists_realized t₀ hs hg hv he
  exact S.tune r K ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
