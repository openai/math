module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureIntervalAndTags
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Quad
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Loop.Beat
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.IndexSetSummation
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.AnalyticDisc.Reproduce

/-!
# Pulse shapes and the algebra of exact extrapolation

Towards Paper III §N5. Two independent ingredients; both exploit
quadrature exact on the whole Tate algebra.

* A pair of pulses, actor and sensor. Each is invisible to
  every Tate test. Yet testing the double primitive of the
  actor against the sensor gives one.

* Repetitions indexed by quadrature nodes. We test signals (one
  value per repetition) by the total pairing against test families.
  The polarized relations introduced here will let us extrapolate
  pulsed interactions exactly to a central time.

Time sampling is linked to both via soft segment continuation.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol
namespace Pulse

abbrev unitTime := uIcc (0 : 𝓡) 1

theorem norm_unitTime {x : 𝓡} (h : x ∈ unitTime) : ‖x‖ ≤ 1 :=
  (dc_norm_step h).trans norm_one.le

private theorem ni_test {g : 𝓡 → 𝓡} (h : IsTate g) : NearlyInternalOn g unitTime :=
  h.niOn_unit.mono fun _ hx => norm_unitTime hx

/-! ### Pulse shapes -/

/-- Both pulses live strictly inside their slot. -/
abbrev pulseCore := Icc (1 / 3 : 𝓡) (2 / 3)

structure PulseShape (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  jet : ∀ t, JetBound {v | ‖v‖ ≤ 1} f t 1
  zero : ∀ t ∉ pulseCore, f t = 0
  blind {g : 𝓡 → 𝓡} : IsTate g → intervalIntegral 0 1 (fun t => g t • f t) = 0

/-- Two invisible pulse shapes, calibrated with exact unit coupling. -/
structure Shapes where
  play : 𝓡 → 𝓡
  hear : 𝓡 → 𝓡
  play_shape : PulseShape play
  hear_shape : PulseShape hear
  couple : intervalIntegral 0 1
    (fun t => hear t * intervalIntegral 0 t (fun s => intervalIntegral 0 s play)) = 1

namespace PulseShape

variable {f : 𝓡 → 𝓡}

lemma left (hf : PulseShape f) : f 0 = 0 := hf.zero _ (by norm_num [pulseCore])
lemma right (hf : PulseShape f) : f 1 = 0 := hf.zero _ (by norm_num [pulseCore])

lemma ni (hf : PulseShape f) : NearlyInternalOn f unitTime := hf.reg.ni.mono (subset_univ _)

lemma mul (hf : PulseShape f) {a : 𝓡} (ha : ‖a‖ ≤ 1) : PulseShape (fun t => a * f t) where
  reg := (RegularOn.const a).mul hf.reg
  jet t := ((JetBound.const a).mul (hf.jet t)).mono ((mul_one _).trans_le ha)
  zero t ht := by rw [hf.zero _ ht, mul_zero]
  blind hg := by simpa only [smul_eq_mul, mul_assoc] using hf.blind (hg.mul (IsTate.const a))

lemma diff (hf : PulseShape f) (t) : HasDerivAt f (deriv f t) t :=
  (hf.jet t).reg.diff.hasDerivAt

lemma slope (hf : PulseShape f) : PulseShape (deriv f) := by
  have e : deriv f = dirDerivWithin univ 1 f := by funext t; rw [dirDerivWithin_one, derivWithin_univ]
  have h : Regular (deriv f) := e.symm ▸ hf.reg.cd uniqueDiffOn_univ _
  have n := h.ni.mono (subset_univ unitTime)
  refine ⟨h, fun t => ?_, fun t ht => ?_, ?_⟩
  · rw [e]
    exact (hf.jet t).cd norm_one.le
  · have a : f =ᶠ[𝓝 t] fun _ => 0 :=
      Eventually.mono (isClosed_Icc.isOpen_compl.mem_nhds ht) (fun _ hs => hf.zero _ hs)
    rw [a.deriv_eq, deriv_const]
  · intro g hg
    rw [intervalIntegral_parts (ni_test hg) (ni_test hg.deriv) hf.ni n
      (fun _ hs => (hg.differentiableAt (norm_unitTime hs)).hasDerivAt.hasDerivWithinAt)
      (fun _ _ => (hf.diff _).hasDerivWithinAt),
      hf.blind hg.deriv, hf.left, hf.right]
    simp

lemma intervalIntegral_slope (hf : PulseShape f) (t) : intervalIntegral 0 t (deriv f) = f t := by
  rw [intervalIntegral_eq_sub (hf.reg.ni.mono (subset_univ _))
    (fun _ _ => (hf.diff _).hasDerivWithinAt), hf.left, sub_zero]

/-- Normalize by a scalar of unit magnitude. -/
lemma shapes (hf : PulseShape f)
    (h : 1 ≤ ‖intervalIntegral 0 1 (fun t => f t * f t)‖) : Nonempty Shapes := by
  set c := intervalIntegral 0 1 (fun t => f t * f t)
  have hc : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h)
  have b : ‖c⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h

  refine ⟨_, _, hf.slope.slope, hf.mul b, ?_⟩
  simp_rw [hf.slope.intervalIntegral_slope, hf.intervalIntegral_slope, mul_assoc]
  trans c⁻¹ * c
  · exact intervalIntegral_smul (hf.ni.mul hf.ni) _
  · exact inv_mul_cancel₀ hc

end PulseShape

instance : Nonempty Shapes := by
  obtain ⟨f, hr, hj, hz, hb, h⟩ := exists_pulse
  exact PulseShape.shapes ⟨hr, hj, hz, hb _⟩ h

end Pulse

/-- A soft waveform sampled along a short affine segment
continues to a Tate function of the segment parameter. -/
lemma Loop.Soft.continues {l : Loop} {g : 𝓡 → 𝓡} (h : l.Soft g)
    {x δ} (hx : x ∈ l.span) (hδ : ‖δ‖ < l.width) :
    ∃ f, IsTate f ∧ ∀ t, ‖t‖ ≤ 1 → x + t * δ ∈ l.span → g (x + t * δ) = f t := by
  let d := cpowN (Real.log l.width)
  have p : 0 < d := cpowN_pos _
  have e : ‖d‖ = l.width := norm_cpowN_log l.pos
  have v : d ∈ l.step := e.le
  let r := δ / d
  have small : ‖r‖ < 1 := by simpa [r, e, div_lt_one l.pos] using hδ

  obtain ⟨A, k⟩ := h.jet
  refine ⟨_, (CJet.lineTaylor (k _ hx) v).tate small, ?_⟩
  intro t ht m
  have b : ‖r * t‖ < 1 :=
    (norm_mul ..).trans_lt ((mul_le_of_le_one_right (norm_nonneg r) ht).trans_lt small)
  have eq : t * δ = (r * t) • d := by
    rw [mul_comm r, smul_eq_mul, mul_assoc, div_mul_cancel₀ _ p.ne']
  rw [eq] at m ⊢

  have F : Monotone (fun u : 𝓡 => x + u • d) := fun _ _ huv =>
    add_le_add_right (mul_le_mul_of_nonneg_right huv p.le) _
  have y := F.mapsTo_uIcc (a := 0) (b := r * t)
  simp only [zero_smul, add_zero] at y
  have j := y.mono_right (ordConnected_Icc.uIcc_subset hx m)
  symm
  apply RegOn.lineTaylor_eq h.reg (A := A) l.openU b (fun _ hu => l.within (j hu))
  exact fun _ hu _ => (k _ (j hu)).bound _ fun _ hw =>
    (List.mem_replicate.mp hw).2.symm ▸ v

/-! ### Replay -/

namespace Pulse
open Index

open Quad (origin)

/-- Repetitions, indexed by equispaced quadrature nodes in [1/2, 1] —
unit magnitude, pairwise unit separation. -/
abbrev Copy := Index.Range Quad.origin.count
def key (i : Copy) := Quad.origin.node (encode i)
def mass (i : Copy) := Quad.origin.weight (encode i)

lemma key_sample (i) : key i ∈ Quad.sample := Quad.origin.node_mem _ (Index.mem i)
lemma key_pos (i) : 0 < key i := (by norm_num : (0 : 𝓡) < 1 / 2).trans_le (key_sample i).1

@[simp] lemma norm_key (i) : ‖key i‖ = 1 :=
  Quad.norm_sample_eq (key_sample i)

lemma norm_mass (i) : ‖mass i‖ ≤ 1 := Quad.origin.norm_weight _ (Index.mem i)

lemma size_copy : ‖Index.size Copy‖ = 1 := Quad.origin.norm_count

lemma key_var : Varies key :=
  Varies.encode.comp Quad.origin.nodeNI Index.mem

lemma mass_var : Varies mass :=
  Varies.encode.comp Quad.origin.weightNI Index.mem

lemma replay {f} (hf : IsTate f) :
    total (fun i => mass i * f (key i)) = f 0 :=
  (isum_congr (f := fun x => mass (decode x) * f (key (decode x)))
    (g := fun x => Quad.origin.weight x * f (Quad.origin.node x))
    (fun x hx => by dsimp [mass, key]; rw [encode_decode _ hx])).trans (Quad.apply_origin hf)

lemma key_gap {i j} (h : ‖key i - key j‖ < 1) : i = j := by
  by_contra ne
  exact not_lt_of_ge (Quad.origin.node_sep (integer i) (integer j) (inj.ne ne)) h

/-! ### Polarization -/

/-- A scalar Tate sample with zeroth coefficient. -/
def Sample (a : Copy → 𝓡) (x : 𝓡) : Prop :=
  ∃ f, IsTate f ∧ a = (fun i => f (key i)) ∧ x = f 0

namespace Sample
variable {a b : Copy → 𝓡} {x y : 𝓡}

lemma const (c : 𝓡) : Sample (fun _ => c) c :=
  ⟨_, IsTate.const _, rfl, rfl⟩

lemma of_key : Sample key 0 := ⟨_, IsTate.id, rfl, rfl⟩

lemma mul (ha : Sample a x) (hb : Sample b y) :
    Sample (fun i => a i * b i) (x * y) := by
  obtain ⟨_, hf, rfl, rfl⟩ := ha
  obtain ⟨_, hg, rfl, rfl⟩ := hb
  exact ⟨_, hf.mul hg, rfl, rfl⟩

lemma varies (ha : Sample a x) : Varies a := by
  obtain ⟨_, hf, rfl, rfl⟩ := ha
  exact key_var.comp hf.niOn_unit (fun i => (norm_key i).le)

lemma replay (ha : Sample a x) :
    total (fun i => mass i * a i) = x := by
  obtain ⟨_, hf, rfl, rfl⟩ := ha
  exact replay hf

end Sample

/-- A family of tests on the repetitions, stable under multiplication
by sampled Tate functions. Each test consists of a signal and
a prospective lead. -/
structure Tests where
  test : (Copy → 𝓡) → 𝓡 → Prop
  varies {a x} : test a x → Varies a
  mul {a b x y} : test a x → Sample b y → test (fun i => a i * b i) (x * y)

namespace Tests
variable {P : Tests}

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F]

/-- The pairing against any test returns exactly the pairing of leads. -/
structure Fits (P : Tests) (f : Copy → E) (u : E) : Prop where
  varies : Varies f
  pair {a x} : P.test a x → total (fun i => a i • f i) = x • u

variable [ModelVectorSpace E E₀] [ModelVectorSpace F F₀]
variable {f g : Copy → E} {u v : E} {a : Copy → 𝓡} {x : 𝓡}

lemma Fits.zero : P.Fits (fun _ => (0 : E)) 0 where
  varies := .const _
  pair _ := by simp [total_zero]

lemma Fits.add (hf : P.Fits f u) (hg : P.Fits g v) :
    P.Fits (fun i => f i + g i) (u + v) where
  varies := hf.varies.add hg.varies
  pair h := by
    simp_rw [smul_add]
    rw [total_add ((P.varies h).smul hf.varies) ((P.varies h).smul hg.varies),
      hf.pair h, hg.pair h]

lemma Fits.smul (hf : P.Fits f u) (ha : Sample a x) :
    P.Fits (fun i => a i • f i) (x • u) where
  varies := ha.varies.smul hf.varies
  pair h := by simpa only [mul_smul] using hf.pair (P.mul h ha)

lemma Fits.neg (hf : P.Fits f u) : P.Fits (fun i => -f i) (-u) := by
  simpa using hf.smul (.const (-1))

lemma Fits.map {L : E →L[𝓡] F} (hf : P.Fits f u) (hL : NearlyInternal L) :
    P.Fits (fun i => L (f i)) (L u) where
  varies := hL.after hf.varies
  pair h := by
    simp_rw [← map_smul]
    rw [total_map ((P.varies h).smul hf.varies) hL (map_sub L), hf.pair h]

lemma Fits.linear [FiniteDimensional 𝓡 E] (hf : P.Fits f u) (L : E →ₗ[𝓡] F) :
    P.Fits (fun i => L (f i)) (L u) :=
  hf.map (NearlyInternalOn.id.clm L.toContinuousLinearMap)

/-- The dual family. -/
def polar (P : Tests) : Tests where
  test := P.Fits
  varies h := h.varies
  mul := by
    intro a b x y h j
    simpa only [smul_eq_mul, mul_comm y x, mul_comm (b _) (a _)] using h.smul j

/-- Weight the test while keeping its lead. -/
def scale (P : Tests) {w : Copy → 𝓡} (hw : Varies w) : Tests where
  test a x := ∃ b, P.test b x ∧ a = (fun i => w i * b i)
  varies := by
    rintro _ _ ⟨b, h, rfl⟩
    exact hw.mul (P.varies h)
  mul := by
    rintro _ _ _ _ ⟨b, h, rfl⟩ j
    exact ⟨_, P.mul h j, funext fun _ => mul_assoc ..⟩

omit [ModelVectorSpace E E₀] in
/-- A sampled weight vanishing in the extrapolation slot
downgrades leads to zero. -/
lemma Fits.drop (hf : P.Fits f u) {w} (hw : Sample w 0) :
    (P.scale hw.varies).Fits f 0 where
  varies := hf.varies
  pair := by
    rintro _ x ⟨b, h, rfl⟩
    simpa [mul_comm (w _) (b _)] using hf.pair (P.mul h hw)

/-- Extraction, scalar output. -/
lemma Fits.extract {f g : Copy → 𝓡} {u v w} {hw : Varies w}
    (hf : (P.polar.scale hw).Fits f u) (hg : P.Fits g v) :
    total (fun i => w i * (f i * g i)) = u * v := by
  rw [mul_comm u v]
  simp_rw [mul_comm (f _) (g _), ← mul_assoc]
  exact hf.pair ⟨g, hg, rfl⟩

/-- Plain Tate tests. -/
def base : Tests := ⟨Sample, Sample.varies, Sample.mul⟩

end Tests

/-! ### Balanced test families

Slot widths Δ, a Tate sample with lead zero. We use a fixed
height h as actuator weight, with size like Δ^(-3/2). As
sensor weight w we must then use mass/(h·Δ³), paying for
three time integrations (two between actuator and displacement;
one in measurement).
-/

variable [p : Params]

abbrev tickSize := cpowN (p.B 690 * (-1.05))
abbrev playWeight := cpowN (p.B 690 * 1.575)

def depth (i) := key i * tickSize

lemma sample_depth : Sample depth 0 := by
  unfold depth
  simpa using Sample.of_key.mul (.const tickSize)

lemma depth_var : Varies depth := sample_depth.varies

lemma depth_pos (i) : 0 < depth i := mul_pos (key_pos i) (cpowN_pos _)

lemma norm_depth (i) : ‖depth i‖ = peak (-1.05) := by simp [depth, tickSize]

def hearWeight (i) := mass i / (playWeight * depth i ^ 3)

lemma hearWeight_var : Varies hearWeight :=
  mass_var.ni.div ((Varies.const playWeight).ni.mul (depth_var.ni.pow _))
    (fun _ _ => mul_ne_zero (cpowN_pos _).ne' (pow_ne_zero _ (depth_pos _).ne'))

/-- Multiply tests by the slot widths. -/
abbrev Tests.shift (P : Tests) := P.scale depth_var

/-- Tests at displacement level: Δw times the plain Tate tests.
This is dictated by the sensor weights w in conjunction with dt. -/
def readLevel := Tests.base.scale (depth_var.mul hearWeight_var)
abbrev stateLevel := readLevel.shift
abbrev playLevel := stateLevel.shift
abbrev hearLevel := readLevel.polar.shift

/-- Sensor weights fit at the measurement level. -/
lemma hearWeight_fit : hearLevel.Fits hearWeight 1 where
  varies := hearWeight_var
  pair := by
    rintro _ x ⟨a, h, rfl⟩
    have u : readLevel.test (fun i => depth i * hearWeight i) 1 :=
      ⟨_, Sample.const 1, by simp⟩
    have h : readLevel.Fits a x := h
    simpa [mul_assoc, mul_comm (a _) (hearWeight _)] using h.pair u

/-- Actuator weights: at this level all factors assemble into
the quadrature masses. -/
lemma playWeight_fit : playLevel.Fits (fun _ => playWeight) 1 where
  varies := .const _
  pair := by
    rintro _ x ⟨_, ⟨_, ⟨a, h, rfl⟩, rfl⟩, rfl⟩
    rw [smul_eq_mul, mul_one]
    refine Eq.trans (congrArg total (funext fun i => ?_)) (Sample.replay h)
    have h : playWeight ≠ 0 := (cpowN_pos _).ne'
    simp only [smul_eq_mul, hearWeight]
    field_simp [h, (depth_pos i).ne']

end Pulse
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
