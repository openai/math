module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Service
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Input
public import OAI.Analysis.Harmonic.SolidHarmonic.Gauge
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColLinear
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import OAI.Analysis.AsymptoticField.Step
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Picard
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Playback
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Algebra
import OAI.Analysis.AsymptoticField.VecDescent
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Point
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.BeaconRegistration.Tuning

/-!
## Beacon spatial test

Paper IV GJ.b. The **second pulse alone** already separates frames:
on the coordinate axes, action of infinitesimal rotation on the
quadratic has visible pure-square coefficients. We use this to
simplify the beacon to a single pulse.

Here we give the kernel test on quadratic velocity jets: application
of an instantaneous infinitesimal similarity and boost to the pulse
shape has full rank. Pass to Col with a fixed linear left inverse,
hence unit cost to read this spatial data from quadratic Taylor jets.
-/

section
open Analysis.AsymptoticField VJet Set PotentialSynthesis.Build
open scoped FastVector FastVJet FastCol

theorem contrast : Q (unitVec 0 + unitVec 1) = unitVec 2 := by
  ext i
  fin_cases i <;> simp +decide [Q_apply]

theorem axial (i) (t : ℝ) : Q (t • unitVec i) = 0 := by
  ext j
  by_cases h : j + 1 = i
  · subst i; simp [Q_apply]
  · simp [Q_apply, h]

theorem dilation (l : ℝ) (x : R3) :
    l • Q x - strain x (l • x) = -(l • Q x) := by
  rw [map_smul, Q_eq]
  module

theorem kernel {l : ℝ} {w T v : R3}
    (h : ∀ x, l • Q x + cross w (Q x) - strain x (l • x + cross w x + T) + v = 0) :
    l = 0 ∧ w = 0 ∧ T = 0 ∧ v = 0 := by
  obtain rfl : v = 0 := by simpa [Q_eq] using h 0
  have axis (i : Fin 3) (t : ℝ) : t * (-(w i * t) + T (i + 1)) = 0 := by
    let x : R3 := t • unitVec (i + 2)
    have hz : strain x (l • x + cross w x + T) = 0 := by
      simpa [-map_add, show Q x = 0 from axial _ _] using h x
    have u := congrArg (fun y : R3 => y i) hz
    simpa [-map_add, strain_apply, cross_apply_fin, x, add_assoc,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] using u
  obtain rfl : w = 0 := by
    ext i
    change w i = 0
    linear_combination -(axis i 1) / 2 - (axis i (-1)) / 2
  obtain rfl : T = 0 := by
    ext i
    simpa using axis (i - 1) 1
  refine ⟨?_, rfl, rfl, rfl⟩
  specialize h (unitVec 0 + unitVec 1)
  simp only [cross_zero_left, add_zero, dilation, neg_eq_zero] at h
  rw [contrast] at h
  simpa using congrArg (fun y : R3 => y 2) h

section
variable [HarmGauge] {b : VJet 2} (hb : b.eval = Q)
include hb

theorem inverse :
    ∃ L : VJet 2 →L[ℝ] Frame3, ∀ p v, L (gen p b + constantVec 2 v) = p := by
  let U := (gen.flip b).toLinearMap.coprod (constant 2).toLinearMap
  have ker : U.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    suffices ∀ l (w T v : R3), U ((l, w.ofLp, T.ofLp), v) = 0 → ((l, w.ofLp, T.ofLp), v) = 0 by
      rintro ⟨⟨l, w, T⟩, v⟩
      exact this l (WithLp.toLp _ w) (WithLp.toLp _ T) v
    intro l w T v h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := kernel (l := l) (w := w) (T := T) (v := v) (fun x => by
      have he : evalL x (gen (l, w.ofLp, T.ofLp) b + constant 2 v) = evalL x 0 :=
        congrArg (evalL x) h
      rw [map_add, map_zero] at he
      change eval _ x + eval _ x = _ at he
      rw [HarmGauge.generates_gen, eval_constant, hb, (Q_deriv x).fderiv] at he
      exact he)
    rfl
  obtain ⟨G, hG⟩ := U.exists_leftInverse_of_injective ker
  exact ⟨((LinearMap.fst ..).comp G).toContinuousLinearMap, fun p v =>
    congrArg Prod.fst (DFunLike.congr_fun hG (p, WithLp.toLp _ v))⟩

theorem dilate [HarmTheory] : gen (1, 0, 0) b = -b := by
  apply eval_injective
  funext x
  change eval _ x = evalL x (-b)
  rw [map_neg]
  change _ = -(eval b x)
  refine (HarmGauge.generates_gen 2 1 0 0 b x).trans ?_
  rw [hb, (Q_deriv x).fderiv]
  simpa only [cross_zero_left, add_zero, one_smul] using dilation 1 x

end

variable [Scale]

/-- Spatial building block and tests for the beacon field. -/
public structure Probe where
  seed : Col (VJet 2)
  test : Col (VJet 2) →L[𝓡] CFrame3
  norm_seed : ‖seed‖ ≤ 1
  norm_test : ‖test‖ ≤ 1
  seed_zero : ceval seed 0 = 0
  loud : ceval seed (asymptoticUnitVec 0 + asymptoticUnitVec 1) = asymptoticUnitVec 2
  dark : jacobianWithin univ (ceval seed) 0 = 0
  read (p v) : test (cgen p seed + cconstant 2 v) = p
  dilate : cgen (1, 0, 0) seed = -seed

open scoped Matrix.Norms.Elementwise in
public theorem probe [HarmTheory] [HarmCol] [HarmGauge] : Nonempty Probe := by
  obtain ⟨b, hb⟩ := AsymptoticSynthesis.harm_eval Q_harmonic
  obtain ⟨L, hL⟩ := inverse hb
  have B := represents_fixed b
  have z : VRep (fun _ => (0 : R3)) 0 := Represents.zero
  refine ⟨⟨fixed b, actCLM _ _ (fixed L), norm_fixed_le _, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [norm_actCLM]
    exact norm_fixed_le _
  · refine (represents_ceval B z).eq_of_eq .zero (.of_forall fun _ => ?_)
    simp [hb, Q_eq]
  · have e : VRep (fun _ => (unitVec 0 + unitVec 1 : R3))
      (asymptoticUnitVec 0 + asymptoticUnitVec 1) :=
      Represents.add (vrep_unitVec 0) (vrep_unitVec 1)
    refine (represents_ceval B e).eq_of_eq (vrep_unitVec 2) (.of_forall fun _ => ?_)
    rw [hb, contrast]
  · refine (represents_jacobianWithin_ceval B z).eq_of_eq .zero (.of_forall fun _ => ?_)
    ext i j
    simp [hb, partialDeriv, (Q_deriv 0).fderiv]
  · intro p v
    obtain ⟨_, hp⟩ := exists_represents p
    obtain ⟨_, hv⟩ := exists_represents v
    exact ((represents_fixed L).actCLM CFrame3
      ((represents_cgen _ hp B).add (represents_cconstant _ hv))).eq_of_eq
      hp (.of_forall fun _ => hL ..)
  · have f : Represents (fun _ => ((1, 0, 0) : Frame3)) ((1, 0, 0) : CFrame3) :=
      .prod .one (.prod .zero .zero)
    exact (represents_cgen _ f B).eq_of_eq B.neg (.of_forall fun _ => dilate hb)

end

/-!
## Two time windows for a single quadratic beacon pulse

* `track`: a primitive vanishing at both ends.
* `tone` (its derivative): constant on I, linearly varying on II.
* `flash` and `glow`: unit mass, isolating windows I and II.
* Three tests to recover dilation and time action.
-/

section
open Analysis.AsymptoticField Set Filter
open scoped FastCol Topology

variable [Scale]

@[expose] public section

abbrev start : 𝓡 := 0.11
abbrev stop : 𝓡 := 0.12
abbrev span : Set 𝓡 := uIcc start stop

lemma gap : (start : 𝓡) < stop := by norm_num [start, stop]

lemma span_eq : span = Icc start stop := uIcc_of_le gap.le

lemma span_sub : span ⊆ Icc (0 : 𝓡) 1 := by
  rw [span_eq]
  exact Icc_subset_Icc (by norm_num [start]) (by norm_num [stop])

lemma time_norm {t} (ht : t ∈ span) : ‖t‖ ≤ 1 :=
  col_unit_le (span_sub ht)

lemma length : ‖(stop : 𝓡) - start‖ ≤ 1 :=
  col_unit_le (by constructor <;> norm_num [start, stop])

abbrev unit : Set 𝓡 := {v | ‖v‖ ≤ 1}

/-- Smooth unit cost profile, vanishing near the complement of the window. -/
structure Note (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  jet t : JetBound unit f t 1
  rest {t} : t ∉ Ioo start stop → f =ᶠ[𝓝 t] fun _ => 0

lemma velocity {f : 𝓡 → 𝓡} (hf : Regular f) (t : 𝓡) : HasDerivAt f (deriv f t) t :=
  (differentiableOn_univ.mp hf.diff t).hasDerivAt

lemma still {f : 𝓡 → 𝓡} {t c} (h : f =ᶠ[𝓝 t] fun _ => c) :
    deriv f =ᶠ[𝓝 t] fun _ => 0 := by
  simpa only [deriv_const'] using h.deriv

lemma note_deriv {f} (reg : Regular f) (jet : ∀ t, JetBound unit f t 1)
    (rest : ∀ t ∉ Ioo start stop, deriv f =ᶠ[𝓝 t] fun _ => 0) :
    Note (deriv f) where
  reg := deriv_as_dirDerivWithin f ▸ reg.cd uniqueDiffOn_univ _
  jet t := deriv_as_dirDerivWithin f ▸ (jet t).cd norm_one.le
  rest ht := rest _ ht

lemma Note.dot {f} (hf : Note f) : Note (deriv f) :=
  note_deriv hf.reg hf.jet (fun _ ht => still (hf.rest ht))

lemma Note.off {f t} (hf : Note f) (ht : t ∉ Ioo start stop) : f t = 0 :=
  (hf.rest ht).eq_of_nhds

abbrev width : 𝓡 := 1000⁻¹
abbrev edge (a : 𝓡) := cramp a width

/-- Bounded walk. -/
def track (t : 𝓡) :=
  edge 0.1105 t * (1 - edge 0.118 t) * (1 - edge 0.114 t * (1 - 2⁻¹ * t)) * t

/-- Waveform. -/
abbrev tone := deriv track

abbrev flash := deriv (edge 0.112)
abbrev glow := deriv (edge 0.116)

/-- The second window's centroid. -/
def center : 𝓡 := intervalIntegral start stop (fun t => glow t * t)

end

variable {a t : 𝓡}

lemma width_pos : (0 : 𝓡) < width := by norm_num [width]

lemma before (h : t < a) : edge a =ᶠ[𝓝 t] fun _ => 0 :=
  (gt_mem_nhds h).mono fun _ h => cramp.left width_pos h.le

lemma after (h : a + width < t) : edge a =ᶠ[𝓝 t] fun _ => 1 :=
  (lt_mem_nhds h).mono fun _ h => cramp.right width_pos h.le

lemma edge_regular (a) : Regular (edge a) := cramp.reg a width

lemma edge_jet (a t) : JetBound unit (edge a) t 1 :=
  cramp.jetNorm (by rw [width, norm_inv, norm_ofNat_col, inv_one])

abbrev within (a : 𝓡) := start < a ∧ a + width < stop

abbrev window (a : 𝓡) := Icc a (a + width)

lemma edge_quiet (h : t ∉ window a) : deriv (edge a) =ᶠ[𝓝 t] fun _ => 0 :=
  (lt_or_ge t a).elim (fun l => still (before l))
    (fun r => still (after (not_le.mp fun h' => h ⟨r, h'⟩)))

lemma note_edge (ha : within a) : Note (deriv (edge a)) :=
  note_deriv (edge_regular a) (edge_jet a) fun _ ht =>
    edge_quiet (fun h => ht ⟨ha.1.trans_le h.1, h.2.trans_lt ha.2⟩)

lemma mass_edge (ha : within a) : intervalIntegral start stop (deriv (edge a)) = 1 := by
  rw [intervalIntegral_eq_sub ((edge_regular a).ni.mono (subset_univ _))
    (fun t _ => (velocity (edge_regular a) t).hasDerivWithinAt),
    (after ha.2).eq_of_nhds, (before ha.1).eq_of_nhds, sub_zero]

lemma f_day : within 0.112 := by norm_num [within, width, start, stop]
lemma g_day : within 0.116 := by norm_num [within, width, start, stop]

public lemma flash_note : Note flash := note_edge f_day
public lemma glow_note : Note glow := note_edge g_day
public lemma flash_mass : intervalIntegral start stop flash = 1 := mass_edge f_day
lemma glow_mass : intervalIntegral start stop glow = 1 := mass_edge g_day

lemma track_rest (ht : t ∉ Ioo start stop) : track =ᶠ[𝓝 t] fun _ => 0 := by
  rcases le_or_gt t start with h | h
  · have w : t < 0.1105 := h.trans_lt (by norm_num [start])
    exact (before w).mono fun _ e => by rw [track, e, zero_mul, zero_mul, zero_mul]
  · have k : stop ≤ t := not_lt.mp fun h' => ht ⟨h, h'⟩
    have w : 0.118 + width < t := lt_of_lt_of_le (by norm_num [stop, width]) k
    exact (after w).mono fun _ e => by rw [track, e, sub_self, mul_zero, zero_mul, zero_mul]

lemma track_note : Note track where
  reg :=
    let c := RegularOn.const (S := univ (α := 𝓡)) (1 : 𝓡)
    (((edge_regular _).mul (c.sub (edge_regular _))).mul
      (c.sub ((edge_regular _).mul (c.sub ((RegularOn.const _).mul .id))))).mul .id
  rest := track_rest
  jet t := by
    by_cases h : t ∈ Ioo start stop
    · have i : JetBound unit (fun s => s) t 1 :=
        .id_box (time_norm (mem_uIcc_of_le h.1.le h.2.le))
      have c : JetBound unit (fun _ => (1 : 𝓡)) t 1 := .const_of norm_one.le
      have q : JetBound unit (fun _ => (2⁻¹ : 𝓡)) t 1 :=
        .const_of (by rw [norm_inv, norm_ofNat_col, inv_one])
      exact (((edge_jet _ t).mul_one_left (c.sub_same (edge_jet _ t))).mul_one_left
        (c.sub_same ((edge_jet _ t).mul_one_left (c.sub_same (q.mul_one_left i))))).mul_one_left i
    · exact (JetBound.zero zero_le_one).congr (track_rest h)

public lemma tone_note : Note tone := track_note.dot

lemma track_range (t : 𝓡) : track t ∈ Icc (0 : 𝓡) 1 := by
  by_cases h : t ∈ Ioo start stop
  · have i : t ∈ Icc 0 1 := span_sub (mem_uIcc_of_le h.1.le h.2.le)
    have e a : edge a t ∈ Icc 0 1 := ⟨cstep_nonneg _, cstep_le_one _⟩
    have m {a b : 𝓡} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a * b ∈ Icc 0 1 :=
      ⟨mul_nonneg ha.1 hb.1, ProductBound.le_one ha.2 hb.1 hb.2⟩
    exact m (m (m (e _) (Icc.one_sub_mem (e _)))
      (Icc.one_sub_mem (m (e _) (Icc.one_sub_mem (m (by constructor <;> norm_num) i))))) i
  · simp [track_note.off h]

lemma first (h : t ∈ window 0.112) : tone =ᶠ[𝓝 t] fun _ => 1 := by
  have q : track =ᶠ[𝓝 t] fun s => s := by
    filter_upwards [
      after (a := 0.1105) (lt_of_lt_of_le (by norm_num [width]) h.1),
      before (a := 0.114) (h.2.trans_lt (by norm_num [width])),
      before (a := 0.118) (h.2.trans_lt (by norm_num [width]))] with _ h k e
    simp [track, h, k, e]
  simpa only [deriv_id''] using q.deriv

lemma second (h : t ∈ window 0.116) : tone =ᶠ[𝓝 t] fun s => s := by
  have q : track =ᶠ[𝓝 t] fun s => (2⁻¹ : 𝓡) * s * s := by
    filter_upwards [
      after (a := 0.1105) (lt_of_lt_of_le (by norm_num [width]) h.1),
      after (a := 0.114) (lt_of_lt_of_le (by norm_num [width]) h.1),
      before (a := 0.118) (h.2.trans_lt (by norm_num [width]))] with _ h k e
    simp [track, h, k, e]
  refine q.deriv.trans (Eventually.of_forall fun s => ?_)
  exact (((hasDerivAt_id' s).const_mul _).mul (hasDerivAt_id' s)).deriv.trans (by ring)

lemma accent (ht : t ∈ Icc 0.112 0.113) : tone t = 1 :=
  (first ⟨ht.1, ht.2.trans (by norm_num [width])⟩).eq_of_nhds

@[expose] public section
lemma Note.ni {f} (hf : Note f) : NearlyInternalOn f span :=
  hf.reg.ni.mono (subset_univ _)

variable {X : Type} {E : ℕ → Type} [Model X E]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- A time sample. -/
abbrev sample (φ : 𝓡 → 𝓡) (y : 𝓡 → X) : X :=
  intervalIntegral start stop (fun t => φ t • y t)

private lemma sample_congr {φ : 𝓡 → 𝓡} {a} (off : ∀ t ∉ window a, φ t = 0)
    {y z : 𝓡 → X} (eq : EqOn y z (window a)) :
    sample φ y = sample φ z :=
  intervalIntegral_congr fun t _ => by
    by_cases h : t ∈ window a
    · rw [eq h]
    · rw [off t h, zero_smul, zero_smul]

lemma sample_flash {y z : 𝓡 → X}
    (h : ∀ t, tone t = 1 → deriv tone t = 0 → y t = z t) :
    sample flash y = sample flash z :=
  sample_congr (fun _ ht => (edge_quiet ht).eq_of_nhds) fun t ht =>
    h t (first ht).eq_of_nhds (still (first ht)).eq_of_nhds

variable [ModelVectorSpace X E]

private lemma sample_const {φ} (h : Note φ) (m : intervalIntegral start stop φ = 1) (x : X) :
    sample φ (fun _ => x) = x :=
  calc _ = (intervalIntegral start stop φ) • x := intervalIntegral_clm h.ni (.toSpanSingleton 𝓡 x)
       _ = x := by rw [m, one_smul]

lemma sample_flash_eq (x : X) : sample flash (fun _ => x) = x :=
  sample_const flash_note flash_mass x

lemma norm_center : ‖center‖ ≤ 1 :=
  (norm_intervalIntegral_le (glow_note.ni.mul NearlyInternalOn.id) (fun t ht =>
    (norm_mul_le ..).trans (ProductBound.le_one
      (glow_note.jet t).norm (norm_nonneg _) (time_norm ht)))).trans
    (by simpa using length)

end

public lemma sample_glow {y : 𝓡 → 𝓡} {r b : 𝓡}
    (h : ∀ t, tone t = t → deriv tone t = 1 → y t = r * t + b) :
    sample glow y = r * center + b ∧ sample (deriv glow) y = -r := by
  have e : EqOn y (fun t => r * t + b) (window 0.116) := fun t ht =>
    h t (second ht).eq_of_nhds ((second ht).deriv.eq_of_nhds.trans ((hasDerivAt_id' t).deriv))
  constructor
  · rw [sample_congr (fun _ ht => (edge_quiet ht).eq_of_nhds) e]
    have n := glow_note.ni.mul NearlyInternalOn.id
    refine Eq.trans (intervalIntegral_congr ?_)
      ((intervalIntegral_add ((NearlyInternalOn.const r).smul n)
      (glow_note.ni.smul (.const b))).trans
        (congrArg₂ (· + ·) (intervalIntegral_smul n r) (sample_const glow_note glow_mass b)))
    intro t _
    exact (mul_add ..).trans (congrArg (· + _) (mul_left_comm ..))
  · rw [sample_congr (fun _ ht => (still (edge_quiet ht)).eq_of_nhds) e]
    rw [← neg_eq_iff_eq_neg, eq_comm]
    refine Eq.trans (sample_const glow_note glow_mass r).symm
      ((intervalIntegral_parts glow_note.ni glow_note.dot.ni
      (((NearlyInternalOn.const r).mul .id).add (.const b)) (.const r)
      (fun t _ => (velocity glow_note.reg t).hasDerivWithinAt)
      (fun t _ => by simpa only [mul_one] using
        (((hasDerivAt_id' t).const_mul r).add_const b).hasDerivWithinAt (s := span))).trans ?_)
    rw [glow_note.off (t := start) (by simp), glow_note.off (t := stop) (by simp),
      zero_smul, zero_smul, sub_zero, zero_sub]

end

/-! ## The pulse -/

@[expose] public section
open Analysis.AsymptoticField HarmonicTransfer NominalLaunch VJet Set
open scoped FastCol FastVJet Matrix Matrix.Norms.Elementwise

variable [Scale]

abbrev level := cpowN (-1)

namespace Probe

variable (p : Probe)

/-- Paying for nonlinear travel by damping. -/
def motif := level • p.seed

/-- Single pulse with zero-integral waveform. -/
def pulse (t) := tone t • p.motif

abbrev flag : Insignia := ⟨p.pulse⟩

lemma damping : ‖p.motif‖ ≤ Real.exp (-1) := by
  rw [motif, norm_smul, norm_cpowN]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) p.norm_seed

lemma ready [Params] [FarApart] : letI := p.flag; Insignia.Ready := by
  let := p.flag
  have m : ‖p.motif‖ ≤ TwoRegionControl.e 212 := p.damping.trans (by tfast)
  exact ⟨⟨tone_note.reg.smul (.const _), fun t =>
    ((tone_note.jet t).smul_one_left (.const_of m)).mono_set fun v hv =>
      (show ‖v‖ ≤ (TwoRegionControl.e 212)⁻¹ by simpa using hv).trans (by tfast),
    fun {t} h => by_contra fun k => h
      (by change p.pulse t = 0; rw [pulse, tone_note.off k, zero_smul])⟩⟩

lemma contrast [HarmCol] {t} (ht : t ∈ Icc 0.112 0.113) :
    Real.exp (-2) ≤ ‖ceval (p.pulse t)
      (asymptoticUnitVec 0 + asymptoticUnitVec 1) - ceval (p.pulse t) 0‖ := by
  rw [pulse, accent ht, one_smul, motif, ceval_smul, ceval_smul, p.loud, p.seed_zero,
    smul_zero, sub_zero, norm_smul, norm_cpowN, norm_asymptoticUnitVec, mul_one]
  exact Real.exp_le_exp.mpr (by norm_num)

lemma quiet [HarmCol] (t) : jacobianWithin univ (ceval (p.pulse t)) 0 = 0 := by
  let c := tone t * level
  have e : ceval (p.pulse t) = fun x => c • ceval p.seed x :=
    funext fun _ => by rw [pulse, motif, smul_smul, ceval_smul]
  rw [e, jacobianWithin_smul_left, p.dark, smul_zero]

end Probe
end

/-!
## Crossing the beacon

Run a tiny autonomous field, reparameterized on the primitive clock
`track`, so the total motion is exactly the identity.
-/

section
open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Guard Return NominalLaunch
open PacketTravel VJet Set Metric
open scoped FastCol Matrix Matrix.Norms.Elementwise FastVJet

variable [Scale]

open Asymptotic.CW

variable [Params]

abbrev size := e 239
abbrev disk := closedBall (0 : AsymptoticVector3) size

abbrev budget := Real.exp (-1) * size ^ 2
abbrev clocks := Icc (0 : 𝓡) 1
abbrev days := Icc tTurn dStart

namespace Probe

variable (p : Probe)

def wind : Tiny.Wind := fun _ => ceval p.motif

variable [HarmCol] [FarApart]

lemma good : Tiny.Good clocks disk 1 budget p.wind where
  nonneg := by tfast
  small := by tfast
  stable {x y} hx h := by
    rw [disk, IsUltrametricDist.closedBall_eq_of_mem hx,
      mem_closedBall, dist_eq_norm]
    exact h.le.trans (by tfast)
  interval := ordConnected_Icc
  time h k := (k h).elim
  ni := (regular_ceval_at_jetNorm p.motif).ni.after NearlyInternalOn.id.snd
  reg _ _ := (regular_ceval_at_jetNorm p.motif).mono (subset_univ _)
  jet _ _ _ hx := cjet_ceval_ball p.damping (mem_closedBall_zero_iff.mp hx) (by tfast)

def path (t) := Tiny.step p.wind 0 (track t)

omit [Params] [HarmCol] [FarApart] in
lemma zero_time : (0 : 𝓡) ∈ clocks := left_mem_Icc.mpr zero_le_one

lemma stays (t) : MapsTo (p.path t) disk disk :=
  p.good.step_mapsTo zero_time (track_range t)

lemma ni_path : NearlyInternalOn (Function.uncurry p.path) (days ×ˢ disk) :=
  p.good.step_ni.comp
    ((NearlyInternalOn.const 0).prod
      ((track_note.reg.ni.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd))
    (fun _ hx => ⟨zero_time, track_range _, hx.2⟩)

lemma jet_path (t) (x) (hx : x ∈ disk) :
    JetBound (closedBall 0 (fee 300)⁻¹) (p.path t) x (fee 300) := by
  have j : JetBound (closedBall 0 1) (fun y : AsymptoticVector3 => y) x size :=
    .id (mem_closedBall_zero_iff.mp hx)
      (fun _ hy => (mem_closedBall_zero_iff.mp hy).trans (by tfast))
  have b := (p.good.step_jet zero_time (track_range t) hx).add j
  simp only [sub_add_cancel] at b
  exact (b.mono_set (closedBall_subset_closedBall (by tfast))).mono (by tfast)

variable [Main] (h : ∀ t ∈ days, Main.pulse t = p.pulse t)

include h

omit [Params] [FarApart] in
lemma speed {t} (ht : t ∈ days) (x) :
    ceval (Main.pulse t) x = tone t • p.wind (track t) x := by
  rw [h t ht, pulse, ceval_smul]; rfl

lemma ride : Rides days disk (fee 300)
    (fun t => ceval (Main.pulse t)) p.path where
  ni := p.ni_path
  reg t _ := p.good.step_reg zero_time (track_range t)
  jet t _ := p.jet_path t
  traj x hx := {
    ni := (p.ni_path.comp (NearlyInternalOn.id.prod (.const x)) (fun _ ht => ⟨ht, hx⟩) : _)
    deriv t ht := by
      rw [p.speed h ht]
      exact ((p.good.traj zero_time hx).deriv _ (track_range t)).scomp t
        (velocity track_note.reg t).hasDerivWithinAt (fun u _ => track_range u)
  }
  sound := {
    ni := ((tone_note.reg.ni.after NearlyInternalOn.id.fst).smul
      ((regular_ceval_at_jetNorm p.motif).ni.after NearlyInternalOn.id.snd)).congr
        (fun _ hx => p.speed h hx.1 _)
    reg _ _ := (regular_ceval_at_jetNorm _).mono (subset_univ _)
    div t _ x _ := cdiv_ceval _ x
    jet t ht y hy := by
      obtain ⟨x, hx, hy⟩ := hy
      have m : y ∈ disk := by
        rw [disk, IsUltrametricDist.closedBall_eq_of_mem (p.stays t hx)]
        exact closedBall_subset_closedBall (by tfast) hy
      rw [funext (p.speed h ht)]
      exact (((JetBound.const_of (tone_note.jet t).norm).smul_one_left
        (p.good.jet _ (track_range t) y m)).mono_set
          (closedBall_subset_closedBall (by tfast))).mono (by tfast)
  }

lemma cross : CanCross := by
  refine ⟨p.path, p.ride h, fun x hx => ?_, fun t _ x hx => ?_, fun t _ x hx y hy => ?_⟩
  · have c {t} (ht : t ∉ Ioo start stop) : p.path t x = x := by
      rw [path, track_note.off ht]
      exact p.good.start zero_time hx
    exact ⟨c (fun h => not_lt.mpr (by norm_num [tTurn, start]) h.1),
      c (fun h => not_lt.mpr (by norm_num [dStart, stop]) h.2)⟩
  · exact (mem_closedBall_zero_iff.mp (p.stays t hx)).trans (by tfast)
  · rw [path, p.good.step_iso zero_time (track_range t) hx hy]
    exact le_mul_of_one_le_left (norm_nonneg _) (by tfast)

omit h in
public lemma crossing (he : letI := p.flag; Embossed) : CanCross := by
  let := p.flag
  let : Embossed := he
  refine p.cross (fun _ ht => Embossed.agree ?_)
  exact ⟨ht.1, ht.2.trans (by norm_num [dStart])⟩

end Probe
end

end StableCascade.BeaconRegistration.Tuning

end

end OAI.MathematicalPhysics.NavierStokes
