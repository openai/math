module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Experiment.Bench
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations

/-!
# Criterion at fixed viscosity

An endpoint argument in two stages:

* Verify a criterion (`Bench.Passes`) of linearized estimates —
  only needed for finitely many signals (plus disturbances).
* The rest is qualitative real-variable analysis; see `Criterion` below.

In particular, we need not prove the pulse positioning against
arbitrary measures during the construction of the pressure model;
it suffices to plan a choice of pulse timing ensuring an
`Envelope` for a **single** measure at this seam.

Also here the observation theory for any bench of the right size,
and some tools for working with the criterion.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.Restart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory

namespace PressureFeedback.Experiment
open scoped FastNormed FastVector FastRealJet FastVorticity

variable {d : ℕ}

/-! ## Criterion and slack hypothesis -/

namespace Bench

variable (B : Bench d)

/-- Scorecard for the response. Add `net` (direct term minus signal)
to the inward velocity response; this should give approximately zero.
`sharp` tells whether to ask for pointwise accuracy during the measurement
interval in addition to the primitive estimate. -/
structure Tracks (κ : ℝ → ℝ) (w : ℝ → VF) (net : ℝ → VJet d)
    (ε M H : ℝ) (sharp : Prop) : Prop where
  leak : B.Leak w ε
  inner : ∀ center, Primitive B.E (B.inside center w + net) ε
  precise : sharp → ∀ center, ∀ s ∈ Ioo (0 : ℝ) 1,
    ‖B.inside center w s + net s‖ ≤ ε * κ s
  outer : ∀ t ∈ B.obs \ B.Z, ‖B.outside w t‖ ≤ M
  peak_in : ∀ center, ∀ s ∈ Icc 0 B.E, ‖B.inside center w s‖ ≤ H
  peak_out : ∀ t ∈ B.obs, ‖B.outside w t‖ ≤ H

/-- Include regularity; this is useful when restricting from a setup
prepared through higher degrees. -/
structure Travels (κ : ℝ → ℝ) (w : ℝ → VF) (net : ℝ → VJet d)
    (ε M H : ℝ) (sharp : Prop) : Prop extends B.Tracks κ w net ε M H sharp where
  regular : CxPer 2 B.L w B.times

/-- Linearized criterion. -/
structure Passes {count : ℕ} (κ : ℝ → ℝ) (signals : Fin count → ℝ → VJet d)
    (ε M H : ℝ) : Prop where
  reference : B.Reference
  leak : B.Leak B.baseline ε
  pulses : B.Pulses (ε / B.n ^ 2 / H)
  disturbance : ∀ g, B.Admissible g →
    B.Travels κ (B.response 0 g) (B.direct g) ε M H False
  exterior : ∀ g, B.Admissible g → (∀ v, (g v).1 = 0) →
    ∀ t ∈ B.obs \ B.Z, ‖B.outside (B.response 0 g) t‖ ≤
      M * (∫ v in (1 : ℝ)..t, ‖(g v).2‖) + ε
  signal : ∀ i, ∃ f, B.Seed f ∧
    B.Travels κ (B.response f 0) (-signals i) ε M H True

end Bench

/-- Slack in the requested bounds, from raw ε to final δ and
from raw M to final N. H raw height. -/
structure Budget (ε M H δ N : ℝ) : Prop where
  small : ε ∈ Ioc 0 1
  old : 1 ≤ M
  height : 1 ≤ H
  error : 3 * ε ≤ δ
  exterior : 3 * M ≤ N

/-- Qualitative passage to the nonlinear experiments from a criterion
involving a fixed list of signals and factor-three slack.
The geometry, extensions, seed, pulse set and viscosity stay fixed.
-/
class Criterion : Prop where
  qualify {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] {β : F →ₗ[ℝ] ℝ → VJet d} (hβ : ∀ z, Signal (β z))
      {m : ℕ} {μ : Fin m → Test d} (hμ : ∀ i, (μ i).Finite) (hli : LinearIndependent ℝ μ) :
    ∃ (count : ℕ) (signals : Fin count → ℝ → VJet d)
        (σ : Measure OpenUnit),
      (∀ i, Signal (signals i)) ∧ IsFiniteMeasure σ ∧
      ∀ (B : Bench d) {ε M H δ N : ℝ}, Budget ε M H δ N →
      ε * (1 + σ.real univ) < 1 / 2 →
      B.Setup N → ∀ {κ}, Envelope σ κ →
      B.Passes κ signals ε M H → B.Performs N δ β μ

/-! ## Primitive estimate -/

namespace Primitive

variable {a b : ℝ → VJet d} {ε δ : ℝ}

-- Subintervals of [0,E]
variable {E s t : ℝ}

private lemma sub (hs : s ∈ Icc 0 E) (ht : t ∈ Icc s E) :
    uIcc s t ⊆ Icc 0 E :=
  uIcc_of_le ht.1 ▸ Icc_subset_Icc hs.1 ht.2

lemma part (h : IntervalIntegrable a volume 0 E)
    (hs : s ∈ Icc 0 E) (ht : t ∈ Icc s E) :
    IntervalIntegrable a volume s t :=
  h.mono_set ((sub hs ht).trans Icc_subset_uIcc)

lemma mono (h : Primitive E a ε) (le : ε ≤ δ) : Primitive E a δ :=
  ⟨h.1, fun s hs t ht => (h.2 s hs t ht).trans le⟩

lemma add (ha : Primitive E a ε) (hb : Primitive E b δ) :
    Primitive E (a + b) (ε + δ) := by
  refine ⟨ha.1.add hb.1, fun s hs t ht => ?_⟩
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (part ha.1 hs ht) (part hb.1 hs ht)]
  exact (norm_add_le ..).trans (add_le_add (ha.2 s hs t ht) (hb.2 s hs t ht))

lemma smul (h : Primitive E a ε) (c : ℝ) :
    Primitive E (c • a) (|c| * ε) := by
  refine ⟨h.1.smul _, fun s hs t ht => ?_⟩
  simp only [Pi.smul_apply]
  rw [intervalIntegral.integral_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (h.2 s hs t ht) (abs_nonneg _)

lemma congr (hE : 0 ≤ E) (h : Primitive E a ε) (he : EqOn b a (Icc 0 E)) :
    Primitive E b ε := by
  have sub0 : uIoc 0 E ⊆ Icc 0 E := by rw [uIoc_of_le hE]; exact Ioc_subset_Icc_self
  refine ⟨IntervalIntegrable.congr (he.symm.mono sub0) h.1, fun s hs t ht => ?_⟩
  rw [intervalIntegral.integral_congr (he.mono (sub hs ht))]
  exact h.2 s hs t ht

lemma bdd (ha : IntervalIntegrable a volume 0 E) (h : ∀ s ∈ Icc 0 E, ‖a s‖ ≤ ε) :
    Primitive E a (E * ε) := by
  refine ⟨ha, fun s hs t ht => ?_⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun _ hu => h _ (sub hs ht (uIoc_subset_uIcc hu)))).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm ε]
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ hs.1).trans ht.2)
    ((norm_nonneg _).trans (h _ hs))

end Primitive

namespace Bench

variable {B : Bench d} {M : ℝ}

section
variable {ε δ N H : ℝ} {a : ℝ → VJet d}

variable {w w' : ℝ → VF} {κ : ℝ → ℝ} {sharp : Prop}

lemma Tracks.congr (hw : B.Tracks κ w a ε M H sharp) (h : B.Size N) (he : EqOn w' w B.times) :
    B.Tracks κ w' a ε M H sharp where
  leak := hw.leak.congr h he
  inner c := Primitive.congr h.E₀ (hw.inner c) (fun _ hs =>
    congrArg₂ (· + ·) (inside_congr h he c hs) rfl)
  precise p c s hs := by
    rw [inside_congr h he c (h.unit (Ioo_subset_Icc_self hs))]
    exact hw.precise p c s hs
  outer t ht := by rw [outside_congr h he ht.1]; exact hw.outer t ht
  peak_in c s hs := by rw [inside_congr h he c hs]; exact hw.peak_in c s hs
  peak_out t ht := by rw [outside_congr h he ht]; exact hw.peak_out t ht

end

/-! ## Locality and cost of the experimental readings -/

section
open Metric

variable (B) (c : Bool) (t : ℝ) {v w : VF} {A : ℝ}
variable [VJet.Reading]

lemma outerRead_add (hv : Continuous v) (hw : Continuous w) :
    B.outerRead (v + w) = B.outerRead v + B.outerRead w :=
  VJet.readOut_add d (hv.comp (continuous_id.const_smul B.R)).continuousOn
    (hw.comp (continuous_id.const_smul B.R)).continuousOn

lemma outerRead_sub (hv : Continuous v) (hw : Continuous w) :
    B.outerRead (v - w) = B.outerRead v - B.outerRead w := by
  refine eq_sub_of_add_eq ?_
  rw [← B.outerRead_add (hv.sub hw) hw, sub_add_cancel]

omit [VJet.Reading] in
private lemma wide {x} (hx : x ∈ VJet.shell) : ‖B.R • x‖ ≤ |B.R| * 2 := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)

lemma outerRead_congr (h : ∀ x, ‖x‖ ≤ |B.R| * 2 → v x = w x) :
    B.outerRead v = B.outerRead w :=
  VJet.readOut_congr d fun _ hx => h _ (B.wide hx)

lemma outerRead_le (h : ∀ x, ‖x‖ ≤ |B.R| * 2 → ‖v x‖ ≤ A) :
    ‖B.outerRead v‖ ≤ VJet.readC d * A :=
  VJet.norm_readOut_le d (fun _ hx => h _ (B.wide hx))

lemma innerRead_eq (v) :
    B.innerRead c t v =
      B.n⁻¹ • VJet.scale B.r⁻¹ (VJet.read d c (fun x => v (B.o t + B.aperture • x))) := by
  rw [← map_smul, ← VJet.read_smul]
  rfl

omit [VJet.Reading] in
private lemma rescale (hv : Differentiable ℝ v) :
    Differentiable ℝ (fun x => v (B.o t + B.aperture • x)) :=
  hv.comp (by fun_prop)

lemma innerRead_add (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) :
    B.innerRead c t (v + w) = B.innerRead c t v + B.innerRead c t w := by
  have f := B.rescale t hv
  have g := B.rescale t hw
  simp only [innerRead_eq]
  rw [← smul_add, ← map_add, ← VJet.read_add d c f.continuous.continuousOn
    g.continuous.continuousOn (f _) (g _)]
  rfl

lemma innerRead_sub (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) :
    B.innerRead c t (v - w) = B.innerRead c t v - B.innerRead c t w := by
  refine eq_sub_of_add_eq ?_
  rw [← B.innerRead_add c t (hv.sub hw) hw, sub_add_cancel]

omit [VJet.Reading] in
private lemma narrow {x : R3} (hx : x ∈ closedBall 0 1) :
    B.o t + B.aperture • x ∈ closedBall (B.o t) |B.aperture| := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (mem_closedBall_zero_iff.mp hx)

lemma innerRead_congr (h : EqOn v w (closedBall (B.o t) |B.aperture|)) :
    B.innerRead c t v = B.innerRead c t w := by
  rw [innerRead_eq, innerRead_eq]
  exact congrArg _ (congrArg _ (VJet.read_congr d c (fun _ hx => h (B.narrow t hx))))

lemma innerRead_le (h : ∀ x ∈ closedBall (B.o t) |B.aperture|, ‖v x‖ ≤ A)
    (dh : |B.aperture| * ‖fderiv ℝ v (B.o t)‖ ≤ A) :
    ‖B.innerRead c t v‖ ≤ |B.n⁻¹| * (max 1 |B.r⁻¹| ^ d * (VJet.readC d * A)) := by
  rw [innerRead_eq, norm_smul, Real.norm_eq_abs]
  gcongr
  refine (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul (VJet.norm_scale_le ..)
      (VJet.norm_read_le _ _ (fun _ hx => h _ (B.narrow t hx)) ?_) (norm_nonneg _) (by positivity))
  rw [fderiv_comp_smul (f := fun x => v (B.o t + x)), fderiv_comp_add_left,
    smul_zero, add_zero, norm_smul, Real.norm_eq_abs]
  exact dh

end

/-!
## Chamber observations as bounded linear maps

We package all necessary evaluations into a lens over
`C(B.times, FieldR)`, where `FieldR` is BUC with 2 derivatives.
This includes continuity in time of both readings.
-/

section

/-- Linear, bounded readouts on a space of histories. -/
structure Lens (B : Bench d) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  raw : X →ₗ[ℝ] ℝ → VF
  bound (x) : ∀ t ∈ B.times, ∀ y, ‖raw x t y‖ ≤ ‖x‖
  inner (c : Bool) : X →L[ℝ] C(B.child, VJet d)
  outer : X →L[ℝ] C(B.obs, VJet d)
  inner_eq (c x s) : inner c x s = B.inside c (raw x) s
  outer_eq (x t) : outer x t = B.outside (raw x) t

lemma Lens.continuousOn {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : Lens B X) (c) (x : X) :
    ContinuousOn (B.inside c (L.raw x)) B.child := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (L.inner c x).continuous.congr (L.inner_eq c x)

/-! ### Readings at one time -/

abbrev FieldR := BUC 2 R3 R3

def dilate (r : ℝ) (u : FieldR) (x : R3) := u (r • x)

lemma dilate_joint (r : ℝ) : Continuous (Function.uncurry (dilate r)) :=
  continuous_fst.eval (continuous_snd.const_smul r)

lemma dilate_deriv (r : ℝ) :
    Continuous (fun u => fderiv ℝ (dilate r u) 0) := by
  unfold dilate
  simp only [fderiv_comp_smul, smul_zero]
  exact ((BUC.fderivCLM (k := 1) ℝ).continuous.eval (continuous_const (y := (0 : R3)))).const_smul r

lemma dilate_diff (r : ℝ) (u : FieldR) : Differentiable ℝ (dilate r u) :=
  (u.contDiff.differentiable (by norm_num)).comp (differentiable_id.const_smul r)

section
variable [HarmFrame]

def readIn (d : ℕ) (c : Bool) (r : ℝ) : FieldR →L[ℝ] VJet d where
  toFun u := VJet.read d c (dilate r u)
  map_add' u v := VJet.read_add d c
    (dilate_diff r u).continuous.continuousOn (dilate_diff r v).continuous.continuousOn
    (dilate_diff r u _) (dilate_diff r v _)
  map_smul' a u := VJet.read_smul d c a (dilate r u)
  cont := continuousOn_univ.mp (VJet.continuousOn_read d c
    (dilate_joint r).continuousOn (dilate_deriv r).continuousOn)

def outerOp (B : Bench d) : FieldR →L[ℝ] VJet d where
  toFun u := B.outerRead u
  map_add' u v := B.outerRead_add u.contDiff.continuous v.contDiff.continuous
  map_smul' a u := VJet.readOut_smul d a (dilate B.R u)
  cont := continuousOn_univ.mp (VJet.continuousOn_readOut d (dilate_joint B.R).continuousOn)

/-- Inner reading on recentered fields. -/
def innerOp (B : Bench d) (c : Bool) : FieldR →L[ℝ] VJet d :=
  B.n⁻¹ • (VJet.scale B.r⁻¹).comp (readIn d c B.aperture)

lemma innerOp_eq (c t) (v : FieldR) :
    innerOp B c (v.shift (B.o t)) = B.innerRead c t v :=
  (B.innerRead_eq ..).symm

end

/-! ### Lens on histories -/

abbrev History (B : Bench d) := C(B.times, FieldR)

open Classical in
/-- Total evaluation index (return to initial time outside range). -/
def index (h : B.Size M) (t : ℝ) : B.times :=
  if ht : t ∈ B.times then ⟨t, ht⟩ else ⟨_, left_mem_Icc.mpr h.span⟩

def project (h : B.Size M) : History B →ₗ[ℝ] ℝ → VF where
  toFun X t := X (index h t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma project_eq (h : B.Size M) (X : History B) {t} (ht : t ∈ B.times) :
    project h X t = ⇑(X ⟨t, ht⟩) := by
  change ⇑(X (index h t)) = _
  rw [index, dite_eq_left ht]

-- Shift origin at each time.
def moving {T : Type} [TopologicalSpace T] [CompactSpace T] (o : C(T, R3)) :
    C(T, FieldR) →L[ℝ] C(T, FieldR) :=
  LinearMap.mkContinuous {
    toFun f := ⟨_, BUC.continuous_shift_joint.comp (f.continuous.prodMk o.continuous)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl } 1 (fun f => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr ?_
      exact fun t => ((f t).norm_shift (o t)).trans_le (f.norm_coe_le_norm t))

-- Time maps.
def fromObs (h : B.Size M) : C(B.obs, B.times) :=
  ⟨_, continuous_subtype_val.subtype_mk (fun t => h.observe t.property)⟩

def fromChild (h : B.Size M) : C(B.child, B.obs) :=
  ⟨_, (B.continuous_down.comp continuous_subtype_val).subtype_mk
    (fun s => h.maps s.property)⟩

variable [KernelTheory]

-- Velocity at observation times.
def velocity (h : B.Size M) : History B →L[ℝ] C(B.obs, FieldR) :=
  ((BUC.bsCLM (𝕜 := ℝ) (k := 2) h.L).compLeftContinuous ℝ B.obs).comp
    (ContinuousMap.compCLM ℝ FieldR (fromObs h))

lemma velocity_eq (h : B.Size M) (X : History B) (t : B.obs) :
    ⇑(velocity h X t) = biotSavart B.L (project h X t) := by
  rw [project_eq h X (h.observe t.property)]
  rfl

variable [HarmFrame]

def lens (h : B.Size M) : Lens B (History B) where
  raw := project h
  bound X t _ y := (BUC.norm_apply_le (X (index h t)) y).trans (X.norm_coe_le_norm _)
  inner c := (ContinuousMap.compCLM ℝ _ (fromChild h)).comp
    (((innerOp B c).compLeftContinuous ℝ B.obs).comp
      ((moving ⟨_, h.o_cont.domRestrict⟩).comp (velocity h)))
  outer := (B.outerOp.compLeftContinuous ℝ B.obs).comp (velocity h)
  inner_eq c X s := (innerOp_eq c (B.down s) (velocity h X (fromChild h s))).trans
    (congrArg (B.innerRead _ _) (velocity_eq ..))
  outer_eq X t := congrArg B.outerRead (velocity_eq h X t)

/-! ### In particular, inner readings are continuous -/

lemma continuousOn_inside (h : B.Size M) {w : ℝ → VF}
    (hw : CxPer 2 B.L w B.times) (c) :
    ContinuousOn (B.inside c w) B.child := by
  let X : History B := ⟨_, (hw.continuousOn_toBUC h.L).domRestrict⟩
  have eq : EqOn w (project h X) B.times := by
    intro t ht
    rw [project_eq h X ht]
    exact (hw.coe_toBUC h.L t ht).symm
  exact ((lens h).continuousOn c X).congr (inside_congr h eq c)

end

end Bench
end PressureFeedback.Experiment

/-! ## Changing time coordinates for integrals -/

namespace PressureFeedback.Age.Clock

variable {n a b : ℝ} {G : Type*} [NormedAddCommGroup G] {f : ℝ → G}

lemma integrable_dn (h : IntervalIntegrable f volume (IV.Age.Clock.dn n a)
    (IV.Age.Clock.dn n b)) (hn : n ≠ 0) :
    IntervalIntegrable (f ∘ IV.Age.Clock.dn n) volume a b := by
  have k := h.comp_add_left 1
  simp only [IV.Age.Clock.dn, add_sub_cancel_left] at k
  have k' := k.comp_mul_right (c := (n ^ 2)⁻¹)
  rw [div_inv_eq_mul, div_inv_eq_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 hn), div_mul_cancel₀ _ (pow_ne_zero 2 hn)] at k'
  simp only [← div_eq_mul_inv] at k'
  exact k'

lemma integral_dn [NormedSpace ℝ G] (f : ℝ → G) (hn : n ≠ 0) (a b : ℝ) :
    ∫ s in a..b, f (IV.Age.Clock.dn n s) =
      (n ^ 2) • ∫ t in IV.Age.Clock.dn n a..IV.Age.Clock.dn n b, f t :=
  intervalIntegral.integral_comp_add_div f (pow_ne_zero _ hn) 1

end PressureFeedback.Age.Clock

end

end OAI.MathematicalPhysics.NavierStokes
