module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalTransWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.TransWave.MicroClassicalWKB -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- internal

/-!
# Propagation of classical wavefront sets ([V] I)

Smooth-coefficient scalar-principal systems on the line of a
Hamilton trajectory; a local theorem, also uniform in families.
The equation need only hold in the weak limit; accordingly it is
the intrinsic wavefront set that propagates.

Proof method: transport oscillating tests along short segments,
via an auxiliary WKB evolution.

Proof map:

* `WKB`: cosine testing identity `op_osc`. The elliptic argument
  `elliptic_substitution` is direct; it gives a weighted version
  with leading term, also useful in [V] I4.
* For propagation we use a short auxiliary time and Hamilton-Jacobi
  phase evolving from a plane wave. Instead of an explicit WKB series,
  improve the bound for moments **integrated** along this time, one power
  per step (`Flight`). To improve it on an amplitude, solve the
  amplitude transport with that amplitude as forcing and zero initial
  data; the final-endpoint contribution decays rapidly if assuming
  regularity there, and the error has an extra inverse frequency.
  Now homogeneous transport gives the plane-wave test bound on the
  initial neighborhood by the same identity. Thus an initial wavefront
  point cannot travel into such a regular patch. We use the zeroth-order
  test criterion, so never need to differentiate this argument with
  respect to parameters.
* Here: construct the HJ phase via extended Hamilton flow
  (additional action variable); label variation and local label
  inversion give the desired gradient and eikonal equation (`sheet`).
  Use the same label coordinates for exact transport: `Tube` for a
  small closed set of labels. In `short_rapid` we fix an outer chart
  and shrink labels further after knowing the final regular patch.
  `short` adds frequency as a parameter, so this gives propagation
  of singularity to all sufficiently short times around each singular
  point. Continue along variable-speed Hamiltonian trajectories by
  connectedness. For geometric segments we need only the null
  Hamiltonian ODE up to time change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.TransWave

open scoped Accelerate FastAdditive

set_option autoImplicit false
noncomputable section
open scoped Est
open Filter Topology MeasureTheory Set
open scoped ContDiff

-- begin internal

section
open Extensions
open scoped PD
variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P κ]
variable {n : ℕ} {ι A : Type} [Fintype ι]
local notation "E" => (X (n + 1))
local notation "V" => (ι → ℝ)

variable {L : TransWave n P ι}
  {U : Set P} {D : Set (X (n + 1))}
  {u f : A → 𝒲 (P × X (n + 1) → ι → ℝ)}
  {p : P}

/-! ## Auxiliary calculus and boxes -/

section
variable {B W : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem sweep {g : ℝ × B → W} {x : ℝ → B} {b : B} {r : ℝ}
    (hx : HasDerivAt x b r) (hg : CAt ⊤ g (r, x r)) :
    HasDerivAt (fun r => g (r, x r))
      (deriv (fun s => g (s, x r)) r + fderiv ℝ (fun y => g (r, y)) (x r) b) r := by
  have d := hg.diff le_top
  rw [← fderiv_apply_one_eq_deriv, ← fderiv_split d]
  exact d.along_path ((hasDerivAt_id' r).prodMk hx) rfl

end

section
variable {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
  {b : B} {c : C} {U : Set B} {I : Set ℝ} {D : Set C}
  {R : (B × ℝ) × C → Prop}

theorem box (hb : U ∈ 𝓝 b) (h0 : I ∈ 𝓝 0) (hc : D ∈ 𝓝 c)
    (h : ∀ᶠ z in 𝓝 ((b, 0), c), R z) :
    ∃ U' I' D',
      (IsOpen U' ∧ b ∈ U' ∧ U' ⊆ U) ∧
      (IsOpen I' ∧ 0 ∈ I' ∧ OrdConnected I' ∧ I' ⊆ I) ∧
      (IsOpen D' ∧ c ∈ D' ∧ D' ⊆ D) ∧
      ∀ z ∈ (U' ×ˢ I') ×ˢ D', R z := by
  have hU := (nhds_basis_opens b).restrict_subset hb
  have hI := (nhds_basis_Ioo 0).restrict_subset h0
  have hD := (nhds_basis_opens c).restrict_subset hc
  obtain ⟨⟨⟨U', a⟩, D'⟩, ⟨⟨u, i⟩, d⟩, s⟩ :=
    ((hU.prod_nhds hI).prod_nhds hD).eventually_iff.mp h
  exact ⟨U', Ioo a.1 a.2, D', ⟨u.1.2, u.1.1, u.2⟩,
    ⟨isOpen_Ioo, i.1, ordConnected_Ioo, i.2⟩, ⟨d.1.2, d.1.1, d.2⟩, @s⟩

theorem throughout (h : ∀ᶠ z in 𝓝 ((b, 0), c), R z) :
    ∀ᶠ z in 𝓝 ((b, 0), c), ∀ r ∈ uIcc 0 z.1.2, R ((z.1.1, r), z.2) := by
  obtain ⟨U, I, D, ⟨ou, hu, -⟩, ⟨oi, hi, ci, -⟩, ⟨od, hd, -⟩, m⟩ :=
    box univ_mem univ_mem univ_mem h
  filter_upwards [((ou.prod oi).prod od).mem_nhds ⟨⟨hu, hi⟩, hd⟩] with z hz r hr
  exact m _ ⟨⟨hz.1.1, ci.uIcc_subset hi hz.1.2 hr⟩, hz.2⟩

theorem compact_box [LocallyCompactSpace C] {Q : B × C → Prop}
    (hb : U ∈ 𝓝 b) (hc : D ∈ 𝓝 c) (h : ∀ᶠ z in 𝓝 (b, c), Q z) :
    ∃ U' D',
      (IsOpen U' ∧ b ∈ U' ∧ U' ⊆ U) ∧ (IsCompact D' ∧ D' ∈ 𝓝 c ∧ D' ⊆ D) ∧
      ∀ b ∈ U', ∀ c ∈ D', Q (b, c) := by
  have hU := (nhds_basis_opens b).restrict_subset hb
  have hD := (compact_basis_nhds c).restrict_subset hc
  obtain ⟨⟨U', D'⟩, ⟨u, d⟩, s⟩ := (hU.prod_nhds hD).eventually_iff.mp h
  exact ⟨U', D', ⟨u.1.2, u.1.1, u.2⟩, ⟨d.1.2, d.1.1, d.2⟩,
    fun _ hb _ hc => s ⟨hb, hc⟩⟩

end

/-! ## Hamilton characteristics -/

/-- Phase-space field. -/
def drift (L : TransWave n P ι) (p : P) (z : E × E) : E × E :=
  (L.vel p z.1 z.2, -(fun i => pd i (fun y => L.symb p y z.2) z.1))

/-- Also evolving the action. -/
def extended (L : TransWave n P ι) (p : P) (z : E × E) : (E × E) × ℝ :=
  (L.drift p z, z.2 ⬝ᵥ (L.drift p z).1 - L.symb p z.1 z.2)

/-- Extended Hamilton trajectory: position, momentum, action. -/
def tracePath (L : TransWave n P ι) (p : P) (ξ x : E) (r : ℝ) : (E × E) × ℝ :=
  Ode.flow (fun _ z => L.extended p z.1) 0 r ((x, ξ), ξ ⬝ᵥ x)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem trace_zero (L : TransWave n P ι) (p : P) (ξ x : E) :
    L.tracePath p ξ x 0 = ((x, ξ), ξ ⬝ᵥ x) := Ode.flow_self

variable {x ξ : X (n + 1)}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem symb_dξ (L : TransWave n P ι) (p : P) (x ξ v : E) :
    fderiv ℝ (L.symb p x) ξ v = L.vel p x ξ ⬝ᵥ v := by
  have h : CAt ⊤ (L.symb p x) ξ := by unfold symb; est
  rw [← ((h.diff le_top).along_line v).deriv, ← pd_real]
  unfold symb vel
  pdiff
  simp only [axis_real, smul_eq_mul, one_mul, zero_add, zero_smul, Pi.add_apply,
    Pi.zero_apply, add_zero, smul_add, ← Axes.dot_pi, Axes.sum_dot, Axes.add_dot,
    Axes.smul_dot, Axes.axis_dot, Axes.coord_pi]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Eqn.symb_smooth (h : L.Eqn U D u f) (hp : p ∈ U) (hx : x ∈ D) (ξ : E) :
    CAt ⊤ (fun z : E × E => L.symb p z.1 z.2) (x, ξ) := by
  have := h.a
  unfold symb
  est
  exact ⟨hp, hx⟩

theorem Eqn.hamilton (h : L.Eqn U D u f) (hp : p ∈ U) (hx : x ∈ D) (b c : E) :
    fderiv ℝ (fun z : E × E => L.symb p z.1 z.2) (x, ξ) (b, c) =
      -(L.drift p (x, ξ)).2 ⬝ᵥ b + (L.drift p (x, ξ)).1 ⬝ᵥ c := by
  have hs := h.symb_smooth hp hx ξ
  rw [fderiv_split (hs.diff le_top)]
  dsimp [drift]
  rw [neg_neg, L.symb_dξ, dotProduct_comm _ b, fderiv_eq_sum]
  rfl

theorem Eqn.extended_smooth (h : L.Eqn U D u f) :
    COn ⊤ (fun z => L.extended z.1 z.2) (U ×ˢ D ×ˢ univ) := by
  intro z hz
  have ha := h.a
  have hd : CAt ⊤ (fun z : P × E × E => L.drift z.1 z.2) z := by
    unfold drift vel
    est
    · exact ⟨hz.1, hz.2.1⟩
    · let g : (P × E × E) × E → ℝ := fun z => L.symb z.1.1 z.2 z.1.2.2
      have hg : CAt ⊤ g (z, z.2.1) := by
        unfold g symb
        est
        exact ⟨hz.1, hz.2.1⟩
      exact CAt.thenPost (f := fun z : P × E × E => (z, z.2.1)) (by est) (pdSlice hg _)
  unfold extended symb
  est
  exact ⟨hz.1, hz.2.1⟩

section
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [FDReal P]

/-- Short trajectories are smooth as long as the field is smooth near
the basepoint. -/
theorem short_flow {v : P → B → B} {x : B}
    (h : ∀ᶠ z in 𝓝 (p, x), CAt ⊤ (fun z => v z.1 z.2) z) :
    let f (z : (P × ℝ) × B) := Ode.flow (fun _ => v z.1.1) 0 z.1.2 z.2
    ∀ᶠ z in 𝓝 ((p, 0), x), CAt ⊤ f z ∧
      Ode.Flows (fun _ => v z.1.1) 0 z.1.2 z.2 := by
  intro f
  let V' p (_ : ℝ) := v p
  have of_v (p : P) (r : ℝ) (y : B) (hy : CAt ⊤ (fun z => v z.1 z.2) (p, y)) :
      CAt ⊤ (fun z : P × ℝ × B => V' z.1 z.2.1 z.2.2) (p, r, y) :=
    CAt.thenPost (x := (p, r, y)) (f := fun z => (z.1, z.2.2)) (by est) hy
  have reg : Ode.Regular (V' p) 0 x := Ode.regular_of_contDiffAt
    (CAt.thenPost (x := ((0 : ℝ), x)) (f := fun z => (p, z.2)) (by est) h.self_of_nhds) (by simp)
  have base := Ode.contDiffAt_flow_param le_top reg.flows
    (fun r hr => of_v _ _ _ (by rw [(show r = 0 by simpa using hr), Ode.flow_self]
                                exact h.self_of_nhds))
  let a (z : (P × ℝ) × B) := (z.1.1, (0 : ℝ), z.1.2, z.2)
  have ca (z) : CAt ⊤ a z := by unfold a; est
  have cf : CAt ⊤ f ((p, 0), x) := (ca ((p, 0), x)).thenPost base.1
  have hc : Tendsto (fun z => (z.1.1, f z)) (𝓝 ((p, 0), x)) (𝓝 (p, x)) := by
    have c : ContinuousAt (fun z => (z.1.1, f z)) ((p, 0), x) :=
      continuousAt_fst.fst.prodMk cf.continuousAt
    simpa [ContinuousAt, f] using c
  filter_upwards [(ca ((p, 0), x)).continuousAt.eventually base.2,
    throughout (hc.eventually h)] with z hz vz
  refine ⟨(ca z).thenPost (Ode.contDiffAt_flow_param le_top hz (fun r hr => ?_)).1, hz⟩
  exact of_v _ _ _ (vz r hr)

end

/-! ## Action variation -/

/-- In label variation of the action ODE, terms with variation of momentum
cancel by Hamilton's equations. -/
theorem Eqn.action_derivative (h : L.Eqn U D u f) (hp : p ∈ U)
    {w : E → E × E} (hw : DifferentiableAt ℝ w x) (hx : (w x).1 ∈ D) (v : E) :
    fderiv ℝ (fun y => (L.extended p (w y)).2) x v =
      (L.drift p (w x)).2 ⬝ᵥ fderiv ℝ (fun y => (w y).1) x v +
      (w x).2 ⬝ᵥ fderiv ℝ (fun y => (L.drift p (w y)).1) x v := by
  have ham := (h.symb_smooth hp hx (w x).2).diff le_top
  have he := (h.extended_smooth (p, w x) ⟨hp, hx, trivial⟩).diff le_top
  have dc := he.comp (f := fun y => (p, w y)) x ((differentiableAt_const _).prodMk hw)
  have dx := hw.fst.along_line v
  have dξ := hw.snd.along_line v
  have da : DifferentiableAt ℝ (fun y => (L.drift p (w y)).1) x := dc.fst.fst
  have d₁ := dξ.dotProd (da.along_line v)
  have d₂ := ham.along_path (dx.prodMk dξ) (by simp)
  refine ((dc.snd.along_line v).unique (d₁.sub d₂)).trans ?_
  rw [h.hamilton hp hx, neg_dotProduct, zero_smul, add_zero,
    dotProduct_comm (L.drift p (w x)).1]
  abel

theorem label_time {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {g g' : ℝ × E → B} {r : ℝ}
    (hg : CAt ⊤ g (r, x)) (hg' : CAt ⊤ g' (r, x))
    (h : ∀ᶠ z in 𝓝 (r, x), HasDerivAt (fun t => g (t, z.2)) (g' z) z.1)
    (v : E) :
    HasDerivAt (fun t => fderiv ℝ (fun y => g (t, y)) x v)
      (fderiv ℝ (fun y => g' (r, y)) x v) r := by
  have d := Ode.hasDerivAt_fderiv (f := fun r x => g (r, x)) (g := fun r x => g' (r, x))
    (joint_of_contDiffAt (hg.lower le_top)) (joint_of_contDiffAt (hg'.lower le_top)) h
  simpa using d.clm_apply (hasDerivAt_const r v)

/-- Action variation identity at fixed parameter, proved along
a trajectory by commuting label and time derivatives. -/
theorem Eqn.variation (h : L.Eqn U D u f) (hp : p ∈ U)
    {w : ℝ × E → (E × E) × ℝ} {r : ℝ}
    (hw : ∀ t ∈ uIcc 0 r, CAt ⊤ w (t, x) ∧ (w (t, x)).1.1 ∈ D ∧
      ∀ᶠ z in 𝓝 (t, x), HasDerivAt (fun r => w (r, z.2)) (L.extended p (w z).1) z.1)
    (h0 : ∀ y, w (0, y) = ((y, ξ), ξ ⬝ᵥ y))
    (v : E) :
    fderiv ℝ (fun y => (w (r, y)).2) x v =
      (w (r, x)).1.2 ⬝ᵥ fderiv ℝ (fun y => (w (r, y)).1.1) x v := by
  let d t := fderiv ℝ (fun y => (w (t, y)).2) x v -
      (w (t, x)).1.2 ⬝ᵥ fderiv ℝ (fun y => (w (t, y)).1.1) x v
  have hd t (ht : t ∈ uIcc 0 r) : HasDerivAt d 0 t := by
    obtain ⟨hw, hD, he⟩ := hw t ht
    have hc := h.extended_smooth (p, (w (t, x)).1) ⟨hp, hD, trivial⟩
    have hc' := CAt.thenPost ((contDiffAt_const (c := p)).prodMk hw.fst) hc
    have d₁ := label_time hw.snd hc'.snd (he.mono fun z hz => hz.snd_val) v
    have d₂ := he.self_of_nhds.fst_val.snd_val.dotProd
      (label_time hw.fst.fst hc'.fst.fst (he.mono fun z hz => hz.fst_val.fst_val) v)
    have hy : CAt ⊤ (fun y => (w (t, y)).1) x := by est
    have de := h.action_derivative hp (hy.diff le_top) hD v
    rw [de] at d₁
    simpa only [extended, sub_self] using! d₁.sub d₂
  have dz : d 0 = 0 := by
    simp [d, h0, ← dotCLM_apply]
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  simpa only [dz, sub_zero, intervalIntegral.integral_zero, d, sub_eq_zero] using eq.symm

/-! ## Hamilton–Jacobi germ -/

variable [FDReal P]

theorem inverse_label {g : P × E → E}
    (h : ∀ᶠ z in 𝓝 (p, x), CAt ⊤ g z)
    (h0 : ∀ y, g (p, y) = y) :
    ∃ Y, ∀ᶠ z in 𝓝 (p, x),
      CAt ⊤ Y z ∧ Y (z.1, g z) = z.2 ∧ g (z.1, Y z) = z.2 := by
  obtain ⟨hl, hr⟩ := paramInv_spec h le_top (by
    rw [funext h0, fderiv_fun_id]
    exact Function.injective_id)
  rw [h0] at hr
  exact ⟨_, (hl.and hr).mono fun _ e => ⟨e.2.1, e.1, e.2.2⟩⟩

variable {η : P → X (n + 1)}

/-- Pointwise facts in an HJ chart: the phase `ψ` and
the label-to-position correspondence `R` with inverse `Y`. -/
structure Sheet (L : TransWave n P ι) (η : P → E)
    (ψ : (P × ℝ) × E → ℝ) (R Y : (P × ℝ) × E → E)
    (z : (P × ℝ) × E) : Prop where
  smooth : CAt ⊤ ψ z
  plane : z.1.2 = 0 → ψ z = η z.1.1 ⬝ᵥ z.2
  hj : deriv (fun s => ψ ((z.1.1, s), z.2)) z.1.2 = - L.flightL.ham ψ z
  go : CAt ⊤ R z
  go0 : z.1.2 = 0 → R z = z.2
  back : CAt ⊤ Y z
  left : Y (z.1, R z) = z.2
  right : R (z.1, Y z) = z.2
  tangent : HasDerivAt (fun s => R ((z.1.1, s), z.2))
    (L.vel z.1.1 (R z) (grad ψ (z.1, R z))) z.1.2
  trace : (L.tracePath z.1.1 (η z.1.1) z.2 z.1.2).1 = (R z, grad ψ (z.1, R z))

def curve (L : TransWave n P ι) (η : P → E) (z : (P × ℝ) × E) :=
  L.tracePath z.1.1 (η z.1.1) z.2 z.1.2

theorem Eqn.curve_reg (h : L.Eqn U D u f)
    (hp : p ∈ U) (hx : x ∈ D) (hη : COn ⊤ η U) :
    ∀ᶠ z in 𝓝 ((p, 0), x),
      CAt ⊤ (L.curve η) z ∧
      HasDerivAt (fun s => L.curve η ((z.1.1, s), z.2))
        (L.extended z.1.1 (L.curve η z).1) z.1.2 := by
  let B (z : (P × ℝ) × E) := (z.1, (z.2, η z.1.1), η z.1.1 ⬝ᵥ z.2)
  let o : (P × ℝ) × E := ((p, 0), x)
  let v p (w : (E × E) × ℝ) := L.extended p w.1
  have b (z : (P × ℝ) × E) (hp : z.1.1 ∈ U) : CAt ⊤ B z := by unfold B; est
  have he : ∀ᶠ z in 𝓝 (p, (B o).2), CAt ⊤ (fun z => v z.1 z.2) z := by
    have c : ContinuousAt (fun z => (z.1, z.2.1.1)) (p, (B o).2) := by fun_prop
    filter_upwards [c ((h.U_open.prod h.D_open).mem_nhds ⟨hp, hx⟩)] with z hz
    exact CAt.thenPost (x := z) (f := fun z => (z.1, z.2.1)) (by est)
      (h.extended_smooth _ ⟨hz.1, hz.2, trivial⟩)
  have c : ContinuousAt (fun z => z.1.1) o := by fun_prop
  filter_upwards [c (h.U_open.mem_nhds hp), (b o hp).continuousAt.eventually (short_flow he)]
    with z hz hr
  exact ⟨(b z hz).thenPost hr.1, hr.2.hasDerivAt⟩

/-- Action variation = momentum dotted with position variation,
for variations of the label. -/
def Generating (w : (P × ℝ) × E → (E × E) × ℝ) (z : (P × ℝ) × E) : Prop :=
  ∀ v, fderiv ℝ (fun y => (w (z.1, y)).2) z.2 v =
      (w z).1.2 ⬝ᵥ fderiv ℝ (fun y => (w (z.1, y)).1.1) z.2 v

theorem Eqn.generating (h : L.Eqn U D u f)
    (hp : p ∈ U) (hx : x ∈ D) (hη : COn ⊤ η U) :
    ∀ᶠ z in 𝓝 ((p, 0), x), Generating (L.curve η) z := by
  have hr := h.curve_reg hp hx hη
  have hv : ∀ᶠ z in 𝓝 ((p, 0), x), z.1.1 ∈ U ∧ (L.curve η z).1.1 ∈ D :=
    (continuousAt_fst.fst.prodMk hr.self_of_nhds.1.continuousAt.fst.fst)
      ((h.U_open.prod h.D_open).mem_nhds ⟨hp, by simpa [curve, trace_zero]⟩)
  filter_upwards [hv, throughout (hv.and hr.eventually_nhds)] with z hz m
  let j (y : ℝ × E) := ((z.1.1, y.1), y.2)
  refine h.variation hz.1 (w := fun y => L.curve η (j y)) (r := z.1.2) (x := z.2)
    (ξ := η z.1.1) (fun t ht => ?_) (fun y => trace_zero ..)
  have cj : CAt ⊤ j (t, z.2) := by unfold j; est
  have h := m t ht
  exact ⟨cj.thenPost h.2.self_of_nhds.1, h.1.2,
    cj.continuousAt.eventually (h.2.mono fun _ h => h.2)⟩

omit [FDReal P] in
/-- Action written in final position coordinates solves HJ. -/
theorem hj_at {w : (P × ℝ) × E → (E × E) × ℝ} {z : (P × ℝ) × E}
    {Y : (P × ℝ) × E → E}
    (cy : CAt ⊤ Y z) (e : ∀ᶠ z in 𝓝 z, (w (z.1, Y z)).1.1 = z.2)
    (cw : CAt ⊤ w (z.1, Y z))
    (dw : HasDerivAt (fun s => w ((z.1.1, s), Y z)) (L.extended z.1.1 (w (z.1, Y z)).1) z.1.2)
    (hg : Generating w (z.1, Y z)) :
    let ψ := fun z => (w (z.1, Y z)).2
    grad ψ z = (w (z.1, Y z)).1.2 ∧
    deriv (fun s => ψ ((z.1.1, s), z.2)) z.1.2 = -L.flightL.ham ψ z := by
  intro ψ
  let ξ := (w (z.1, Y z)).1.2
  have g : grad ψ z = ξ := by
    -- At fixed time with varying final position: by `Generating`,
    -- final momentum is the position-gradient of action.
    have eq : (fun x => (w (z.1, Y (z.1, x))).1.1) =ᶠ[𝓝 z.2] (fun x => x) :=
      (continuousAt_const.prodMk continuousAt_id).eventually e
    have wy : CAt ⊤ (fun x => w (z.1, x)) (Y z) := by est
    have dy : CAt ⊤ (fun x => Y (z.1, x)) z.2 := by est
    ext i
    have d := pd_congr i eq
    rw [pd_chain i (x := z.2) (f := fun x => Y (z.1, x)) (g := fun x => (w (z.1, x)).1.1)
      ((wy.diff le_top).fst.fst) (dy.diff le_top), pd_id] at d
    unfold grad ψ
    rw [pd_chain i (x := z.2) (f := fun x => Y (z.1, x)) (g := fun x => (w (z.1, x)).2)
      ((wy.diff le_top).snd) (dy.diff le_top), hg, d,
      ← Axes.dot_pi, Axes.dot_axis]
    rfl
  refine ⟨g, ?_⟩
  -- At varying time with fixed final position: vary the label too.
  -- In `ea` (action) the term from varying label, by `Generating`,
  -- cancels against momentum × velocity via `ex` (position).
  let ℓ (s : ℝ) := Y ((z.1.1, s), z.2)
  have cl : CAt ⊤ ℓ z.1.2 := by unfold ℓ; est
  have c : CAt ⊤ (fun y : ℝ × E => w ((z.1.1, y.1), y.2)) (z.1.2, ℓ z.1.2) :=
    CAt.thenPost (f := fun y : ℝ × E => ((z.1.1, y.1), y.2)) (by est) cw
  have ex := sweep (cl.diff le_top).hasDerivAt c.fst.fst
  have ea := sweep (cl.diff le_top).hasDerivAt c.snd
  dsimp [ℓ] at ex ea
  rw [dw.fst_val.fst_val.deriv] at ex
  rw [dw.snd_val.deriv, hg] at ea
  have ce : ContinuousAt (fun s => ((z.1.1, s), z.2)) z.1.2 := by fun_prop
  have eq := congrArg (fun v => ξ ⬝ᵥ v)
    (ex.unique ((hasDerivAt_const _ z.2).congr_of_eventuallyEq (ce.eventually e)))
  refine ea.deriv.trans ?_
  unfold ham
  rw [g]
  simp only [extended, dotProduct_add, dotProduct_zero, ξ, e.self_of_nhds] at eq ⊢
  rw [sub_add_eq_add_sub, eq, zero_sub]
  rfl

theorem Eqn.sheet (h : L.Eqn U D u f)
    (hp : p ∈ U) (hx : x ∈ D) (hη : COn ⊤ η U) :
    ∃ ψ R Y, ∀ᶠ z in 𝓝 ((p, 0), x), L.Sheet η ψ R Y z := by
  let o : (P × ℝ) × E := ((p, 0), x)
  let w := L.curve η
  have cw := h.curve_reg hp hx hη
  let R z := (w z).1.1
  have cr : ∀ᶠ z in 𝓝 o, CAt ⊤ R z := cw.mono fun _ hz => hz.1.fst.fst
  have r0 (p : P) (y : E) : R ((p, 0), y) = y := by simp [R, w, curve, trace_zero]
  obtain ⟨Y, cy⟩ := inverse_label cr (r0 p)
  have y0 : Y o = x := by simpa [o, r0] using cy.self_of_nhds.2.1
  have yr := (continuousAt_fst.prodMk cy.self_of_nhds.1.continuousAt).tendsto
  rw [y0] at yr
  let ψ z := (w (z.1, Y z)).2
  have hj : ∀ᶠ z in 𝓝 o,
      grad ψ z = (w (z.1, Y z)).1.2 ∧
      deriv (fun s => ψ ((z.1.1, s), z.2)) z.1.2 = -L.flightL.ham ψ z := by
    filter_upwards [cy.eventually_nhds, yr.eventually cw,
      yr.eventually (h.generating hp hx hη)] with z yz wz gz
    exact hj_at yz.self_of_nhds.1 (yz.mono fun _ hz => hz.2.2) wz.1 wz.2 gz
  have ry := (continuousAt_fst.prodMk cr.self_of_nhds.continuousAt).tendsto
  rw [r0] at ry
  refine ⟨ψ, R, Y, ?_⟩
  -- Track facts at position and at label
  filter_upwards [cr, cy, cw, yr.eventually cw, hj, ry.eventually hj] with z r y ww wy hz hz'
  have e : grad ψ (z.1, R z) = (w z).1.2 := by rw [hz'.1, y.2.1]
  have cs := CAt.thenPost (contDiffAt_fst.prodMk y.1) wy.1
  refine ⟨cs.snd, ?_, hz.2, r, ?_, y.1, y.2.1, y.2.2, ?_, ?_⟩
  · rcases z with ⟨⟨p, r⟩, x⟩
    rintro rfl
    have yx : Y ((p, 0), x) = x := by simpa [r0] using y.2.1
    simp [ψ, yx, w, curve, trace_zero]
  · rcases z with ⟨⟨p, r⟩, x⟩
    rintro rfl
    exact r0 p x
  · rw [e]
    exact ww.2.fst_val.fst_val
  · rw [e]
    rfl

/-! ## Transport in a tube -/

/-- Smooth solvability of linear ODEs. -/
theorem affine_solution {I : Set ℝ}
    (h0 : 0 ∈ I) (hI : OrdConnected I)
    {A : P × ℝ → (V →L[ℝ] V)} {g : P × ℝ → V} {b : P → V}
    (hA : COn ⊤ A (U ×ˢ I)) (hg : COn ⊤ g (U ×ˢ I)) (hb : COn ⊤ b U) :
    ∃ w : P × ℝ → V, COn ⊤ w (U ×ˢ I) ∧ (∀ p, w (p, 0) = b p) ∧
      (∀ p ∈ U, ∀ r ∈ I, HasDerivAt (fun s => w (p, s)) (A (p, r) (w (p, r)) + g (p, r)) r) ∧
      (∀ p ∈ U, b p = 0 → (∀ s ∈ I, g (p, s) = 0) → ∀ r ∈ I, w (p, r) = 0) := by
  let v p r x := A (p, r) x + g (p, r)
  have c p (hp : p ∈ U) r (hr : r ∈ I) x :
      CAt ⊤ (fun z : P × ℝ × V => v z.1 z.2.1 z.2.2) (p, r, x) := by
    unfold v
    est <;> exact ⟨hp, hr⟩
  have flow p (hp : p ∈ U) r (hr : r ∈ I) : Ode.Flows (v p) 0 r (b p) := by
    have ha : Ode.Coeff (fun s => A (p, s)) 0 r := fun s hs =>
      (hA (p, s) ⟨hp, hI.uIcc_subset h0 hr hs⟩).right.lower le_top
    exact ha.flows_affine (g := fun s => g (p, s)) (fun s hs =>
      (hg (p, s) ⟨hp, hI.uIcc_subset h0 hr hs⟩).right.lower le_top) _
  refine ⟨fun z => Ode.flow (v z.1) 0 z.2 (b z.1), ?_, fun _ => Ode.flow_self,
    fun p hp r hr => (flow p hp r hr).hasDerivAt, ?_⟩
  · rintro ⟨p, r⟩ ⟨hp, hr⟩
    have hw := (Ode.contDiffAt_flow_param le_top (flow p hp r hr)
      (fun s hs => c p hp s (hI.uIcc_subset h0 hr hs) _)).1
    exact CAt.thenPost (x := (p, r)) (f := fun z => (z.1, (0 : ℝ), z.2, b z.1)) (by est) hw
  · intro p hp h0' hz r hr
    dsimp only
    rw [h0']
    exact Ode.flow_zero (fun s hs => by simp [v, hz s (hI.uIcc_subset h0 hr hs)])

/-- A coordinate tube in a `Sheet`. Labels in closed `F`, with buffer
`B`; support compactum `S` contains all corresponding positions. -/
structure Tube (L : TransWave n P ι) (u f : A → 𝒲 (P × E → V))
    (η : P → E) (ψ : (P × ℝ) × E → ℝ) (R Y : (P × ℝ) × E → E)
    (U : Set P) (I : Set ℝ) (D S B F : Set E) : Prop where
  eqn : L.Eqn U D u f
  openI : IsOpen I
  zero : 0 ∈ I
  conn : OrdConnected I
  compact : IsCompact S
  sub : S ⊆ D
  openB : IsOpen B
  subB : B ⊆ D
  closed : IsClosed F
  fine : F ⊆ B
  sheet : ∀ z ∈ (U ×ˢ I) ×ˢ D, L.Sheet η ψ R Y z
  path : MapsTo R ((U ×ˢ I) ×ˢ B) S

/-- Amplitudes supported over the label set `F`. -/
def TubeAmp (Y : (P × ℝ) × E → E) (U : Set P) (I : Set ℝ) (S F : Set E)
    (α : (P × ℝ) × E → V) : Prop :=
  TestFamily (U ×ˢ I) S α ∧
  ∀ q ∈ U ×ˢ I, ∀ x, Y (q, x) ∉ F → α (q, x) = 0

variable [Fintype κ]
  {I : Set ℝ} {S B F : Set (X (n + 1))}
  {ψ : (P × ℝ) × X (n + 1) → ℝ}
  {R Y : (P × ℝ) × X (n + 1) → X (n + 1)}
  {α : (P × ℝ) × X (n + 1) → ι → ℝ}

namespace Tube
variable (h : L.Tube u f η ψ R Y U I D S B F)
include h

theorem patch : L.flightL.Patch ψ (U ×ˢ I) D S :=
  (h.eqn.along (ρ := Prod.fst) (h.eqn.U_open.prod h.openI) h.eqn.D_open
    (fun _ _ => contDiffAt_fst) (fun _ hz => hz.1) subset_rfl).patch
    h.compact h.sub (fun z hz => (h.sheet z hz).smooth)

omit [Fintype κ] in
theorem support (ha : TubeAmp Y U I S F α) {q} (hq : q ∈ U ×ˢ I) {x} (hx : α (q, x) ≠ 0) :
    ∃ y ∈ F, R (q, y) = x :=
  ⟨_, by_contra (mt (ha.2 _ hq _) hx),
    (h.sheet (q, x) ⟨hq, h.sub ((ha.1.test hq).mem hx)⟩).right⟩

theorem far
    (off : ∀ q ∈ U ×ˢ I, ∀ x, Y (q, x) ∉ F → α (q, x) = 0)
    {z} (hz : z ∈ (U ×ˢ I) ×ˢ D) (hn : Y z ∉ F) :
    α =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(h.sheet z hz).back.continuousAt (h.closed.isOpen_compl.mem_nhds hn),
    continuousAt_fst (h.patch.openU.mem_nhds hz.1)] with y hy hy'
  exact off _ hy' _ hy

theorem op (ha : TubeAmp Y U I S F α) : TubeAmp Y U I S F (L.flightL.opAmp α) := by
  have ao := h.patch.op_amp ha.1
  refine ⟨ao, fun q hq x hx => ?_⟩
  by_cases hs : x ∈ S
  · exact L.flightL.op_zero ((continuousAt_const.prodMk continuousAt_id).eventually
      (h.far ha.2 ⟨hq, h.sub hs⟩ hx))
  · exact amp_zero ao hq hs

/-- Push from label coordinates, extending by zero. -/
theorem extend {w : (P × E) × ℝ → V} (cw : COn ⊤ w ((U ×ˢ B) ×ˢ I))
    (vanish : ∀ p ∈ U, ∀ y ∈ B, y ∉ F → ∀ r ∈ I, w ((p, y), r) = 0) :
    ∃ β, TubeAmp Y U I S F β ∧
      ∀ p ∈ U, ∀ y ∈ B, ∀ r ∈ I, β ((p, r), R ((p, r), y)) = w ((p, y), r) := by
  classical
  let j' (z : (P × ℝ) × E) := ((z.1.1, Y z), z.1.2)
  let β (z : (P × ℝ) × E) :=
    if z.2 ∈ D ∧ Y z ∈ B then w (j' z) else 0
  have off (q) (hq : q ∈ U ×ˢ I) (x : E) (hn : Y (q, x) ∉ F) : β (q, x) = 0 := by
    unfold β
    split
    next hy => exact vanish _ hq.1 _ hy.2 hn _ hq.2
    next => rfl
  have cb : COn ⊤ β ((U ×ˢ I) ×ˢ D) := by
    intro z hz
    by_cases hy : Y z ∈ F
    swap
    · exact contDiffAt_const.congr_of_eventuallyEq (h.far off hz hy)
    have cy := (h.sheet z hz).back
    have cj : CAt ⊤ j' z := by unfold j'; est
    apply (cj.thenPost (cw _ ⟨⟨hz.1.1, h.fine hy⟩, hz.1.2⟩)).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd (h.eqn.D_open.mem_nhds hz.2),
      cy.continuousAt (h.openB.mem_nhds (h.fine hy))] with y hyd hyb
    exact ite_eq_left ⟨hyd, hyb⟩
  have amp : TestFamily (U ×ˢ I) S β := by
    refine amp_of_supp h.patch.openU h.compact
      (fun z hz => cb z ⟨hz.1, h.sub hz.2⟩) (fun q hq x hx => ite_eq_right ?_)
    rintro ⟨xd, yb⟩
    have e := (h.sheet (q, x) ⟨hq, xd⟩).right
    exact hx (mem_of_eq_of_mem e.symm (h.path ⟨hq, yb⟩))
  refine ⟨β, ⟨amp, off⟩, fun p hp y hy r hr => ?_⟩
  have e := (h.sheet ((p, r), y) ⟨⟨hp, hr⟩, h.subB hy⟩).left
  have xd : R ((p, r), y) ∈ D := h.sub (h.path ⟨⟨hp, hr⟩, hy⟩)
  simp [β, j', e, hy, xd]

/-- Solve in label coordinates, then extend the resulting amplitude by zero. -/
theorem solve (ha : TubeAmp Y U I S F α) {b} (hb : Test F b) :
    ∃ β, TubeAmp Y U I S F β ∧
      (∀ p ∈ U, ∀ x, β ((p, 0), x) = b x) ∧
      (∀ p ∈ U, ∀ r ∈ I, ∀ x ∈ D, deriv (fun s => β ((p, s), x)) r =
        α ((p, r), x) - L.flightL.transport ψ β ((p, r), x)) := by
  -- Solve the affine amplitude ODE along each trajectory;
  -- outside F the source and initial data vanish.
  let j (z : (P × E) × ℝ) := ((z.1.1, z.2), z.1.2)
  let k z := ((j z).1, R (j z))
  have ck : COn ⊤ k ((U ×ˢ B) ×ˢ I) := by
    intro z hz
    have cj : CAt ⊤ j z := by unfold j; est
    exact cj.fst.prodMk (cj.thenPost (h.sheet (j z)
      ⟨⟨hz.1.1, hz.2⟩, h.subB hz.1.2⟩).go)
  have km : MapsTo k ((U ×ˢ B) ×ˢ I) ((U ×ˢ I) ×ˢ D) :=
    fun _ hz => ⟨⟨hz.1.1, hz.2⟩, h.sub (h.path ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩)⟩
  obtain ⟨w, cw, w0, dw, vw⟩ := affine_solution (U := U ×ˢ B) (b := fun z => b z.2)
    (A := fun z => -L.flightL.lower ψ (k z)) (g := fun z => α (k z))
    h.zero h.conn
    (fun z hz => ((ck z hz).thenPost (h.patch.lower_smooth _ (km hz))).neg)
    (fun z hz => (ck z hz).thenPost (ha.1.smooth _ ⟨(km hz).1, trivial⟩))
    (fun z _ => hb.smooth.comp_contDiffAt z contDiffAt_snd)
  have vanish (p) (hp : p ∈ U) (y) (hy : y ∈ B) (hn : y ∉ F) (r) (hr : r ∈ I) :
      w ((p, y), r) = 0 :=
    vw (p, y) ⟨hp, hy⟩ (not_ne_iff.mp (mt hb.mem hn))
      (fun s hs => by
        have left := (h.sheet ((p, s), y) ⟨⟨hp, hs⟩, h.subB hy⟩).left
        exact ha.2 (p, s) ⟨hp, hs⟩ (R ((p, s), y)) (by rw [left]; exact hn)) r hr
  obtain ⟨β, hβ, label⟩ := h.extend cw vanish
  refine ⟨β, hβ, fun p hp x => ?_, fun p hp r hr x hx => ?_⟩
  · have q : (p, 0) ∈ U ×ˢ I := ⟨hp, h.zero⟩
    have r0 y (hy : y ∈ F) : R ((p, 0), y) = y :=
      (h.sheet _ ⟨q, h.subB (h.fine hy)⟩).go0 rfl
    by_cases hx : x ∈ F
    · simpa only [r0 x hx, w0] using label p hp x (h.fine hx) 0 h.zero
    rw [not_ne_iff.mp (mt hb.mem hx)]
    by_contra hn
    obtain ⟨y, hy, rfl⟩ := h.support hβ q hn
    exact hx (by rwa [r0 y hy])
  · have q : (p, r) ∈ U ×ˢ I := ⟨hp, hr⟩
    by_cases hy : Y ((p, r), x) ∈ F
    swap
    · have hf := h.far hβ.2 ⟨q, hx⟩ hy
      have dt : (fun s => β ((p, s), x)) =ᶠ[𝓝 r] fun _ => 0 :=
        ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const).eventually hf
      have dx : (fun y => β ((p, r), y)) =ᶠ[𝓝 x] fun _ => 0 :=
        (continuousAt_const.prodMk continuousAt_id).eventually hf
      simp [dt.deriv_eq, transport, dx.fderiv_eq, hf.eq_of_nhds, ha.2 _ q x hy]
    -- Compare derivatives along the trajectory with label y
    let y := Y ((p, r), x)
    have yb : y ∈ B := h.fine hy
    have tan := (h.sheet ((p, r), y) ⟨q, h.subB yb⟩).tangent
    have eq : R ((p, r), y) = x := (h.sheet ((p, r), x) ⟨q, hx⟩).right
    have c : CAt ⊤ (fun z => β ((p, z.1), z.2)) (r, R ((p, r), y)) := by
      exact CAt.thenPost (x := (r, R ((p, r), y))) (f := fun z => ((p, z.1), z.2))
        (by est) (hβ.1.smooth _ ⟨q, trivial⟩)
    have ex := (sweep tan c).unique ((dw (p, y) ⟨hp, yb⟩ r hr).congr_of_eventuallyEq
      (eventually_of_mem (h.openI.mem_nhds hr) (label p hp y yb)))
    rw [← label p hp y yb r hr] at ex
    dsimp only [k, j] at ex
    rw [eq, neg_apply] at ex
    unfold transport
    dsimp only
    rw [← sub_sub, sub_right_comm]
    apply eq_sub_of_add_eq
    exact ex.trans (by abel)

theorem flight {K : Set P} {T : ℝ} {G : Set E}
    (cK : IsCompact K) (hK : K ⊆ U) (ht : T ∈ I)
    (hs : ∀ p ∈ K, ∀ r ∈ I, ∀ x ∈ S,
      grad ψ ((p, r), x) ≠ 0 ∧ ¬IPWF f p x (grad ψ ((p, r), x)))
    (cG : IsCompact G) (hG : G ⊆ D)
    (hr : ∀ p ∈ U, ∀ y ∈ F, R ((p, T), y) ∈ G)
    (hu : ∀ p ∈ K, ∀ x ∈ G,
      grad ψ ((p, T), x) ≠ 0 ∧ ¬IPWF u p x (grad ψ ((p, T), x))) :
    L.Flight u f U K I T D S F η ψ (TubeAmp Y U I S F) := by
  refine ⟨h.eqn, h.openI, h.conn.uIcc_subset h.zero ht, cK, hK, h.compact, h.sub, h.patch.phase,
    fun p hp x hx => (h.sheet ((p, 0), x) ⟨⟨hp, h.zero⟩, hx⟩).plane rfl,
    fun p hp r hr x hx => (h.sheet ((p, r), x) ⟨⟨hp, hr⟩, hx⟩).hj,
    ⟨amp_const Test.zero, fun _ _ _ _ => rfl⟩, fun ha => ha.1, h.op,
    fun ha _ hb => h.solve ha hb, hs, G, cG, hG, fun α ha p hp x hn => ?_, hu⟩
  obtain ⟨y, hy, rfl⟩ := h.support ha ⟨hp, ht⟩ hn
  exact hr p hp y hy

end Tube

/-! ## Short propagation -/

theorem Eqn.subset {U' : Set P} {D' : Set E}
    (h : L.Eqn U D u f) (oU : IsOpen U') (hU : U' ⊆ U) (oD : IsOpen D') (hD : D' ⊆ D) :
    L.Eqn U' D' u f :=
  h.along (ρ := id) oU oD (fun _ _ => contDiffAt_id) hU hD

theorem avoid_near {z : (P × ℝ) × E}
    (h : CAt ⊤ ψ z) (hn : grad ψ z ≠ 0) (hf : ¬IPWF f z.1.1 z.2 (grad ψ z)) :
    ∀ᶠ z in 𝓝 z, grad ψ z ≠ 0 ∧ ¬IPWF f z.1.1 z.2 (grad ψ z) :=
  have cg := (grad_smooth h).continuousAt
  (cg.eventually_ne hn).and
    ((continuousAt_fst.fst.prodMk (continuousAt_snd.prodMk cg)).eventually (not_front_near hf hn))

/-- Test in one direction `η p` per parameter. Regularity at a nearby
Hamilton endpoint gives uniform rapid decay for tests at the base. -/
theorem Eqn.short_rapid
    (h : L.Eqn U D u f) (hp : p ∈ U) (hx : x ∈ D)
    (hη : COn ⊤ η U) (hn : η p ≠ 0) (hf : ¬IPWF f p x (η p)) :
    ∀ᶠ T in 𝓝 (0 : ℝ),
      let z := (L.tracePath p (η p) x T).1
      z.1 ∈ D ∧
      (¬IPWF u p z.1 z.2 →
        ∃ K ∈ 𝓝 p, K ⊆ U ∧ ∃ F ∈ 𝓝 x, F ⊆ D ∧
        ∀ b, Test F b → ∀ m : ℕ, ∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
          k ^ m * |planeMoment (fun y => u a (p, y)) (η p) b k t| ≤ C) := by
  obtain ⟨ψ, R, Y, s⟩ := h.sheet hp hx hη
  let o : (P × ℝ) × E := ((p, 0), x)
  have s0 := s.self_of_nhds
  have ro : R o = x := s0.go0 rfl
  have g0 : η p = grad ψ o := by
    have e := s0.trace
    rw [trace_zero, ro] at e
    exact congrArg Prod.snd e
  rw [g0] at hn hf
  -- Working coordinates where phase, inverse, and source avoidance hold
  obtain ⟨U₀, I₀, D₀, ⟨oU, pU, usub⟩, ⟨oI, iI, -⟩, ⟨oD, xD, dsub⟩, h₀⟩ :=
    box (h.U_open.mem_nhds hp) univ_mem (h.D_open.mem_nhds hx) (s.and (avoid_near s0.smooth hn hf))
  obtain ⟨S, xS, hS, cS⟩ := local_compact_nhds (oD.mem_nhds xD)
  have rS : ∀ᶠ z in 𝓝 o, R z ∈ S := s0.go.continuousAt (by rw [ro]; exact xS)
  -- Smaller label set B: all corresponding trajectories remain in S
  obtain ⟨U₁, I, B, ⟨ou, pu, su⟩, ⟨oi, ii, ci, si⟩, ⟨oB, xB, sb⟩, h₁⟩ :=
    box (oU.mem_nhds pU) (oI.mem_nhds iI) (oD.mem_nhds xD) rS
  filter_upwards [oi.mem_nhds ii] with T ht
  let z := ((p, T), x)
  have sz := (h₀ z ⟨⟨pU, si ht⟩, xD⟩).1
  have rz := hS (h₁ z ⟨⟨pu, ht⟩, xB⟩)
  have tr : (L.tracePath p (η p) x T).1 = (R z, grad ψ ((p, T), R z)) := sz.trace
  rw [tr]
  refine ⟨dsub rz, fun hu => ?_⟩
  -- Sharpen parameter and label neighborhoods to end inside a regularity patch
  obtain ⟨sr, hn, -⟩ := h₀ ((p, T), R z) ⟨⟨pU, si ht⟩, rz⟩
  have slice (y : E) : ContinuousAt (fun w => ((w.1, T), w.2)) (p, y) := by fun_prop
  obtain ⟨U₂, G, ⟨o₂, p₂, s₂⟩, ⟨cG, rG, hG⟩, goal⟩ :=
    compact_box (ou.mem_nhds pu) (oD.mem_nhds rz)
      ((slice _).eventually (avoid_near sr.smooth hn hu))
  obtain ⟨U', F, ⟨o', p', s'⟩, ⟨cF, xF, fb⟩, hr⟩ :=
    compact_box (o₂.mem_nhds p₂) (oB.mem_nhds xB) (slice x (sz.go.continuousAt rG))
  have uu := s'.trans s₂
  have uu₀ := uu.trans su
  have uu' := uu₀.trans usub
  obtain ⟨K, pK, hK, cK⟩ := local_compact_nhds (o'.mem_nhds p')
  have tube : L.Tube u f η ψ R Y U' I D₀ S B F :=
    ⟨h.subset o' uu' oD dsub, oi, ii, ci, cS, hS, oB, sb, cF.isClosed, fb,
      fun y hy => (h₀ y ⟨⟨uu₀ hy.1.1, si hy.1.2⟩, hy.2⟩).1,
      fun y hy => h₁ y ⟨⟨uu hy.1.1, hy.1.2⟩, hy.2⟩⟩
  have fl := tube.flight cK hK ht
    (fun q hq r hr y hy => (h₀ ((q, r), y) ⟨⟨uu₀ (hK hq), si hr⟩, hS hy⟩).2)
    cG hG hr (fun q hq => goal q (s' (hK hq)))
  exact ⟨K, pK, hK.trans uu', F, xF, fb.trans (sb.trans dsub), fun _ hb => fl.rapid hb⟩

/-- Include frequency as a parameter in `short_rapid`, to give
microlocal regularity in a neighborhood by the plane-wave criterion.
Hence short propagation of singularity. -/
theorem Eqn.short
    (h : L.Eqn U D u f) (hp : p ∈ U) (hx : x ∈ D)
    (hf : ¬IPWF f p x ξ) (hu : IPWF u p x ξ) :
    ∀ᶠ T in 𝓝 (0 : ℝ),
      IPWF u p (L.tracePath p ξ x T).1.1 (L.tracePath p ξ x T).1.2 := by
  let ρ : P × E → P := Prod.fst
  have l := h.along (ρ := ρ) (h.U_open.prod isOpen_univ) h.D_open
    (fun _ _ => contDiffAt_fst) (fun _ hy => hy.1) subset_rfl
  have hr := l.short_rapid (p := (p, ξ)) ⟨hp, trivial⟩ hx (η := Prod.snd)
    (fun _ _ => contDiffAt_snd) hu.ne_zero
    (not_lift (h.source _ hp _ hx) (Eventually.of_forall fun _ => contDiffAt_fst) hf)
  filter_upwards [hr] with T ht
  have e : (L.along ρ).tracePath (p, ξ) ξ x T = L.tracePath p ξ x T := rfl
  by_contra hn
  obtain ⟨K, pK, hK, F, xF, hF, b⟩ := ht.2
    (not_lift (h.field _ hp _ ht.1) (Eventually.of_forall fun _ => contDiffAt_fst)
      (by rw [e]; exact hn))
  apply not_front_of_plane h.field hp pK hK xF hF _ hu
  intro g hg m
  obtain ⟨C, hC⟩ := b g hg m
  exact ⟨C, fun q η => hC (q, η)⟩

/-! ## Reparameterization and continuation -/

/-- Also allow variable speed along the Hamilton curve. -/
theorem Eqn.continueFront (h : L.Eqn U D u f) (hp : p ∈ U)
    (hI : OrdConnected I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {z : ℝ → E × E} {a : ℝ → ℝ}
    (ha : COn 1 a I)
    (hd : ∀ r ∈ I, HasDerivAt z (a r • L.drift p (z r)) r)
    (hx : ∀ r ∈ I, (z r).1 ∈ D)
    (hn : ∀ r ∈ I, (z r).2 ≠ 0)
    (hf : ∀ r ∈ I, ¬ IPWF f p (z r).1 (z r).2)
    (hu : IPWF u p (z s).1 (z s).2) :
    IPWF u p (z t).1 (z t).2 := by
  let Bad r := IPWF u p (z r).1 (z r).2
  -- Show singularity is locally constant along z
  refine (hI.isPreconnected.induction₂ (fun r q => Bad r ↔ Bad q)
    ?_ (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hs ht).mp hu
  intro r hr
  by_cases H : Bad r
  swap
  · have e := ((continuousAt_const.prodMk (hd r hr).continuousAt).eventually
      (not_front_near H (hn r hr)))
    exact (e.mono fun _ h => iff_of_false H h).filter_mono nhdsWithin_le_nhds
  -- In the singular case compare with an ordinary Hamilton trajectory W
  -- and use short propagation. Local time change τ, derivative a:
  let b r (_ : ℝ) := a r
  have ba := ha _ hr
  have cb : CAt 1 (Function.uncurry b) (r, 0) := CAt.thenPost contDiffAt_fst ba
  have bf := (Ode.regular_of_contDiffAt cb (by simp)).flows
  let τ q := Ode.flow b r q 0
  have τ0 : τ r = 0 := Ode.flow_self
  have ct : Tendsto τ (𝓝 r) (𝓝 0) :=
    τ0 ▸ bf.hasDerivAt.continuousAt
  let W t := (L.tracePath p (z r).2 (z r).1 t).1
  have dc : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt W (L.drift p (W t)) t := by
    have e := h.curve_reg hp (hx r hr) (η := fun _ => (z r).2)
      (fun _ _ => contDiffAt_const)
    have c : ContinuousAt (fun t => ((p, t), (z r).1)) (0 : ℝ) := by fun_prop
    exact (c.eventually e).mono fun _ et => et.2.fst_val
  have dw : ∀ᶠ q in 𝓝 r,
      HasDerivAt (fun q => W (τ q)) (a q • L.drift p (W (τ q))) q := by
    have c : ContinuousAt (fun q => (r, q, (0 : ℝ))) r := by fun_prop
    filter_upwards [ct.eventually dc, c.eventually bf.eventually]
      with q hq gq using hq.scomp q gq.hasDerivAt
  -- By uniqueness, z agrees with W ∘ τ
  let v q x := a q • L.drift p x
  have sol : Ode.Sol v z I := by
    intro r hr
    have d := (h.extended_smooth (p, z r) ⟨hp, hx r hr, trivial⟩).lower (l := 1) le_top
    have c : CAt 1 (Function.uncurry v) (r, z r) :=
      (CAt.thenPost (x := (r, z r)) contDiffAt_fst (ha r hr)).smul
        (CAt.thenPost (x := (r, z r)) ((contDiffAt_const (c := p)).prodMk contDiffAt_snd) d).fst
    exact ⟨Ode.regular_of_contDiffAt c (by simp), (hd _ hr).hasDerivWithinAt⟩
  obtain ⟨c, d, hcd, m⟩ := mem_nhds_iff_exists_Ioo_subset.mp dw
  have eq : EqOn z (fun q => W (τ q)) (I ∩ Ioo c d) :=
    (sol.mono inter_subset_left).unique'
      (fun _ hq => (m hq.2).hasDerivWithinAt)
      (hI.inter ordConnected_Ioo) ⟨hr, hcd⟩ (by simp [τ0, W, trace_zero])
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hcd),
    (ct.eventually (h.short hp (hx r hr) (hf r hr) H)).filter_mono nhdsWithin_le_nhds]
    with q hq hcd h
  apply iff_of_true H
  unfold Bad
  rw [eq ⟨hq, hcd⟩]
  exact h

/-! ## Geometric segments -/

open Ray

omit [FDReal P] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem metric_drift {G : E → Mat (n + 1)} {e : E → ℝ}
    (hg : MetricAt 1 G x) (he : CAt 1 e x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ ξ, L.symb p y ξ = e y * (G y).inv.bil ξ ξ)
    (hz : (G x).inv.bil ξ ξ = 0) :
    L.drift p (x, ξ) = (2 * e x) • Coord.fullRhs G (x, ξ) := by
  have db := hg.inv.reg.diff le_rfl
  have sym : (G x).inv.Symm := hg.inv.symm.self_of_nhds
  apply Prod.ext
  · ext i
    have vel : pd i (L.symb p x) ξ = L.vel p x ξ i := by
      rw [pd, L.symb_dξ, ← Axes.dot_pi, Axes.dot_axis]
      rfl
    have b : CAt 1 (fun η => (G x).inv.bil η η) ξ :=
      CAt.bil contDiffAt_const contDiffAt_id contDiffAt_id
    dsimp [drift, Coord.fullRhs]
    rw [← vel, funext hs.self_of_nhds,
      pd_mul _ (by fun_prop) (b.diff le_rfl),
      pd_bil _ (by fun_prop) (by fun_prop) (by fun_prop),
      pd_id, sym.bil ξ (axis E i), Mat.bil_axis_left]
    simp only [pd_const, zero_mul, Mat.zero_bil, zero_add]
    ring
  · ext i
    have b : CAt 1 (fun x => (G x).inv.bil ξ ξ) x :=
      CAt.bil hg.inv.reg contDiffAt_const contDiffAt_const
    dsimp [drift]
    rw [Coord.fullRhs_snd_inv hg, pd_congr i (hs.mono fun _ h => h ξ),
      pd_mul _ (he.diff le_rfl) (b.diff le_rfl), hz,
      pd_bil _ db (by fun_prop) (by fun_prop)]
    simp only [mul_zero, pd_const, Mat.bil_zero_left, add_zero, Mat.bil_zero_right, zero_add]
    ring

end

-- end internal

public section

variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
variable {ι A : Type} [Fintype ι] [DecidableEq ι]
  {n : ℕ} {L : TransWave n P ι}
  {U : Set P} {D : Set (X (n+1))}
  {u f : A → 𝒲 (P × X (n+1) → ι → ℝ)}
  {p : P}

-- Preserve the [DecidableEq ι] parameter of the stable interface.

set_option linter.unusedSectionVars false

/-- Microlocal elliptic regularity, in terms of the intrinsic wavefront sets. -/
theorem Eqn.elliptic (h : L.Eqn U D u f)
    (hp : p ∈ U) {x ξ} (hx : x ∈ D)
    (hf : ¬ IPWF f p x ξ)
    (hu : IPWF u p x ξ) :
    L.symb p x ξ = 0 := /-impl-/
  h.elliptic_aux hp hx hf hu

open Ray

/-- Propagation along a geometric massless segment.
The principal symbol need only match the metric at a single
parameter value. Multiplication by a nonzero scalar doesn't matter. -/
theorem Eqn.propagate (h : L.Eqn U D u f)
    (hp : p ∈ U) {G : X (n+1) → Mat (n+1)}
    {e : X (n+1) → ℝ}
    (he : COn 1 e D) (hn : ∀ x ∈ D, e x ≠ 0)
    (hs : ∀ x ∈ D, ∀ ξ, L.symb p x ξ = e x * (G x).inv.bil ξ ξ)
    {s t : ℝ} {z : Phase n} (seg : Segment G s t z D)
    (hf : ∀ r ∈ Set.uIcc s t,
          let w := flow G 0 s r z
          let x := event r w
          ¬ IPWF f p x (cov (G x) 0 w.2))
    (hu : IPWF u p (event s z) (cov (G (event s z)) 0 z.2)) :
    let w := flow G 0 s t z
    let x := event t w
    IPWF u p x (cov (G x) 0 w.2) := /-impl-/ by
  let W := fun r => flow G 0 s r z
  let Z := fun r => (event r (W r), Ray.momentum G 0 r (W r))
  let σ := fun r => 1 * tick G 0 r (W r)
  have path (r) (hr : r ∈ uIcc s t) :=
    (seg.flows.mono hr).along (I := univ)
  have null (r) (hr : r ∈ uIcc s t) := (path r hr).nullAt
  have stay (r) (hr : r ∈ uIcc s t) : (Z r).1 ∈ D := seg.stays r hr
  have d (r) (hr : r ∈ uIcc s t) : HasDerivAt Z (σ r • Coord.fullRhs G (Z r)) r :=
    hasDerivWithinAt_univ.mp (Coord.hamAt_iff.mp (null r hr).toHamAt)
  let a := fun r => σ r / (2 * e (Z r).1)
  apply h.continueFront hp (a := a) (z := Z) ordConnected_uIcc
    (left_mem_uIcc (a := s) (b := t)) right_mem_uIcc _ _ stay _ hf
  · simpa only [Z, W, flow_self] using! hu
  · intro r hr
    have cw : CAt 1 W r := CAt.thenPost (x := r) (f := fun r => (s, r, z))
      (by est) (seg.flows.mono hr).reg
    have ct : CAt 1 σ r :=
      contDiffAt_const.mul (CAt.thenPost (contDiffAt_id.prodMk cw)
        ((path r hr).good.reg_tick.lower (by decide)))
    have c : CAt 1 (fun r => (Z r).1) r := by
      dsimp [Z, event]
      est
    exact ct.div (contDiffAt_const.mul (c.thenPost (he _ (stay r hr))))
      (mul_ne_zero (by norm_num) (hn _ (stay r hr)))
  · intro r hr
    have md : L.drift p (Z r) = (2 * e (Z r).1) • Coord.fullRhs G (Z r) :=
      metric_drift ((path r hr).good.metric.metricAt.lower (by decide))
        (he _ (stay r hr)) (eventually_of_mem (h.D_open.mem_nhds (stay r hr)) hs)
        (null r hr).null
    unfold a
    rw [md, smul_smul, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (hn _ (stay r hr)))]
    exact d r hr
  · intro r hr h0
    have e := congrArg X.tail h0
    simp only [Z, Ray.momentum, cov, X.tail_cons] at e
    exact (path r hr).good.snd_ne e

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.TransWave
