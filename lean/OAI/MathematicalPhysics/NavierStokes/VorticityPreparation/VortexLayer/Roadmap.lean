module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Scenario
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.BandData
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.JetsInLabelAndGraphCoordinates
public import OAI.Analysis.Calculus.JetBounds.Slopes
public import OAI.Analysis.AsymptoticField.SlackFactors


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer

open Set Analysis.AsymptoticField Spec
open scoped FastVector ContDiff

/-! ## Launch -/

/-- Graph state of an initial datum. The transported longitude is initialized
to the label longitude. -/
def Run.initState (r : Run) (f : Fluid) (x : R3) : GS :=
  let t := r.p.start f
  let y := r.s.c.F t x
  (r.frame f).state t x (r.init f y) (curl (r.init f) y) 0 0

namespace Line

/-- Data are prepared for unwinding: in both fluids they are close
in graph variables to one stationary-in-frame state. It suffers no frame
damping and can serve as a comparison down to depth R_s. It belongs
locally to the desired spectral class. See also the spectral entrance
conditions of Paper I §39. -/
structure Ready (l : Line) (h : ℕ) (Λ : Carriers) (silent : R2 → Prop) (K : ℝ)
    (stat : Bool → R3 → GS) : Prop where
  carriers : CarrierOK Λ l.p.κ l.p.P l.p.length
  undamped : ∀ b x i, GS.power i * stat b x i = 0

  initial : ∀ f b, ∀ x ∈ l.p.strip 10,
    ‖(l.pair b).initState f x - stat b x‖ ≤ l.p.eps 10
  jet : DJets 4 (l.p.d .euler 0) l.p.factor stat (l.p.strip 10) K
  local_spec : ∀ y ∈ l.p.strip 8, ∀ (quiet : Bool), (quiet = true → silent (hor y)) →
    ∀ w, Matches l.p Λ quiet w →
    ∃ v : Bool → R3 → GS,
      (∀ b, Continuous (v b)) ∧
      (∀ b, EqOn (v b) (stat b) (box y 1 4)) ∧
      ((Vert w (l.p.d .euler 0) (h+2)).pair l.p.factor).Bounds (Function.uncurry v) K

def Prepared (l : Line) (h : ℕ) (Λ : Carriers) (silent : R2 → Prop) (K : ℝ) : Prop :=
  ∃ stat, l.Ready h Λ silent K stat

end Line

/-- There is a choice of initial data such that each request (including
a direction for variation) results in a good launch: run line admissible
for physical estimates (`OK`), graph states prepared (`Prepared`).
All with soft costs. -/
class LaunchAPI : Prop where
  rule [Scale] {p : RepresentativeSequence Param}
    (hp : Scales p) (h : ℕ) (hh : 12 ≤ h) (σ : ℝ) (hσ : 2 ≤ σ) :
    ∃ K : RepresentativeSequence ℝ, K ≼ 1 ∧
      Ev i, ∀ s : Schedule, s.Good (p i) →
        ∀ Λ, CarrierOK Λ (p i).κ (p i).P (p i).length →
        ∃ r : Rule, r.InitialBounds (p i) s Λ h σ ∧
          ∀ q : Request, q.Good (p i) s Λ h σ RightReg →
            (r.line (p i) s Λ q).OK h σ (K i) ∧
            (r.line (p i) s Λ q).Prepared h Λ (q.silent Λ) (K i)

/-! ## Physical-space estimates during unwinding

Paper I: “Transport estimates in physical space” and “Size and localization
during unwinding”. Even when starting directly with a small impulse (wound
at sufficiently great depth), we need matching estimates: depth losses for
one-forms and two-forms, buffer tails, a potential witnessing smallness
of the variation in a weak norm, and the control needed for the graph
longitude.
-/

/-- Single-run existence and physical-space bounds (no spectral information).
The off-chart estimate uses labels for the set where no smallness is required,
and handles all periodic copies together. -/
structure Run.Safe (r : Run) (f : Fluid) (h : ℕ) (K : ℝ) : Prop
    extends r.Solved f h where
  one : 1 ≤ K
  m_size : ∀ t ∈ r.p.I f, ∀ x, ‖r.m f t x‖ ≤ K / r.p.R t ^ 2
  ω_size : ∀ t ∈ r.p.I f, ∀ x, ‖r.ω f t x‖ ≤ K / r.p.R t
  tail : ∀ t ∈ r.p.I f, ∀ x, x ∉ r.s.c.inside r.s.L t (r.p.strip 4) →
    ‖r.m f t x‖ ≤ r.p.eps 20 ∧ ‖r.ω f t x‖ ≤ r.p.eps 20
  m_crude : ∀ t ∈ r.p.I f, JetBoundOn (h+64) 1 1 (r.m f t) univ (r.p.eps 2)⁻¹
  ω_crude : ∀ t ∈ r.p.I f, JetBoundOn (h+64) 1 1 (r.ω f t) univ (r.p.eps 2)⁻¹
  vel_crude : ∀ t ∈ r.p.I f, JetBoundOn (h+64) 1 1 (r.vel f t) univ (r.p.eps 2)⁻¹
  jet_b : ∀ t ∈ r.p.I f,
    JetBoundOn 1 2 (r.p.G * r.p.R t)⁻¹ (r.vel f t - r.s.H t) univ (r.p.R t ^ (-1.25 : ℝ))

/-- All runs of the affine family. We include, in particular, a curl
potential for the difference quotient for the designated pair of runs.
For estimates, this quotient will play the role of the linearized
solution up to a tiny error. -/
structure Line.Safe (l : Line) (h : ℕ) (K : ℝ) : Prop where
  runs : ∀ a ∈ Icc (-1) 1, ∀ f, (l.atPar a).Safe f h K
  potential (f : Fluid) : ∃ v : Field, CxPer 2 l.s.L v (l.p.I f) ∧
    (∀ t ∈ l.p.I f, curl (v t) =
      l.p.factor • ((l.pair true).ω f t - (l.pair false).ω f t)) ∧
    ∀ t ∈ l.p.I f, ∀ x, ‖v t x‖ ≤ K / l.p.R t ^ 2

/-- Estimates through the construction of the longitude (see also
`Run.Graphed`). `gradient` is the equation for its gradient as a one-form
using the differentiated source. -/
structure Run.Regular (r : Run) (f : Fluid) (h : ℕ) (K : ℝ) : Prop
    extends r.Safe f h K, r.Graphed f h where
  src_reg : CxRPer (h+4 : ℕ) r.s.L (r.lonSrc f) (r.p.I f)
  gradient : Impulses (r.ν f) (r.vel f) (fun t => grad (r.lonSrc f t))
    (fun t => grad (r.δ f t)) (r.p.I f)
  g_reg : SpatialContDiffOn (h+4 : ℕ) (r.g f) (r.p.I f ×ˢ r.p.strip 10)
  g_size : ∀ t ∈ r.p.I f, ∀ x ∈ r.p.strip 10, ‖r.g f t x‖ ≤ K
  δ_crude : ∀ t ∈ r.p.I f, JetBoundOn (h+4) 1 1 (r.δ f t) univ (r.p.eps 4)⁻¹
  src_size : ∀ t ∈ r.p.I f, ∀ x, ‖r.lonSrc f t x‖ ≤ (r.p.eps 4)⁻¹

/-- Physical and graphical estimates, with *crude* first-order Taylor
control. This will let us do all spectral calculations with pairs,
then deduce results also for the actual first variation. -/
structure Line.Regular (l : Line) (h : ℕ) (K : ℝ) : Prop extends l.Safe h K where
  regular : ∀ a ∈ Icc (-1) 1, ∀ f, (l.atPar a).Regular f h K
  ω_slopes : ∀ f, ∀ t ∈ l.p.I f,
    Slopes (h+4) (fun a => (l.atPar a).ω f t) univ (l.p.eps 4)⁻¹
  g_slopes : ∀ f, ∀ t ∈ l.p.I f,
    Slopes (h+4) (fun a => (l.atPar a).g f t) (l.p.strip 10) (l.p.eps 4)⁻¹

/-- Physical-space estimates through the setup of the graph variables.
No spectral assumptions required. -/
class PhysicalRegularity : Prop where
  regular {h : ℕ} {σ : ℝ} [Scale] {l : RepresentativeSequence Line}
      (good : GoodSeq l h σ) :
    ∃ K : RepresentativeSequence ℝ, K ≼ 1 ∧ Ev i, (l i).Regular h (K i)

/-! ## Propagation and comparison -/

namespace Line

/-- The pair of graph states (we also study their magnified difference). -/
def states (l : Line) (f : Fluid) (t : ℝ) (b : Bool) : R3 → GS :=
  (l.pair b).g f t

/-- Horizontal spectral approximation in the graph longitude. Both on the
fields and the magnified difference. -/
structure Resolved (l : Line) (h : ℕ) (Λ : Carriers) (silent : R2 → Prop) (K : ℝ) : Prop where
  one : 1 ≤ K
  jet : ∀ f, ∀ t ∈ l.p.I f,
    DJets (h+1) (l.p.d f t) l.p.factor (l.states f t) (l.p.strip 8) K
  local_spec : ∀ f, ∀ t ∈ l.p.I f,
    ∀ y ∈ l.p.strip 8, ∀ (quiet : Bool), (quiet = true → silent (hor y)) →
    ∀ w, Matches l.p Λ quiet w →
    ∃ v : Bool → R3 → GS,
      (∀ b, Low w (v b)) ∧
      (∀ b, ContDiff ℝ ∞ (v b)) ∧
      ((Vert w (l.p.d f t) (h+2)).pair l.p.factor).Bounds (Function.uncurry v) K ∧
      DJets (h+1) (l.p.d f t) l.p.factor (l.states f t - v) (box y 1 1.75) (l.p.eps 8)

/-- Small discrepancy in the pair of states (including the magnified difference). -/
def Near (l : Line) (a b : ℝ) : Prop :=
  ∀ t ∈ l.p.I .euler, ∀ x ∈ l.p.strip 5,
    Graph.Both l.p.factor (fun i => l.states .visc t i x - l.states .euler t i x) a b

def Close (l : Line) (η : ℝ) : Prop := l.Near η η

end Line

/-- Parameter for splitting off the near velocity. -/
def Param.ρ (p : Param) := p.G ^ (-2000 : ℝ)

def Run.bsFar (r : Run) (f : Fluid) (t : ℝ) : R3 → R3 :=
  biotSavart r.s.L (r.ω f t) - biotSavart (r.p.ρ / r.p.R t) (r.ω f t)

namespace Line

/-- Difference of far velocities and gradients in common units. Evaluated
at *Euler* graph points. -/
def farDiff (l : Line) (t : ℝ) (x : R3) (i : Bool) : Graph.Vel :=
  let r := l.pair i
  (l.frame .visc).beta t (r.flat .euler t x) (r.bsFar .visc t - r.bsFar .euler t)

/-- Comparison reduced to that of the far velocity. Used in a bootstrap,
with `Δ` a measure of the global error. -/
def Transfer (l : Line) (M : ℝ) : Prop :=
  ∀ Δ ∈ Icc (l.p.S ^ (-1e-9 : ℝ)) (M ^ 2),
    (∀ t ∈ l.p.I .euler, ∀ x ∈ l.p.strip 6,
      Graph.Both l.p.factor (l.farDiff t x)
        (Δ ^ 2 / ((l.frame .visc).c t * M ^ 20))
        (Δ / ((l.frame .visc).c t * M ^ 20))) →
    l.Near (Δ ^ 2 / M) (Δ / M)

end Line

/-- Graph propagation step. Input: solutions controlled in physical space,
launches spectrally prepared. Output: spectra through unwinding,
comparison reduced to far-field velocities. -/
class BridgeAPI : Prop where
  propagate [Scale] {l : RepresentativeSequence Line}
    {h : ℕ} {σ : ℝ} {Λ : RepresentativeSequence Carriers}
      {silent : RepresentativeSequence (R2 → Prop)} {Kp Kr : RepresentativeSequence ℝ}
      (good : GoodSeq l h σ)
      (hKp : Kp ≼ 1)
      (prep : Ev i, (l i).Prepared h (Λ i) (silent i) (Kp i))
      (hKr : Kr ≼ 1)
      (regular : Ev i, (l i).Regular h (Kr i)) :
    ∃ K : RepresentativeSequence ℝ, K ≼ 1 ∧
      (Ev i, (l i).Resolved h (Λ i) (silent i) (K i)) ∧
      (Ev i, (l i).Transfer (Scale.n i))

/-- Non-local closure. Obtain graph state comparison and bound the moments
through actual variation. -/
class ComparisonAPI : Prop where
  compare [Scale] {l : RepresentativeSequence Line}
    {h : ℕ} {σ : ℝ} {Λ : RepresentativeSequence Carriers}
      {silent : RepresentativeSequence (R2 → Prop)} {Kr K Kout : RepresentativeSequence ℝ}
      (good : GoodSeq l h σ)
      (regular : Ev i, (l i).Regular h (Kr i))
      (hK : K ≼ 1)
      (resolved : Ev i, (l i).Resolved h (Λ i) (silent i) (K i))
      (transfer : Ev i, (l i).Transfer (Scale.n i))
      (hpos : Ev i, 0 < Kout i) (hout : (1 : RepresentativeSequence ℝ) ≺ Kout) :
    Ev i, (l i).Close ((l i).p.S ^ (-1e-10 : ℝ)) ∧
      Dr.Moments (l i) (Kout i) (l i).p.gain

/-! ## Reading observations

To finish we need both the full spectral output analysis and an extension
by compactness from right-continuous inputs. The compactness step is
especially convenient at a certain intermediate point in the spectral
analysis: we have estimates on actual outputs **and variations**,
but have not yet put together a representation for all longitudes.
-/

/-- This is that intermediate point. See `HH` for the spectral
approximation criterion, which is local in height. -/
def Dynamics.Readings (D : Dynamics) (l : Line) (h : ℕ) (M : ℝ)
    (Λ : Carriers) (silent : R2 → Prop) : Prop :=
  ∀ X : R2, ‖X‖ ≤ 2 * Real.sqrt l.p.κ →
    ∀ quiet : Bool, (quiet = true → silent X) →
    ∀ w, Matches l.p Λ quiet w →
      (∀ f, HH l.p w X (h+1) (l.p.d .visc 1) M (D.output l f)) ∧
      (∀ x ∈ cylinder X (3/2),
        ‖D.output l .visc x - D.output l .euler x‖ ≤ l.p.S ^ (-1e-12 : ℝ))

/-- Granting a larger output cost K, we can pass from these estimates
to the endpoint conclusions. -/
def Upgrade (p : Param) (h : ℕ) (M K : ℝ) : Prop :=
  ∀ (D : Dynamics) (l : Line), l.p = p →
    ∀ Λ, CarrierOK Λ p.κ p.P p.length →
      ∀ silent, D.Readings l h M Λ silent → D.Endpoint l h K Λ silent

/-- Final comparison and reading of spectra, in two stages. -/
class EndpointAPI : Prop where
  readings [Scale] {l : RepresentativeSequence Line}
    {h : ℕ} {σ : ℝ} {Λ : RepresentativeSequence Carriers}
      {silent : RepresentativeSequence (R2 → Prop)} {Kr K : RepresentativeSequence ℝ}
      (good : GoodSeq l h σ)
      (regular : Ev i, (l i).Regular h (Kr i))
      (hK : K ≼ 1)
      (resolved : Ev i, (l i).Resolved h (Λ i) (silent i) (K i))
      (close : Ev i, (l i).Close ((l i).p.S ^ (-1e-10 : ℝ)))
      (ε : ℝ) (he : 0 < ε) :
    Ev i, Dr.Readings (l i) h (scalePower ε i) (Λ i) (silent i)

  gives_slopes [Scale] {l : RepresentativeSequence Line}
    {h : ℕ} {σ : ℝ} {K : RepresentativeSequence ℝ}
      (good : GoodSeq l h σ)
      (hK : K ≼ 1)
      (regular : Ev i, (l i).Regular h (K i)) :
    Ev i, ∀ f, Slopes (h+3) (fun a => Dr.Q ((l i).atPar a) f)
      ((l i).p.strip 3.9) ((l i).p.eps 10)⁻¹

  upgrade [Scale] {p : RepresentativeSequence Param} (hp : Scales p)
    (h : ℕ) {M K : RepresentativeSequence ℝ} (hM : Slack M)
      (hpos : Ev i, 0 < K i) (hout : (1 : RepresentativeSequence ℝ) ≺ K) :
    Ev i, Upgrade (p i) h (M i) (K i)

/-! ## Measurable inputs -/

/-- Uniform package for the first stage (before both compactness
and final spectrum readout). -/
structure Line.Success (l : Line) (h : ℕ) (M K : ℝ) (Λ : Carriers)
    (silent : R2 → Prop) : Prop where
  regular : l.Regular h K
  moments : Dr.Moments l K l.p.gain
  readings : Dr.Readings l h M Λ silent
  slopes : ∀ f, Slopes (h+3) (fun a => Dr.Q (l.atPar a) f) (l.p.strip 3.9) (l.p.eps 10)⁻¹

/-- Preparation with right-continuous inputs, through the first stage. -/
def Strong (p : Param) (h : ℕ) (σ M K : ℝ) (s : Schedule) : Prop :=
  ∀ Λ, CarrierOK Λ p.κ p.P p.length →
    ∃ r : Rule, r.InitialBounds p s Λ h σ ∧
      ∀ q : Request, q.Good p s Λ h σ RightReg →
        (r.line p s Λ q).Success h M K Λ (q.silent Λ)

/-- Extension to measurable inputs. -/
class FinishAPI : Prop where
  finish {p : Param} {h : ℕ} {σ M K : ℝ} {s : Schedule} (hs : s.Good p)
      (up : Upgrade p h M K) (H : Strong p h σ M K s) : Prepares p h σ K s

/-! ## Helpers -/

variable {l : Line} {r : Run} {f : Fluid} {h : ℕ} {K K' : ℝ}

theorem Line.Safe.pair (s : l.Safe h K) (b : Bool) (f : Fluid) :
    (l.pair b).Safe f h K := s.runs _ (l.p.step_mem b) f

theorem Line.Safe.base (s : l.Safe h K) (f : Fluid) :
    l.toRun.Safe f h K := by
  simpa only [l.pair_false] using s.pair false f

theorem Run.Safe.mono (s : r.Safe f h K) (hK : K ≤ K') :
    r.Safe f h K' where
  __ := s
  one := s.one.trans hK
  m_size t ht x := (s.m_size t ht x).trans
    (div_le_div_of_nonneg_right hK (sq_nonneg _))
  ω_size t ht x := (s.ω_size t ht x).trans
    (div_le_div_of_nonneg_right hK (r.p.R_pos _).le)

theorem Line.Safe.mono (s : l.Safe h K) (hK : K ≤ K') :
    l.Safe h K' where
  runs a ha f := (s.runs a ha f).mono hK
  potential f := by
    obtain ⟨v, hreg, hc, hv⟩ := s.potential f
    exact ⟨v, hreg, hc, fun t ht x =>
      (hv t ht x).trans (div_le_div_of_nonneg_right hK (sq_nonneg _))⟩

lemma Line.Regular.pair (s : l.Regular h K) (b : Bool) (f : Fluid) :
    (l.pair b).Regular f h K := s.regular _ (l.p.step_mem b) f

lemma Run.Regular.mono (s : r.Regular f h K) (he : K ≤ K') : r.Regular f h K' :=
  { s with
    toSafe := s.toSafe.mono he
    g_size t ht x hx := (s.g_size t ht x hx).trans he }

lemma Line.Regular.mono (s : l.Regular h K) (he : K ≤ K') : l.Regular h K' :=
  { s with toSafe := s.toSafe.mono he, regular := fun a ha f => (s.regular a ha f).mono he }

namespace Run.Graphed
variable (s : r.Graphed f h) {t : ℝ} {x : R3}
include s

lemma flat_shift (ht : t ∈ r.p.I f) (hx : x ∈ r.p.strip 10) :
    r.flat f t (x + r.δ f t (r.s.c.F t x) • ez) = x := by
  rw [flat, add_assoc, ← add_smul, (s.graphing t ht).inverse_theta x hx, zero_smul, add_zero]

lemma shift_flat (ht : t ∈ r.p.I f) (hx : x ∈ r.p.strip 10) :
    r.flat f t x + r.δ f t (r.s.c.F t (r.flat f t x)) • ez = x := by
  rw [flat, add_assoc, ← add_smul, (s.graphing t ht).inverse_delta x hx, zero_smul, add_zero]

lemma encode (ht : t ∈ r.p.I f) (hx : x ∈ r.p.strip 10) :
    r.g f t (x + r.δ f t (r.s.c.F t x) • ez) = r.flatState f t x := by
  rw [g, s.flat_shift ht hx]

lemma flat_state (hr : 0 < r.s.c.R t) (ht : t ∈ r.p.I f) (hx : x ∈ r.p.strip 10)
    (f' : Fluid) :
    (r.frame f').flat t x (r.g f t x) = r.flat f t x := by
  let w := r.frame .visc
  change x - (w.k t / w.c t * GS.s (r.g f t x)) • ez = _
  have hk : 0 < w.k t := inv_pos.mpr (pow_pos hr 3)
  have hc : 0 < w.c t := Real.rpow_pos_of_pos hr 0.05
  have hs : GS.s (r.g f t x) = w.c t / w.k t * r.δ f t (r.s.c.F t (r.flat f t x)) := by
    rw [g, flatState, Frame.readState, Frame.state, GS.s_pack]
    rfl
  rw [hs, ← mul_assoc, div_mul_div_cancel₀ hc.ne', div_self hk.ne', one_mul, sub_eq_iff_eq_add]
  exact (s.shift_flat ht hx).symm

end Run.Graphed
end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
