module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DeletionAnchor
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Observer.Geometry
public import OAI.Analysis.AsymptoticField.Homotopy
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Voices: single-marker readings

Setup for the two-point kernel argument (Paper IV §CA.5).
We want to supply `Observer.Endpoints` from **actual** marker data.

* Hypothesize sharp tickets (`Anchor`) in booking coordinates,
  including a formula for measured entries as interactions
  by the physical law.
* Also hypothesize agreement (`Mirrors`) with an aperture motion.

In this file we describe endpoint probes in material coordinates
at individual markers (their "voices"). Each source marker has
a voice testing velocities against the packet as source.
Each receiver marker has a voice measuring how the packet reacts
to velocity via Lie derivative, using local readout.

* `Actual`: how they should behave on locally regular tests.
* `Dynamics`: single-marker estimates and evolution laws
  to use for the expansion.
* `Coupled`: reproduce the measured entries via the voices.
* We also prove spatial regularity of velocities emitted from
  such sources (last part of file).

In [Dynamics.lean](Endpoint/Dynamics.lean) we'll construct voices with `Actual` and `Dynamics`;
in [Coupling.lean](Endpoint/Coupling.lean) deduce `Coupled`. Finally in [Assembly.lean](Endpoint/Assembly.lean) we'll
combine markers, solving the interpolation problem, to get the probes
of `Observer.Endpoints`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Endpoint

open Analysis.AsymptoticField HarmonicTransfer MaterialKernel Observer ChronologicalExpansion Filter
open Set Metric
open SensingAperture hiding buffer Sol center
open scoped Matrix Matrix.Norms.Elementwise Topology
open scoped FastNormed FastCol FastMatrix

variable [Scale] [Params]

section Interface

/-! ## Experiment data -/

/-- Required accuracy of the increments in `Mirrors`. -/
abbrev fee := SensingAperture.V (-2000)

/-- Marker and motion data (see `Run.OK` for hypotheses). -/
structure Run (C : SimultaneousObservation.Params) where
  c : Cues C
  l : Lease
  r : Deletion.Reel C
  K : C.Mat
  dK : C.Mat
  m : Motion
  ψ : AsymptoticVector3 → SensingAperture.Field

variable {C : SimultaneousObservation.Params} (d : Run C)

structure Run.OK [FarApart] : Prop where
  caps : d.c.Caps
  valid : d.l.Valid
  anchor : Deletion.Anchor d.c d.l d.r d.K d.dK
  mirrors : Mirrors fee d.m d.l d.ψ
  controls : Controls a d.m

lemma Run.OK.venue [FarApart] {d : Run C} (h : d.OK) : Venue a d.m d.r.γ :=
  ⟨h.controls, h.anchor.gamma⟩

/-! ## The reading voice of one marker -/

/-- Nominal and variation, as a pair. -/
abbrev Pair := 𝓡 × 𝓡

/-- The nominal and varied endpoint functionals for one marker. -/
abbrev Voice := 𝓡 → Velocity →ₗ[𝓡] Pair

structure Voices (C : SimultaneousObservation.Params) where
  rx : Ultra C.Row → Voice
  tx : Ultra C.ColIx → Voice

/-- Testing components and combinations. -/
abbrev Mixer := Pair →ₗ[𝓡] AsymptoticVector3

def Voice.mix (p : Voice) (q : Mixer) (t : 𝓡) : Probe :=
  q.comp (p t)

/-- Test radius at a single marker. -/
abbrev grain := SensingAperture.V (-0.6665)

/-- Norm weight on variations. -/
abbrev weight := SensingAperture.V (-1.025)

/-- Loss allowed in the interpolation system. -/
abbrev feeI [FarApart] := coeffBudget a

/-- Charge a mixer by its op norm on weighted pairs, in units of
the interpolation coefficient budget. -/
structure Cost [FarApart] (q : Mixer) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  bound : ∀ z, ‖q z‖ ≤ c * feeI * dm weight z

/-- Dynamics of one marker (all components by mixing).
`tx` is true when used as a transmitter (source), false for a receiver. -/
def Follows [FarApart] (tx : Prop) (z : AsymptoticVector3) (v : Voice) :=
  ∀ ⦃q c⦄, Cost q c → Admissible a d.m d.r.γ tx c z (v.mix q)

/-- Family of regular tests on one ball. -/
structure Tests {α : Type} {α₀ : ℕ → Type} [Model α α₀] (S : Set α) (x : AsymptoticVector3)
    (r : ℝ) (f : α → Velocity) : Prop where
  ni : NearlyInternalOn (Function.uncurry f) (S ×ˢ closedBall x r)
  jet : ∃ N, ∀ s ∈ S, BallJet x r (f s) N

/-- Local probes preserving nearly-internal families, calibrated in triples. -/
structure Choir [FarApart] (m : Motion) {I : ℕ → Type} (z : Ultra I → AsymptoticVector3)
    (triple : (Fin 3 → Ultra I) → Prop) (p : Ultra I → Voice) : Prop where
  loc (i) {v N} : BallJet (z i) grain v N → ∀ t ∈ m.I,
    dm weight (p i t v) ≤ feeI * N
  rank : ∀ i, triple i → ∀ v : AsymptoticVector3, ‖v‖ ≤
    feeI * ‖fun k => (p (i k) m.star (fun _ => v)).1‖
  ni {α : Type} {α₀ : ℕ → Type} [Model α α₀]
      {S : Set α} {i : α → Ultra I} {t : α → 𝓡} :
    NearlyInternalOn i S → NearlyInternalOn t S → MapsTo t S m.I →
    ∀ ⦃x b f⦄, grain ≤ b → MapsTo (z ∘ i) S (closedBall x b) →
    Tests S x b f → NearlyInternalOn (fun s => p (i s) (t s) (f s)) S

/-- Estimates used to assemble the observer. -/
structure Dynamics [FarApart] (p : Voices C) : Prop where
  rx : Choir d.m d.c.rx d.c.rx3 p.rx
  tx : Choir d.m d.c.tx d.c.tx3 p.tx
  receiver (i) : Follows d False (d.c.rx i) (p.rx i)
  source (i) : Follows d True (d.c.tx i) (p.tx i)

/-! ## Formula on admissible tests -/

/-- Source test. -/
def source (v Z : Plume) : 𝓡 :=
  spaceIntegral (fun u => DeRham.primitive v u ⬝ᵥ Z u)

/-- Pairing with a source packet, including variation. -/
def send (v Z : Flame) : Pair :=
  (source (stem v) (stem Z), source (tip v) (stem Z) + source (stem v) (tip Z))

namespace Run

/-- Cell to material labels. -/
def μ (z : AsymptoticVector3) (t : 𝓡) (u : AsymptoticVector3) := d.ψ z t (d.c.label z u)

/-- Off-buffer values don't matter. -/
def clamp (u : AsymptoticVector3) := ChronologicalExpansion.buffer.indicator id u

/-- Ordinary pullback of test velocities to cell coordinates (clamped to buffer). -/
def T (z : AsymptoticVector3) (t : 𝓡) : Velocity →ₗ[𝓡] Plume where
  toFun v u :=
    (jacobianWithin univ (d.μ z t) (clamp u))⁻¹ *ᵥ v (d.μ z t (clamp u))
  map_add' _ _ := funext fun _ => Matrix.mulVec_add _ _ _
  map_smul' c _ := funext fun _ => Matrix.mulVec_smul _ c _

/-- Same, with variation. In material labels the positional variation is represented
by θ = `pull d.m t`; a fixed test v thus picks up a variation [v,θ]. -/
def read (z : AsymptoticVector3) (t : 𝓡) (v : Velocity) : Flame :=
  light (d.T z t v) (d.T z t (br v (pull d.m t)))

end Run

/-- How the voices act on locally regular tests.

* Receiver: insert the test by taking negative Lie derivative of the
  packet, then read out (`play`).
* Source: pair against the source packet.

Cell operations with variation; so pull the test there and take into
account the variation of the pull itself. -/
structure Actual (p : Voices C) : Prop where
  rx : ∀ i, ∀ t ∈ d.m.I, ∀ {v N}, BallJet (d.c.rx i) grain v N →
    p.rx i t v = d.c.H •
      Deletion.play (d.r.ell i t) (d.r.rx i t) (d.read (d.c.rx i) t v)
  tx : ∀ i, ∀ t ∈ d.m.I, ∀ {v N}, BallJet (d.c.tx i) grain v N →
    p.tx i t v = d.c.H • send (d.read (d.c.tx i) t v) (d.r.tx i t)

/-! ## Interaction -/

/-- Velocity induced by applying one source to the kernel. -/
def voiceEmit (m : Motion) (s : Voice) (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => (s t (fun y => m.K t x y i)).1

/-- Variation of that velocity, including clock weight. -/
def dotVoiceEmit (m : Motion) (s : Voice) (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => (s t (fun y => m.K t x y i)).2 + (s t (fun y => J m t x y i)).1

/-- Reception of that velocity. -/
def heard (m : Motion) (r s : Voice) (t : 𝓡) : Pair :=
  let z := r t (voiceEmit m s t)
  (z.1, z.2 + (r t (dotVoiceEmit m s t)).1)

/-- Time integration of the interaction must reproduce the measurements.
We demand it for sufficiently separated pairs. -/
def Coupled [FarApart] (p : Voices C) : Prop :=
  ∀ i j, Far a (d.c.rx i) (d.c.tx j) →
    HasCI d.m.t₀ d.m.t₁ (heard d.m (p.rx i) (p.tx j))
      (C.entry d.K i j, C.entry d.dK i j)

end Interface

omit [Scale] in
lemma grain_pos : 0 < grain := Real.exp_pos _

variable [FarApart]

omit [Scale] in
lemma grain_fine : grain ≤ fine a := by trop []

omit [Scale] in
lemma grain_wide : grain ≤ wide a := grain_fine.trans fine_le_wide

lemma _root_.OAI.MathematicalPhysics.NavierStokes.StableCascade.Observer.BallJet.toGrain
    {x : AsymptoticVector3} {v : Velocity} {N : ℝ}
    (h : BallJet x (wide a) v N) : BallJet x grain v N :=
  h.shrink grain_pos grain_wide

/-!
## Spatial regularity of emissions

Apply a voice in y to a field f(x,y) passing the wide jet test (think
of a row of the kernel). We get the wide jet test in x. Derivatives can
be taken under the voice: the usual argument with Taylor's formula is
possible since we can estimate the remainder in jet norm by its values.
For regularity we also need to check the NI condition, but voices are
hypothesized to preserve such conditions on families.
-/

abbrev patch (x : AsymptoticVector3) := closedBall x (wide a)

lemma mem_pair {x x' y y'} (hx : x' ∈ patch x) (hy : y' ∈ patch y) :
    (x', y') ∈ closedBall (x, y) (wide a) := by
  rw [← closedBall_prod_same]
  exact ⟨hx, hy⟩

open Function

private lemma remainder {x z z' y} {N} {f : AsymptoticVector3 × AsymptoticVector3 → AsymptoticVector3}
    (hf : BallJet (x, y) (wide a) f N) (hz : z ∈ patch x) (hz' : z' ∈ patch x) :
    BallJet y (wide a)
      (curry f z' - curry f z - curry (dirDerivWithin univ (z' - z, 0) f) z)
      (N / wide a ^ 2 * ‖z' - z‖ ^ 2) := by
  refine (((hf.right hz').sub (hf.right hz)).sub
    ((hf.diff (z' - z, 0)).right hz)).interp (fun w hw => ?_)
  have h := hf.first (mem_pair hz hw) (mem_pair hz' hw)
  rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at h
  exact h

namespace Choir
variable {m : Motion} {I : ℕ → Type} {z : Ultra I → AsymptoticVector3} {triple} {s}
  (h : Choir m z triple s) (i : Ultra I) {t} (ht : t ∈ m.I)
  {x y : AsymptoticVector3} {N : ℝ} {f : AsymptoticVector3 × AsymptoticVector3 → AsymptoticVector3}
include h ht

lemma bound {v} (hv : BallJet (z i) (wide a) v N) :
    ‖s i t v‖ ≤ SensingAperture.V 2 * N := by
  obtain ⟨b, c⟩ := max_le_iff.mp (h.loc i (hv.shrink grain_pos grain_wide) t ht)
  rw [Prod.norm_def]
  trop [b, c, hv.nonneg]

open Asymptotics in
private lemma deriv (hf : BallJet (x, z i) (wide a) f N) (hy : y ∈ patch x) :
    ∃ L : AsymptoticVector3 →L[𝓡] Pair, HasFDerivAt (s i t ∘ curry f) L y ∧
      ∀ v, L v = s i t (curry (dirDerivWithin univ (v, 0) f) y) := by
  let D : AsymptoticVector3 →ₗ[𝓡] Velocity :=
    { toFun v := curry (dirDerivWithin univ (v, 0) f) y
      map_add' v w := by
        rw [show (v + w, (0 : AsymptoticVector3)) = (v, 0) + (w, 0) by simp]
        exact funext fun _ => dirDerivWithin_add_dir ..
      map_smul' c v := by
        rw [show (c • v, (0 : AsymptoticVector3)) = c • (v, 0) by simp]
        exact funext fun _ => dirDerivWithin_smul_dir .. }
  refine ⟨((s i t).comp D).toContinuousLinearMap, .of_isLittleO ?_, fun _ => rfl⟩
  have lim : Tendsto (fun w => ‖w - y‖) (𝓝 y) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝 y) _ from tendsto_id).sub_const y).norm
  have sq : (fun w => ‖w - y‖ ^ 2) =o[𝓝 y] (fun w => w - y) :=
    IsLittleO.of_norm_right ((isLittleO_pow_id (by decide : 1 < 2)).comp_tendsto lim)
  refine IsBigO.trans_isLittleO (.of_bound (SensingAperture.V 2 * (N / wide a ^ 2)) ?_) sq
  filter_upwards [(test_open vpos).mem_nhds hy] with w hw
  have b := h.bound i ht (remainder hf hy hw)
  rw [map_sub, map_sub, ← mul_assoc] at b
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact b

lemma commute (hf : BallJet (x, z i) (wide a) f N) (hy : y ∈ patch x) (v : AsymptoticVector3) :
    dirDerivWithin univ v (s i t ∘ curry f) y = s i t (curry (dirDerivWithin univ (v, 0) f) y) := by
  obtain ⟨L, hd, e⟩ := h.deriv i ht hf hy
  rw [dirDerivWithin, fderivWithin_univ, hd.fderiv]
  exact e v

private lemma iter (hf : BallJet (x, z i) (wide a) f N) (vs : List AsymptoticVector3) :
    ∃ g M, BallJet (x, z i) (wide a) g M ∧ ((∀ v ∈ vs, ‖v‖ ≤ wide a) → M ≤ N) ∧
      EqOn (cds (patch x) vs (s i t ∘ curry f)) (s i t ∘ curry g) (patch x) := by
  induction vs with
  | nil => exact ⟨_, _, hf, fun _ => le_rfl, fun _ _ => rfl⟩
  | cons v vs ih =>
    obtain ⟨g, M, hg, le, e⟩ := ih
    refine ⟨_, _, hg.diff (v, 0), ?_, fun y hy => ?_⟩
    · rw [List.forall_mem_cons, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      rintro ⟨hv, hvs⟩
      trop [hv, hg.nonneg, le hvs]
    exact (cds_congr e hy [v]).trans ((cds_of_mem_nhds
      ((test_open vpos).mem_nhds hy) [v]).trans (h.commute i ht hg hy v))

/-- A voice maps joint tests to tests in the first variable. -/
lemma test (hf : BallJet (x, z i) (wide a) f N) :
    BallJet x (wide a) (s i t ∘ curry f) (SensingAperture.V 2 * N) := by
  have o : IsOpen (patch x) := test_open vpos
  have r : RegularOn (s i t ∘ curry f) (patch x) := by
    refine (regularOn_iff_cds o.uniqueDiffOn).mpr fun vs => ?_
    obtain ⟨g, _, hg, -, e⟩ := h.iter i ht hf vs
    refine ⟨NearlyInternalOn.congr ?_ e, DifferentiableOn.congr ?_ e⟩
    · have tests : Tests (patch x) (z i) (wide a) (curry g) :=
        ⟨hg.reg.ni.mono (fun _ hp => mem_pair hp.1 hp.2), _, fun _ => hg.right⟩
      exact h.ni (.const i) (.const t) (fun _ _ => ht) grain_wide (fun _ _ => center vpos) tests
    · intro y hy
      obtain ⟨_, hd, -⟩ := h.deriv i ht hg hy
      exact hd.differentiableAt.differentiableWithinAt
  refine ⟨vpos, r, fun y hy => ⟨r.regAt (o.mem_nhds hy), fun vs hv => ?_⟩⟩
  obtain ⟨g, _, hg, le, e⟩ := h.iter i ht hf vs
  rw [← cds_of_mem_nhds (o.mem_nhds hy), e hy]
  exact (h.bound i ht (hg.right hy)).trans (mul_le_mul_of_nonneg_left (le hv) (Real.exp_pos _).le)

lemma congr {v w} (e : EqOn v w (patch (z i))) : s i t v = s i t w := by
  have e₀ : EqOn (v - w) (fun _ => 0) (patch (z i)) :=
    fun _ hy => sub_eq_zero.mpr (e hy)
  have b : BallJet (z i) (wide a) (v - w) ‖(0 : AsymptoticVector3)‖ :=
    ⟨vpos, (RegularOn.const 0).congr e₀, fun _ hy =>
      (JetBound.const 0).congr (eventually_of_mem ((test_open vpos).mem_nhds hy) e₀)⟩
  have n := h.bound i ht b
  rwa [map_sub, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at n

variable {γ : 𝓡} (a₀ : Venue a m γ) (r : Far a x (z i))
include a₀ r

lemma test_emit : BallJet x (wide a) (voiceEmit m (s i) t) (SensingAperture.V 3) := by
  have k l := (h.test i ht ((a₀.pair_K ht r).row l)).mono
    (show _ ≤ SensingAperture.V 3 by trop [a.budget])
  exact ⟨vpos, .pi fun l => (k l).reg.fst, fun _ hy =>
    .pi (Real.exp_pos _).le (fun l => ((k l).jet _ hy).fst)⟩

lemma test_dot : BallJet x (wide a) (dotVoiceEmit m (s i) t) (SensingAperture.V 3) := by
  have k l := h.test i ht ((a₀.pair_K ht r).row l)
  have j l := h.test i ht ((a₀.pair_J ht r).row l)
  refine ⟨vpos, .pi fun l => (k l).reg.snd.add (j l).reg.fst, fun _ hy =>
    .pi (Real.exp_pos _).le (fun l =>
      (((k l).jet _ hy).snd.add ((j l).jet _ hy).fst).mono ?_)⟩
  trop [a.budget]

lemma diff_emit (v : AsymptoticVector3) (l) :
    dirDerivWithin univ v (voiceEmit m (s i) t) x l =
      (s i t (curry (dirDerivWithin univ (v, 0) (fun p => (uncurry (m.K t) p).row l)) x)).1 := by
  have k := (a₀.pair_K ht r).row l
  have j := (h.test_emit i ht a₀ r).centerJet.reg
  rw [← j.cdr.dirDerivWithin_apply l, ← h.commute i ht k (center vpos)]
  exact (h.test i ht k).centerJet.reg.cdr.dirDerivWithin_fst _

end Choir

end StableCascade.Endpoint

end

end OAI.MathematicalPhysics.NavierStokes
