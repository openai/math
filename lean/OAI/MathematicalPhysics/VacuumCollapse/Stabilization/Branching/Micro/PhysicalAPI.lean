module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearWaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopMachine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro

open scoped Names

open_stabilization_methods

/-!
# Physical realization of waves

Quantitative correspondence of Fourier evolution and classical wave
equations on the torus (three spatial dimensions). Also locality
and chamber well-posedness without delay.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Micro

open Set SmoothBranching.Ultra Branching.WJ SmoothBranching.WJ Branching.Ground SmoothBranching.Ground
open scoped Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I K : Type} [RCLike K]

/-! ## Phase Fourier transforms -/

/-- Canonical embedding (definitionally identity on ℂ). -/
def phaseEmbed : K →L[ℝ] ℂ :=
  (RCLike.map K ℂ).copy (fun z => ⟨RCLike.re z, RCLike.im z⟩) (by
    funext z; apply Complex.ext <;> simp)

def analyzeField : (V 3 → I → K) →ₗ[ℝ] FSeq 3 I :=
  vanalyze.restrictScalars ℝ ∘ₗ
    (phaseEmbed.toLinearMap.compLeft I).compLeft _

def synthField : FSeq 3 I →ₗ[ℝ] (V 3 → I → K) :=
  ((RCLike.map ℂ K).toLinearMap.compLeft I).compLeft _ ∘ₗ
    vsynth.restrictScalars ℝ

def analyzePhase : Phase (I → K) →ₗ[ℝ] Arr (WaveIdx 3 I) :=
  (((binj false).restrictScalars ℝ) ∘ₗ analyzeField).coprod
    (((binj true).restrictScalars ℝ) ∘ₗ analyzeField)

def analyzeForce : (V 3 → I → K) →ₗ[ℝ] Arr (WaveIdx 3 I) :=
  ((binj true).restrictScalars ℝ) ∘ₗ analyzeField

variable (K) in
def synthPhase : Arr (WaveIdx 3 I) →ₗ[ℝ] Phase (I → K) :=
  (synthField ∘ₗ (bpr false).restrictScalars ℝ).prod
    (synthField ∘ₗ (bpr true).restrictScalars ℝ)

def analyzePhaseC : Phase (I → ℂ) →ₗ[ℂ] Arr (WaveIdx 3 I) :=
  (binj false ∘ₗ vanalyze).coprod (binj true ∘ₗ vanalyze)

def analyzeForceC : (V 3 → I → ℂ) →ₗ[ℂ] Arr (WaveIdx 3 I) :=
  binj true ∘ₗ vanalyze

def synthPhaseC : Arr (WaveIdx 3 I) →ₗ[ℂ] Phase (I → ℂ) :=
  (vsynth ∘ₗ bpr false).prod (vsynth ∘ₗ bpr true)

theorem analyzePhase_apply (x : Phase (I → K)) :
    analyzePhase x = joinWave (analyzeField x.1) (analyzeField x.2) := rfl

theorem analyzeForce_apply (f : V 3 → I → K) :
    analyzeForce f = binj true (analyzeField f) := rfl

theorem analyzeForce_eq (f : V 3 → I → K) :
    analyzeForce f = analyzePhase (0, f) := by
  simp only [analyzeForce_apply, analyzePhase_apply, joinWave, map_zero, zero_add]

theorem synthPhase_apply (y : Arr (WaveIdx 3 I)) :
    synthPhase K y = (synthField (bpr false y), synthField (bpr true y)) := rfl

theorem analyzePhase_C (x : Phase (I → ℂ)) :
    analyzePhase x = analyzePhaseC x := rfl

theorem analyzeField_C (x : V 3 → I → ℂ) :
    analyzeField x = vanalyze x := rfl

theorem analyzeForce_C (x : V 3 → I → ℂ) :
    analyzeForce x = analyzeForceC x := rfl

theorem synthField_C (x : FSeq 3 I) :
    synthField (K := ℂ) x = vsynth x := by
  rw [synthField, RCLike.map_same_eq_id]; rfl

theorem synthField_R (x : FSeq 3 I) :
    synthField (K := ℝ) x = (fun z i => (vsynth x z i).re) := by
  rw [synthField, RCLike.map_to_real]; rfl

theorem synthPhase_C (y : Arr (WaveIdx 3 I)) :
    synthPhase ℂ y = synthPhaseC y := by
  rw [synthPhase_apply, synthField_C, synthField_C]; rfl

/-- Continuous periodic field. -/
def FieldCP (x : V 3 → I → K) : Prop := Continuous x ∧ TPer x

def PhaseCP (x : Phase (I → K)) : Prop := FieldCP x.1 ∧ FieldCP x.2

variable [Fintype I]

theorem phaseCP_of_mem {s} {x : Phase (I → K)}
    (hx : (Phase.gauge s).mem x) : PhaseCP x :=
  let ⟨_, h⟩ := hx
  ⟨⟨h.1.continuous, h.1.per⟩, h.2.continuous, h.2.per⟩

/-- Cost comparison in all Sobolev levels.
Synthesis estimates require some regularity to have a pointwise field.
These estimates do not require any reality on the Fourier side. -/
structure PhaseProps (I K : Type) [Fintype I] [RCLike K] (C : ℝ) : Prop where
  pos : 0 < C
  analyze {s r} {x : Phase (I → K)} :
    Phase.gauge s x r → Ball (waveWt s) (analyzePhase x) (C*r)
  of_analyze {s r} {x : Phase (I → K)} :
    PhaseCP x → Ball (waveWt s) (analyzePhase x) r → Phase.gauge s x (C*r)
  synth {s r} {y : Arr (WaveIdx 3 I)} :
    Fits (waveWt 20) y → Ball (waveWt s) y r → Phase.gauge s (synthPhase K y) (C*r)

class PhaseAPI : Prop where
  props (I K : Type) [Fintype I] [RCLike K] : ∃ C, PhaseProps I K C
  inject {I K : Type} [Fintype I] [RCLike K] {x x' : Phase (I → K)} :
    PhaseCP x → PhaseCP x' → analyzePhase x = analyzePhase x' → x = x'
  synth_analyze {I K : Type} [Fintype I] [RCLike K] {x : Phase (I → K)} :
    (Phase.gauge 20).mem x → synthPhase K (analyzePhase x) = x
  analyze_synth {I : Type} [Fintype I] {y : Arr (WaveIdx 3 I)} :
    Fits (waveWt 20) y → analyzePhase (synthPhase ℂ y) = y
  analyze_real {I : Type} [Fintype I] {x : Phase (I → ℝ)} :
    PhaseCP x → vflipConj (analyzePhase x) = analyzePhase x
  analyze_synth_R {I : Type} [Fintype I] {y : Arr (WaveIdx 3 I)} :
    Fits (waveWt 20) y →
      analyzePhase (synthPhase ℝ y) = (2:ℂ)⁻¹ • (y + vflipConj y)
  cut_synth {I K : Type} [Fintype I] [RCLike K] {y : Arr (WaveIdx 3 I)} {c : Ha.Shop} :
    c.st.Inward c.out → Fits (waveWt 20) y →
      c.cutPair (synthPhase K y) = synthPhase K (c.st.extend c.out y)
  analyze_cut {I K : Type} [Fintype I] [RCLike K] {x : Phase (I → K)} {c : Ha.Shop} :
    c.st.Inward c.out → (Phase.gauge 20).mem x →
      analyzePhase (c.cutPair x) = c.st.extend c.out (analyzePhase x)
  vanish {I K : Type} [Fintype I] [RCLike K] {x : Phase (I → K)} {O : Set (V 3)} :
    PhaseCP x → TorOpen O →
      (Vanish O (analyzePhase x) ↔ ∀ z ∈ O, x.1 z = 0 ∧ x.2 z = 0)
  mem_cd {I K : Type} [Fintype I] [RCLike K] {x : Phase (I → K)} {k : ℕ} :
    TPer x.1 → TPer x.2 → ContDiff ℝ k x.1 → ContDiff ℝ k x.2 →
      (Phase.gauge (k:ℝ)).mem x

variable {T : Set ℝ} {s C : ℝ}

theorem PhaseProps.analyze_force (h : PhaseProps I K C) {r} {f : V 3 → I → K}
    (hf : TorBall (sob (s-1)) f r) : Ball (waveWt s) (analyzeForce f) (C*r) := by
  rw [analyzeForce_eq]
  exact h.analyze ⟨(torGauge_valid _).mono (torGauge_valid _).zero hf.nonneg, hf⟩

section
variable [PhaseAPI]

theorem fits_analyzePhase {x : Phase (I → K)} (hx : (Phase.gauge s).mem x) :
    Fits (waveWt s) (analyzePhase x) :=
  let ⟨_, hx⟩ := hx; let ⟨_, h⟩ := PhaseAPI.props I K; ⟨_, h.analyze hx⟩

theorem mem_synthPhase {y : Arr (WaveIdx 3 I)}
    (hy : Fits (waveWt s) y) (hy' : Fits (waveWt 20) y) :
    (Phase.gauge s).mem (synthPhase K y) :=
  let ⟨_, hy⟩ := hy; let ⟨_, h⟩ := PhaseAPI.props I K; ⟨_, h.synth hy' hy⟩

theorem analyze_synth_real {y : Arr (WaveIdx 3 I)}
    (hy : Fits (waveWt 20) y) (hr : vflipConj y = y) :
    analyzePhase (synthPhase ℝ y) = y := by
  rw [PhaseAPI.analyze_synth_R hy, hr, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

variable {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [g : GRel R B]
include g
variable {x : Hy (Phase (I → K))} {s z : Hy ℝ}

theorem r_analyzePhase (hx : GBound R (Phase.gauge s) x z) :
    RBall R (waveWt s) (analyzePhase x) z := by
  obtain ⟨r, hx, hr⟩ := hx
  obtain ⟨C, h⟩ := PhaseAPI.props I K
  refine ⟨_, filter_all _ => h.analyze ¡hx, ?_⟩
  simpa only [one_mul] using GRel.mul_right (Budget.Bound.const C) hr

theorem RBall.of_analyzePhase (hx : RBall R (waveWt s) (analyzePhase x) z)
    (hc : Ev (PhaseCP x)) : GBound R (Phase.gauge s) x z := by
  obtain ⟨r, hx, hr⟩ := hx
  obtain ⟨C, h⟩ := PhaseAPI.props I K
  refine ⟨_, filter_all _ => h.of_analyze ¡hc ¡hx, ?_⟩
  simpa only [one_mul] using GRel.mul_right (Budget.Bound.const C) hr

theorem RBall.synthPhase {y : Hy (Arr (WaveIdx 3 I))}
    (hy : RBall R (waveWt s) y z) (hf : Ev (Fits (waveWt 20) y)) :
    GBound R (Phase.gauge s) (Micro.synthPhase K y) z := by
  obtain ⟨r, hy, hr⟩ := hy
  obtain ⟨C, h⟩ := PhaseAPI.props I K
  refine ⟨_, filter_all _ => h.synth ¡hf ¡hy, ?_⟩
  simpa only [one_mul] using GRel.mul_right (Budget.Bound.const C) hr

end

/-! ## True wave equations -/

/-- Classical equation on a slab, using two-sided derivatives. -/
structure TorSol (T : Set ℝ) (l : Ground (LC I K)) (f u : Ground (I → K)) : Prop where
  smooth : u.Class 2 T
  per : u.Per T
  eqn : ∀ t ∈ T, ∀ x, (l t x).resid (u.j2 t x) = f t x

/-- Classical coefficients. -/
structure NiceLC (k : ℕ) (T : Set ℝ) (l : Ground (LC I K)) : Prop where
  smooth : l.Class k T
  per : l.Per T
  good : ∀ t ∈ T, ∀ x, (l t x).good

def lcWave (l : Ground (LC I K)) : ℝ → WC 3 I :=
  fun t x =>
    ((l t x).1, fun i => ((l t x).2.1 i).map phaseEmbed, (l t x).2.2.map phaseEmbed)

omit [Fintype I] in
theorem lcWave_real (l : Ground (LC I ℝ)) :
    lcWave l = fun t x => (l t x).toComplex := rfl

omit [Fintype I] in
theorem lcWave_complex (l : Ground (LC I ℂ)) : lcWave l = l := rfl

def phasePath (u : Ground (I → K)) : Traj (WaveIdx 3 I) :=
  fun t => analyzePhase (u.pair t)

def forcePath (f : Ground (I → K)) : Traj (WaveIdx 3 I) :=
  fun t => analyzeForce (f t)

variable {l : Ground (LC I K)} {u v f : Ground (I → K)}
variable {a b t₀ r M : ℝ} {k : ℕ}

theorem NiceLC.of_le (h : NiceLC k T l) {k'} (hk : k' ≤ k) :
    NiceLC k' T l :=
  ⟨h.smooth.of_le hk, h.per, h.good⟩

theorem NiceLC.mono (h : NiceLC k T l) {T'} (ht : T' ⊆ T) :
    NiceLC k T' l :=
  ⟨h.smooth.mono ht, fun _ hm => h.per _ (ht hm), fun _ hm => h.good _ (ht hm)⟩

theorem TorSol.mono (h : TorSol T l f u) {T'} (ht : T' ⊆ T) :
    TorSol T' l f u :=
  ⟨h.smooth.mono ht, fun _ hm => h.per _ (ht hm), fun _ hm => h.eqn _ (ht hm)⟩

theorem TorSol.class1 (h : TorSol T l f u) : u.Class 1 T :=
  h.smooth.of_le (by decide)

theorem TorSol.congr (h : TorSol T l f u)
    (hv : v.Class 2 T) (hT : Span T) (he : EqOn u v T) : TorSol T l f v :=
  ⟨hv, fun _ ht => he ht ▸ h.per _ ht, fun _ ht x => by
    rw [← h.smooth.j2_congr hv hT he ht]; exact h.eqn _ ht x⟩

theorem TorSol.congr_rhs (h : TorSol T l f u)
    {f'} (he : EqOn f f' T) : TorSol T l f' u :=
  ⟨h.smooth, h.per, fun _ ht x => by rw [← he ht]; exact h.eqn _ ht x⟩

theorem TorSol.zero : TorSol T l 0 0 := by
  have h : Ground.Class (0 : Ground (I → K)) 2 T := .zero
  refine ⟨h, fun _ _ => TPer.zero, ?_⟩
  intro t ht x
  have hz := h.j2_add h ht
  rw [zero_add, Pi.add_apply] at hz
  have h0 := add_eq_left.mp hz.symm
  rw [h0]
  exact (LC.residL I K (l t x)).map_zero

def lcEmbed : LC I K →ₗ[ℝ] LC I ℂ where
  toFun z := lcWave (fun _ _ => z) 0 0
  map_add' _ _ := Prod.ext rfl (Prod.ext
    (funext fun _ => Matrix.ext fun _ _ => phaseEmbed.map_add ..)
    (Matrix.ext fun _ _ => phaseEmbed.map_add ..))
  map_smul' _ _ := Prod.ext rfl (Prod.ext
    (funext fun _ => Matrix.ext fun _ _ => phaseEmbed.map_smul ..)
    (Matrix.ext fun _ _ => phaseEmbed.map_smul ..))

theorem NiceLC.complex (h : NiceLC k T l) :
    NiceLC k T (lcWave l : Ground (LC I ℂ)) where
  smooth := h.smooth.comp (g := lcEmbed.toContinuousLinearMap)
    (fun _ _ _ => ContDiff.contDiffAt (ContinuousLinearMap.contDiff _))
  per _ ht x z := congrArg lcEmbed (h.per _ ht x z)
  good := h.good

omit [Fintype I] in
theorem forcePath_zero : forcePath (0 : Ground (I → K)) = 0 :=
  funext fun _ => analyzeForce.map_zero

abbrev trueL (w : ℝ → WC 3 I) : TrajOp (WaveIdx 3 I) (WaveIdx 3 I) :=
  instant fun t => (w t).trueGen

/-- Fourier-vs-classical bridges for a particular solution. -/
structure TorFacts (a b : ℝ) (l : Ground (LC I K)) (f u : Ground (I → K)) : Prop where
  pair (t) : t ∈ Icc a b → PhaseCP (u.pair t)
  force : (wpg (Icc a b) (waveWt 1)).mem (forcePath f)
  traj : TrajSol (waveQ 1) a b (trueL (lcWave l))
    (phasePath u a) (forcePath f) (phasePath u)

/-- A cost estimate for charges in a given wave level,
under a supplied price. -/
def TorEstimate (a b : ℝ) (l : Ground (LC I K)) (s C : ℝ) : Prop :=
  ∀ ⦃f u⦄, TorSol (Icc a b) l f u → ∀ ⦃A⦄, Phase.gauge s (u.pair a) A →
    ∀ ⦃d : ℝ → ℝ⦄, ContinuousOn d (Icc a b) →
    (∀ t ∈ Icc a b, TorBall (sob (s-1)) (f t) (d t)) →
      Wave s (Icc a b) u (C * (A + ∫ t in a..b, d t))

/-! ## Torus bridges -/

class BasicTorAPI : Prop where
  facts {I K : Type} [Fintype I] [RCLike K]
    {a b r M : ℝ} (hab : a < b)
    {l : Ground (LC I K)} (hl : WC.WaveReg (Icc a b) r M (lcWave l))
    {f u} (hu : TorSol (Icc a b) l f u) :
    TorFacts a b l f u
  solve {I K : Type} [Fintype I] [RCLike K]
    {a b r M : ℝ} (hab : a < b)
    {l : Ground (LC I K)} (hl : WC.WaveReg (Icc a b) r M (lcWave l))
    {t₀} (ht : t₀ ∈ Icc a b)
    {x : Phase (I → K)} (hx : (Phase.gauge 20).mem x)
    {f : Ground (I → K)} (hf : ContinuousOn f (Icc a b))
    (hws : (WS 19 0 (Icc a b)).mem f) :
    ∃ u, TorSol (Icc a b) l f u ∧ u.pair t₀ = x

theorem TorSol.facts [BasicTorAPI]
    (hu : TorSol (Icc a b) l f u)
    (hab : a < b) (hl : WC.WaveReg (Icc a b) r M (lcWave l)) :
    TorFacts a b l f u :=
  BasicTorAPI.facts hab hl hu

theorem true_biWP_uniform [WaveWPAPI]
    (I : Type) [Fintype I] (hs : -(r/2) ≤ s) (hs' : s ≤ r+1)
    (M L : ℝ) :
    ∃ C, 0 < C ∧ ∀ {a b}, b - a ≤ L →
      ∀ {w : ℝ → WC 3 I}, WC.WaveReg (Icc a b) r M w →
      BiWP (wg (waveWt s)) a b (fun t => (w t).trueGen) C :=
  WaveWPAPI.biWP (n := 3) (c := .actual) (by decide) I trivial
    (.inl (WaveChoice.allows hs hs')) M L

theorem WC.WaveReg.true_biWP_one [WaveWPAPI]
    {w : ℝ → WC 3 I} (h : WC.WaveReg (Icc a b) r M w) :
    ∃ C, BiWP (wg (waveWt 1)) a b (fun t => (w t).trueGen) C := by
  have := h.threshold
  obtain ⟨_, _, hw⟩ := true_biWP_uniform I (s := 1) (r := r)
    (by linarith) (by linarith) M (b-a)
  exact ⟨_, hw le_rfl h⟩

theorem TorSol.unique [PhaseAPI] [BasicTorAPI] [WaveWPAPI]
    (hu : TorSol (Icc a b) l f u) (hv : TorSol (Icc a b) l f v)
    (hab : a < b) (hl : WC.WaveReg (Icc a b) r M (lcWave l))
    (ht : t₀ ∈ Icc a b) (he : u.pair t₀ = v.pair t₀) :
    EqOn u v (Icc a b) := by
  have hu := hu.facts hab hl
  have hv := hv.facts hab hl
  obtain ⟨_, hw⟩ := hl.true_biWP_one
  intro t ht'
  exact congrArg Prod.fst (PhaseAPI.inject (hu.pair t ht') (hv.pair t ht')
    (hw.unique ht hu.traj hv.traj (congrArg analyzePhase he) ht'))

omit [Fintype I] in
theorem BiWP.upgrade_mem {w v : Wt I} {G : ℝ → Op I I} {D}
    (h : BiWP (wg w) a b G C) (g : BiWP (wg v) a b G D)
    (hle : w ≤ v)
    {x f y} (hy : TrajSol (fixedQ w) a b (instant G) x f y)
    (ht : t₀ ∈ Icc a b) (hx : Fits v (y t₀))
    (hf : (wpg (Icc a b) v).mem f) :
    TrajSol (fixedQ v) a b (instant G) x f y := by
  obtain ⟨_, hz, he⟩ := g.ex ht hx hf
  exact ⟨pg_congr hz.mem (h.unique ht (hz.wmono hle) hy he), hy.init, hy.deriv⟩

theorem PhaseProps.path_force (h : PhaseProps I K C)
    (hc : ContinuousOn (forcePath f) T)
    (hf : WS (s-1) 0 T f M) :
    PathBall T (waveQ s) (forcePath f) (C*M) :=
  let ⟨hm, hw⟩ := WS_zero_iff.mp hf
  ⟨mul_nonneg h.pos.le hm, hc, fun t ht => h.analyze_force (hw t ht)⟩

theorem PhaseProps.of_path (h : PhaseProps I K C) (hc : u.Class 1 T)
    (hp : ∀ t ∈ T, PhaseCP (u.pair t))
    (hu : PathBall T (waveQ s) (phasePath u) M) :
    Wave s T u (C*M) :=
  ⟨mul_nonneg h.pos.le hu.nonneg, hc, fun t ht => h.of_analyze (hp t ht) (hu.bound t ht)⟩

section
variable [PhaseAPI] [BasicTorAPI] [WaveWPAPI]

theorem TorSol.traj (hu : TorSol (Icc a b) l f u)
    (hab : a < b) (hl : WC.WaveReg (Icc a b) r M (lcWave l))
    (hs : 1 ≤ s) (hs' : s ≤ r+1)
    (ht : t₀ ∈ Icc a b) (hx : (Phase.gauge s).mem (u.pair t₀))
    (hf : (WS (s-1) 0 (Icc a b)).mem f) :
    TrajSol (waveQ s) a b (trueL (lcWave l))
      (phasePath u a) (forcePath f) (phasePath u) := by
  obtain ⟨_, h⟩ := PhaseAPI.props I K
  have hh := hu.facts hab hl
  obtain ⟨_, low⟩ := hl.true_biWP_one
  obtain ⟨_, _, high⟩ := true_biWP_uniform I
    (by linarith only [hs, hl.threshold]) hs' M (b-a)
  obtain ⟨_, hf⟩ := hf
  exact low.upgrade_mem (high le_rfl hl) (waveWt_mono hs) hh.traj ht
    (fits_analyzePhase hx) (h.path_force (pg_cont hh.force) hf).mem

/-- Uniform bound for torus solutions at the available levels.
This is an unconditional estimate: no assumption a priori that the
solution has that many derivatives. -/
theorem tor_bound (I K : Type) [Fintype I] [RCLike K]
    (hr : 50000 ≤ r) (hs : 1 ≤ s) (hs' : s ≤ r+1) (M L : ℝ) :
    ∃ D, 0 < D ∧ ∀ {a b}, a < b → b-a ≤ L →
      ∀ {l : Ground (LC I K)}, WC.WaveReg (Icc a b) r M (lcWave l) →
      ∀ {f u}, TorSol (Icc a b) l f u →
      ∀ {t₀}, t₀ ∈ Icc a b → ∀ {A N}, Phase.gauge s (u.pair t₀) A →
      WS (s-1) 0 (Icc a b) f N →
      Wave s (Icc a b) u (D * (A + (b-a) * N)) := by
  obtain ⟨C, hc, hwp⟩ := true_biWP_uniform I (by linarith) hs' M L
  obtain ⟨P, h⟩ := PhaseAPI.props I K
  refine ⟨P*C*P, mul_pos (mul_pos h.pos hc) h.pos, ?_⟩
  intro a b hab len l hl f u hu t ht A N hx hf
  have hh := hu.facts hab hl
  have hb := (hwp len hl).bound ht (hu.traj hab hl hs hs' ht ⟨_, hx⟩ ⟨_, hf⟩)
    (h.analyze hx) (h.path_force (pg_cont hh.force) hf)
  rw [mul_assoc, mul_assoc, mul_add P A, mul_left_comm P (b-a)]
  exact h.of_path hu.class1 hh.pair hb

end

open MeasureTheory in
theorem WP.bound_integral {J : Type} {q : ℝ → Gauge (Arr J)} {L : TrajOp J J}
    (h : WP q a b L C) {x f y} (hy : TrajSol q a b L x f y)
    (hf : (pg (Icc a b) q).mem f) (hx : q a x r) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc a b)) (hb : ∀ t ∈ Icc a b, q t (f t) (d t)) :
    PathBall (Icc a b) q y (C * (r + ∫ t in a..b, d t)) := by
  have h₀ : ∀ t ∈ Icc a b, 0 ≤ d t := fun t ht => (h.valid ht).nonneg (hb t ht)
  refine ⟨mul_nonneg h.nonneg (add_nonneg (h.initValid.nonneg hx)
    (intervalIntegral.integral_nonneg h.le h₀)), pg_cont hy.mem, fun t ht => ?_⟩
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  refine (h.valid ht).mono (h.est hy hf hx ht (hd.mono hs) (fun u hu => hb u (hs hu)))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) h.nonneg)
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    ((ae_restrict_mem measurableSet_Ioc).mono (fun _ hu => h₀ _ (Ioc_subset_Icc_self hu)))
    (hd.intervalIntegrable_of_Icc h.le)

theorem PhaseProps.bound_integral {P} (p : PhaseProps I K P)
    {L} (h : WP (waveQ s) a b L C)
    {x : Phase (I → K)} {y}
    (hy : TrajSol (waveQ s) a b L (analyzePhase x) (forcePath f) y)
    (hf : (wpg (Icc a b) (waveWt s)).mem (forcePath f))
    (hx : Phase.gauge s x r) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc a b))
    (hb : ∀ t ∈ Icc a b, TorBall (sob (s-1)) (f t) (d t)) :
    PathBall (Icc a b) (waveQ s) y (P * C * (r + ∫ t in a..b, d t)) := by
  have hu := h.bound_integral hy hf (p.analyze hx)
    (d := fun t => P*d t) (continuousOn_const.mul hd) (fun t ht => p.analyze_force (hb t ht))
  rwa [intervalIntegral.integral_const_mul, ← mul_add, mul_left_comm C, ← mul_assoc] at hu

/-- Transfer any WP price up to fixed factor. -/
theorem tor_estimate [PhaseAPI] [BasicTorAPI] [WaveWPAPI]
    (I K : Type) [Fintype I] [RCLike K] :
    ∃ D, 0 < D ∧ ∀ {a b}, a < b →
      ∀ {r M : ℝ} {l : Ground (LC I K)}, WC.WaveReg (Icc a b) r M (lcWave l) →
      ∀ {s}, 1 ≤ s → s ≤ r+1 →
      ∀ {C}, WP (waveQ s) a b (trueL (lcWave l)) C → TorEstimate a b l s (D*C) := by
  obtain ⟨P, p⟩ := PhaseAPI.props I K
  refine ⟨P*P, mul_pos p.pos p.pos, ?_⟩
  intro a b hab r M l hl s hs hs' C h f u hu A hx d hd hb
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  have hf : WS (s-1) 0 (Icc a b) f N :=
    WS_zero_iff.mpr
      ⟨(norm_nonneg _).trans (hN a h.left),
      fun t ht => (torGauge_valid _).mono (hb t ht)
        ((le_abs_self _).trans (by simpa using hN t ht))⟩
  have hh := hu.facts hab hl
  have hy := hu.traj hab hl hs hs' h.left ⟨_, hx⟩ ⟨_, hf⟩
  rw [mul_assoc P P C, mul_assoc P]
  exact p.of_path hu.class1 hh.pair (p.bound_integral h hy
    (p.path_force (pg_cont hh.force) hf).mem hx hd hb)

/-! ## Smooth solutions -/

/-- Higher regularity solving tools, standalone
(no need `[PhaseAPI]` etc. just for solving). -/
class TorAPI : Prop where
  reg {I K : Type} [Fintype I] [RCLike K] {k : ℕ} {a b : ℝ}
    {l : Ground (LC I K)} (h : NiceLC k (Icc a b) l)
    (hab : a < b) (hk : 51000 ≤ k) :
    ∃ M, WC.WaveReg (Icc a b) ((k:ℝ)-10) M (lcWave l)
  unique {I K : Type} [Fintype I] [RCLike K] {k : ℕ} {a b : ℝ}
    {l : Ground (LC I K)} (h : NiceLC k (Icc a b) l)
    (hab : a < b) (hk : 51000 ≤ k)
    {t₀} (ht : t₀ ∈ Icc a b)
    {f u v} (hu : TorSol (Icc a b) l f u) (hv : TorSol (Icc a b) l f v)
    (he : u.pair t₀ = v.pair t₀) :
    EqOn u v (Icc a b)
  solve {I K : Type} [Fintype I] [RCLike K] {k : ℕ} {a b : ℝ}
    {l : Ground (LC I K)} (h : NiceLC k (Icc a b) l)
    (hab : a < b) (hk : 51000 ≤ k)
    {t₀} (ht : t₀ ∈ Icc a b) {x} (hx : (Phase.gauge (k:ℝ)).mem x)
    {f : Ground (I → K)} (hf : f.Class k (Icc a b)) (hp : f.Per (Icc a b)) :
    ∃ u, TorSol (Icc a b) l f u ∧ u.pair t₀ = x ∧ u.Per univ ∧ u.Class (k-200) (Icc a b)
  periodic_rep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set ℝ} {u : Ground E} {k : ℕ}
    (hu : u.Class k T) (hp : u.Per T) :
    ∃ v : Ground E, EqOn u v T ∧ v.Per univ ∧ v.Class k T
  solve_top {I K : Type} [Fintype I] [RCLike K] {a b α β : ℝ}
    {l : Ground (LC I K)} (h : ∀ k, NiceLC k (Icc α β) l)
    (hab : a < b) (ha : α < a) (hb : b < β)
    {t₀} (ht : t₀ ∈ Icc a b) {x} (hx : ∀ k : ℕ, (Phase.gauge (k:ℝ)).mem x)
    {f : Ground (I → K)} (hf : ∀ k, f.Class k (Icc α β)) (hp : f.Per (Icc α β)) :
    ∃ u, TorSol (Icc a b) l f u ∧ u.pair t₀ = x ∧ u.Per univ ∧ ContDiff ℝ ∞ u.uncurry
  iso_bound (I K : Type) [Fintype I] [RCLike K]
    {k : ℕ} (hk : 51000 ≤ k) (M : ℝ) :
    ∃ C, 0 < C ∧ ∀ {a b}, a < b → b-a ≤ M →
      ∀ {l : Ground (LC I K)}, l.Class 2 (Icc a b) → l.Per (Icc a b) →
        Iso k (Icc a b) l M → (∀ t ∈ Icc a b, (lcWave l t).Hyp M) →
      ∀ {f u}, TorSol (Icc a b) l f u →
      ∀ {t₀}, t₀ ∈ Icc a b → ∀ {N},
        Phase.gauge (k:ℝ) (u.pair t₀) N →
        Iso k (Icc a b) f N → Iso (k-200) (Icc a b) u (C*N)

namespace NiceLC

export TorAPI (reg unique solve solve_top)

section
variable [TorAPI] (h : NiceLC k (Icc a b) l)
  (hab : a < b) (hk : 51000 ≤ k)
include h hab hk

theorem solve_cd [PhaseAPI]
    (ht : t₀ ∈ Icc a b) {x : Phase (I → K)}
    (hp : TPer x.1) (hp' : TPer x.2)
    (hx : ContDiff ℝ k x.1) (hx' : ContDiff ℝ k x.2)
    (hf : f.Class k (Icc a b)) (hfp : f.Per (Icc a b)) :
    ∃ u, TorSol (Icc a b) l f u ∧ u.pair t₀ = x ∧ u.Per univ ∧ u.Class (k-200) (Icc a b) :=
  h.solve hab hk ht (PhaseAPI.mem_cd hp hp' hx hx') hf hfp

omit hab in
theorem collar (hu : TorSol (Icc a b) l f u)
    {a' b' : ℝ} (hab' : a' < b') (hs : Icc a' b' ⊆ Icc a b)
    (ht : t₀ ∈ Icc a' b')
    (hx : u.pair t₀ = 0) (hf : EqOn f 0 (Icc a' b')) :
    EqOn u 0 (Icc a' b') :=
  (h.mono hs).unique hab' hk ht ((hu.mono hs).congr_rhs hf) .zero
    (hx.trans (pair_zero t₀).symm)

variable [BasicTorAPI] [WaveWPAPI]

/-- A Fourier solution with smooth source and phase at one time
is realized by a classical solution. -/
theorem realize {x₀ y}
    (hy : TrajSol (waveQ 1) a b (trueL (lcWave l)) x₀ (forcePath f) y)
    (hf : f.Class k (Icc a b)) (hp : f.Per (Icc a b))
    (ht : t₀ ∈ Icc a b)
    {x : Phase (I → K)} (hx : (Phase.gauge (k:ℝ)).mem x)
    (he : analyzePhase x = y t₀) :
    ∃ u, TorSol (Icc a b) l f u ∧
      EqOn (phasePath u) y (Icc a b) ∧ u.Per univ ∧ u.Class (k-200) (Icc a b) := by
  obtain ⟨_, hr⟩ := h.reg hab hk
  obtain ⟨_, hw⟩ := hr.true_biWP_one
  obtain ⟨_, hu, hx, hp⟩ := h.solve hab hk ht hx hf hp
  exact ⟨_, hu, hw.unique ht (hu.facts hab hr).traj hy
    ((congrArg analyzePhase hx).trans he), hp⟩

theorem realize_fin [PhaseAPI] {x y}
    (hy : TrajSol (waveQ 1) a b (trueL (lcWave l)) x 0 y)
    (hx : FinSupp x) (he : analyzePhase (synthPhase K x) = x) :
    ∃ u, TorSol (Icc a b) l 0 u ∧
      EqOn (phasePath u) y (Icc a b) ∧ u.Per univ ∧ u.Class (k-200) (Icc a b) :=
  h.realize hab hk (by rw [forcePath_zero]; exact hy) .zero
    (fun _ _ => TPer.zero) (left_mem_Icc.mpr hab.le)
    (mem_synthPhase (hx.fits _) (hx.fits _)) (he.trans hy.init.symm)

end

end NiceLC

/-! ## Short amplifiers from true waves -/

theorem CostLadder.poly (H : Hy ℝ) : CostLadder (Budget.poly 0 H) := by
  have hm (x : ℝ) : 1 ≤ max 2 x := one_le_two.trans (le_max_left ..)
  have hn (x : ℝ) (n : ℕ) : 1 ≤ max 2 x ^ (n:ℝ) :=
    Real.one_le_rpow (hm x) (Nat.cast_nonneg n)
  refine ⟨fun n => max 2 H ^ (n:ℝ), .of_forall (fun h =>
    Real.rpow_le_rpow_of_exponent_le (hm H) (Nat.cast_le.mpr h)), ?_, ?_⟩
  · intro n
    refine ⟨.of_forall (hn H n), (Budget.bound_one _).mpr ?_⟩
    exact ⟨fun [_] => (n:ℝ), .const _, .of_forall
      (abs_of_nonneg (zero_le_one.trans (hn H n))).le⟩
  · intro x hx
    obtain ⟨d, hd, he⟩ := (Budget.bound_one _).mp hx
    obtain ⟨r, hr⟩ := std_zero_iff.mp hd
    exact ⟨⌈r⌉₊, filter_all _ => (le_abs_self x).trans ((¡he).trans
      (Real.rpow_le_rpow_of_exponent_le (hm H) ((¡hr).le.trans (Nat.le_ceil r))))⟩

/-- The smooth homogeneous solution realizing amplification.
Its initial pair lies in every Sobolev level. -/
structure LCAmplifies (B : Budget) (k : ℕ)
    (l : Hy (Ground (LC I K))) (T : Hy (Set ℝ)) (a b : Hy ℝ)
    (u : Hy (Ground (I → K))) : Prop where
  amp : Amplifies B (waveWt 1) T (trueL (lcWave l)) a b (phasePath u a) (phasePath u)
  short : b-a ≺ 1
  sol : Ev (TorSol (Icc a b) l 0 u)
  per : Ev (u.Per univ)
  smooth : Ev (u.Class (k-200) (Icc a b))
  cp : Ev (∀ t ∈ Icc a b, PhaseCP (u.pair t))
  initial : Ev (∀ s, (Phase.gauge s).mem (u.pair a))
  finite_data : Ev (FinSupp (phasePath u a))

section
variable {B : Budget} {l : Hy (Ground (LC I K))}
  {a b : Hy ℝ} {T : Hy (Set ℝ)} {u : Hy (Ground (I → K))}

theorem LCAmplifies.initial_tiny [PhaseAPI] (h : LCAmplifies B k l T a b u) :
    u.pair a ≺₀g[B, Phase.gauge 1] 1 :=
  h.amp.tiny.of_analyzePhase
    (h.initial.mono fun h => phaseCP_of_mem (h 1))

theorem LCAmplifies.final_not_tiny [PhaseAPI] (h : LCAmplifies B k l T a b u) :
    ¬ u.pair b ≺₀g[B, Phase.gauge 1] 1 :=
  fun ht => h.amp.false_of_tiny (r_analyzePhase ht)

theorem LCAmplifies.path [PhaseAPI] (h : LCAmplifies B k l T a b u) :
    u ≲g[Wave 1 (Icc a b)] 1 := by
  obtain ⟨P, p⟩ := PhaseAPI.props I K
  refine ⟨P*2, ?_, .const _⟩
  filter_upwards [h.cp, h.sol, h.amp.test] with _ hp hs ht
  exact p.of_path hs.class1 hp ⟨zero_le_two, pg_cont ht.sol.mem, ht.bound⟩

variable [TorAPI] [BasicTorAPI] [PhaseAPI] [WaveWPAPI] [WaveGenAPI]

/-- On failure of pricing on a bounded interval, we can test with a smooth
solution on an infinitesimal interval, real if the coefficients are real. -/
theorem lc_amplifier_of_test
    (test : ∀ y : Arr (WaveIdx 3 I), FinSupp y → vflipConj y = y →
      analyzePhase (synthPhase K y) = y)
    (hl : CostLadder B) (hab : Ev (a < b)) (hlen : b-a ≲ 1)
    (hk : 51000 ≤ k)
    (hn : Ev (NiceLC k (Icc a b) l))
    (hw : ¬ UWPOn B (waveQ 1) (Icc a b) (trueL (lcWave l))) :
    ∃ (a' b' : Hy ℝ) (u : Hy (Ground (I → K))),
      LCAmplifies B k l (Icc a b) a' b' u := by
  by_contra hno
  refine hw (UWPOn.of_test_short hl hlen (lo := waveWt (1-1)) ?_
    (.of_forall (TestSet.real_fin (waveWt_even _))) ?_)
  · filter_upwards [hab, hn] with _ hab hn
    obtain ⟨_, hr⟩ := hn.reg hab hk
    have := hr.threshold
    exact hr.gen_pair (c := .actual) (by decide) trivial
      (WaveChoice.allows (by linarith) (by linarith))
  · intro c d x y g hx hs
    obtain ⟨u, hu⟩ := ev_exists.mp (filter_all _ =>
      ((¡hn).mono ¡g.sub).realize_fin ¡g.lt hk ¡g.sol (¡hx).1 (test _ (¡hx).1 (¡hx).2))
    have he := hu.right.left
    have he₀ : Ev (x = phasePath u c) :=
      filter_all _ => ((¡he) (left_mem_Icc.mpr ¡g.le) |>.trans (¡g.sol).init).symm
    have hp : Ev (∀ t ∈ Icc c d, PhaseCP (u.pair t)) := by
      filter_upwards [hn, g.sub, hu.left, g.lt] with _ hn hsub hu hcd
      obtain ⟨_, hr⟩ := (hn.mono hsub).reg hcd hk
      exact (hu.facts hcd hr).pair
    have hf : Ev (FinSupp (phasePath u c)) := filter_all _ => ¡he₀ ▸ (¡hx).1
    refine hno ⟨c, d, u, ⟨?_, g.tiny.congr he₀⟩, hs, hu.left,
      hu.right.right.left, hu.right.right.right, hp, ?_, hf⟩
    · filter_upwards [g.test, he, he₀] with _ ht he he₀
      refine ⟨ht.le, ht.sub, ?_, fun t ht' => ?_, ?_⟩
      · rw [← he₀]
        exact ht.sol.congr_instant ht.le (fun _ _ => rfl) he.symm
      · rw [he ht']; exact ht.bound t ht'
      · rw [he (right_mem_Icc.mpr ht.le)]
        exact ht.endpoint
    · obtain ⟨_, p⟩ := PhaseAPI.props I K
      filter_upwards [hp, hf, g.le] with _ hp hf hle
      intro s
      obtain ⟨_, h⟩ := hf.fits (waveWt s)
      exact ⟨_, p.of_analyze (hp c (left_mem_Icc.mpr hle)) h⟩

theorem lc_amplifier (hl : CostLadder B) (hab : Ev (a < b)) (hlen : b-a ≲ 1)
    (hk : 51000 ≤ k)
    {l : Hy (Ground (LC I ℝ))} (hn : Ev (NiceLC k (Icc a b) l))
    (hw : ¬ UWPOn B (waveQ 1) (Icc a b) (trueL (lcWave l))) :
    ∃ (a' b' : Hy ℝ) (u : Hy (Ground (I → ℝ))),
      LCAmplifies B k l (Icc a b) a' b' u :=
  lc_amplifier_of_test (fun _ hy => analyze_synth_real (hy.fits _)) hl hab hlen hk hn hw

end

/-! ## Locality and workshop bridge -/

open SmoothBranching.He Branching.Ha SmoothBranching.Ha

/-- Spatial condition on a (possibly moving) region slice:
it admits an inward stencil; wave stencil(s), if specified, are inward;
active damping is supported inside or disjoint. -/
structure WaveInward (O : Set (V 3)) (c : WaveChoice 3) (d : Damp) (freq : ℝ) : Prop where
  inward : ∃ st : Stencil 3, st.Inward O
  para : ∀ cfg p, c = .para cfg p →
    cfg.stencil.Inward O ∧ p.stencil.Inward O
  damp : freq ≠ 0 → tsupport d.pad ⊆ O ∨ Disjoint (tsupport d.pad) O

def waveMetric (w : ℝ → WC 3 I) (z : V 4) : Mat 4 4 :=
  ((Ground.uncurry w z).1)⁻¹

/-- Domain of dependence assumption on slice regions. -/
structure WavePast (T : Set ℝ) (Ω : ℝ → Set (V 3))
    (c : WaveChoice 3) (d : Damp) (freq : ℝ) (w : ℝ → WC 3 I) : Prop where
  slice (t) : t ∈ T → WaveInward (Ω t) c d freq
  past : Shop.Past (waveMetric w) T Ω

omit [Fintype I] in
theorem WavePast.mono {Ω c d freq} {w : ℝ → WC 3 I}
    (h : WavePast T Ω c d freq w) {T'} (ht : T' ⊆ T) :
    WavePast T' Ω c d freq w :=
  ⟨fun _ hx => h.slice _ (ht hx), h.past.mono ht⟩

/-- The undelayed Fourier evolution. -/
abbrev machineWave (m : Machine I) : TrajOp (WaveIdx 3 I) (WaveIdx 3 I) :=
  He.wave m.choice m.damp m.k m.w

structure WaveFacts (a b : ℝ) (l : Ground (LC I K)) (c : WaveChoice 3)
    (d : Damp) (freq : ℝ) (f u : Ground (I → K)) : Prop where
  cp (t) : t ∈ Icc a b → FieldCP (f t)
  force : (wpg (Icc a b) (waveWt 1)).mem (forcePath f)
  traj : TrajSol (waveQ 1) a b (He.wave c d freq (lcWave l))
    (phasePath u a) (forcePath f) (phasePath u)

class WavePhysicalAPI : Prop where
  gen_local {I : Type} [Fintype I] {T : Set ℝ} {r M s : ℝ}
    {w : ℝ → WC 3 I} (hw : WC.WaveReg T r M w)
    {c : WaveChoice 3} (hc : c.Good) {d : Damp} (hd : DampOK d)
    {freq : ℝ} (hk : 0 ≤ freq) (hs : c.Allows r s)
    {O} (hi : WaveInward O c d freq) {t} (ht : t ∈ T)
    {x} (hx : Fits (waveWt s) x) (hz : Vanish O x) :
    Vanish O (He.generator c d freq w t x)
  localSol {I : Type} [Fintype I] {a b r M s : ℝ}
    {w : ℝ → WC 3 I} (hw : WC.WaveReg (Icc a b) r M w)
    (hab : a ≤ b)
    {c : WaveChoice 3} (hc : c.Good) {d : Damp} (hd : DampOK d)
    {freq : ℝ} (hk : 0 ≤ freq) (hs : c.Allows r s)
    {Ω} (hp : WavePast (Icc a b) Ω c d freq w) :
    LocalSol (waveWt s) a b (He.wave c d freq w) (fun t => Vanish (Ω t))
  bridge {I : Type} [Fintype I] {a b r M : ℝ}
    {l : Ground (LC I ℝ)} (hl : WC.WaveReg (Icc a b) r M (lcWave l))
    (hab : a < b)
    {c : WaveChoice 3} (hc : c.Good) {d : Damp} (hd : DampOK d)
    {freq : ℝ} (hk : 0 ≤ freq)
    {u} (hw : (Wave 20 (Icc a b)).mem u) (hu : Ground.Class u 2 (Icc a b))
    {f} (he : EqOn (c.op l u + d.op freq u) f (Icc a b)) :
    WaveFacts a b l c d freq f u
  bridge_C {I : Type} [Fintype I] {a b r M : ℝ}
    {l : Ground (LC I ℂ)} (hl : WC.WaveReg (Icc a b) r M (lcWave l))
    (hab : a < b)
    {c : WaveChoice 3} (hc : c.Good) {d : Damp} (hd : DampOK d)
    {freq : ℝ} (hk : 0 ≤ freq)
    {u} (hw : (Wave 20 (Icc a b)).mem u) (hu : Ground.Class u 2 (Icc a b))
    {f} (he : EqOn (c.op l u + d.opC freq u) f (Icc a b)) :
    WaveFacts a b l c d freq f u
  noDelay_runs {I : Type} [Fintype I] {a b r M : ℝ}
    {m : Machine I} {c : Shop} (hr : m.Regular c r (Icc a b) M)
    (hn : m.NoDelay) (hab : a < b) : m.Runs c a b
  noDelay_estimate (I : Type) [Fintype I] (st : Stencil 3) (s : ℝ) (hs : 1 ≤ s) :
    ∃ D : ℝ, 0 < D ∧ ∀ {a b r M} {m : Machine I} {c : Shop},
      m.Regular c r (Icc a b) M → m.NoDelay → a < b →
      c.st = st → m.Reaches r s →
      ∀ {C}, WP (waveQ s) a b (machineWave m) C →
        m.Estimate c s a b (D*C)
  noDelay_lift {I : Type} [Fintype I] {a b r M : ℝ}
    {m : Machine I} {c : Shop} (hr : m.Regular c r (Icc a b) M)
    (hn : m.NoDelay) (hab : a < b)
    {x y} (hy : TrajSol (waveQ 20) a b (machineWave m) x 0 y) :
    ∃ u, m.Sol c.erase 20 (Icc a b) 0 u ∧
      ∀ t ∈ Icc a b, u.pair t = c.cutPair (synthPhase ℝ (y t))

/-! ### Converting workshop hypotheses -/

section
variable {m : Machine I} {c : Shop}
  (h : m.Regular c r T M)
include h

theorem machine_waveReg : WC.WaveReg T r M m.w :=
  ⟨h.path, h.reg, h.principal⟩

theorem machine_past_out :
    WavePast T (fun _ => c.out) m.choice m.damp m.k m.w where
  slice _ _ :=
    ⟨⟨_, h.shop.out⟩, fun _ _ he => ⟨(h.stencil _ _ he).1.out, (h.stencil _ _ he).2.out⟩,
      fun hk => .inl (h.pad hk).1⟩
  past := h.out

theorem machine_past_inner :
    WavePast T c.inner m.choice m.damp m.k m.w where
  slice t ht :=
    ⟨h.shop.inner t, fun _ _ he =>
      ⟨(h.stencil _ _ he).1.inner t, (h.stencil _ _ he).2.inner t⟩,
      fun hk => .inr ((h.pad hk).2 t ht)⟩
  past := h.inner

theorem machine_allows (hs : 1 ≤ s) (hr : m.Reaches r s) :
    m.choice.Allows r s := by
  have h : 50000 ≤ r := h.reg
  intro hc
  rcases hr with hr|hp
  · exact ⟨by linarith, hr⟩
  · exact (hp.1 hc).elim

end

section
variable [WaveWPAPI] [WaveGenAPI] {m : Machine I} {c : Shop}
  (h : m.Regular c r (Icc a b) M)
include h

theorem machine_pair (hs : m.choice.Allows r s) :
    PairWP (Icc a b) (waveWt s) (waveWt (s-1))
      (He.generator m.choice m.damp m.k m.w) :=
  (machine_waveReg h).wave_pair h.choice h.damp h.k hs

theorem machine_wp (hab : a ≤ b) (hs : m.choice.Allows r s) :
    ∃ C, WP (waveQ s) a b (machineWave m) C :=
  (machine_waveReg h).wave_wp hab h.choice h.damp h.k hs

end

/-! ## Sliced hyperbolicity and the index condition -/

namespace WC
open SmoothBranching.Micro.WC
open scoped Matrix

/-- Quadratic form of the Schur complement (normalized time coefficient). -/
def sliceQ (g : Mat 4 4) (ξ : V 3) : ℝ :=
  ((fun i => g 0 i.succ) ⬝ᵥ ξ)^2 +
    ξ ⬝ᵥ ((g.submatrix Fin.succ Fin.succ) *ᵥ ξ)

local notation "eₜ" => (Pi.single 0 1 : V 4)

theorem sliceQ_bil (g : Mat 4 4) (ξ : V 3) :
    sliceQ g ξ = bil g eₜ (tx 0 ξ) ^ 2 + bil g (tx 0 ξ) (tx 0 ξ) := by
  rw [bil_single_left]
  simp only [sliceQ, bil, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ (n := 3), Matrix.submatrix_apply, tx,
    Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, zero_add]

theorem goodA_iff_sliceQ (g : Mat 4 4) :
    GoodA g ↔ g.IsSymm ∧ g 0 0 = -1 ∧ ∀ ξ, ξ ≠ 0 → 0 < sliceQ g ξ := by
  constructor
  · rintro ⟨hg, ht⟩
    refine ⟨hg.1, ht, fun ξ hξ => ?_⟩
    have he : bil g eₜ eₜ = -1 := (bil_single ..).trans ht
    have hn : ¬ ∃ r : ℝ, tx 0 ξ = r • eₜ := by
      rintro ⟨r, h⟩
      exact hξ (funext fun i => by simpa [tx] using congrFun h i.succ)
    have hc := hg.cauchy_lt (he.trans_lt (by norm_num)) hn
    rw [he, neg_one_mul] at hc
    rw [sliceQ_bil]
    linarith only [hc]
  · rintro ⟨hs, ht, hp⟩
    have he : bil g eₜ eₜ = -1 := (bil_single ..).trans ht
    refine ⟨Lorentz.of_perp_pos hs (he.trans_lt (by norm_num)) ?_, ht⟩
    intro v hv hn
    have hsp : tx 0 (sp v) = v - v 0 • eₜ := by
      funext i
      cases i using Fin.cases <;> simp [tx, sp]
    have hξ : sp v ≠ 0 := by
      intro h
      have he' : v = v 0 • eₜ := sub_eq_zero.mp (by rw [← hsp, h]; exact (txCLE 3).map_zero)
      rw [he', bil_smul_right, he, mul_neg_one, neg_eq_zero] at hv
      exact hn (he'.trans (by rw [hv, zero_smul]))
    have hx := hp _ hξ
    have hv' : bil g v eₜ = 0 := (bil_comm hs ..).trans hv
    simp only [sliceQ_bil, hsp, bil_sub_left, bil_sub_right, bil_smul_left,
      bil_smul_right, he, hv, hv'] at hx
    linarith only [hx]

theorem sliceQ_smul (g : Mat 4 4) (ξ : V 3) (r : ℝ) :
    sliceQ g (r • ξ) = r^2 * sliceQ g ξ := by
  simp only [sliceQ, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem continuous_sliceQ :
    Continuous (fun p : Mat 4 4 × V 3 => sliceQ p.1 p.2) := by
  simp only [sliceQ, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  fun_prop

omit [Fintype I] in
theorem Hyp.goodA {w : WC 3 I} (h : w.Hyp M) (x) : GoodA (w.a x) :=
  (goodA_iff_sliceQ _).mpr ⟨h.symm _, h.time _, fun ξ hξ =>
    have hpos : 0 < ξ ⬝ᵥ ξ := lt_of_le_of_ne
      (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hξ))
    pos_of_mul_pos_right (hpos.trans_le (h.pos x ξ)) (zero_le_one.trans h.one_le)⟩

theorem compact_hyp {K : Set (Mat 4 4)}
    (hc : IsCompact K) (hg : ∀ z ∈ K, GoodA z) :
    ∃ M, 1 ≤ M ∧ ∀ {I : Type} {w : WC 3 I}, (∀ x, w.a x ∈ K) → w.Hyp M := by
  let S : Set (V 3) := Metric.sphere 0 1
  have hpos : ∀ p ∈ K ×ˢ S, 0 < sliceQ p.1 p.2 := by
    rintro ⟨z,ξ⟩ ⟨hz,hξ⟩
    apply ((goodA_iff_sliceQ _).mp (hg _ hz)).2.2
    rintro rfl
    simp [S] at hξ
  have hd : ContinuousOn (fun p => (p.2 ⬝ᵥ p.2) / sliceQ p.1 p.2) (K ×ˢ S) := by
    refine ContinuousOn.div ?_ continuous_sliceQ.continuousOn (fun p hp => (hpos p hp).ne')
    exact (continuous_snd.dotProduct continuous_snd).continuousOn
  obtain ⟨C, hC⟩ := (hc.prod (isCompact_sphere ..)).exists_bound_of_continuousOn hd
  refine ⟨max C 1, le_max_right .., ?_⟩
  intro I w hw
  refine ⟨le_max_right .., fun x => (hg _ (hw x)).1.1, fun x => (hg _ (hw x)).2, fun x ξ => ?_⟩
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hn := norm_ne_zero_iff.mpr hξ
  let η := ‖ξ‖⁻¹ • ξ
  have hm : (w.a x, η) ∈ K ×ˢ S :=
    ⟨hw _, by simp [η, S, norm_smul, hn]⟩
  have hy : η ⬝ᵥ η ≤ max C 1 * sliceQ (w.a x) η :=
    (div_le_iff₀ (hpos _ hm)).mp
      ((le_abs_self _).trans ((hC _ hm).trans (le_max_left ..)))
  change ξ ⬝ᵥ ξ ≤ max C 1 * sliceQ (w.a x) ξ
  rw [show ξ = ‖ξ‖ • η from (smul_inv_smul₀ hn _).symm, sliceQ_smul,
    mul_left_comm (max C 1), dotProduct_smul, smul_dotProduct, smul_smul, ← sq]
  exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)

omit [Fintype I] in
theorem exists_hyp {w : ℝ → WC 3 I} {T : Set ℝ}
    (ht : IsCompact T)
    (hc : ContinuousOn (Ground.uncurry w) {p | p 0 ∈ T})
    (hp : Ground.Per w T)
    (hg : ∀ t ∈ T, ∀ x, GoodA ((w t).a x)) :
    ∃ M, 1 ≤ M ∧ ∀ t ∈ T, (w t).Hyp M := by
  let S := T ×ˢ (Icc 0 1 : Set (V 3))
  let f (p : ℝ × V 3) := (w p.1).a p.2
  have hf : ContinuousOn f S :=
    (hc.fst.comp (txCLE 3).continuous.continuousOn (fun _ hs => hs.1)).congr
      (fun p _ => congrArg Prod.fst (Ground.uncurry_tx w p.1 p.2).symm)
  have hk := (ht.prod isCompact_Icc).image_of_continuousOn hf
  have hkg : ∀ z ∈ f '' S, GoodA z := by
    rintro _ ⟨_,⟨ht,-⟩,rfl⟩
    exact hg _ ht _
  obtain ⟨_, hm, h⟩ := compact_hyp hk hkg
  refine ⟨_, hm, fun t ht => h (fun x => ?_)⟩
  let z := grid fun i => ⌊x i⌋
  refine ⟨(t, x - z), ⟨ht, ⟨fun i => sub_nonneg.mpr (Int.floor_le _), fun i => ?_⟩⟩, ?_⟩
  · exact (Int.fract_lt_one (x i)).le
  · exact congrArg Prod.fst
      ((hp t ht (x-z) _).symm.trans (congrArg (w t) (sub_add_cancel x z)))

end WC

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro
