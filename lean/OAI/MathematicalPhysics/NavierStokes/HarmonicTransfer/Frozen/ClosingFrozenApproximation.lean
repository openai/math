module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.ConstructionAndBounds
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.PressureMismatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketCoefficientBounds
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Closing the frozen approximation through elastic feedback

Paper II A8.6. We pass from the wave comparison at the pressure given by
an actual engine state, to the model at prescribed pressure.

This file:

* States `BankComparison`, the two per-speed results we need.
* Establishes the estimates on the model responses with startup weights.
* Integrates in speed for the mass estimate (`report`).
* Deduces `Match` and `Twist`. On the spin bank we first subtract the
  screened linear solution, writing the difference exactly as `screen`
  applied to the nonlinear and error terms (`spin_gap`). At this point
  the remaining manipulations are simple substitutions through errors.
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Frozen

open AsymptoticField Packet Set ElasticDrive ElasticDrive.BoreBounds
open LinearMapClass
open scoped FastPack

variable [Scale]

/-- Time-weighted packet bound with a single cost. -/
abbrev Clocked {X : Type} {X₀ : ℕ → Type} [AsymptoticField.Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}
    (f : Packet b) (M : ℝ) : Prop :=
  WOver f tWeight univ (.const M)

abbrev reportErr := ‖A‖ * Real.exp (-0.2865)
abbrev inputSize := ‖A‖ * ‖D‖ ^ 500
abbrev quadSize := ‖A‖ * ‖eps‖ * ‖D‖ ^ 1100

/-- The high-label part of the grating incident at each bank. -/
def forcing (s : State) : Bank → Skt
  | .core => kp s.gr
  | .spin => 0

/-- High-label mass report of the solved engine, in pressure units. -/
def mass (s : State) (b : Bank) : Ypk :=
  K • kp (s.rows b).n

/-- Residual in the mass response at actual pressure `aim`. -/
def gap [Data] (s : State) (b : Bank) : Ypk :=
  mass s b -
    (moment b (aim s b) + K • liftY (forcing s b) +
      kp (cross b (aim s b, forcing s b) (aim s b)))

/-- Spin response through the quadratic term at given pressure. -/
def swirl (f : Qpkt) : Qpkt :=
  turn f + turn (kick f f)

def kZone : Set Compact.Coord :=
  {x | ‖Frame.z x‖ ≤ Real.exp Ex.b ∧ ‖x.2 - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖}

/-- K-band per-speed comparison error; here density per speed.
Speed integration and multiplying by K gives `reportErr`. -/
abbrev waveErr := ‖A‖ * Real.exp (-0.2867)

/-- Density deviation in the K model; not projected to K labels. -/
def predicted [KPop] [GratingSpectrum] (s : State) (b : Bank) : Qpkt :=
  waves b (aim s b) (forcing s b) +
    beats b (aim s b) (forcing s b) (aim s b)

def injection [GratingSpectrum] (s : State) : Bank → Qpkt
  | .core => feed s.gr
  | .spin => 0

def observed [ElasticDrive.Base] [Vacuum] [GratingSpectrum] [Ride.Solver] (s : State)
    (μ : Bool) (b : Bank) : Qpkt :=
  injection s b + (s.run μ b).dm

/-- Wave comparison at K speeds through quadratic order. -/
class BankComparison [Elastic] [ElasticDrive.Base] [Vacuum] [GratingSpectrum] [Ride.Solver] [KPop] :
    Prop where
  density {μ w} {s : State} (hs : s.Trial μ w) (b : Bank) :
    WOver (kp (observed s μ b - predicted s b)) pWeight kZone (.const waveErr)
  spin {s : State} (hs : s.Trial false .narrow) :
    WOver (kp (s.spin .spin - swirl (liftQ (aim s .spin)))) pWeight kZone (.const reportErr)

lemma observed_eq [ElasticDrive.Base] [Vacuum] [GratingSpectrum] [Ride.Solver]
    (s : State) (μ) (b) :
    observed s μ b = (s.kit b).m (s.run μ b) - Base.m b := by
  have init : (s.kit b).m₀ = Base.m b + injection s b := by
    cases b <;> rfl
  rw [Ride.Kit.m, init, add_assoc, add_sub_cancel_left]
  rfl

lemma narrow_iff (q) : narrow q ↔ ‖q - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖ := by
  rw [narrow, norm_div, norm_pow]

lemma weight_core {x : Compact.Coord} (hx : ‖Frame.z x‖ ≤ Real.exp Ex.b) :
    pWeight x = tWeight x :=
  pWeight_small (hx.trans (by tfast))

/-! ## Algebra of screening -/

lemma kick_sub (f g) :
    kick f f - kick g g = kick (f - g) f + kick g (f - g) := by
  simp only [kick, ContinuousLinearMap.map_sub, sub_mul, mul_sub, smul_sub, sub_add_sub_cancel]

lemma cross_sub [Data] (b) (p q) :
    cross b (p, 0) p - cross b (q, 0) q =
      cross b (p - q, 0) p + cross b (q, 0) (p - q) := by
  have h : ((p - q, (0 : Skt)) : Ypk × Skt) = (p, 0) - (q, 0) :=
    Prod.ext rfl (sub_zero _).symm
  simp only [h, ContinuousLinearMap.map_sub, sub_apply,
    sub_add_sub_cancel]

lemma aim_spin (s : State) :
    aim s .spin = liftY s.Pk + Elastic.pad (mass s .spin) := by
  rw [aim, ite_eq_left rfl]; rfl

lemma aim_core (s : State) : aim s .core = liftY s.Pk := by
  rw [aim, ite_eq_right (by decide), add_zero]

section
variable [Data] [Model]

lemma spin_gap (s : State) :
    mass s .spin - outer s.Pk =
      screen (gap s .spin + kp (cross .spin (aim s .spin, 0) (aim s .spin))) := by
  apply Eq.symm
  apply screen_ext
  have hg : gap s .spin + kp (cross .spin (aim s .spin, 0) (aim s .spin)) =
      mass s .spin - moment .spin (aim s .spin) := by
    simp only [gap, forcing, map_zero, smul_zero, add_zero, ← sub_sub,
      sub_add_cancel]
  have ho : outer s.Pk =
      moment .spin (liftY s.Pk) + moment .spin (Elastic.pad (outer s.Pk)) := by
    conv_lhs => rw [Model.outer_eq, Model.level_eq, ContinuousLinearMap.map_add]
  rw [hg]
  simp only [aim_spin, ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub]
  exact aux ho
where
  aux {G : Type} [AddCommGroup G] {x y a b c : G} (h : y = a + c) :
      x - y = x - (a + b) + (b - c) := by rw [h]; abel

lemma spin_shift (s : State) :
    aim s .spin - level s.Pk = Elastic.pad (mass s .spin - outer s.Pk) := by
  rw [aim_spin, Model.level_eq, ContinuousLinearMap.map_sub, add_sub_add_left_eq_sub]

lemma mismatch_identity (s : State) (v : Skt) :
    v - (disp s.Pk + K • kp s.gr + quad s.Pk (kp s.gr)) =
      v - (impOp s.Pk + K • kp s.N) +
        intY .core (gap s .core) +
        intY .spin (mass s .spin - (outer s.Pk + outBil s.Pk s.Pk)) := by
  have scaled b (p : Ypk) : intY b (K • p) = K • intY b p := map_smul_of_tower ..
  have total : K • kp s.N = intY .core (mass s .core) + intY .spin (mass s .spin) := by
    simp only [State.N, ContinuousLinearMap.map_add, smul_add, mass, scaled,
      (vert_intY _).kp]
    rfl
  simp only [Model.disp_eq, quad, Model.bil_eq, total, gap, aim_core, forcing,
    ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub, scaled, intY_lift_one .core rfl]
  exact aux ..
where
  aux {G : Type} [AddCommGroup G] (v i a b g c d n m : G) :
      v - (i + a + b + g + (c + d)) =
        v - (i + (n + m)) + (n - (a + g + c)) + (m - (b + d)) := by abel

end

/-! ## Startup weights through frozen responses -/

variable {M N : ℝ}

namespace Clocked

section
variable {X : Type} {X₀ : ℕ → Type} [AsymptoticField.Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}
  {f : Packet b}

lemma value (hf : Clocked f M) {x} (hx : x ∈ b.dom) (i) :
    ‖f i x‖ ≤ (tWeight x).eval i * M := by
  simpa only [Cost.eval_const] using hf x hx trivial i

lemma of_value (h : ∀ x ∈ b.dom, ∀ i, ‖f i x‖ ≤ (tWeight x).eval i * M) :
    Clocked f M := by
  intro x hx _ i
  rw [Cost.eval_const]
  exact h x hx i

lemma proj (hf : Clocked f M) : Clocked (kp f) M :=
  hf.part _

lemma weaken (hf : Clocked f M) (h : M ≤ N) : Clocked f N := hf.le h

lemma smulC {k : Type} [NormedField k] [NormedAlgebra k 𝓒]
    (hf : Clocked f M) (c : k) : Clocked (c • f) (‖c‖ * M) := hf.smul c

end

lemma liftY {f : Skt} (hf : Clocked f M) : Clocked (liftY f) M :=
  vert_liftY.wOver hf

lemma liftQ {f : Ypk} (hf : Clocked f M) : Clocked (liftQ f) M :=
  vert_liftQ.wOver hf

lemma sat {f : Skt} (hf : Clocked f M) {t} (ht : t ∈ timeTile.dom) (i) :
    SAt f t i ((rampWeight t).eval i * M) :=
  fun _ => hf.value ⟨ht, trivial⟩ i

lemma yat {f : Ypk} (hf : Clocked f M) {t} (ht : t ∈ timeTile.dom) (i) :
    YAt f t i ((rampWeight t).eval i * M) :=
  fun z y hy => hf.value (x := ((t, z), y)) ⟨⟨ht, trivial⟩, hy⟩ i

lemma along {f : Qpkt} (hf : Clocked f M) (r : Fiber) (i) :
    Along f r i ((rampWeight r.t).eval i * M) :=
  fun z => hf.value (r.dom z) i

lemma via_y {f : Ypk} {E : ℝ}
    (h : ∀ t ∈ timeTile.dom, ∀ i, YAt f t i (E * ((rampWeight t).eval i * M))) :
    Clocked f (E * M) := by
  apply of_value
  intro x hx i
  rw [mul_left_comm]
  exact h _ hx.1.1 i _ _ hx.2

lemma pad {f : Ypk} (hf : Clocked f M) : Clocked (Elastic.pad f) M := by
  apply of_value
  intro x hx i
  have p := hf.yat hx.1.1 i
  exact (p.pad hx.1.1 _ _ hx.2).trans
    (mul_le_of_le_one_left p.nonneg (by tfast))

lemma via_fiber {f : Qpkt} {E : ℝ}
    (h : ∀ (r : Fiber) i, Along f r i (E * ((rampWeight r.t).eval i * M))) :
    Clocked f (E * M) := by
  apply of_value
  intro x hx i
  rw [mul_left_comm]
  exact h ⟨_, _, _, hx.1.1.1, hx.1.2, hx.2⟩ i _

section
variable {f g : Qpkt}

lemma vel (hf : Clocked f M) :
    Clocked (vel f) (Real.exp (3 * Ex.b) * ‖K‖ * M) :=
  via_fiber fun r i => (hf.along r i).vel

lemma turn (hf : Clocked f M) : Clocked (turn f) (Real.exp (3 * Ex.b) * M) :=
  via_fiber fun r i => (hf.along r i).turn

lemma kick (hf : Clocked f M) (hg : Clocked g N) :
    Clocked (kick f g) (kickCost * (M * N)) := by
  have h := smulC (hf.vel.cmul hg.vel) (2 : 𝓒)⁻¹
  rw [show ‖(2 : 𝓒)⁻¹‖ = 1 by simp, one_mul, mul_mul_mul_comm _ M] at h
  rw [show kickCost =
    (Real.exp (3 * Ex.b) * ‖K‖) * (Real.exp (3 * Ex.b) * ‖K‖) by tfast]
  exact h

end

variable [Data] [Sizes]

lemma screen {f} (hf : Clocked f M) : Clocked (screen f) M :=
  of_value fun _ hx i => Sizes.screen_at hx.1.1 (hf.yat hx.1.1 i) _ _ hx.2

lemma level {p} (hp : Clocked p M) : Clocked (level p) M :=
  of_value fun _ hx i => Sizes.level_at hx.1.1 (hp.sat hx.1.1 i) _ _ hx.2

/-- Spin-bank form of cross (no grating or charge there in the forcing slot). -/
lemma cross {p q} (hp : Clocked p M) (hq : Clocked q N) :
    Clocked (cross .spin (p, 0) q) (bilCost * (M * N)) := by
  apply via_y
  intro t ht i
  apply Sizes.cross_at _ (w := .wide) .zero (map_zero _) ht
  rintro j k rfl z z' y hy
  rw [Pack.zero_apply, TrigonometricField.zero_apply, norm_zero, mul_zero,
    max_eq_left (norm_nonneg _)]
  have h := hp.yat ht j z y hy
  have h' := hq.yat ht k z' y hy
  have p0 := (norm_nonneg _).trans hp.norm_const
  have q0 := (norm_nonneg _).trans hq.norm_const
  refine (mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right ((rampWeight t).mul_le_add j k) (mul_nonneg p0 q0)

end Clocked

/-! ## High-label data -/

variable [Elastic] {s : State} {μ : Bool} {w : Width}

lemma pk_sharp (hs : s.Trial μ w) : Sharp w s.Pk :=
  ⟨hs.input.Pk.macro, hs.input.kp⟩

lemma mass_sharp (hs : s.Trial μ w) (b) : Sharp w (mass s b) := by
  rw [mass, ← map_smul_of_tower]
  exact .project ((hs.rows b).good.n.macro.smul _)

lemma forcing_sharp (hs : s.Trial μ w) (b) : Sharp w (forcing s b) := by
  cases b
  · exact .project hs.input.gr.macro
  · exact ⟨.zero, map_zero _⟩

lemma aim_sharp (hs : s.Trial μ w) (b) : Sharp w (aim s b) := by
  cases b
  · rw [aim_core]
    exact (pk_sharp hs).liftY
  · rw [aim_spin]
    exact (pk_sharp hs).liftY.add (mass_sharp hs .spin).pad

lemma pk_bound (hs : s.Trial μ w) : Clocked s.Pk inputSize :=
  hs.input.pk_le.le (by tfast)

omit [Elastic] in
private lemma high {X : Type} {X₀ : ℕ → Type} [AsymptoticField.Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}
    {f : Packet b} {c : Cost} (hf : WOver f tWeight univ c) (hc : 0 ≤ c.k) :
    Clocked (kp f) c.k :=
  hf.kp_only.mono ⟨hc, hc, le_rfl⟩

lemma forcing_bound (hs : s.Trial μ w) (b) :
    Clocked (forcing s b) (inputSize / ‖K‖) := by
  cases b
  · have h : Clocked (kp s.gr) ‖A * J / K‖ := high hs.input.gr.size (norm_nonneg _)
    exact h.weaken (by tfast)
  · exact WOver.zero.mono (Cost.const_nonneg (by tfast))

lemma mass_bound (hs : s.Trial μ w) (b) : Clocked (mass s b) inputSize := by
  have h : Clocked (kp (s.rows b).n) (‖D‖ ^ 480 * ‖A‖ / ‖K‖) :=
    high (hs.rows b).n (by change 0 ≤ ‖D‖ ^ 480 * ‖A‖ / ‖K‖; tfast)
  exact (h.smulC K).weaken (by tfast)

lemma aim_bound (hs : s.Trial μ w) (b) : Clocked (aim s b) inputSize := by
  cases b
  · rw [aim_core]
    exact (pk_bound hs).liftY
  · rw [aim_spin]
    exact (pk_bound hs).liftY.add_same (mass_bound hs .spin).pad

/-! ## Exact report formulas -/

lemma observed_mass [ElasticDrive.Base] [Vacuum] [GratingSpectrum] [Ride.Solver]
    [DirectMap] [ActiveCore] (hs : s.Core μ w) (b) :
    kp (collect (observed s μ b)) = mass s b := by
  have h : intQ (observed s μ b) = (s.rows b).n := by
    rw [observed_eq, ← ActiveCore.output hs]
    rfl
  rw [collect_eq, h, ContinuousLinearMap.map_smul, algebraMap_smul]
  rfl

section
variable [Data] [Moves]

lemma predicted_mass [GratingSpectrum] [GrateGood] [KPop] [Formula]
    (hs : s.Trial μ w) (b) :
    kp (collect (predicted s b)) =
      moment b (aim s b) + K • liftY (forcing s b) +
        kp (cross b (aim s b, forcing s b) (aim s b)) := by
  have hf := forcing_sharp hs b
  have hp := aim_sharp hs b
  simp only [predicted, waves, ContinuousLinearMap.map_add, ← cross_collect,
    ← response_eq, ← moment_response, (hp.moment b).proj]
  rw [collect_eq, (compilation hf.macro hf.proj).frost_moment,
    ContinuousLinearMap.map_smul, hf.liftY.proj, algebraMap_smul]

lemma gap_density [ElasticDrive.Base] [Vacuum] [GratingSpectrum] [Ride.Solver]
    [DirectMap] [ActiveCore] [GrateGood] [KPop] [Formula]
    (hs : s.Core μ w) (b) :
    gap s b = collect (kp (observed s μ b - predicted s b)) := by
  rw [collect_kp, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub,
    observed_mass hs, predicted_mass hs.trial]
  rfl

lemma gap_sharp (hs : s.Trial μ w) (b) : Sharp w (gap s b) := by
  have f := forcing_sharp hs b
  have p := aim_sharp hs b
  have f' : Sharp w (K • liftY (forcing s b)) :=
    ⟨f.liftY.macro.smul _, by rw [map_smul_of_tower, f.liftY.proj]⟩
  have h := ((p.moment b).add f').add
    (Sharp.project (Moves.cross_macro b p.macro f.macro f.proj p.macro))
  exact ⟨(mass_sharp hs b).macro.sub h.macro, by rw [gap, ContinuousLinearMap.map_sub,
    (mass_sharp hs b).proj, h.proj]⟩

end

/-! ## Off the K band -/

variable [GratingSpectrum] [GrateGood]

lemma injection_detune (hs : s.Trial μ w) (b) {i} {x} (hx : x ∈ qSlab.dom)
    (h : injection s b i x ≠ 0) : GratingSpectrum.Detuning w i x.2 := by
  cases b
  · exact (GrateGood.compile hs.input.gr.toGrateShape).inject.detune _ _ hx h
  · exact (h rfl).elim

lemma injection_off (hs : s.Trial μ w) (b) {i} (hi : Label.isK i)
    {x} (hx : x ∈ qSlab.dom) (hoff : ¬narrow x.2) :
    injection s b i x = 0 := by
  by_contra h
  exact hoff (((injection_detune hs b hx h).nearK hi).trans (by tfast))

variable [ElasticDrive.Base] [Vacuum] [Ride.Solver] [ActiveLaw]

lemma observed_off (hs : s.Trial μ w) (b) {i} (hi : Label.isK i)
    {x} (hx : x ∈ qSlab.dom) (hoff : ¬narrow x.2) (hz : ‖Frame.z x‖ ≤ Real.exp Ex.b)
    (h : observed s μ b i x ≠ 0) :
    ‖x.2 - 2‖ ≤ ‖D‖ ^ 2 / ‖K‖ ∧
    ‖observed s μ b i x‖ ≤ (pWeight x).eval i * waveErr := by
  rw [observed, Pack.add_apply, TrigonometricField.add_apply,
    injection_off hs b hi hx hoff, zero_add] at h ⊢
  have dm := (ActiveLaw.good hs b).dm
  have hm : majorant b x.2 ≠ 0 := by
    intro h0
    have g := dm.bound _ _ x hx (mem_qPatch_self x) i
    rw [Cost.eval_smul, h0, zero_mul, mul_zero] at g
    exact h (norm_le_zero_iff.mp g)
  obtain ⟨hq, e⟩ : ‖x.2 - 2‖ ≤ ‖D‖ ^ 2 / ‖K‖ ∧ majorant b x.2 = Real.exp (-0.287) := by
    rw [majorant, ite_eq_right (mt (narrow_iff _).mpr hoff)] at hm ⊢
    split at hm
    next h => exact ⟨h.1, ite_eq_left h⟩
    exact (hm rfl).elim
  have g := dm.plate _ _ (hz.trans (by tfast)) (hq.trans_lt (by tfast)) x hx
    (mem_qPatch_self x) i
  rw [Cost.eval_smul, Cost.eval_k _ hi, e] at g
  exact ⟨hq, g.trans (mul_le_mul_of_nonneg_left
    (show Real.exp (-0.287) * (‖A‖ * ‖D‖ ^ 220) ≤ waveErr by tfast)
    ((pWeight x).nonneg_eval _))⟩

variable [KPop] [KPopBounds]

omit [ElasticDrive.Base] [Vacuum] [Ride.Solver] [ActiveLaw] in
lemma predicted_off (hs : s.Trial μ w) (b i)
    {x} (hx : x ∈ qSlab.dom) (hoff : ¬narrow x.2) :
    predicted s b i x = 0 := by
  have f := forcing_sharp hs b
  have c := compilation f.macro f.proj
  let r : Fiber := ⟨x.1.1.1, x.1.2, x.2, hx.1.1.1, hx.1.2, hx.2⟩
  have zero : Along (predicted s b) r i 0 :=
    (waves_off c f.proj hoff _ _ _).add (beats_off c f.proj hoff _ _ _ _)
  exact zero.null x.1.1.2

/-! ## Harvest with a two-center width bound -/

variable [BankComparison]

lemma per_speed (hs : s.Trial μ w) (b i) {x} (hx : x ∈ qSlab.dom)
    (hz : ‖Frame.z x‖ ≤ Real.exp Ex.b)
    (h : kp (observed s μ b - predicted s b) i x ≠ 0) :
    (‖x.2 - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖ ∨ ‖x.2 - 2‖ ≤ ‖D‖ ^ 2 / ‖K‖) ∧
      ‖kp (observed s μ b - predicted s b) i x‖ ≤ (pWeight x).eval i * waveErr := by
  by_cases hq : narrow x.2
  · rw [narrow_iff] at hq
    refine ⟨.inl hq, ?_⟩
    simpa only [Cost.eval_const] using BankComparison.density hs b x hx ⟨hz, hq⟩ i
  have hi : Label.isK i := by
    by_contra hn
    simp [kp, hn] at h
  simp only [kp_apply, ite_eq_left hi, Pack.sub_apply,
    TrigonometricField.sub_apply, predicted_off hs b i hx hq,
    sub_zero] at h ⊢
  exact (observed_off hs b hi hx hq hz h).imp_left Or.inr

variable [Data] [Moves] [Formula] [DirectMap] [ActiveCore]

lemma report (hs : s.Core μ w) (b) : Clocked (gap s b) reportErr := by
  classical
  apply Clocked.of_value
  intro x hx i
  rcases le_or_gt ‖Frame.z x‖ (Real.exp Ex.b) with hz | hz
  · rw [gap_density hs]
    have hw := (tWeight x).nonneg_eval i
    refine le_trans (b := ‖K‖ * (‖D‖ ^ 2 / ‖K‖ * ((tWeight x).eval i * waveErr)))
      (collect_width hx {1, 2} ?_) ?_
    · intro q hq
      by_cases h : kp (observed s μ b - predicted s b) i (x, q) = 0
      · refine ⟨1, by simp, ?_⟩
        rw [h, norm_zero, mul_zero]
        exact mul_nonneg (by tfast) (mul_nonneg hw (by tfast))
      obtain ⟨near, bound⟩ := per_speed hs.trial b i (x := (x, q)) ⟨hx, hq⟩ hz h
      rw [weight_core (x := (x, q)) hz] at bound
      rcases near with near | near
      · exact ⟨1, by simp, mul_le_mul near bound (norm_nonneg _) (by tfast)⟩
      · exact ⟨2, by simp, mul_le_mul near bound (norm_nonneg _) (by tfast)⟩
    rw [← mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by tfast) hw
  rw [(gap_sharp hs.trial b).edge i hx (lt_trans (by tfast) hz), norm_zero]
  exact mul_nonneg ((tWeight x).nonneg_eval _) (by tfast)

/-! ## Screen the spin response -/

variable [Model] [Sizes]

lemma spin_linear (hs : s.Core μ w) :
    Clocked (aim s .spin - level s.Pk) quadSize := by
  have ha := aim_bound hs.trial .spin
  rw [spin_shift, spin_gap]
  apply Clocked.pad
  apply Clocked.screen
  exact ((report hs _).weaken (by tfast)).add_same
    ((ha.cross ha).proj.weaken (by tfast))

lemma spin_quadratic (hs : s.Core μ w) :
    Clocked (mass s .spin - (outer s.Pk + outBil s.Pk s.Pk)) reportErr := by
  rw [← sub_sub, spin_gap, Model.outBil_eq, ← ContinuousLinearMap.map_sub,
    add_sub_assoc, ← ContinuousLinearMap.map_sub, cross_sub]
  apply Clocked.screen
  apply (report hs _).add_same
  apply Clocked.proj
  exact (((spin_linear hs).cross (aim_bound hs.trial .spin)).weaken (by tfast)).add_same
    (((pk_bound hs.trial).level.cross (spin_linear hs)).weaken (by tfast))

lemma spin_pressure (hs : s.Core μ w) :
    Clocked (aim s .spin - level s.Pk - Elastic.pad (outBil s.Pk s.Pk)) reportErr := by
  rw [spin_shift, ← ContinuousLinearMap.map_sub, sub_sub]
  exact (spin_quadratic hs).pad

/-! ## Mismatch -/

lemma match_aux [BoreAfter] : Match where
  approx hs := by
    rw [mismatch_identity]
    have h₁ := (vert_intY .core).wOver (report hs .core)
    have h₂ := (vert_intY .spin).wOver (spin_quadratic hs)
    exact (((BoreAfter.approx hs).le (show _ ≤ reportErr by tfast)).add_same h₁ |>.add_same h₂).le
      (by tfast)

/-! ## Outgoing spin -/

lemma swirl_bound (hs : s.Core μ w) :
    Clocked (swirl (liftQ (aim s .spin)) - torque s.Pk) err := by
  have hu := (aim_bound hs.trial .spin).liftQ
  have hv := (pk_bound hs.trial).level.liftQ
  have d : Clocked (liftQ (aim s .spin) - liftQ (level s.Pk)) quadSize := by
    rw [← ContinuousLinearMap.map_sub]
    exact (spin_linear hs).liftQ
  have de : Clocked (kick (liftQ (aim s .spin)) (liftQ (aim s .spin)) - energy s.Pk s.Pk)
      reportErr := by
    rw [Formula.energy_eq, kick_sub]
    exact ((d.kick hu).weaken (by tfast)).add_same ((hv.kick d).weaken (by tfast))
  simp only [swirl, torque, Formula.spinKick_eq, ← ContinuousLinearMap.map_add,
    ← ContinuousLinearMap.map_sub]
  rw [← add_assoc _ _ (energy _ _), add_sub_add_comm, ← sub_sub,
    ← ContinuousLinearMap.map_sub, ← ContinuousLinearMap.map_sub]
  exact (Clocked.turn ((spin_pressure hs).liftQ.add_same de)).weaken (by tfast)

lemma twist_aux : Twist where
  approx {s} hs := by
    rw [← sub_add_sub_cancel _ (swirl (liftQ (aim s .spin))), ContinuousLinearMap.map_add]
    refine WOver.add_same ?_ ((swirl_bound hs).proj.restrict (subset_univ _))
    intro x hx hk
    rw [← weight_core hk.1]
    exact (BankComparison.spin hs.trial).le (by tfast) x hx hk

end HarmonicTransfer.Frozen

end

end OAI.MathematicalPhysics.NavierStokes
