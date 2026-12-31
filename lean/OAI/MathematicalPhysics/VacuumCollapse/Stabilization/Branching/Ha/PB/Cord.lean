module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBInfill
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.BareAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWardProof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Weak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Geometry.Manifold.SmoothApprox
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB

open scoped Names

open_stabilization_methods

/-!
# Feedback test classes and installation (Ha)

We treat the C, X and allocator channels. In each case we can
listen via sensing on the aperture and can play densely there.
This gives finite channel banks suppressing ancient modes (if
inserted into the machine as extra delay channels). The ingredients:

* detected by X tests: infinitesimal metric gauge modulo scale;
  use exclusion of conformal Killing fields;
* played by C tests: normalized divergence; density by weak Killing theory;
* periodicize all the tests.

We also describe the installation of these channels on a station,
and the resulting linear delay operators.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Filter Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Topology

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

section
open SmoothBranching.Extensions

open Feedback SmoothBranching.EAlg.Weak Branching.EAlg.Weak MeasureTheory

/-! ## Channels -/

def inTime (P : ℝ) := Ioo 0 (P/2)
def outTime (P : ℝ) := Ioo (P/2) P

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {I J : Type} [Fintype I] [Fintype J]
  {P α : ℝ} {Ω : Set (V 4)} {T : Set ℝ} {k : ℕ∞} {f : Ground E}

/-- Smooth test with periodic support restrictions. -/
structure Test (P : ℝ) (Ω : Set (V 4)) (T : Set ℝ)
    (k : ℕ∞) (f : Ground E) : Prop where
  profile : Profile k f
  periodic : Function.Periodic f P
  sub : footprint f ⊆ Ω
  times : ∀ z ∈ footprint f, z 0 ∈ Icc 0 P → z 0 ∈ T

namespace Test

theorem zero : Test P Ω T k (0 : Ground E) :=
  ⟨.zero, fun _ => rfl, by simp [footprint_zero], by simp [footprint_zero]⟩

theorem of_le (h : Test P Ω T k f) {n : ℕ∞} (hn : n ≤ k) :
    Test P Ω T n f := { h with profile := h.profile.of_le hn }

theorem early (h : Test P Ω (inTime P) k f) (hp : 0 < P) :
    ∃ pad > 0, Early P pad f :=
  tile_early hp h.profile.per h.periodic h.times

theorem late (h : Test P Ω (outTime P) k f) (hp : 0 < P) :
    ∃ pad > 0, Late P pad f :=
  tile_late hp h.profile.per h.periodic h.times

theorem after (h : Test P Ω T k f) {g : Ground F} {m : ℕ∞}
    (hc : Profile m g) (hp : Function.Periodic g P)
    (hs : footprint g ⊆ footprint f) :
    Test P Ω T m g :=
  ⟨hc, hp, hs.trans h.sub, fun z hz => h.times z (hs hz)⟩

theorem smul (h : Test P Ω T k f) (r : ℝ) :
    Test P Ω T k (r • f) :=
  h.after (h.profile.smul r) (fun t => congrArg (r • ·) (h.periodic t))
    (footprint_of_zero fun t x e => by simp [e])

/-- postprocessing with a state -/
theorem process {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (h : Test P Ω T k f)
    {u : Ground S} (hu : Profile k u) (hp : Function.Periodic u P)
    (φ : S → E → F) (hz : ∀ s, φ s 0 = 0)
    (hc : ∀ z ∈ Ω, ContDiffAt ℝ k f.uncurry z → ContDiffAt ℝ k u.uncurry z →
      ContDiffAt ℝ k (fun y => φ (u.uncurry y) (f.uncurry y)) z) :
    Test P Ω T k (fun t x => φ (u t x) (f t x)) := by
  have hs : footprint (fun t x => φ (u t x) (f t x)) ⊆ footprint f :=
    footprint_of_zero (fun t x e => by rw [e, hz])
  refine h.after (Profile.of_footprint (fun t x i => ?_)
    (fun z hh => hc z (h.sub (hs hh)) h.profile.cd.contDiffAt hu.cd.contDiffAt))
    (fun t => funext fun x => ?_) hs
  · exact congrArg₂ φ (hu.per _ _ _) (h.profile.per _ _ _)
  · rw [hp, h.periodic]

theorem jet (h : Test P Ω T (k+1) f) : Test P Ω T k f.j1 :=
  h.after h.profile.j1 (periodic_j1 h.periodic) footprint_j1

end Test

abbrev Speaker (P : ℝ) (Ω : Set (V 4)) (f : Ground E) : Prop :=
  Test P Ω (outTime P) ⊤ f

/-- Sensor, with allowed components `A`. -/
structure Mic (P : ℝ) (Ω : Set (V 4)) (A : Set J) (q : Ground (J → ℝ)) : Prop
    extends Test P Ω (inTime P) ⊤ q where
  allow (t x i) : i ∉ A → q t x i = 0

/-- A finite bank of channels. -/
structure Cord (J E : Type) where
  count : ℕ
  recv : ℕ → Ground (J → ℝ)
  send : ℕ → Ground E

structure Wired (P : ℝ) (Ω : Set (V 4)) (A : Set J) (b : Cord J E) : Prop where
  recv : ∀ i, Mic P Ω A (b.recv i)
  send : ∀ i, Speaker P Ω (b.send i)
  zero : ∀ i ≥ b.count, b.recv i = 0 ∧ b.send i = 0
  quiet : Ω = ∅ → b.count = 0

def Cord.nil (J : Type) (E : Type) [Zero E] : Cord J E := ⟨0, 0, 0⟩

variable {A : Set J}

theorem Mic.zero : Mic P Ω A 0 := ⟨.zero, fun _ _ _ _ => rfl⟩

theorem Wired.nil : Wired P Ω A (Cord.nil J E) :=
  ⟨fun _ => .zero, fun _ => Test.zero, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem Wired.pad {b : Cord J E} (h : Wired P Ω A b) (hp : 0 < P) :
    ∀ᶠ r in 𝓝 (0 : ℝ), (∀ i, Early P r (b.recv i)) ∧ (∀ i, Late P r (b.send i)) := by
  have each (i) : ∀ᶠ r in 𝓝 (0 : ℝ), Early P r (b.recv i) ∧ Late P r (b.send i) := by
    obtain ⟨_, hu, he⟩ := (h.recv i).early hp
    obtain ⟨_, hv, hl⟩ := (h.send i).late hp
    filter_upwards [ge_mem_nhds hu, ge_mem_nhds hv] with _ h1 h2
    exact ⟨he.mono h1, hl.mono h2⟩
  filter_upwards [eventually_all.mpr (fun i : Fin b.count => each i)] with _ hh
  rw [← forall_and]
  intro i
  rcases lt_or_ge i b.count with hi|hi
  · exact hh ⟨i, hi⟩
  · rw [(h.zero i hi).1, (h.zero i hi).2]; exact ⟨.zero, .zero⟩

section

variable (scan : Ground (J → ℝ) → Ground (Jet1 (I → ℝ)))
    (emit : Ground E → Ground (I → ℝ))

def Cord.delay (P : ℝ) (b : Cord J E) : Delay I :=
  ⟨P, b.count, fun i => scan (b.recv i), fun i => emit (b.send i)⟩

def hears (P : ℝ) (Ω : Set (V 4)) (A : Set J) :=
  Listen P Ω (scan '' {q | Mic P Ω A q})

def plays (P : ℝ) (Ω : Set (V 4)) :=
  Play P Ω (emit '' {q | Speaker P Ω q})

variable [RegAPI] [ThermAPI] [LabelAPI] [He.RenewalAPI] [FeedbackAPI]
  [BenchLAS] [StabilityAPI] [Green.Dichotomy]
  [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [StateAPI]

theorem Role.wire [DecidableEq I] {l : Machine I} {c : Shop}
    (h : Role l c P α Ω) (hi : c.inner 0 = ∅ → l.delay.count = 0)
    (hr : hears scan P Ω A) (hs : plays emit P Ω) :
    ∃ b, Wired P Ω A b ∧ Sound l c α (b.delay scan emit P) := by
  obtain ⟨d, hd⟩ := h.stage hi hr hs
  have each (i) : ∃ q r,
      Mic P Ω A q ∧ Speaker P Ω r ∧
      (i < d.count → scan q = d.sensor i ∧ emit r = d.sender i) ∧
      (d.count ≤ i → q = 0 ∧ r = 0) := by
    rcases lt_or_ge i d.count with hi|hi
    · obtain ⟨⟨q, hq, e⟩, ⟨r, hr, e'⟩⟩ := hd.rows i hi
      exact ⟨q, r, hq, hr, fun _ => ⟨e, e'⟩, fun g => (hi.not_ge g).elim⟩
    · exact ⟨0, 0, .zero, Test.zero, fun g => (g.not_ge hi).elim, fun _ => ⟨rfl, rfl⟩⟩
  choose q r hq hr e hz using each
  refine ⟨⟨d.count, q, r⟩, ⟨hq, hr, hz, hd.quiet⟩, fun w hw hf he => hd.sound w hw hf
    (fun t ht x hx => ?_)⟩
  refine Eq.trans (congrArg (_ + ·) ?_) (he t ht x hx)
  unfold Delay.act Delay.readings push
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨e1, e2⟩ := e i (Finset.mem_range.mp hi)
  simp only [Cord.delay, hd.span, e1, e2]

end

/-! ## Tiles -/

def sector (Ω : Set (V 4)) (T : Set ℝ) : Set (V 4) :=
  Ω ∩ {z | z 0 ∈ T}

structure Zone (P : ℝ) (Ω : Set (V 4)) : Prop where
  pos : 0 < P
  isOpen : IsOpen Ω
  small : ∀ z ∈ Ω, ‖sp z‖ < 1/2
  period : ∀ y, y + tx P 0 ∈ Ω ↔ y ∈ Ω

namespace Zone

variable (h : Zone P Ω)
include h

theorem in_open : IsOpen (sector Ω (inTime P)) :=
  h.isOpen.inter (isOpen_Ioo.preimage (continuous_apply 0))

theorem out_open : IsOpen (sector Ω (outTime P)) :=
  h.isOpen.inter (isOpen_Ioo.preimage (continuous_apply 0))

theorem in_sub : inTime P ⊆ Ioo 0 P :=
  Ioo_subset_Ioo_right (half_le_self h.pos.le)

theorem out_sub : outTime P ⊆ Ioo 0 P :=
  Ioo_subset_Ioo_left (half_pos h.pos).le

theorem central {z} (hz : z ∈ Ω) : sp z ∈ cube := by
  rw [cube, Metric.mem_closedBall, dist_zero_right]
  exact (h.small z hz).le

theorem periodic : Function.Periodic (· ∈ Ω) (tx P 0) :=
  fun y => propext (h.period y)

/-- Tile a compactly supported test. -/
theorem test (ht : T ⊆ Ioo 0 P)
    {w : V 4 → E} (hc : ContDiff ℝ ∞ w) (hi : Inside (sector Ω T) w) :
    ∃ q, Test P Ω T ⊤ q ∧ ∀ z ∈ tile P, q.uncurry =ᶠ[𝓝 z] w := by
  obtain ⟨q, hq, hp, e⟩ := exists_tile h.pos hc hi.1
    (fun _ hz => h.small _ (hi.2 hz).1)
    (fun _ hz => ht (hi.2 hz).2)
  have on (z) (hz : z ∈ footprint q) (ht : z 0 ∈ Icc 0 P) : z ∈ sector Ω T := by
    by_contra hn
    exact notMem_tsupport_iff_eventuallyEq.mpr ((e z ht hz.2).trans (hi.off hn)) hz.1
  refine ⟨q, ⟨hq, hp, fun z hz => ?_, fun z hz ht => (on z hz ht).2⟩, fun z hz => e z hz.1 hz.2⟩
  obtain ⟨i, ht⟩ := frame_wrap h.pos hz.2
  have hz' : z + i • tx P 0 ∈ footprint q := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero, footprint_periodic hp]
    exact hz
  exact (h.periodic.zsmul i z) ▸ (on _ hz' ht.2).1

theorem integral {w : V 4 → ℝ}
    (hc : Continuous w) (hi : Inside (sector Ω (inTime P)) w) :
    sample P 0 (Ground.curry w) = ∫ z, w z := by
  have c : sampleCont P 0 (Ground.curry w) := by
    unfold sampleCont
    simpa only [uncurry_curry] using hc.continuousOn
  rw [sample_prod c, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact tx_volume.integral_comp (txCLE 3).toHomeomorph.measurableEmbedding w
  · rintro ⟨t, x⟩ hn
    refine hi.off_eq (x := tx t x) (fun g => hn ⟨?_, ?_⟩)
    · simpa [first] using Ioo_subset_Icc_self g.2
    · simpa using h.central g.1

/-- Separation of allowed components by periodic microphone tests. -/
theorem detect {w : Ground (J → ℝ)}
    (hc : ∀ z ∈ sector Ω (inTime P), ContinuousAt w.uncurry z)
    (he : ∀ q, Mic P Ω A q →
      sample P 0 (fun t x => q t x ⬝ᵥ w t x) = 0)
    {z} (hz : z ∈ sector Ω (inTime P)) {i} (hi : i ∈ A) :
    w.uncurry z i = 0 := by
  by_contra hn
  classical
  let a := w.uncurry z i
  have ha : 0 < a * w.uncurry z i := mul_self_pos.mpr hn
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (h.in_open.mem_nhds hz)
      ((continuousAt_const.mul (continuousAt_pi.mp (hc z hz) i)).eventually (lt_mem_nhds ha)))
  let b : ContDiffBump z := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have hb : Inside (sector Ω (inTime P)) (b : V 4 → ℝ) :=
    ⟨b.hasCompactSupport, b.tsupport_eq ▸ fun _ hy => (hs hy).1⟩
  obtain ⟨q, hq, e⟩ := h.test h.in_sub b.contDiff hb
  have hm : Mic P Ω A (fun t x => (q t x) • Pi.single i a) := by
    refine ⟨hq.process hq.profile hq.periodic (fun _ s => s • Pi.single i a)
      (fun _ => zero_smul ..) (fun _ _ cs _ => cs.smul contDiffAt_const), fun t x j hj => ?_⟩
    simp [ne_of_mem_of_not_mem hi hj |>.symm]
  let f : V 4 → ℝ := fun y => b y * (a * w.uncurry y i)
  have hf : Inside (sector Ω (inTime P)) f :=
    hb.post (by simp [f]; tauto)
  have cf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ sector Ω (inTime P)
    · exact b.continuous.continuousAt.mul
        (continuousAt_const.mul (continuousAt_pi.mp (hc y hy) i))
    · exact continuousAt_const.congr_of_eventuallyEq (hf.off hy)
  have eq : sample P 0 (Ground.curry f) = 0 := by
    rw [← he _ hm]
    refine sample_congr fun t ht x hx => ?_
    simp [first] at ht
    rw [smul_dotProduct, single_dotProduct, ← uncurry_tx q,
      (e _ ⟨⟨ht.1, ht.2.trans (half_le_self h.pos.le)⟩, by simpa⟩).eq_of_nhds,
      ← uncurry_tx w]
    rfl
  rw [h.integral cf hf] at eq
  refine (integral_pos_of_integrable_nonneg_nonzero (x := z) cf
    (cf.integrable_of_hasCompactSupport hf.1) ?_ ?_).ne' eq
  · intro y
    by_cases hy : b y = 0
    · simp [f, hy]
    have : y ∈ Metric.closedBall z b.rOut := b.tsupport_eq ▸ subset_tsupport _ hy
    exact mul_nonneg b.nonneg (hs this).2.le
  · simpa [f, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] using ha.ne'

end Zone

/-! ## Sensors -/

def plain (q : Ground (I → ℝ)) : Ground (Jet1 (I → ℝ)) :=
  fun t x => (q t x, 0)

theorem dot_plain (q : Ground (I → ℝ)) (t x j) :
    Delay.dot (plain q t x) j = q t x ⬝ᵥ j.1 := by simp [Delay.dot, plain]

theorem Zone.hears_plain (h : Zone P Ω) : hears (plain (I := I)) P Ω univ where
  profile := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((show Mic .. from hq).profile.of_le le_top).prodMk (.const _)
  periodic := by
    rintro _ ⟨q, hq, rfl⟩ t
    unfold plain
    rw [(show Mic .. from hq).periodic]
  detect w _ _ hc he z hz ht := by
    have e : ∀ q, Mic P Ω univ q → sample P 0 (fun t x => q t x ⬝ᵥ w t x) = 0 := by
      intro q hq
      simpa only [dot_plain] using! he _ ⟨q, hq, rfl⟩
    exact funext fun _ => h.detect (fun _ g => (hc.at (h.in_sub g.2)).continuousAt)
      e ⟨hz, ht⟩ (mem_univ _)

variable {u : Ground G} {s : Scene} {ch : Cyl.Ch}

def scanX (s : Scene) (u : Ground G) (q : Ground G) : Ground (Jet1 X) :=
  fun t x => Aux.xScan (s.auxState u t x) (q t x)

def allowX : Set SymIx := {ix 1 1}ᶜ

def physical (ch : Cyl.Ch) (u : Ground G) : V 4 → Mat 4 4 :=
  fun z => EAlg.mat (gland ch u z)

/-- Geometry to rule out (conformal) Killing fields in both windows. -/
structure Eyes (ch : Cyl.Ch) (u : Ground G) (P : ℝ) (Ω : Set (V 4)) : Prop where
  conn : IsPreconnected (sector Ω (inTime P))
  early : Coord.NoHomothety (physical ch u) (sector Ω (inTime P))
  late : Coord.NoKilling (physical ch u) (sector Ω (outTime P))

/-- Background for tests. -/
structure TestBed (s : Scene) (ch : Cyl.Ch) (u : Ground G) (P : ℝ)
    (Ω : Set (V 4)) : Prop extends Zone P Ω, Eyes ch u P Ω where
  state : Profile 100 (s.auxState u)
  echo : Function.Periodic (s.auxState u) P
  desk : ∀ z ∈ Ω, s.Desk ch u z
  vac : ∀ z ∈ Ω, weft ch u z = 0
  good : ∀ z ∈ closure Ω, Reduced.Good (u.uncurry z)

namespace TestBed

variable (h : TestBed s ch u P Ω) {w : Ground X} {z : V 4}
include h

theorem cd : ContDiffAt ℝ 100 u.uncurry z :=
  h.state.cd.contDiffAt.snd.fst

theorem healthy {U : Set (V 4)} (hs : U ⊆ Ω) : Healthy 100 U (gland ch u) :=
  ⟨fun _ _ => gland_cd ch h.cd, fun _ hz => gland_det ch (h.desk _ (hs hz)).good⟩

theorem scan_test {q} (hq : Mic P Ω allowX q) :
    Test P Ω (inTime P) 100 (scanX s u q) :=
  (hq.of_le le_top).process h.state h.echo Aux.xScan Aux.xScan_zero
    (fun z hz cq cu => Aux.xScan_cd cu (h.desk z hz).good cq)

variable [WardAPI]

theorem conformal (hz : z ∈ Ω)
    (he : ∀ i ∈ allowX, (s.J u w).uncurry z i = 0) :
    ∃ c : ℝ, Coord.lieDeriv w.uncurry (physical ch u) z = c • physical ch u z := by
  let a := (s.J u w).uncurry z (ix 1 1)
  have eq : (s.J u w).uncurry z = a • Reduced.scale := by
    funext i
    by_cases hi : i = ix 1 1
    · simp [a, Reduced.scale, hi]
    · simp [he i hi, Reduced.scale, hi]
  refine ⟨a * 2, ?_⟩
  unfold physical
  rw [← lie_j1 ((gland_cd ch h.cd).differentiableAt (by decide)),
    ← (eq_drape_iff ch (h.good z (subset_closure hz))).mp ((h.desk z hz).J_eq w),
    dGland, eq, Matrix.mulVec_smul, Reduced.lift_scale,
    ← mul_smul a, smul_comm _ (a*2), map_smul]
  rfl

theorem hearsX [Coord.CK_API] [GeometryAPI] : hears (scanX s u) P Ω allowX where
  profile := by rintro _ ⟨q, hq, rfl⟩; exact (h.scan_test hq).profile
  periodic := by rintro _ ⟨q, hq, rfl⟩; exact (h.scan_test hq).periodic
  detect w _ _ hc he z hz ht := by
    have hg := h.healthy (inter_subset_left (t := {z | z 0 ∈ inTime P}))
    refine Coord.CK_API.vanish h.early h.in_open h.conn
      (fun y hy => mat_isMetricAt ((hg.1 y hy).of_le (by decide)) (hg.2 y hy)) ?_
      (fun _ hy => (hc.at (h.in_sub hy.2)).of_le (by decide)) ?_ ⟨hz, ht⟩
    · intro y hy
      have v := h.vac y hy.1
      rw [weft, ein_zero ((hg.1 y hy).of_le (by decide)) (hg.2 y hy), zero_smul] at v
      exact v
    · intro y hy
      refine h.conformal hy.1 fun i hi => h.detect ?_ ?_ hy hi
      · intro x hx
        refine (drape_cd (n := 0) ch (h.cd.of_le (by decide))
          ((hc.at (h.in_sub hx.2)).of_le (by decide))
          (h.good _ (subset_closure hx.1))).continuousAt.congr_of_eventuallyEq ?_
        exact (eventually_mem_set.mpr (h.isOpen.mem_nhds hx.1)).mono (fun _ g => (h.desk _ g).J_eq w)
      · intro q hq
        rw [← he _ ⟨q, hq, rfl⟩]
        exact sample_congr (fun _ _ _ _ => (Aux.dot_xScan ..).symm)

end TestBed

/-! ## Actuators -/

/-- Uniformity of normalization. -/
structure Regulator [DecidableEq I] (Ω : Set (V 4)) (N : V 4 → Matrix I I ℝ) : Prop where
  cd : Weak.Reg 100 (closure Ω) N
  det : ∀ z ∈ closure Ω, (N z).det ≠ 0

variable [DecidableEq I] {N : V 4 → Matrix I I ℝ}

theorem Regulator.control (r : Regulator Ω N) (P : ℝ) {ε} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ tile P ∩ closure Ω, ∀ v, ‖v‖ ≤ δ → ‖(N z)⁻¹ *ᵥ v‖ ≤ ε := by
  have hc : IsCompact (tile P) := by
    have e : tile P = frame cube 0 P := Set.ext fun _ => and_comm
    rw [e]
    exact compact_frame isCompact_cube
  have hy : ∀ᶠ v in 𝓝 0, ∀ z ∈ tile P ∩ closure Ω, ‖(N z)⁻¹ *ᵥ v‖ ≤ ε := by
    refine (hc.inter_right isClosed_closure).eventually_all fun z hz => ?_
    have c : ContinuousAt (fun p : (I → ℝ) × V 4 => (N p.2)⁻¹ *ᵥ p.1) (0, z) := by
      apply ContinuousAt.matrix_mulVec _ continuousAt_fst
      exact ((r.cd z hz.2).matrix_inv (r.det z hz.2)).continuousAt.comp
        (g := fun y => (N y)⁻¹) (f := Prod.snd) continuousAt_snd
    rw [← nhds_prod_eq]
    apply c.norm.eventually (p := fun x => x ≤ ε)
    exact ge_mem_nhds (by simpa)
  obtain ⟨δ, hδ, g⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hy
  exact ⟨δ, hδ, fun z hz v hv => @g v (by simpa) z hz⟩

/-- Sufficient range hypotheses on processed speaker tests. -/
structure Voice (P : ℝ) (Ω : Set (V 4)) (N : V 4 → Matrix I I ℝ)
    (emit : Ground E → Ground (I → ℝ)) : Prop where
  regulator : Regulator Ω N
  test (q) : Speaker P Ω q → Test P Ω (outTime P) 100 (emit q)
  smul (q) (a : ℝ) : emit (a • q) = a • emit q
  approx (f : V 4 → I → ℝ) (hc : Continuous f) (hi : Inside (sector Ω (outTime P)) f)
      {δ : ℝ} (hδ : 0 < δ) :
    ∃ q, Speaker P Ω q ∧ ∀ z ∈ tile P ∩ sector Ω (outTime P),
      ‖N z *ᵥ (emit q).uncurry z - f z‖ ≤ δ

theorem Voice.plays {emit : Ground E → Ground (I → ℝ)}
    (h : Voice P Ω N emit) (hp : 0 < P) : plays emit P Ω where
  profile := by rintro _ ⟨q, hq, rfl⟩; exact (h.test q hq).profile
  periodic := by rintro _ ⟨q, hq, rfl⟩; exact (h.test q hq).periodic
  late := by rintro _ ⟨q, hq, rfl⟩; exact (h.test q hq).late hp
  support := by rintro _ ⟨q, hq, rfl⟩; exact (h.test q hq).sub
  smul := by
    rintro a _ ⟨q, hq, rfl⟩
    exact ⟨a • q, Test.smul hq a, h.smul q a⟩
  dense f hc hf hs ε hε := by
    have hi : Inside (sector Ω (outTime P)) f := ⟨hf, hs⟩
    let g z := N z *ᵥ f z
    have hg : Inside (sector Ω (outTime P)) g := hi.post (fun z hz => by simp [g, hz])
    have cg : Continuous g := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      by_cases hz : z ∈ sector Ω (outTime P)
      · exact (h.regulator.cd z (subset_closure hz.1)).continuousAt.matrix_mulVec hc.continuousAt
      · exact continuousAt_const.congr_of_eventuallyEq (hg.off hz)
    obtain ⟨δ, hδ, b⟩ := h.regulator.control P hε
    obtain ⟨q, hq, e⟩ := h.approx g cg hg hδ
    refine ⟨_, ⟨q, hq, rfl⟩, fun z ht hx => ?_⟩
    by_cases hz : z ∈ sector Ω (outTime P)
    · rw [← inv_mv (h.regulator.det z (subset_closure hz.1)) (_ - _), Matrix.mulVec_sub]
      exact b z ⟨⟨ht, hx⟩, subset_closure hz.1⟩ _ (e z ⟨⟨ht, hx⟩, hz⟩)
    · have hy : (emit q).uncurry z = 0 := by
        by_contra hn
        have hm : z ∈ footprint (emit q) := ⟨subset_tsupport _ hn, hx⟩
        exact hz ⟨(h.test q hq).sub hm, (h.test q hq).times z hm ht⟩
      rw [hy, hi.off_eq hz, sub_zero, norm_zero]
      exact hε.le

theorem Zone.speaker (h : Zone P Ω)
    {f : V 4 → E} (hc : Continuous f) (hi : Inside (sector Ω (outTime P)) f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q, Speaker P Ω q ∧ ∀ z ∈ tile P, ‖q.uncurry z - f z‖ ≤ δ := by
  obtain ⟨g, cg, e, s⟩ := hc.exists_contDiff_approx ⊤ continuous_const (fun _ => hδ)
  obtain ⟨q, hq, h⟩ := h.test h.out_sub cg (hi.of_subset (closure_mono s))
  refine ⟨q, hq, fun z hz => ?_⟩
  rw [(h z hz).eq_of_nhds, ← dist_eq_norm]
  exact (e z).le

def emitC (s : Scene) (u : Ground G) (q : Ground G) : Ground X :=
  fun t x => Aux.cSend (s.auxState u t x) (q.j1 t x)

def emitX (u : Ground G) : Ground X → Ground X :=
  Aux.x.invN u

def emitA (u : Ground G) (q : Ground G) : Ground G :=
  -invNE u q

namespace TestBed

variable (h : TestBed s ch u P Ω)
include h

theorem regulator (a : Aux) : Regulator Ω (fun z => a.normal (u.uncurry z)) :=
  ⟨fun z hz => (normal_cd a (h.good z hz)).comp z (f := u.uncurry) h.cd,
    fun z hz => a.normal_det (h.good z hz)⟩

theorem voiceX : Voice P Ω (fun z => Aux.x.normal (u.uncurry z)) (emitX u) where
  regulator := h.regulator _
  test _ hq := (hq.of_le le_top).process h.state h.echo Aux.xSend Aux.xSend_zero
    (fun z hz cq cu => Aux.xSend_cd cu (h.desk z hz).good cq)
  smul _ _ := by funext; simp [emitX, Aux.invN, Matrix.mulVec_smul]
  approx f hc hi δ hδ := by
    obtain ⟨q, hq, e⟩ := h.speaker hc hi hδ
    refine ⟨q, hq, fun z hz => ?_⟩
    change ‖(NX u (Aux.x.invN u q)).uncurry z - _‖ ≤ _
    rw [NX, Aux.N_invN _ (h.desk z hz.2.1).good]
    exact e z hz.1

theorem voiceA : Voice P Ω (fun z => Reduced.normE (u.uncurry z)) (emitA u) where
  regulator := ⟨fun z hz => Reduced.normE_cd h.cd (h.good z hz),
    fun z hz => (h.good z hz).normE_det⟩
  test _ hq := (hq.of_le le_top).process h.state h.echo
    (fun p q => -((Reduced.normE p.2.1)⁻¹ *ᵥ q)) (by simp)
    (fun z hz cq _ => by
      have g := (h.desk z hz).good
      exact (((Reduced.normE_cd h.cd g).matrix_inv g.normE_det).matrix_mulVec cq).neg)
  smul _ _ := by funext; simp [emitA, invNE, Matrix.mulVec_smul]
  approx f hc hi δ hδ := by
    obtain ⟨q, hq, e⟩ := h.speaker hc hi hδ
    refine ⟨(-1 : ℝ) • q, Test.smul hq _, fun z hz => ?_⟩
    change ‖_ *ᵥ -((invNE u _).uncurry z) - _‖ ≤ _
    rw [Matrix.mulVec_neg]
    change ‖-((NE u _).uncurry z) - _‖ ≤ _
    rw [NE_invNE (h.desk z hz.2.1).good, neg_one_smul]
    change ‖ - -q.uncurry z - _‖ ≤ _
    rw [neg_neg]
    exact e z hz.1

theorem voiceC [WardAPI] [Weak.API] :
    Voice P Ω (fun z => Aux.c.normal (u.uncurry z)) (emitC s u) where
  regulator := h.regulator _
  test _ hq := (hq.of_le le_top).jet.process h.state h.echo Aux.cSend Aux.cSend_zero
    (fun z hz cq cu => Aux.cSend_cd cu (h.desk z hz).good cq)
  smul _ _ := by
    funext
    simp only [emitC, Ground.j1_smul, Aux.cSend, Pi.smul_apply, map_smul, Matrix.mulVec_smul]
  approx f hc hi δ hδ := by
    obtain ⟨g, cg, hg, a⟩ := Weak.dense_change h.out_open
      ((h.healthy inter_subset_left).of_le (by decide)) h.late
      (fun z hz => Reduced.sendRaise_cd (h.cd.of_le (by decide)) (h.desk z hz.1).good)
      (fun z hz => Reduced.sendLower_cd (h.cd.of_le (by decide)) (h.desk z hz.1).good)
      (fun z hz => Reduced.sendRaise_sendLower (h.desk z hz.1).good)
      hc hi hδ
    obtain ⟨q, hq, e⟩ := h.test h.out_sub cg hg
    refine ⟨q, hq, fun z hz => ?_⟩
    have hd := h.desk z hz.2.1
    let w := Ground.curry (fun y => Reduced.sendRaise (u.uncurry y) (g y))
    have j : Aux.raiseJ (u.j1.uncurry z) (q.j1.uncurry z) = w.j1.uncurry z := by
      rw [uncurry_j1, uncurry_j1, uncurry_j1, j1_congr (e z hz.1),
        Aux.raiseJ_j1 (h.cd.differentiableAt (by decide)) hd.good (cg.differentiable (by decide) z)]
      simp [w]
    have em : (emitC s u q).uncurry z = (Aux.c.invN u (s.D u w)).uncurry z := by
      change (Reduced.normC _)⁻¹ *ᵥ Reduced.D ((s.auxState u).uncurry z)
        (Aux.raiseJ (u.j1.uncurry z) (q.j1.uncurry z)) = _
      rw [j]; rfl
    rw [em]
    change ‖(Aux.c.N u (Aux.c.invN u (s.D u w))).uncurry z - _‖ ≤ _
    rw [Aux.N_invN _ hd.good, hd.D_eq, rip]
    simp only [w, uncurry_curry]
    exact a z

end TestBed

end

/-!
## Installing the feedback

Starting with bare settings realizing a gauge on a station, attach channel
banks. Keep exactly the same environment on the station: recalibrate
the local target to offset X-actuation; make C readings zero; make
allocator output zero. Bare Ward identity thus still gives the vacuum
station solution.

We describe the effects on auxiliary and metric linear equations as
certain delays.

-/

local notation "Settings" => PDE.Ein.Settings

abbrev CordC := Cord Ix G
abbrev CordX := Cord SymIx X
abbrev CordA := Cord SymIx G

/-- X and C channels. -/
structure Rack where
  x : CordX
  c : CordC

def mute : Rack := ⟨Cord.nil _ _, Cord.nil _ _⟩
def hush : CordA := Cord.nil _ _

/-- Canvas for calibrating equipment. -/
structure House where
  ch : Cyl.Ch
  P : ℝ
  k : ℕ∞
  u : Ground G
  K : Set (V 3)
  S : Ground Settings
  Ω : Set (V 4)

namespace House

variable (p : House) (b : Rack) (a : CordA)

def paint : Paint := Paint.basic p.ch.sgn

def bare : Scene := ⟨Setup.bare p.P p.S, p.paint, 0⟩

def adjust : Ground Settings :=
  fun t x => PDE.Ein.target
    (push p.P b.x.count b.x.send (senses p.P b.x.recv p.u) t x)

def setup : Setup :=
  ⟨p.P, b.x.count, b.c.count, a.count, p.S - p.adjust b,
    b.x.recv, b.x.send, b.c.recv, b.c.send, a.recv, a.send⟩

def xi : Slots ℝ := -senses p.P a.recv p.u

/-- Realization of all channels. -/
def rig : Scene := ⟨p.setup b a, p.paint, p.xi a⟩

theorem xi_eq : p.xi a = -(p.setup b a).readA p.u := rfl

theorem xi_hush : p.xi hush = 0 := by
  let e : ℕ → Ground G := 0
  have hz : senses p.P e p.u = 0 := by
    funext n i
    simp [senses, e, sample]
  change -senses p.P e p.u = _
  rw [hz, neg_zero]

theorem output : (p.rig b a).output p.u = 0 :=
  add_neg_cancel _

/-- Delays for C, X, allocator. -/
def cDelay : Delay Ix := b.c.delay plain (emitC p.bare p.u) p.P
def xDelay : Delay Ix := b.x.delay (scanX p.bare p.u) (emitX p.u) p.P
def aDelay : Delay SymIx := a.delay plain (emitA p.u) p.P

def auxDelay : Aux → Delay Ix
  | .c => p.cDelay b
  | .x => p.xDelay b

/-- Regularity and stationarity of the bare setting. -/
structure Ok : Prop where
  hi : 10000000 ≤ p.k
  long : 1 ≤ p.P
  regular : Profile p.k p.u
  period : Function.Periodic p.u p.P
  sheet : Profile p.k p.S
  sheet_period : Function.Periodic p.S p.P
  compact : IsCompact p.K
  thick (z) : sp z ∈ p.K → z ∈ closure (interior (tube p.K))
  sub : p.Ω ⊆ tube p.K
  good (z) : sp z ∈ p.K → Reduced.Good (p.u.uncurry z)
  vac (z) : sp z ∈ p.K → weft p.ch p.u z = 0
  gauge (z) : sp z ∈ p.K → (p.bare.C p.u).uncurry z = 0
  damp : p.bare.Damped p.P p.u p.K

def Fits (b : Rack) : Prop :=
  Wired p.P p.Ω allowX b.x ∧ Wired p.P p.Ω univ b.c

def Plays (a : CordA) : Prop := Wired p.P p.Ω univ a

structure Install (b : Rack) (a : CordA) : Prop extends Ok p where
  fits : p.Fits b
  plays : p.Plays a

theorem fits_mute : p.Fits mute := ⟨Wired.nil, Wired.nil⟩
theorem plays_hush : p.Plays hush := Wired.nil

theorem rig_mute : p.rig mute hush = p.bare := by
  have e : p.adjust mute = 0 := by
    funext t x
    unfold adjust push
    rw [show mute.x.count = 0 from rfl]
    simp
    rfl
  unfold rig setup
  rw [e, sub_zero, p.xi_hush]; rfl

theorem bare_env (u) : p.bare.env u = p.bare.envBase := by
  unfold Scene.env Doctrine.env
  apply add_eq_left.mpr
  unfold Scene.act
  funext t x
  simp [bare, Setup.bare, push, Scene.scaleWire, paint, Paint.basic]
  right
  simpa using j1_smul_at 0 (0 : Ground X) t x

variable {p b a}

namespace Ok

variable (h : p.Ok)
include h

theorem pos : 0 < p.P := zero_lt_one.trans_le h.long

theorem lo : 1000000 ≤ p.k := le_trans (by decide) h.hi

theorem mute_install : p.Install mute hush := ⟨h, p.fits_mute, p.plays_hush⟩

end Ok

/-! ## Setup laws -/

namespace Install

variable (h : p.Install b a)
include h

theorem hush_install : p.Install b hush := ⟨h.toOk, h.fits, p.plays_hush⟩

theorem timed : ∃ r > 0, (p.setup b a).Timed r := by
  have g := (h.fits.1.pad h.pos).and
    ((h.fits.2.pad h.pos).and (Wired.pad h.plays h.pos))
  obtain ⟨r, hr, ⟨hx, sx⟩, ⟨hc, sc⟩, ha, sa⟩ :=
    ((frequently_gt_nhds (0:ℝ)).and_eventually g).exists
  exact ⟨r, hr, hx, hc, ha, sx, sc, sa, h.fits.1.zero, h.fits.2.zero,
    Wired.zero h.plays, fun i t x => (h.fits.1.recv i).allow t x _ (not_not.mpr rfl)⟩

theorem adjustment : Profile p.k (p.adjust b) :=
  let ⟨_, hr, ht⟩ := h.timed
  (Profile.push (fun i => (h.fits.1.send i).profile.of_le le_top)
    ht.sendX h.pos hr _ _).clm Scene.targetL

theorem smooth : (p.setup b a).Smooth p.k where
  localS := h.sheet.sub h.adjustment
  recvX i := (h.fits.1.recv i).profile.of_le le_top
  sendX i := (h.fits.1.send i).profile.of_le le_top
  recvC i := (h.fits.2.recv i).profile.of_le le_top
  sendC i := (h.fits.2.send i).profile.of_le le_top
  recvA i := (Wired.recv h.plays i).profile.of_le le_top
  sendA i := (Wired.send h.plays i).profile.of_le le_top

theorem shape : Shape p.k (p.rig b a) :=
  let ⟨_, hr, ht⟩ := h.timed
  ⟨⟨h.smooth, Paint.basic_smooth _⟩, ⟨_, hr, ht, .zero, .zero⟩, h.pos⟩

theorem adjust_per : Function.Periodic (p.adjust b) p.P := by
  intro t
  funext x
  refine congrArg PDE.Ein.target (congrFun
    (push_congr (fun i => (h.fits.1.send i).periodic t) ?_) x)
  have e : slabNo p.P (t+p.P) = slabNo p.P t + 1 := by simpa using slabNo_add h.pos t 1
  funext i
  unfold senses
  rw [e, sample_shift]
  refine sample_congr (fun y _ x _ => ?_)
  rw [Int.cast_one, one_mul, (h.fits.1.recv i).periodic, h.period]

theorem periodic : (p.setup b a).Periodic p.P where
  span_pos := h.pos
  pos := h.pos
  reps := by simp [Setup.reps, setup, h.pos.ne']
  localS := h.sheet_period.sub h.adjust_per
  recvX i := (h.fits.1.recv i).periodic
  sendX i := (h.fits.1.send i).periodic
  recvC i := (h.fits.2.recv i).periodic
  sendC i := (h.fits.2.send i).periodic
  recvA i := (Wired.recv h.plays i).periodic
  sendA i := (Wired.send h.plays i).periodic

theorem valid : (p.setup b a).Valid p.P (p.xi a) := by
  rw [p.xi_eq b]
  obtain ⟨_, _, ht⟩ := h.timed
  obtain ⟨hp, hz⟩ := h.periodic.readA_valid ht h.period
  exact ⟨fun n => congrArg Neg.neg (hp n), fun n i hi => neg_eq_zero.mpr (hz n i hi)⟩

theorem station : Station (p.rig b a) p.u p.k p.P :=
  ⟨h.shape, ⟨h.periodic, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, h.valid⟩,
    h.regular, h.period, -p.ch.sgn, by cases p.ch <;> norm_num [mem_Icc], by rw [neg_neg]; rfl⟩

theorem locus : (p.setup b a).locus ⊆ p.Ω :=
  union_subset
    (iUnion_subset fun i => union_subset (union_subset (h.fits.1.recv i).sub
      (h.fits.2.recv i).sub) (Wired.recv h.plays i).sub)
    (iUnion_subset fun i => union_subset (union_subset (h.fits.1.send i).sub
      (h.fits.2.send i).sub) (Wired.send h.plays i).sub)

theorem sensors : (p.rig b a).sensors ⊆ p.Ω :=
  union_subset ((p.setup b a).sensors_subset.trans h.locus)
    (show footprint (0 : Ground G) ⊆ _ by simp [footprint_zero])

theorem senders : (p.rig b a).senders ⊆ p.Ω :=
  union_subset ((p.setup b a).senders_subset.trans h.locus)
    (show footprint (0 : Ground X) ⊆ _ by simp [footprint_zero])

theorem local_eq {z} (hx : sp z ∈ cube) (hz : z ∉ p.Ω) :
    (p.setup b a).localS.uncurry z = p.S.uncurry z := by
  have hs : footprint (p.adjust b) ⊆ p.Ω :=
    (footprint_of_zero (fun t x e => congrArg PDE.Ein.target e)).trans
      (footprint_push fun i => (h.fits.1.send i).sub)
  exact sub_eq_self.mpr ((eventually_zero_of_notMem_footprint hx (mt (@hs z) hz)).eq_of_nhds)

/-! ## Calibration -/

theorem base_first {t n} (ht : t ∈ first p.P n) (x) :
    (p.rig b a).envBase t x = p.bare.env p.u t x := by
  obtain ⟨r, hr, g⟩ := h.timed
  have hl : Late p.P r (p.adjust b) :=
    (Late.push g.sendX).of_zero (fun _ _ e => congrArg PDE.Ein.target e)
  have e : (p.setup b a).localS.uncurry =ᶠ[𝓝 (tx t x)] p.S.uncurry := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (hl.eventually_zero_of_first h.pos hr ht)] with y hy
    exact sub_eq_self.mpr (congrFun hy _)
  rw [p.bare_env]
  refine Prod.ext ?_ rfl
  have ez := j1_congr e
  rwa [← uncurry_j1, ← uncurry_j1, uncurry_tx, uncurry_tx] at ez

theorem czero : ((p.rig b a).signals p.u).c = 0 := by
  funext n i
  refine Eq.trans (sample_congr fun t ht x hx => ?_) sample_zero
  change b.c.recv i t x ⬝ᵥ orthodox.C ((p.rig b a).envBase t x, p.u.j1 t x) = 0
  rw [h.base_first ht]
  by_cases hz : b.c.recv i t x = 0
  · rw [hz, zero_dotProduct]
  have hg := h.gauge (tx t x) (h.sub ((h.fits.2.recv i).sub (tx_mem_footprint hx hz)))
  rw [uncurry_tx] at hg
  change _ ⬝ᵥ p.bare.C p.u t x = 0
  rw [hg, dotProduct_zero]

theorem environment : (p.rig b a).env p.u = p.bare.env p.u := by
  let s := p.rig b a
  let m := s.signals p.u
  have h₁ : s.setup.localS + s.actS m = p.S :=
    sub_add_cancel p.S (p.adjust b)
  have h₂ : s.actDell m = 0 := by funext; simp [s, rig, paint, Paint.basic, Scene.actDell, poke]
  have hz : m.a = 0 := p.output ..
  have h₃ : s.actStress m = 0 := by
    unfold Scene.actStress
    rw [hz, show m.c = 0 from h.czero]
    funext t x
    simp [push]
  funext t x
  rw [Scene.env, orthodox.env_components _ (h.shape.of_le (le_trans (by decide) h.lo)),
    h₁, h₂, h₃, add_zero, p.bare_env]
  rfl

theorem state : (p.rig b a).auxState p.u = p.bare.auxState p.u := by
  unfold Scene.auxState; rw [h.environment]

theorem constraint : (p.rig b a).C p.u = p.bare.C p.u := by
  unfold Scene.C Doctrine.Cfull
  rw [show orthodox.env (p.rig b a) p.u = _ from h.environment]

theorem gz (z) (hz : sp z ∈ p.K) : ((p.rig b a).C p.u).uncurry z = 0 :=
  h.constraint ▸ h.gauge z hz

theorem damped : (p.rig b a).Damped p.P p.u p.K := by
  unfold Scene.Damped
  rw [h.environment, h.constraint]
  exact h.damp

theorem desk {z} (hz : sp z ∈ p.K) : (p.rig b a).Desk p.ch p.u z :=
  ⟨h.shape.of_le (le_trans (by decide) h.lo), rfl,
    (h.regular.of_le (le_trans (by decide) h.lo)).cd.contDiffAt, h.good z hz⟩

theorem profile : Profile 100 ((p.rig b a).auxState p.u) :=
  ((h.shape.of_le (le_trans (by decide) h.lo)).env orthodox p.u).prodMk
    (h.regular.of_le (le_trans (by decide) h.lo)).j1

theorem gj {z} (hz : sp z ∈ p.K) : ((p.rig b a).C p.u).j1.uncurry z = 0 := by
  have c : ContDiffAt ℝ 1 ((p.rig b a).C p.u).uncurry z :=
    Reduced.C_cd (h.profile.cd.contDiffAt.of_le (by decide)) (h.good z hz)
  rw [uncurry_j1, j1_closure c (g := fun _ => 0) contDiffAt_const
    (h.thick z hz) (fun _ hy => h.gz _ hy)]
  exact Prod.ext rfl (funext fun _ => pd_zero)

theorem fz [WardAPI] (z) (hz : sp z ∈ p.K) : ((p.rig b a).F p.u).uncurry z = 0 := by
  rw [← NE_eq_zero (h.good z hz), (h.desk hz).ward,
    h.vac z hz, p.output, Scene.alloc_zero, zero_add]
  refine sub_eq_zero.mpr ?_
  exact Scene.B_eq_zero (h.gj hz) (fun _ hy _ => h.gz _ (h.sub (h.sensors (.inl hy))))

/-- Installing the two auxiliary channels adds the indicated delay to
each auxiliary equation, independently of allocator channels. -/
theorem aux (i : Aux) (w) :
    (p.rig b a).aux i p.u w = p.bare.aux i p.u w + (p.auxDelay b i).act w := by
  have e : (p.rig b a).auxDelay i p.u = p.auxDelay b i := by
    rw [Scene.auxDelay, h.state]
    cases i <;> rfl
  funext t x
  rw [Pi.add_apply, Pi.add_apply, Scene.aux, Scene.aux, e,
    act_nil (show (p.bare.auxDelay i p.u).count = 0 by cases i <;> rfl)]
  rw [Scene.auxLC, h.state, Pi.zero_apply, Pi.zero_apply, add_zero]
  rfl

end Install

namespace Ok

variable (h : p.Ok)
include h

theorem station : Station p.bare p.u p.k p.P :=
  p.rig_mute ▸ h.mute_install.station

theorem test (hz : Zone p.P p.Ω) (he : Eyes p.ch p.u p.P p.Ω) :
    TestBed p.bare p.ch p.u p.P p.Ω where
  toZone := hz
  toEyes := he
  state := p.rig_mute ▸ h.mute_install.profile
  echo := by
    intro t
    funext x
    rw [Scene.auxState, Scene.auxState, p.bare_env, h.station.period.envBase, periodic_j1 h.period]
  desk _ hy := p.rig_mute ▸ h.mute_install.desk (h.sub hy)
  vac _ hy := h.vac _ (h.sub hy)
  good _ hy := h.good _ (closure_minimal h.sub (h.compact.isClosed.preimage continuous_sp) hy)

end Ok

/-! ## Allocator delay for metric linearization -/

def loadA (p : House) (a : CordA) (w : Ground G) : Ground G :=
  push p.P a.count a.send (senses p.P a.recv w)

theorem action (p : House) (a : CordA) (w) :
    (p.aDelay a).act w = -invNE p.u (p.loadA a w) := by
  have e : (p.aDelay a).readings w = senses p.P a.recv w := by
    funext n i
    exact sample_congr (fun t _ x _ => dot_plain ..)
  funext t x
  rw [Delay.act, e]
  change ∑ i ∈ _, _ • emitA p.u (a.send i) t x = -(_ *ᵥ p.loadA a w t x)
  simp [emitA, loadA, push, invNE, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rfl

namespace Install

variable (h : p.Install b a)
include h

theorem change (w) (t x) :
    (p.rig b a).denv p.u w t x = (p.rig b hush).denv p.u w t x +
      Reduced.pulse 0 (p.loadA a w t x, 0) := by
  let s := p.rig b a
  let m := s.dsignals p.u w
  let r := p.rig b hush
  let n := r.dsignals p.u w
  have stress : s.actStress m = r.actStress n + (fun t x => (p.loadA a w t x, 0)) := by
    rw [r.actStress_no_alloc _ rfl]
    unfold Scene.actStress
    have e : m.a = senses p.P a.recv w := add_zero _
    have base : s.dlocalC p.u w = r.dlocalC p.u w := by
      have : s.envBase = r.envBase := rfl
      unfold Scene.dlocalC Doctrine.dlocalC
      rw [this]
    have ec : m.c = n.c := by
      change s.setup.readC (s.dlocalC p.u w) = _
      rw [base]
      rfl
    rw [e, ec]
    funext t x
    simp only [Pi.add_apply, Prod.mk_add_mk, zero_add, add_zero]
    rfl
  have Xeq : s.actS m = r.actS n := by
    unfold Scene.actS Scene.actX
    have : m.x = n.x := rfl
    rw [this]; rfl
  have deq : s.actDell m = r.actDell n := by
    unfold Scene.actDell
    have : m.scale = n.scale := rfl
    rw [this]; rfl
  have hs : Shape 1 s := h.shape.of_le (le_trans (by decide) h.lo)
  have hr : Shape 1 r := h.hush_install.shape.of_le (le_trans (by decide) h.lo)
  change s.act m t x = r.act n t x + _
  have eq (u : Reduced.LoadPair) : Reduced.pulse 0 u = (0, 0, u, 0) := rfl
  rw [hs.act_components, hr.act_components, eq, stress, Xeq, deq]
  simp only [Prod.mk_add_mk, add_zero]
  rfl

/-- Adding allocator channels adds this delay to the metric
linearization everywhere in the chamber. -/
theorem linear [Reduced.ReducedAPI] (w) (t x) (hx : x ∈ p.K) :
    (p.rig b a).dF p.u w t x = (p.rig b hush).dF p.u w t x + (p.aDelay a).act w t x := by
  let s := p.rig b a
  let r := p.rig b hush
  let v := p.loadA a w t x
  have e : s.state p.u t x = r.state p.u t x :=
    Prod.ext (congrFun (congrFun (h.environment.trans h.hush_install.environment.symm) t) x) rfl
  have e' : (s.denv p.u w t x, w.j2 t x) =
      (r.denv p.u w t x, w.j2 t x) + (Reduced.pulse 0 (v, 0), 0) :=
    Prod.ext (h.change w t x) (add_zero _).symm
  have g : Reduced.Good (r.state p.u t x).2.1.1 := by
    change Reduced.Good (p.u t x)
    simpa using h.good (tx t x) (by simpa)
  change fderiv ℝ Reduced.form.resid (s.state p.u t x)
    (s.denv p.u w t x, w.j2 t x) = _
  rw [e, e', map_add, Reduced.fderiv_resid_pulse g, map_zero,
    Reduced.loadT_dual, zero_sub, Matrix.mulVec_neg, p.action]
  rfl

end Install
end House

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB
