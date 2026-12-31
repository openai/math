module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Statement
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky
public import Mathlib

/-!
# Focusing by vacuum waves using just the finite cover from the packed atlas
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Observation

open SmoothBranching Set Filter MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

/-- A finite cover in volume coordinates. The smaller concentric balls
cover the spatial manifold and determine where convergence is tested. -/
class Cover (Y : Mfd 3) where
  reg : Reg Y ∞
  det : Atlas.Volume Y
  count : ℕ
  radius : ℝ
  radius_pos : 0 < radius
  center : Fin count → V 3
  anchor : Fin count → Y
  patch : Fin count → OpenPartialHomeomorph Y (V 3)
  patch_eq (i) : patch i = Y.chart (anchor i)
  target (i) : (patch i).target = Metric.ball (center i) radius
  pref : Y → Fin count
  pref_eq (p) : patch (pref p) = Y.chart p
  pref_small (p) : Y.chart p p ∈ Metric.ball (center (pref p)) (radius / 4)
  /-- The momentum cutoff is uniform under changes of panel. -/
  change_bound : ∃ C : ℝ, 0 < C ∧ ∀ (i j : Fin count) (x : V 3),
    x ∈ (patch i).target → (patch i).symm x ∈ (patch j).source →
      let J : Mat 3 3 := Matrix.of fun b a => pd a (patch j ∘ (patch i).symm) x b
      ∀ v : V 3, √(∑ k, ((Jᵀ *ᵥ v) k) ^ 2) ≤ C * √(∑ k, (v k) ^ 2)

abbrev Patch (Y : Mfd 3) [Cover Y] := Fin (Cover.count Y)

variable {Y : Mfd 3} [Cover Y]

/-- Closed coordinate disk, r in units of the chart radius. -/
def closedDisk (i : Patch Y) (r : ℝ) : Set (V 3) :=
  Metric.closedBall (Cover.center i) (r * Cover.radius Y)

open Cover

def panel (i : Patch Y) : OpenPartialHomeomorph (ℝ × Y) (V 4) :=
  prodChart line Y (line.chart 0) (patch i)

def box (i : Patch Y) : Set (V 4) := plank (patch i).target

def core (i : Patch Y) : Set (V 4) := plank (closedDisk i (1 / 4))

def formula (g : MetricField Y) (i : Patch Y) : V 4 → Mat 4 4 :=
  (Stage Y).inChart g (panel i)

/-- Smooth symmetric two-tensor; on-slab, Lorentzian metric with
spacelike level slices. -/
structure OnStage (g : MetricField Y) : Prop where
  cd {i z} : sp z ∈ (patch i).target → ContDiffAt ℝ ∞ (formula g i) z
  symm {i z} : sp z ∈ (patch i).target → (formula g i z).IsSymm
  sliced {i z} : z ∈ box i → Sliced (formula g i z)

structure Vacuum (g : MetricField Y) : Prop extends OnStage g where
  zero {i z} : z ∈ box i → Coord.ricci (formula g i) z = 0

/-- Initial data unchanged off D. -/
def SameOutside (D : Set Y) (g g' : MetricField Y) : Prop :=
  ∀ (i : Patch Y), ∀ x ∈ (patch i).target, (patch i).symm x ∉ D →
    Coord.sliceData (formula g' i) 0 x = Coord.sliceData (formula g i) 0 x

/-- Density seen in panel coordinates (so input p is also
in panel coordinates). -/
def distribution (f : Density Y) (i : Patch Y) (z : V 4) (p : V 3) : ℝ :=
  let y := (panel i).symm z
  f y ((jac Y (flat 3) (patch i) y.2)ᵀ *ᵥ p)

structure Gas (g : MetricField Y) (f : Density Y) : Prop where
  cd {i z} : sp z ∈ (patch i).target → ContDiffAt ℝ ∞ (formula g i) z
  sliced {i z} : sp z ∈ (patch i).target → Sliced (formula g i z)
  cd_f {i z} : sp z ∈ (patch i).target → ∀ p,
    ContDiffAt ℝ ∞ (Function.uncurry (distribution f i)) (z, p)
  band : ∃ b B : ℝ, 0 < b ∧ ∀ (i z p), sp z ∈ (patch i).target →
    distribution f i z p ≠ 0 → ‖p‖ ∈ Icc b B
  nonneg {i z} : z ∈ box i → ∀ p, 0 ≤ distribution f i z p
  carries {i z} : z ∈ box i → Carries (formula g i) (distribution f i) z
  einstein {i z} : z ∈ box i →
    Coord.einstein (formula g i) z = stress (formula g i z) (distribution f i z)

open Optic

def Inside (i : Patch Y) (x : StateOn Y) : Prop := x.event ∈ (panel i).source

/-- Event and frame in panel coordinates. Used inside the panel. -/
def see (i : Patch Y) (x : StateOn Y) : State :=
  (panel i x.event, jac (Stage Y) (flat 4) (panel i) x.event * x.F)

/-- Inverse of `see`, inside. -/
def here (i : Patch Y) (z : State) : StateOn Y :=
  ⟨(panel i).symm z.1, jac (flat 4) (Stage Y) (panel i).symm z.1 * z.2⟩

/-- A null geodesic with parallel frame, parametrized by slice time
(column 0 is the tangent per unit affine parameter). -/
structure Ray (g : MetricField Y) (s : Set ℝ) (r : ℝ → StateOn Y) : Prop where
  level_eq : ∀ t ∈ s, level (r t) = t
  valid : ∀ t ∈ s, IsFrame (g (r t).event) (r t).F
  cont : ContinuousOn (fun t => (r t).event) s
  ode (i : Patch Y) : ∀ t ∈ s, Inside i (r t) →
    HasDerivWithinAt (see i ∘ r) (field (formula g i) (see i (r t))) s t
/-- The beam equations on the full closed band. Only values on
the band matter. -/
structure Shoots (g : MetricField Y) (x : StateOn Y) (u : Pencil Y) : Prop where
  level_mem : level x ∈ band
  start : u.r (level x) = x
  affine_zero : u.affine (level x) = 0
  D_zero : u.D (level x) = 0
  P_one : u.P (level x) = 1
  ray : Ray g band u.r
  clock : Rate band u.affine (tick ∘ u.r)
  jacobi : Jacobi band (tick ∘ u.r) (tide g ∘ u.r) u.D u.P

/-- One step of upper Cholesky factorization for the spatial metric. -/
def extend {n : ℕ} (next : Mat n n → Mat n n) (A : Mat (n + 1) (n + 1)) :
    Mat (n + 1) (n + 1) :=
  let row := fun i => A 0 i / √(A 0 0)
  let rest := next (Matrix.of fun i j => A i.succ j.succ - row i.succ * row j.succ)
  Matrix.of (Fin.cases row fun i => Fin.cases 0 (rest i))

/-- Use the same orthonormal coframe convention to launch the two beams. -/
def mounted (g F : Mat 4 4) : Mat 4 4 :=
  let c := extend (extend (extend (fun _ => 0))) (sliceMetric g)
  let frame : Mat 4 4 := Matrix.of (Fin.cons (Pi.single 0 (sliceLapse g))
    (fun i => tx ((c *ᵥ sliceShift g) i) (c i)))
  frame⁻¹ * F

/-- Match launches in a panel by using the same event and same
internal null frame. -/
def launch (g : MetricField Y) (i : Patch Y) (x : X) (F : Mat 4 4) : StateOn Y :=
  here i (x, mounted (formula g i x) F)

/-- The finite-accuracy tests for a matched pair of beams. -/
structure Comparison (g : MetricField Y) (u v : Pencil Y) (h : ℝ) (k : ℕ) : Prop where
  clock {s t} : Paired u v s t → |v.affine t - u.affine s| ≤ tol k
  track {s t} : Paired u v s t → ∀ i : Patch Y, Inside i (u.r s) →
    (see i (u.r s)).1 ∈ core i →
    Inside i (v.r t) ∧ ‖see i (v.r t) - see i (u.r s)‖ ≤ tol k
  displacement {s t} : Paired u v s t → ‖v.D t - u.D s‖ ≤ tol k
  expansion {s t} : Paired u v s t → tol k ≤ |u.det s| →
    v.det t ≠ 0 ∧ |v.expansion t - u.expansion s| ≤ tol k
  shear {s t} : Paired u v s t → tol k ≤ |u.det s| →
    ∀ t' ∈ band, ∀ δ ∈ Icc (tol k) (1 / 8),
      v.affine t' - v.affine t = h ^ (1 - δ) →
      (∀ l ∈ uIcc t t', v.det l ≠ 0) ∧
        |v.shearAvg t t' - (u.shearSq s + focusing g (u.r s))| ≤ tol k
  conjugacy {s₀ s₁ t₀ t₁} :
    Paired u v s₀ t₀ → Paired u v s₁ t₁ → tol k ≤ |u.det s₀| → tol k ≤ |u.det s₁| →
    count v.D (uIcc t₀ t₁) = count u.D (uIcc s₀ s₁)

/-- Beams from every event with arbitrary normalized frame.
Well-definedness for the tests. -/
structure Sweeps (g : MetricField Y) : Prop where
  ray (x : StateOn Y) : level x ∈ band → IsFrame (g x.event) x.F → ∃ u, Shoots g x u
  launchable {i : Patch Y} {x F} : x ∈ core i → IsFrame (eta 4) F →
    ∃ u, Shoots g (launch g i x F) u
  affine {x u} : Shoots g x u → StrictMonoOn u.affine band ∨ StrictAntiOn u.affine band
  finite {x u} : Shoots g x u → (zeros u.D band).Finite

/-- Optical agreement test: simultaneously on a bounded launch
family (in panel coordinates and slice coframes). -/
structure Agrees (g a : MetricField Y) (h : ℝ) (k : ℕ) : Prop where
  background : Sweeps g
  actual : Sweeps a
  compare (i : Patch Y) (x : X) (F : Mat 4 4) :
    x ∈ core i → IsFrame (eta 4) F → ‖F‖ ≤ k →
    ∀ u v, Shoots g (launch g i x F) u → Shoots a (launch a i x F) v →
      Comparison g u v h k

/-- Joint vacuum-wave realization: metric convergence, initial-data
localization and all optical conclusions. -/
structure Realization (g : MetricField Y) (D : Set Y)
    (h : ℕ → ℝ) (g' : ℕ → MetricField Y) : Prop where
  pos (n) : 0 < h n
  to_zero : Tendsto h atTop (𝓝 0)
  vacuum (n) : Vacuum (g' n)
  initial (n) : SameOutside D g (g' n)
  uniform (i : Patch Y) :
    TendstoUniformlyOn (fun n => formula (g' n) i) (formula g i) atTop (core i)
  weak (i : Patch Y) (a b c : Fin 4) :
    WeakZero (core i) fun n z => pd a (formula (g' n) i - formula g i) z b c
  wavelength (i : Patch Y) :
    AtWavelength (core i) h (fun n => formula (g' n) i - formula g i)
  optics (k : ℕ) : ∀ᶠ n in atTop, Agrees g (g' n) (h n) k


section

variable {Z : Mfd 3} [p : Pack Z]

-- The cutoffs and extended coordinate changes used in the construction
-- play no role in the tests on the closed slab.
@[instance_reducible] private def coverOfPack (Z : Mfd 3) [q : Pack Z] : Cover Z where
  reg := q.reg
  det := q.det
  count := q.count
  radius := q.radius
  radius_pos := q.radius_pos
  center := q.center
  anchor := q.anchor
  patch := q.patch
  patch_eq := q.patch_eq
  target := q.target
  pref := q.pref
  pref_eq := q.pref_eq
  pref_small := q.pref_small
  change_bound := ⟨1.01, by norm_num, fun i j x hx hy v =>
    q.change_le (i := i) (j := j) (x := x) hx hy v⟩

attribute [local instance] coverOfPack

private lemma shoots_iff {g : MetricField Z} {x : StateOn Z} {u : Pencil Z} :
    Shoots g x u ↔ Optic.Shoots g x u := by
  constructor <;> rintro ⟨a, b, c, d, e, ⟨l, v, h, r⟩, f, k⟩ <;>
    exact ⟨a, b, c, d, e, ⟨l, v, h, r⟩, f, k⟩

private lemma sweeps {g : MetricField Z} (h : Optic.Sweeps g) : Sweeps g := by
  refine ⟨fun x hx hf => ?_, ?_, fun h₁ => h.affine (shoots_iff.mp h₁), fun h₂ => h.finite (shoots_iff.mp h₂)⟩
  · obtain ⟨u, hu⟩ := h.ray x hx hf
    exact ⟨u, shoots_iff.mpr hu⟩
  · intro i x F hx hf
    obtain ⟨u, hu⟩ := h.launchable (i := i) hx hf
    exact ⟨u, shoots_iff.mpr hu⟩

private lemma agrees {g a : MetricField Z} {h : ℝ} {k : ℕ} (ha : Optic.Agrees g a h k) :
    Agrees g a h k := by
  refine ⟨sweeps ha.background, sweeps ha.actual, ?_⟩
  intro i x F hx hf hF u v hu hv
  obtain ⟨clock, track, disp, exp, shear, conj⟩ :=
    ha.compare i x F hx hf hF u v (shoots_iff.mp hu) (shoots_iff.mp hv)
  exact ⟨clock, track, disp, exp, shear, conj⟩

end

/-- Every smooth massless Einstein–Vlasov background on the slab, with
the stated momentum cutoffs, admits vacuum approximations on that same
slab. The beam tests include conjugate points counted with multiplicity. -/
theorem vacuumWaveFocusing :
    ∀ (M : Mfd 3) [CompactSpace M], Reg M ∞ → Atlas.Oriented M →
      ∃ c : Atlas.Change M, c.SameStructure ∧ ∃ _ : Cover c.on,
        ∀ {g : MetricField c.on} {f : Density c.on}, Gas g f →
          ∀ {D : Set c.on}, IsOpen D → fuel f ⊆ D → ∃ h g', Realization g D h g' := by
  intro M compact reg oriented
  obtain ⟨c, hs, p, focus⟩ := focusing_by_vacuum_waves M reg oriented
  let _ : Cover c.on := coverOfPack c.on
  refine ⟨c, hs, coverOfPack c.on, ?_⟩
  intro g f hg D hd hf
  obtain ⟨h, a, hr⟩ := focus (g := g) (f := f)
    ⟨hg.cd, hg.sliced, hg.cd_f, hg.band, hg.nonneg, hg.carries, hg.einstein⟩ hd hf
  refine ⟨h, a, hr.pos, hr.to_zero, fun n => ?_, hr.initial, hr.uniform, hr.weak,
    hr.wavelength, fun k => (hr.optics k).mono fun _ ho => agrees ho⟩
  obtain ⟨⟨cd, symm, sliced⟩, zero⟩ := hr.vacuum n
  exact ⟨⟨cd, symm, sliced⟩, zero⟩

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Observation
