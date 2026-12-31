module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.CycleSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Swing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false
open scoped Accelerate FastAdditive FastGear

/-!
# Interfaces for the construction of stationary paths

`Studio` models the local (near one sphere) observations `read` on
stationary metrics and their linearization via `out`. By prescribing
poles this yields the desired frozen geometry.

At both inner horizon poles, the readings consist of:
* a nonaffinity test;
* the last two coordinates of the generator drift;
* the 2x2 gradient of that drift, with one entry adjusted so we
  prescribe the spin exactly.
Here the readings are left abstract.

`Equipped` records the path of spheres themselves, equipped with analytic
properties such as controllability solver seeds.

`Instrument` adds a retraction onto solutions and the ability to drive the
readings with particular tangent solutions. (Later we "play" this instrument,
producing exact solutions with prescribed geometry.)

Construction order:
* prepare an Equipped path (`Equip`);
* install the Studio there (`Static`);
* get tangents for control (C7, see `Amplify`);
* put together the Instrument (`Prepare`).
* Nonlinear stationary deformations given an Instrument (`Prescribe` etc.).
-/

open Drive Cyl

@[expose] public section

/-- Parameters (four north pole rates + south pole κ), in each case
specifying **changes** per unit amplitude. -/
abbrev Score := Rates × ℝ

/-- North rates given the plan, background rate and amplitude. -/
def planned (v : Rates) (κ μ : ℝ) : Rates :=
  ![κ, 0, 0, 0] + μ • v

def southern (w κ μ : ℝ) : ℝ := κ + μ * w

theorem planned_κ (v κ μ) : (planned v κ μ).κ = κ + μ * v.κ := rfl

theorem planned_b (v κ μ i) : (planned v κ μ).b i = μ * v.b i := by
  fin_cases i <;> simp [planned, Rates.b]

theorem planned_ω (v κ μ) : (planned v κ μ).ω = μ * v.ω := by simp [planned, Rates.ω]

/-- Plan as α→0: induce a source and sink, no further fine tuning. -/
def opening : Score := (![0, 1, 1, 0], 0)

/-- Condition to get separated north eigendirections near-coordinate. -/
structure Gap (v : Rates) (B : ℝ) : Prop where
  lo : 0 < v.b 0
  split : v.b 0 < v.b 1
  hi : v.b 1 < B
  spin : |v.ω| < 0.001 * (v.b 1 - v.b 0)

theorem Gap.scale {v B μ} (h : Gap v B) (κ) (pos : 0 < μ) :
    Gap (planned v κ μ) (B * μ) := by
  constructor <;> simp only [planned_b]
  · exact mul_pos pos h.lo
  · exact mul_lt_mul_of_pos_left h.split pos
  · rw [mul_comm B]; exact mul_lt_mul_of_pos_left h.hi pos
  · rw [planned_ω, abs_mul, abs_of_pos pos, ← mul_sub, mul_left_comm 0.001]
    exact mul_lt_mul_of_pos_left h.spin pos

/-- Readings. True is north. Last component stores columns. -/
abbrev Notes := Bool → ℝ × X 2 × (Fin 2 → X 2)

/-- The linearized readings, extracted from the linearized
nonaffinity test and drift. -/
def reply (w : Response) : Notes :=
  let f := w .inner
  let last (x : X 4) := x.tail.tail
  fun b =>
    let z := stereoPole b
    ((f z) 0, last (f z), fun i => last (pd i.succ f z))

/-- Desired changes: zero drift at each pole, southern pole drift gradient
(opportunely adjusted matrix) is minus that at the northern pole. -/
def tune (s : Score) : Notes :=
  let v := s.1
  let cols : Fin 2 → X 2 := ![![v.b 0, 0], ![-2 * v.ω, v.b 1]]
  fun b => (if b then v.κ else s.2, 0, poleSign b • cols)

def fundamental (κ : ℝ) : Notes := fun _ => (κ, 0, 0)

/-- To ensure seam generator dynamics, require first-order drift to ascend. -/
def Lyapunov (w : Response) : Prop :=
  ∃ φ : X 3 → ℝ,
    φ (stereoPole true) < φ (stereoPole false) ∧ COn ⊤ φ (shell 3) ∧
    (∀ b, fderiv ℝ φ (stereoPole b) = 0) ∧
    (∀ x ∈ shell 3, (1 - x 0 ^ 2) / 2 ≤ fderiv ℝ φ x (w .inner x).tail)

/-- To bring second horizon forward, require its radius derivative positive. -/
abbrev Raises (g h : Met) :=
  ∀ n ∈ shell 3, 0 < height .outer g h n

def InTune (read : Met → Notes) (g : Met) (κ μ : ℝ) (s : Score) : Prop :=
  Gap s.1 2 ∧ 0 < μ ∧ read g = fundamental κ + μ • tune s

open Filter Topology

/-- Stationary observation properties near a sphere at `x`:
* `output` is the linear test interface of `Drive`.
* `crest` is nearby validity of soft tests on both horizons.
* `peaks` are the tougher tests once we prescribe readings.
* Three first-order limits: linearization of `read`; `rise` to stay clear of
  the cap; `seam` (with extra control on the linearization) the remaining
  tests for a designated snapshot (the "seam" of a slow cycle). -/
structure Studio [Cut] {q : ℕ} (x : Canvas q) (k : ℝ)
    (read : Met → Notes) (out : Met → Response) : Prop where
  base : Base x.g
  output : Output x.g out
  smooth (h : Met) : Nice h → ∀ s, ∀ n ≠ 0, CAt 1 (out h s) n
  sphere : rims (toPair x.g) .outer = Passage.sphereH
  ref : read x.g = fundamental k
  cont : ∀ᶠ y in 𝓝 x, ContinuousAt (fun z : Canvas q => read z.g) y
  crest : ∀ᶠ p in 𝓝 (x, k), Crest (toPair p.1.g) p.2 ∧ Bright p.1.frame
  peaks : ∀ᶠ y in 𝓝 x, ∀ κ μ s, InTune read y.g κ μ s →
    ∀ n, TwinPeaks (toPair y.g) μ (planned s.1 κ μ) (southern s.2 κ μ) False n
  secant {a b : ℋ (Canvas q)} {h : Canvas q} {t : ℋ ℝ} :
    CvStep t a b x h →
    Cv (t⁻¹ • (read b.g - read a.g)) (reply (out h.g))
  rise {a b : ℋ (Canvas q)} {h : Canvas q} {t μ : ℋ ℝ} :
    CvStep t a b x h →
    Ev (rims (toPair a.g) .outer = Passage.sphereH) →
    Raises x.g h.g → Cv (μ / t) 0 →
    Ev (Raised (toPair b.g) μ)
  seam {b : ℋ (Canvas q)} {h : Canvas q} {μ : ℋ ℝ} {s : ℋ Score} {θ : X 3} {n : ℕ} :
    CvStep μ x b x h →
    Lyapunov (out h.g) →
    Passage.Swing (toPair x.g) (stereoPole true) θ (out h.g .outer θ).tail n →
    Ev (InTune read b.g k μ s) →
    Ev (TwinPeaks (toPair b.g) μ (planned s.1 k μ) (southern s.2 k μ) True n)

open Solve

/-- Top reserve, as needed for tangent construction. -/
def stock (n : ℕ) := fee (high n + 100)

/-- Prepared sphere path, including solver hypotheses. -/
structure Equipped [Cut] (n : ℕ) (cfg : Radial.Config) : Prop where
  room : Cut.M ≤ n
  slow : cfg.κmax ≤ Real.exp (-100)
  suitable : Radial.Suitable (stock n) cfg
  ok (t) : Radial.Global (stock n) (cfg.seed t)
  seed (t) (j) : 10000 ≤ j → j ≤ stock n → Seed j (cfg.seed t).frame
  freeze {t : ℋ ℝ} {s : ℝ} : Cv t s → Gear.Freeze (stock n) (cfg.seed t).frame (cfg.seed s).frame

abbrev thin {n : ℕ} : Canvas (high n) →L[ℝ] Canvas (fee n) :=
  Canvas.lower (by unfold high; omega)

def metricPart {p : ℕ} : Canvas p →ₗ[ℝ] Met where
  toFun h := h.g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Prepared for prescribing stationary solutions:
* paths `x` of backgrounds and `κ` of nominal rates;
* readings `read`, linear responses `out` (at each background);
* tangent spaces; retraction `r` based at those backgrounds;
* high harmonic control of the responses via tangents;
* control of the horizon position via `radial`;
* `swing` to get Escape at seam.
-/
structure Instrument [Cut] (n : ℕ) where
  x : ℝ → Canvas (high n)
  κ : ℝ → ℝ
  read : Met → Notes
  out : ℝ → Met → Response
  tangent : ℝ → Submodule ℝ (Canvas (high n))
  r : Input n → Canvas (fee n)
  radial : ℝ → Canvas (high n)
  cx : Continuous x
  cκ : Continuous κ
  pos (t) : 0 < κ t
  small : ∀ ε : ℝ, 0 < ε → ∃ t, κ t < ε
  studio (t) : Studio (thin (x t)) (κ t) read (out t)
  ref (t) : r (t, x t) = thin (x t)
  warm (t) : Warm r (t, x t)
  fixes {t : ℝ} {a b : ℋ (Input n)} {h : Canvas (high n)} {d : ℋ ℝ} :
    h ∈ tangent t → CvStep d a b (t, x t) (0, h) →
    CvStep d (r a) (r b) (thin (x t)) (thin h)
  drives (t) : Drives (out t) ((tangent t).map metricPart)
  cr : Continuous radial
  radial_ok (t) : radial t ∈ tangent t ∧
    out t (radial t).g = 0 ∧ Raises (x t).g (radial t).g
  swing : ∃ t θ w count, Passage.Swing (toPair (x t).g) (stereoPole true) θ w count

/-! ## Background and perturbations on a Canvas -/

namespace Canvas

variable {q : ℕ} (hq : 16 < q)
include hq

theorem freezes {a : ℋ (Canvas q)} {x : Canvas q} (c : Cv a x) :
    Gear.Freeze 12 a.frame x.frame :=
  freeze (q := 12) c (by exact_mod_cast hq)

theorem nice (x : Canvas q) : Nice x.g where
  reg := (freezes hq (a := x) cv_const).reg₀.fst.fst.2
  css _ ht := congrFun (x.css.fst.fst _ ht)
  symm := x.adm.2.2.1.1

theorem temporal {a : ℋ (Canvas q)} {x : Canvas q}
    (c : Cv a x) (hx : Red.Temp x.g) : Ev (Red.Temp a.g) := by
  refine Ev.forall_imp.mpr fun y hy => ?_
  obtain ⟨z, hz, cv⟩ := exists_cv_mem (isCompact_shell 4)
    (x := ang y) (hy.mono fun h => len_ang h)
  have nz := ne_zero_of_mem_shell hz
  have g : Cv (a.g (ang y)) (x.g z) := ((freezes hq c).fst.fst.frost z nz _ cv).val
  evt [hy, g.eventually (hx z nz).eventually] with h he
  have e := he ((a.nice hq).symm _)
  rw [ang, (a.nice hq).css _ (inv_pos.mpr (len_pos.mpr h))] at e
  exact e

end Canvas

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
