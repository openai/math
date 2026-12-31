module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Similarity.CycleSimilarity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereModeDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc

-- internal

/-!
# Angular response test (C7)

Test high angular modes in both horizons together. This file is the
interface for an elliptic horizon argument turning a Ricci response
into full high-mode controllability of the generator vector field and
its nonaffinity at a spherical solution.

Use physical punctured coordinates, with section at cylinder time zero.
`T` is the homothety vector (sign chosen to advance cylinder time).
Given a radial profile defining a horizon, `event` parametrizes the
section; `g(T,de)` on the section detects whether generator drift vanishes.
At generators fixed in angle, `Γ(T,T)^0 - sign` measures nonaffinity in the
stationary conformal representative.

Read `Boost` → `Drives` as: given a space `V` of allowed metric
variations, a certain positive test involving linearized Ricci
suffices to drive drift & rate jointly in all high modes. See
`DriveAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

namespace Drive
open Extensions

open Cyl MeasureTheory

def T (s : Side) (x : X 4) := s.sign • x

abbrev Profile := X 3 → ℝ

def round : Profile := fun _ => 0.25

def event (s : Side) (f : Profile) (n : X 3) :=
  X.cons s.sign (f n • ang n)

def sectionTarget (s : Side) (n : X 3) (w : X 4) :=
  w 0 • T s (event s round n) +
    fderiv ℝ (event s round) n w.tail

def scaleNorm (s : Side) (g : Met) (x : X 4) :=
  (g x).bil (T s x) (T s x)

def nullTest (s : Side) (g : Met) (f : Profile) (n : X 3) :=
  scaleNorm s g (event s f n)

def drag (s : Side) (g : Met) (f : Profile) (n v : X 3) :=
  let x := event s f n
  (g x).bil (T s x) (fderiv ℝ (event s f) n v)

def rateTest (s : Side) (g : Met) (f : Profile) (n : X 3) :=
  let x := event s f n
  (christ g x 0).bil (T s x) (T s x) - s.sign

def radial (s : Side) (g : Met) (n : X 3) :=
  fderiv ℝ (scaleNorm s g) (event s round n) (X.cons 0 (ang n))

/-- Variation in radius to maintain g(T,T)=0. -/
def height (s : Side) (g h : Met) (n : X 3) :=
  - nullTest s h round n / radial s g n

structure Nice (h : Met) : Prop where
  reg : ∀ x, x ≠ 0 → CAt 12 h x
  css : ∀ (t : ℝ), 0 < t → ∀ x, h (t • x) = h x
  symm : ∀ x, (h x).Symm

/-- Two rotationally symmetric horizon collars with stationary generators. -/
structure Base (g : Met) : Prop extends Nice g where
  temporal : ∀ x, x ≠ 0 → Temporal (g x)
  rot : ∀ A : Mat 3, Similarity 1 A → ∀ x : X 4, x 0 < 5 * len x.tail →
    Similarity.pullG A g x = g x
  nullTest : ∀ s n, n ≠ 0 → nullTest s g round n = 0
  drag : ∀ s n, n ≠ 0 → ∀ v, drag s g round n v = 0
  rate : ∀ s, ∃ k, ∀ n, n ≠ 0 → rateTest s g round n = k
  radial : ∀ s n, n ≠ 0 → radial s g n ≠ 0

/-- Vanishing first variations of drift and rate. -/
structure Silent (g h : Met) : Prop where
  nullTest : ∀ s n, n ≠ 0 → HasDerivAt (fun a : ℝ =>
    nullTest s (g + a • h) (round + a • height s g h) n) 0 0
  drag : ∀ s n, n ≠ 0 → ∀ v, HasDerivAt (fun a : ℝ =>
    drag s (g + a • h) (round + a • height s g h) n v) 0 0
  rate : ∀ s n, n ≠ 0 → HasDerivAt (fun a : ℝ =>
    rateTest s (g + a • h) (round + a • height s g h) n) 0 0

abbrev Response := Side → X 3 → X 4

/-- Test of drift & rate: linear equivariant response whose vanishing
suffices for silence. Provides flexibility in exactly how to detect rate
(important away from equilibria). -/
structure Output (g : Met) (out : Met → Response) : Prop where
  field : ∀ h, Nice h → ∀ s, Spin.IsField (out h s)
  silent : ∀ h, Nice h → out h = 0 → Silent g h
  equivariant : ∀ h, Nice h → ∀ q ∈ shell 4, ∀ s,
    out (Similarity.pullG (Similarity.R q) h) s = Spin.orbit q (out h s)
  add : ∀ h h', Nice h → Nice h' → out (h+h') = out h + out h'
  smul : ∀ h, Nice h → ∀ a : ℝ, out (a • h) = a • out h

def total (f : Side → X 3 → ℝ) :=
  (∫ n, f .inner n ∂area 3) + ∫ n, f .outer n ∂area 3

def power (W : Response) := total fun s n => len (W s n)^2

def pairing (W : Response) (f : Met) := total fun s n =>
  let x := event s round n
  (f x).bil (T s x) (sectionTarget s n (W s n))

def smallOn (k : ℕ) (m size : ℝ) (f : Met) : Prop :=
  ∀ w : List (Fin 4), w.length ≤ k →
    total (fun s n => ‖pds w f (event s round n)‖^2) ≤ (m ^ w.length * size)^2

/-- Raw conjugation integral, no normalization needed. -/
def avg (L : Response → Met) (W : Response) : Met :=
  fun x => ∫ q,
    Similarity.pullG (Similarity.R q) (L fun s => Spin.orbit (Spin.conj q) (W s)) x
    ∂area 4

/-- High-mode test. `V` is the space of allowed metric variations.
Feed a field W on both sections into L; output a metric variation
with controlled size & Ricci response on the sections. L needn't
respect rotations; its conjugation-average must produce variations in V.
Use a global linear extension to avoid dependent typing on `L`. -/
def Boost (g : Met) (V : Submodule ℝ Met) : Prop :=
  ∃ c > (0:ℝ), ∀ ε > (0:ℝ), ∃ M, ∀ m : ℕ, M ≤ m →
    ∃ L : Response →ₗ[ℝ] Met, ∀ W : Response, (∀ s, Spin.Mode m (W s)) →
      Nice (L W) ∧ avg L W ∈ V ∧
      (power W = 1 →
        smallOn 2 m ε (L W) ∧
        smallOn 1 m (ε*m) (dRic g (L W)) ∧
        c ≤ pairing W (dRic g (L W)))

/-- Desired conclusion. -/
def Drives (out : Met → Response) (V : Submodule ℝ Met) : Prop :=
  ∃ M, ∀ W : Response, (∀ s, W s ∈ Spin.high M) → ∃ h ∈ V, out h = W

/-! ## Basic lemmas -/

open Similarity

variable {g h : Met} {A : Mat 3}

theorem event_ne_zero (s : Side) (f : Profile) (n) : event s f n ≠ 0 := /-impl-/ by
  intro e
  have := congrFun e 0
  cases s <;> simp [event, Side.sign] at this

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.radial_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {f : E → F}
    (h : ∀ r : ℝ, 0 < r → f (r • x) = f x) :
    fderiv ℝ f x x = 0 := /-impl-/ by
  by_cases d : DifferentiableAt ℝ f x
  · refine (d.along_line x).unique ((hasDerivAt_const 0 (f x)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht
    simpa [add_smul] using h (1+t) (by linarith)
  rw [fderiv_zero_of_not_differentiableAt d, zero_apply]

theorem Nice.plus (a : Nice g) (b : Nice h) : Nice (g+h) := /-impl-/ by
  exact
    ⟨fun _ hx => (a.reg _ hx).add (b.reg _ hx),
     fun t ht x => by simp [a.css _ ht, b.css _ ht],
     fun _ => (a.symm _).add (b.symm _)⟩

theorem Nice.scale (a : Nice g) (c : ℝ) : Nice (c • g) := /-impl-/ by
  exact
    ⟨fun _ hx => contDiffAt_const.smul (a.reg _ hx),
     fun t ht x => by simp [a.css _ ht],
     fun _ => (a.symm _).smul _⟩

theorem Nice.pull {c : ℝ} (ha : Similarity c A) (hg : Nice g) :
    Nice (pullG A g) := /-impl-/ {
  reg x hx := by
    have nx : (P A).mv x ≠ 0 := by
      intro e
      apply hx
      rw [← Mat.inv_mv_mv ha.det_p x, e, Mat.mv_zero]
    exact CAt.pull (ContDiffAt.comp (f := (P A).mv) x (hg.reg _ nx)
      (P A).clm.contDiff.contDiffAt) contDiffAt_const
  symm _ := (hg.symm _).pull _
  css t ht x := by simp [pullG, hg.css _ ht] }

theorem round_belt (s : Side) {n : X 3} (hn : n ≠ 0) :
    event s round n 0 < 5 * len (event s round n).tail := /-impl-/ by
  rw [event, X.cons_zero, X.tail_cons, len_smul, round, len_ang hn]
  cases s <;> norm_num [Side.sign]

-- begin internal

private def quarter : Mat 3 := ![axis (X 3) 0, -axis (X 3) 2, axis (X 3) 1]

private theorem q_mv (v : X 3) : quarter.mv v = ![v 0, -v 2, v 1] := by
  funext i
  change quarter i ⬝ᵥ v = _
  fin_cases i <;> simp [quarter]

private theorem q_rot : Similarity 1 quarter := by
  refine ⟨zero_lt_one, fun v => ?_⟩
  rw [q_mv, one_mul]
  simp [len, Fin.sum_univ_succ, add_comm]

private theorem q₂ : (P quarter).mv (axis _ 2) = axis _ 3 := by
  rw [P_mv, q_mv]
  funext i
  fin_cases i <;> first | rfl | exact neg_zero

private theorem q₃ : (P quarter).mv (axis _ 3) = -axis _ 2 := by
  rw [P_mv, q_mv]
  funext i
  fin_cases i <;> first | rfl | exact neg_zero.symm

-- end internal

/-- Quarter-turn forces the angular block at poles to be scalar. -/
theorem Base.pole_isotropic (hg : Base g) (s : Side) (b : Bool) :
    g (event s round (stereoPole b)) 2 2 = g (event s round (stereoPole b)) 3 3 ∧
      g (event s round (stereoPole b)) 2 3 = 0 := /-impl-/ by
  let x := event s round (stereoPole b)
  have fix : (P quarter).mv x = x := by
    have e : quarter.mv (stereoPole b) = stereoPole b := by
      rw [q_mv]; funext i; fin_cases i <;> first | rfl | exact neg_zero
    simp [x, event, P_mv, ang_of_mem (stereoPole_mem b), e]
  have eq := hg.rot _ q_rot x
    (round_belt _ (ne_zero_of_mem_shell (stereoPole_mem b)))
  rw [pullG, fix] at eq
  have h i j : g x i j =
      (g x).bil ((P quarter).mv (axis _ i)) ((P quarter).mv (axis _ j)) := by
    rw [← Mat.pull_bil, eq, Mat.bil_axis_axis]
  constructor
  · rw [h, q₂, Mat.bil_axis_axis]
  · have e := h 2 3
    rw [q₂, q₃, Mat.bil_neg_right, Mat.bil_axis_axis, hg.symm x 3 2] at e
    exact eq_zero_of_neg_eq e.symm

end Drive

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
