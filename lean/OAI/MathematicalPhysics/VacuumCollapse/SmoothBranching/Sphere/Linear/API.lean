module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Grid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage.Matched
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.SteerLayer

/-!
# Spherical linear response: statements

The two uses of the radial linear solver at a spherical seed
(V.C6; Ab, Xb) are density and steering. This file fixes their
interfaces, including the *local* estimates in the steering case.

* `ModeAPI`: exact inversion against one temporal mode, angular
  polynomial, vanishing near axis, conserved. We state this in
  Cartesian variables, with the same operator and launch conventions
  as used in the spacetime retraction.
* `DensityAPI`: physical linear density; the deduction also uses a
  local construction at the axis, and approximation.
* `TangentAPI`: produce tangents compensating a direct launch source,
  with the layer estimates up to each horizon needed in angular steering.

All three specialize to shot parameter `m=0`, the double. This suffices:
the steering uses expansions at the double, and density after deformation
is by openness rather than a two-root version of the radial solver.

No quantitative smallness threshold on ε. Crucially we can choose it
*before* angular degrees or temporal frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Cyl Render Damping

/-! ## Common definitions -/

/-- True region with a margin, used in the linear equations. -/
def lease : Set (V 4) := region (cut 0.209)

/-- Hypotheses on a single seed. -/
structure BaseShot (n : ℕ) (S : Stage) : Prop where
  valid : S.Valid n
  m : S.m = 0
  matched : S.Matched
  gentle : Gentle n S.g

/-- Cartesian rotation-pullback orbit, for physical covariant fields. -/
def orbit (h : V 4 → M) (x : V 4) (g : SO) : M :=
  pull (h (SO.spin g *ᵥ x)) (SO.spin g)

open _root_.Matrix in
/-- Convert to physical covariant and trace-reverse. -/
@[no_expose] def paint (g : Tensor) (x : V 4) : EAlg.Ten ℝ →L[ℝ] M :=
  clm (fun v => (rad x ^ 2)⁻¹ •
    EAlg.mat (EAlg.rev (g x) ((EAlg.raise (g x))⁻¹ *ᵥ v))) {
    map_add := by intros; rw [mulVec_add, EAlg.rev_add, map_add, smul_add]
    map_smul := by intros; rw [mulVec_smul, EAlg.rev_smul, map_smul, smul_comm] }

lemma paint_apply (g x v) :
    paint g x v =
      (rad x ^ 2)⁻¹ • EAlg.mat (EAlg.rev (g x) ((EAlg.raise (g x))⁻¹ *ᵥ v)) := by rfl

def painted (S : Stage) (T : Tensor) (x : V 4) : M := paint S.g x (T x)

/-- Orbit poly for launches (simultaneous spatial rotations). -/
def LaunchPoly (m : ℕ) (F : Launch) : Prop :=
  ∀ x p, APoly m (fun g : SO => F (g.1 *ᵥ x) (g.1 *ᵥ p))

/-! ## Mode statements -/

/-- Class of right hand sides for the linearized Einstein equation;
divergence and angular degree tests are on a slightly larger region.
Angular degree is for pulled physical components. -/
structure Source (k m : ℕ) (w : ℝ) (S : Stage) (T : Duo Tensor) : Prop where
  cd : ∀ i, IsCd k (T i)
  wave : Wave w T
  cons : ∀ i, ∀ x ∈ lease, divert S.g (T i) x = 0
  poly : ∀ i, ∀ x ∈ lease, APoly m (orbit (painted S (T i)) x)

/-- Variation of the seed in a temporal mode. -/
structure ModeSeed (k : ℕ) (w : ℝ) (H : Duo Seed) : Prop where
  cd : ∀ i, IsCd k (H i).1
  phase : ∀ i, Gas.IsPhase 1 k (H i).2
  wave : Wave w H

/-- Also respecting angular degree and support.
Vanishing in the cap is only required on the metric variation. -/
structure PolySeed (k m : ℕ) (w : ℝ) (H : Duo Seed) : Prop
    extends ModeSeed k w H where
  poly : ∀ i x, APoly m (orbit (met (H i).1) x)
  support : ∀ i x, x ∉ lease → (H i).1 x = 0
  launch_poly : ∀ i, LaunchPoly m (H i).2

class ModeAPI : Prop where
  /-- Spherical linear solve, after removing a neighborhood of the axis. -/
  mode (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ ε₀ > (0 : ℝ),
    ∀ S : Stage, S.ε ≤ ε₀ → BaseShot n S →
    ∀ m w T, Source (1000 + k) m w S T →
    (∃ r > (0 : ℝ), ∀ i u, rad (sp u) < r → T i (ofI u) = 0) →
    ∃ H, ModeSeed k w H ∧
      ∀ i, Cap (cut 0.206) (stressLin S.seed (H i) - T i)

class DensityAPI : Prop where
  /-- Physical linear density, including the axis. -/
  density : ∀ᶠ n : ℕ in atTop, ∃ ε₀ > (0 : ℝ),
    ∀ S : Stage, S.ε ≤ ε₀ → BaseShot n S →
      PhysicalDense (gasMode (cut 0.206)) 1 S.seed

/-! ## Steering statements

The direct source comes from a probe launched in addition to the background:
a root variation Fd and/or a brightness variation D (not required to come from
a root variation). The direct source is the stress change with the metric held
fixed. Output gives a variation including Fd, tangent when taken together
with D. We use Fd for E and D for I.

Both the input and output root variations are kept zero in a certain
area, to allow disjoint I probes there.

By "early" we mean in the radial evolution from the past axis to the future.
When the source is small through an early region reaching the edge of
a thin layer, the output has estimates in that layer.

All statements below about smooth families are local at the primary
parameter. The estimates are only at the base primary parameter itself.
-/

open Steer.Layer

def ProbeArea (S : Stage) (x p : V 3) : Prop :=
  S.OnBand (Ioo 0 0.1) x p

def combined (S : Stage) (Fd D : Launch) : Launch :=
  (2 : ℝ) • (S.launch * Fd) + D

def direct (S : Stage) (Fd D : Launch) (x : V 4) : M :=
  Gas.tensor (met S.g x) (Gas.phys (Gas.light S.g (combined S Fd D)) x)

/-- Panel components in unit-angular frame at chart time zero. -/
def field (P : Panel) (T : V 4 → M) : Field :=
  fun y g => pull (T (P.atFrame (0,y) g)) (P.frame (0,y) g)

abbrev fieldI (S : Stage) := field S.I
abbrev fieldE (S : Stage) := field S.E

def metricI (S : Stage) (h : Tensor) : Field :=
  fun y g => (S.aI (0,y))⁻¹ • fieldI S (met h) y g

def metricE (S : Stage) (h : Tensor) : Field :=
  fun x g => (S.aE (0,x))⁻¹ • fieldE S (met h) x g

def EarlyI (S : Stage) (T : V 4 → M) (b P : ℝ) : Prop :=
  ∀ y ≤ b, ∀ g, ‖fieldI S T y g‖ ≤ P

def EarlyE (S : Stage) (T : V 4 → M) (b P : ℝ) : Prop :=
  EarlyI S T (S.Y - (S.Y - S.c)/4) P ∧
  ∀ x ∈ Icc b ((S.Y - S.c)/2), ∀ g, ‖fieldE S T x g‖ ≤ P

/-- Polynomial at launch, checked by labels; zero off the label chart. -/
def LabPoly (m : ℕ) (S : Stage) (B : Launch) : Prop :=
  (∀ s e, APoly m (fun g => Function.uncurry B (S.lab s g e))) ∧
  ∀ x p, ¬ S.OnBand univ x p → B x p = 0

structure Input (k : ℕ) (S : ℝ → Stage) (p₀ : ℝ) (m : ℕ) (Fd D : ℝ → Launch) : Prop where
  phaseFd : PhaseAt 1 k Fd p₀
  phaseD : PhaseAt 2 k D p₀
  area : ∀ᶠ p in 𝓝 p₀, ∀ x v, ProbeArea (S p) x v → Fd p x v = 0
  poly : ∀ᶠ p in 𝓝 p₀, LabPoly m (S p) (combined (S p) (Fd p) (D p))
  early : ∀ᶠ p in 𝓝 p₀, EarlyI (S p) (direct (S p) (Fd p) (D p)) ((S p).height 0.09) 0

def Tangent (S : Stage) (H : Seed) (D : Launch) : Prop :=
  Cap (cut 0.206) (stressLin S.seed H - Gas.stressField S.g D)

/-- Angular and gauge conditions right at a horizon. -/
def AtMark (m : ℕ) (h : Field) (y : ℝ) : Prop :=
  APoly m (response h y) ∧ ∀ g i, h y g i 1 = 0

structure Layers (S : Stage) (C r : ℝ) (T : V 4 → M) (h : Tensor) : Prop where
  layerI : ∀ l ∈ Ioc 0 r, ∀ P ≥ 0, EarlyI S T (S.c - l) P →
    LayerGauge (-1) S.c l (1-S.shot.κ) C P (fieldI S T) (metricI S h)
  layerE : ∀ l ∈ Ioc 0 r, ∀ P ≥ 0, EarlyE S T l P →
    LayerGauge 1 0 l 1 C P (fieldE S T) (metricE S h)

structure Output (k : ℕ) (S : ℝ → Stage) (p₀ : ℝ) (m : ℕ)
    (C r : ℝ) (Fd D : ℝ → Launch) (H : ℝ → Seed) : Prop where
  seedAt : SeedAt 1 k H p₀
  tangent : ∀ᶠ p in 𝓝 p₀, Tangent (S p) (H p) (D p)
  area : ∀ᶠ p in 𝓝 p₀, ∀ x v, ProbeArea (S p) x v → (H p).2 x v = 0
  markI : ∀ᶠ p in 𝓝 p₀, AtMark m (metricI (S p) (H p).1) (S p).c
  markE : ∀ᶠ p in 𝓝 p₀, AtMark m (metricE (S p) (H p).1) 0
  quietI : ∀ᶠ p in 𝓝 p₀, EarlyI (S p) (direct (S p) (Fd p) (D p)) (S p).c 0 →
    response (metricI (S p) (H p).1) (S p).c = 0
  layers : Layers (S p₀) C r (direct (S p₀) (Fd p₀) (D p₀)) (H p₀).1

def TangentSolver (k L : ℕ) (S : ℝ → Stage) : Prop :=
  ∀ p₀ m, ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ Fd D,
    Input L S p₀ m Fd D → ∃ H, Output k S p₀ m C r Fd D H

class TangentAPI : Prop where
  tangent_solver (k : ℕ) : ∃ L, ∀ᶠ n : ℕ in atTop, ∃ ε₀ > (0 : ℝ),
    ∀ ε ∈ Ioc 0 ε₀, ∀ δ (W : Stage.Show δ ε n),
      (∀ p, (W.stage p 0).Matched ∧ Gentle n (W.stage p 0).g) →
      TangentSolver k L (fun p => W.stage p 0)

/-! ## Basic facts for the mode statements -/

open _root_.Matrix

variable {n k j m : ℕ} {w : ℝ} {S : Stage} {x : V 4}

lemma BaseShot.det (h : BaseShot n S) (hx : x ≠ 0) :
    (met S.g x).det ≠ 0 := (h.valid.base.good x hx).det_ne

lemma paint_injective {g : Tensor} (hx : x ≠ 0) (h : (met g x).det ≠ 0) :
    Function.Injective (paint g x) := by
  intro a b e
  rw [paint_apply, paint_apply] at e
  replace e := EAlg.mat_injective <|
    smul_right_injective M (inv_ne_zero (pow_ne_zero 2 (rad_pos_iff.mpr hx).ne')) e
  simpa only [EAlg.rev_rev h, mulVec_mulVec, EAlg.mul_inv_mat (EAlg.raise_det h),
    one_mulVec] using congrArg (fun v => EAlg.raise (g x) *ᵥ EAlg.rev (g x) v) e

lemma isSymm_paint (g : Tensor) (x : V 4) (a) : (paint g x a).IsSymm := by
  rw [paint_apply]
  exact (EAlg.isSymm_mat _).smul _

lemma isSymm_painted (S : Stage) (T : Tensor) (x) : (painted S T x).IsSymm := isSymm_paint ..

lemma painted_injective (h : BaseShot n S) (hx : x ≠ 0) {T U : Tensor}
    (he : painted S T x = painted S U x) : T x = U x :=
  paint_injective hx (h.det hx) he

lemma painted_sub (S : Stage) (T U : Tensor) :
    painted S (T-U) = painted S T - painted S U :=
  funext fun x => map_sub (paint S.g x) (T x) (U x)

lemma cd_paint {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    {g : P → Tensor} {f : P → V 4} {k : ℕ∞ω}
    (hg : ContDiffAt ℝ k (fun q => g q (f q)) p) (hf : ContDiffAt ℝ k f p)
    (hx : f p ≠ 0) (h : (met (g p) (f p)).det ≠ 0) :
    ContDiffAt ℝ k (fun q => paint (g q) (f q)) p := by
  refine cd_clm fun v => ?_
  simp_rw [paint_apply]
  refine ((((contDiffAt_rad hx).comp p hf).pow 2).inv
    (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')).smul ?_
  refine EAlg.mat.contDiff.contDiffAt.comp p (EAlg.rev_cd hg ?_ h)
  exact ((EAlg.raise_cd hg h).matrix_inv (EAlg.raise_det h)).matrix_mulVec contDiffAt_const

lemma BaseShot.paint_smul (h : BaseShot n S) {a : ℝ} (ha : 0 < a) (x : V 4) (v) :
    paint S.g (a • x) v = (a^2)⁻¹ • paint S.g x v := by
  rw [paint_apply, paint_apply, h.valid.css ha, rad_smul, abs_of_pos ha,
    mul_pow, mul_inv, mul_smul]

variable {T : Duo Tensor}

lemma Source.painted_exp (hs : Source k m w S T) (h : BaseShot n S) (t i x) :
    painted S (T i) (Real.exp t • x) =
      ((Real.exp t)^2)⁻¹ • spin (w*t) (fun j => painted S (T j) x) i := by
  rw [painted, hs.wave.eval, h.paint_smul (Real.exp_pos _)]
  exact congrArg _ (map_spin (paint S.g x).toLinearMap _ _ _)

lemma Source.of_le (h : Source k m w S T) (hj : j ≤ k) : Source j m w S T :=
  ⟨fun i => (h.cd i).of_le (Nat.cast_le.mpr hj), h.wave, h.cons, h.poly⟩

variable {G H : Duo Seed}

lemma ModeSeed.of_le (h : ModeSeed k w H) (hj : j ≤ k) : ModeSeed j w H :=
  ⟨fun i => (h.cd i).of_le (Nat.cast_le.mpr hj),
    fun i => (h.phase i).of_le (Nat.cast_le.mpr hj), h.wave⟩

lemma PolySeed.of_le (h : PolySeed k m w H) (hj : j ≤ k) : PolySeed j m w H :=
  ⟨h.toModeSeed.of_le hj, h.poly, h.support, h.launch_poly⟩

lemma ModeSeed.add (hg : ModeSeed k w G) (hh : ModeSeed k w H) : ModeSeed k w (G+H) :=
  ⟨fun i => (hg.cd i).add (hh.cd i), fun i => (hg.phase i).add (hh.phase i),
    hg.wave.add hh.wave⟩

lemma Wave.phase_mem {l : ℕ} {F : Duo (Gas.Phase n)}
    (hw : Wave w F) (hl : l ≠ 0) (hf : ∀ i, Gas.IsPhase l k (F i)) (i) :
    (Gas.phaseGauge l k).mem (F i) := by
  have hp := hw.map Gas.pack (fun _ ha _ => (Gas.pack_dilate ha).symm)
  obtain ⟨r, hr⟩ := Twists.cd_mem (hp.twist 1) Nat.one_pos (fun j => (hf j).pack hl) i
  obtain ⟨C, _, hC⟩ := Gas.unpack_bound n k l hl
  exact ⟨C*r, by simpa only [Gas.unpack_pack (hf i).at_zero (hf i).profile] using hC hr⟩

lemma ModeSeed.mem (h : ModeSeed k w H) (α i) : (seedC (gasMode α) k).mem (H i) := by
  obtain ⟨hf,hg⟩ := wave_prod.mp h.wave
  rw [mem_seedC, mem_launchC]
  exact ⟨Twists.cd_mem (hf.twist 1) Nat.one_pos h.cd i, (by intro hf; cases hf),
    hg.phase_mem one_ne_zero h.phase i⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
