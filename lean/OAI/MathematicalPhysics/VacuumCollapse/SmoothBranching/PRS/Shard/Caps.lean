module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.API

/-!
# Quantitative optical caps

For the proof of the launch tester estimates in `API` and `PreAPI`. Inspired
by PRS III.D, with changes including working on the test side directly
rather than constructing a kernel in all variables.

We will use an ordinary a priori Fourier estimate with a finite reserve.
We give it geometric input in terms of smooth optical transport caps with
controlled derivatives. We will apply it at a specified order (limited costs)
but also internally at every order (possibly unlimited costs). This file
defines the input structures, not yet proving estimates. Proof map:

* Analysis: `Tube`, `Decay`, `Synthesis` (in that order). In `Synthesis` the
  exit points are `plain_density` and `Mark.density`, using `Reserve` with
  `Plain` and `Touch`, respectively.
* Geometry: `Project`, `ShadowBeam` (stability captures cap covers).
* Final client of both sides: `Provider` (assembles the reserves).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Extensions.Matrix

open Set Filter WJ Ultra Metric MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

@[expose] public section

-- Instance shortcuts as in `FastInstances`, also for complex testers.

namespace FastComplex

@[reducible] scoped instance (priority := 1001) : NormedSpace ℝ ℂ := by infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℂ ℂ := by infer_instance

end FastComplex

open scoped FastComplex

variable {I Θ : Type} {n : ℕ}

/-- Smoothness with a cost bound at the indicated order. -/
structure Paid {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (C : ℝ) (U : Set E) (f : E → F) : Prop where
  cd : ∀ x ∈ U, ContDiffAt ℝ ∞ f x
  bound : ∀ x ∈ U, jnorm m f x ≤ C

abbrev sectionAt {A B D : Type} (t : A) (f : A × B → D) : B → D :=
  fun x => f (t, x)

abbrev Field (I : Type) := V 4 → I → ℂ
abbrev Coeff (I : Type) := V 4 → LC I ℂ

/-- Background source trace. Can be vacuous, taking `b < a`. -/
structure Trace where
  a : ℝ
  b : ℝ
  path : ℝ → V 4

namespace Trace

def Cross (t : Trace) (C : ℝ) (D : Set (V 4)) (φ : V 4 → ℝ) : Prop :=
  ∀ r ∈ Icc t.a t.b, t.path r ∈ D →
    r ∈ Ioo t.a t.b ∧ C⁻¹ ≤ |deriv (φ ∘ t.path) r|

end Trace

/-! ## Optical tubes -/

/-- Open transport tube with a phase, chart (`Y`) and scalar weight (`L`). -/
structure Tube where
  h : ℝ
  S : Set ℝ
  O : Set (V 4)
  D : Set (ℝ × V 4)
  Y : ℝ × V 4 → V 4
  F : ℝ × V 4 → V 4
  φ : ℝ × V 4 → ℝ
  L : ℝ × V 4 → ℝ

def symbol (p : LC I ℂ) (k : V 4) : ℝ :=
  bil p.a k k

def transVec (p : LC I ℂ) (k : V 4) : V 4 :=
  -((p.a + p.aᵀ) *ᵥ k)

def dt : V 4 := Pi.single 0 1

/-- Partial derivative in the duration, an auxiliary variable. -/
def durDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × V 4 → E) (z : ℝ × V 4) : E :=
  fderiv ℝ f z (1, 0)

/-- Correction vector for a tester flux. -/
def slipVec (p : LC I ℂ) : ℝ × V 4 :=
  (p.a 0 0, transVec p dt)

namespace Tube

def slice (t : Tube) (s : ℝ) : Set (V 4) := {x | (s, x) ∈ t.D}

def k (t : Tube) (z : ℝ × V 4) : V 4 :=
  grad (sectionAt z.1 t.φ) z.2

def drift (t : Tube) (p : Coeff I) (z : ℝ × V 4) : ℝ × V 4 :=
  (t.L z, transVec (p z.2) (t.k z)) - durDeriv t.φ z • slipVec (p z.2)

/-- The transport tube is priced at `C`, through jet order `m`. The duration
varies from `0` to `t.h`. For each duration in a neighborhood, `Y` maps the
slice of `D` diffeomorphically onto `O`, the set of launch variables. Thus
a profile supported compactly in `O` yields an amplitude on the tube.

When testing against the oscillation with phase `φ`, the eikonal defect
can be compensated by a duration derivative, as `L` is bounded away from
zero. This results in a transport with drift vector `drift`, tangent to
the curves with fixed launch variable.
-/
structure Good (t : Tube) (m : ℕ) (C : ℝ) (U K T : Set (V 4)) (path : Trace)
    (p : Coeff I) (start : V 4 → ℝ) : Prop where
  open_S : IsOpen t.S
  open_O : IsOpen t.O
  open_D : IsOpen t.D
  interval : Icc 0 t.h ⊆ t.S
  pos : 0 < t.h
  duration : t.h ≤ C
  subset : t.D ⊆ t.S ×ˢ K
  F : Paid m C (t.S ×ˢ t.O) t.F
  Y : Paid m C t.D t.Y
  phase : Paid m C t.D t.φ
  weight : Paid m C t.D t.L
  to_chart : ∀ z ∈ t.D, t.Y z ∈ t.O ∧ t.F (z.1, t.Y z) = z.2
  from_chart : ∀ z ∈ t.S ×ˢ t.O, (z.1, t.F z) ∈ t.D ∧ t.Y (z.1, t.F z) = z.2
  entry : U ⊆ t.slice 0
  launch : EqOn (sectionAt 0 t.φ) start U
  terminal : t.slice t.h ⊆ T
  eikonal : ∀ z ∈ t.D, symbol (p z.2) (t.k z) = t.L z * durDeriv t.φ z
  transport : ∀ z ∈ t.D, fderiv ℝ t.Y z (t.drift p z) = 0
  elliptic_weight : ∀ z ∈ t.D, C⁻¹ ≤ |t.L z|
  nonstationary : ∀ z ∈ t.D, C⁻¹ ≤ ‖t.k z‖
  transverse : ∀ s ∈ t.S, path.Cross C (t.slice s) (sectionAt s t.φ)

end Tube

/-! ## Frequency caps -/

/-- Geometric inputs to the analysis. -/
structure Optics (Θ I : Type) (n : ℕ) where
  path : Θ → Trace
  p : Θ × V 4 → LC I ℂ
  label : Θ × V 4 → V n

namespace Optics

def phase (o : Optics Θ I n) (ξ : V n) (z : Θ × V 4) : ℝ :=
  ξ ⬝ᵥ o.label z

def Elliptic (o : Optics Θ I n) (C : ℝ) (P : Set Θ) (U : Set (V 4)) (ξ : V n) : Prop :=
  ∀ θ ∈ P, ∀ x ∈ U,
    C⁻¹ ≤ ‖grad (sectionAt θ (o.phase ξ)) x‖ ∧
    C⁻¹ ≤ |symbol (o.p (θ, x)) (grad (sectionAt θ (o.phase ξ)) x)|

def Exits (o : Optics Θ I n) (m : ℕ) (C : ℝ) (P : Set Θ) (U K T : Set (V 4))
    (ξ : V n) : Prop :=
  ∀ θ ∈ P, ∃ t : Tube, t.Good m C U K T (o.path θ) (sectionAt θ o.p)
    (sectionAt θ (o.phase ξ))

/-- Quantitative cap cover of frequency directions. Lower bounds on
`e` and `t` may be used to restrict the regions. -/
def Caps (o : Optics Θ I n) (m : ℕ) (C : ℝ) (P : Set Θ) (U K T : Set (V 4))
    (e t : V n → ℝ) : Prop :=
  ∀ ξ : V n, ‖ξ‖ = 1 →
    (C⁻¹ ≤ e ξ ∧ o.Elliptic C P U ξ) ∨
    (C⁻¹ ≤ t ξ ∧ o.Exits m C P U K T ξ)

end Optics

/-! ## Weak equation -/

abbrev Functional (I : Type) := Field I → ℂ

variable [Fintype I]

def LinearOn (D : Set (V 4)) (w : Functional I) : Prop :=
  ∀ f g, Test D f → Test D g → ∀ a b : ℂ,
    w (a • f + b • g) = a * w f + b * w g

def VolumeSource (m : ℕ) (C : ℝ) (D : Set (V 4)) (H : Functional I) : Prop :=
  ∃ v : Field I, Paid m C D v ∧ ∀ f, Test D f → H f = ∫ x, v x ⬝ᵥ f x

def ArcSource (m : ℕ) (C : ℝ) (D : Set (V 4)) (H : Functional I) (t : Trace) : Prop :=
  -C ≤ t.a ∧ t.a ≤ t.b ∧ t.b ≤ C ∧ Paid m C (Icc t.a t.b) t.path ∧
    ∃ v : ℝ → I → ℂ, Paid m C (Icc t.a t.b) v ∧
      ∀ f, Test D f → H f = ∫ r in t.a..t.b, v r ⬝ᵥ f (t.path r)

def source (p : Coeff I) (w : Functional I) (f : Field I) : ℂ :=
  w (act p f)

/-! ## Parameters, costs and localization -/

def depth (k d : ℕ) : ℕ := 50 * (k + d + 20)^2

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Fixed background domains. `A` for the crude bound, `P` active parameters,
`B` slightly smaller. `U` launch, `K` working volume, `T` terminal. -/
structure Frame (Θ : Type) [NormedAddCommGroup Θ] where
  A : Set Θ
  P : Set Θ
  B : Set Θ
  open_A : IsOpen A
  open_P : IsOpen P
  open_B : IsOpen B
  cpt : IsCompact (closure P)
  BP : closure B ⊆ P
  clPA : closure P ⊆ A
  U : Set (V 4)
  K : Set (V 4)
  T : Set (V 4)
  launch : IsCompact U
  work : IsCompact K
  UK : U ⊆ K

omit [NormedSpace ℝ Θ] in
theorem Frame.PA (fr : Frame Θ) : fr.P ⊆ fr.A :=
  subset_closure.trans fr.clPA

omit [NormedSpace ℝ Θ] in
theorem Frame.compact (fr : Frame Θ) : IsCompact (closure fr.B) :=
  fr.cpt.of_isClosed_subset isClosed_closure (fr.BP.trans subset_closure)

structure Data (Θ I : Type) (n : ℕ) extends Optics Θ I n where
  w : Θ → Functional I
  χ : Θ × V 4 → I → ℂ

namespace Data

def H (d : Data Θ I n) (θ : Θ) : Functional I :=
  source (sectionAt θ d.p) (d.w θ)

structure Ready (s : Data Θ I n) (fr : Frame Θ) (k d : ℕ) (C : ℝ) : Prop where
  coef : Paid (depth k d) C (fr.P ×ˢ fr.K) s.p
  label : Paid (depth k d) C (fr.P ×ˢ fr.U) s.label
  cutoff : Paid (depth k d) C (fr.P ×ˢ fr.U) s.χ
  supp : ∀ θ ∈ fr.P, tsupport (sectionAt θ s.χ) ⊆ fr.U
  linear : ∀ θ ∈ fr.A, LinearOn fr.K (s.w θ)
  estimate : Scene.Estimate fr.A fr.K s.w (k+1) d C
  terminal : ∀ θ ∈ fr.P, ∀ f, Test (fr.K ∩ fr.T) f → s.w θ f = 0
  source : ∀ θ ∈ fr.P, VolumeSource (depth k d) C fr.K (s.H θ) ∨
                         ArcSource (depth k d) C fr.K (s.H θ) (s.path θ)

/-- Non-contact case. We will use `C` to price analytic data and `Cg > 0`
to price optical caps. This separation is convenient e.g. because we can
fix the caps before receiving the cutoff `χ`. -/
structure Plain (s : Data Θ I n) (fr : Frame Θ) (k d : ℕ) (C Cg : ℝ) : Prop
    extends s.Ready fr k d C where
  clear : ∀ θ ∈ fr.P, VolumeSource (depth k d) C fr.U (s.H θ)
  caps : s.Caps (depth k d) Cg fr.P fr.U fr.K fr.T (fun _ => 1) (fun _ => 1)

end Data

/-- Contact interval (open set) and interior compact. -/
structure Window where
  J : Set ℝ
  j : Set ℝ
  open_J : IsOpen J
  compact : IsCompact j
  subset : j ⊆ J

structure Mark (Θ I : Type) extends Data Θ I 3 where
  edge : Θ × ℝ → V 4
  b : Θ × ℝ → I → ℂ

namespace Mark

/-- Contact case. The source at launch is on an edge which our labels
straighten. There we have a fixed Gram normalization. Elliptic
directions have substantial spatial frequency; tube directions,
substantial axial frequency. -/
structure Touch (s : Mark Θ I) (fr : Frame Θ) (w : Window) (k d : ℕ) (C Cg : ℝ) : Prop
    extends s.Ready fr k d C where
  edge : Paid (depth k d) C (fr.P ×ˢ w.j) s.edge
  b : Paid (depth k d) C (fr.P ×ˢ w.j) s.b
  straight : ∀ θ ∈ fr.P, ∀ r ∈ w.J,
    let x := s.edge (θ, r)
    x ∈ fr.U → r ∈ w.j ∧ s.label (θ, x) = tx r 0 ∧ ∀ ξ : V 3,
      symbol (s.p (θ, x)) (grad (sectionAt θ (s.phase ξ)) x) = sp ξ ⬝ᵥ sp ξ
  eqn : ∀ θ ∈ fr.P, ∀ f, Test fr.U f →
    s.H θ f = ∫ r in w.J, s.b (θ, r) ⬝ᵥ f (s.edge (θ, r))
  caps : s.Caps (depth k d) Cg fr.P fr.U fr.K fr.T (fun ξ => ‖sp ξ‖) (fun ξ => |ξ 0|)

end Mark

/-! ## Return from finite reserves -/

/-- Pushed density property for the cut off tester. -/
def Data.Carries (s : Data Θ I n) (B : Set Θ) (v : Θ × V n → ℂ) : Prop :=
  ∀ θ ∈ B, Integrable (sectionAt θ v) ∧ ∀ φ : V n → ℂ, Test univ φ →
    s.w θ (fun x => φ (s.label (θ, x)) • s.χ (θ, x)) =
      ∫ y, v (θ, y) * φ y

/-- Label image in small cell. -/
def FitsCell (fr : Frame Θ) (a : V n)
    (L : Θ × V 4 → V n) : Prop :=
  ∀ θ ∈ fr.B, MapsTo (sectionAt θ L) fr.U (closedBall a (1/4))

/-- Our axial working compact also fits well inside the cell. -/
structure Window.Small (w : Window) (a : V 3) : Prop where
  center : sp a = 0
  small : w.j ⊆ closedBall (a 0) (1/4)

/-- Two-tier application of the finite-reserve analysis. Specified finite
orders with standard cost, and internally all output orders (no requirement
of standard cost). Arguments of `P` are output order, crude test derivative
order, tester/data cost, optical cap cost. -/
structure Reserve (k d : ℕ) (P : Hy (ℕ → ℕ → ℝ → ℝ → Prop)) : Prop where
  low : ∃ C G : ℝ, 0 < G ∧ Ev (P k d C G)
  all : Ev (∀ l : ℕ, ∃ e C G, 0 < G ∧ P l e C G)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard
