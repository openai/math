module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.PreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Optical launch tests for PRS III.D

Contract on short slabs, used to read the field produced by an individual
outgoing null-ray source. We test distributional solutions directly. The
formula for the singularity at contact uses the coordinate volume and a
label measuring impact on two transverse dimensions.

The differentiability indices in the estimates are fixed finite numbers
(to work with a finite reserve at a given station). To handle continuity
and losses from moving source and reading coordinates:

* We use the ultrapower at its absolute level. The data have limited jets
  through a specified order; the conclusion has limited jets to a desired
  lower order. Geometry hypotheses (such as non-conjugacy and transversality)
  are only posed on the **limiting** ray configurations; they ensure clearances
  do not collapse. The contact normalization itself, not just its limit,
  determines the singular term.
* Along with the field variable there are parameters with base value `θ₀`.
  Our crude test bound assumes joint parameter regularity, as do the operator
  hypotheses. Geometry of the source doesn't require joint regularity except
  in the contact patch.
* We always use ordinary smooth tests freely on each internal instance. Thus
  in this contract the field coefficients, curves and chart functions are
  smooth, though with no uniform cost above certain finite orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Set WJ Bichar Ultra
open Geometry (Lens)
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Generous differentiability order: `k` desired in conclusion;
`d` needed in the a priori tester bound. -/
def loss (k d : ℕ) : ℕ := 100 * (k + d + 20) ^ 2

section Regularity

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth test with compact support in a given set. -/
structure Test (U : Set E) (f : E → F) : Prop where
  cd : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  supp : tsupport f ⊆ U

/-- Internal smoothness, with control through order `m`. -/
structure Tame (m : ℕ) (U : Hy (Set E)) (f : Hy (E → F)) : Prop where
  cd : Ev (∀ x ∈ U, ContDiffAt ℝ ∞ f x)
  bound : ∀ (x : Hy E), Ev (x ∈ U) → jnorm m f x ≲ 1

end Regularity

/-- Data for local launch testing at `z`. `p` acts on tests; i.e., it is the
formal adjoint operator if `w` is a solution tested against coordinate volume. -/
structure Scene (Θ I : Type) where
  Ω : Set (V 4)
  T : Set (V 4)
  g : Met
  z : V 4
  A : Set Θ
  θ₀ : Θ
  p : Hy (Θ × V 4 → LC I ℂ)
  w : Hy (Θ → (V 4 → I → ℂ) → ℂ)
  lo : Hy (Θ → ℝ)
  hi : Hy (Θ → ℝ)
  path : Hy (Θ → ℝ → V 4)
  src : Hy (Θ → ℝ → I → ℂ)

namespace Scene

variable {Θ I : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype I]

/-- A crude joint bound with some number of derivatives of the test. -/
def Estimate (A : Set Θ) (K : Set (V 4)) (w : Θ → (V 4 → I → ℂ) → ℂ)
    (r d : ℕ) (C : ℝ) : Prop :=
  ∀ (f : Θ × V 4 → I → ℂ),
    ContDiffOn ℝ ∞ f (A ×ˢ univ) →
    (∀ θ ∈ A, tsupport (fun x => f (θ, x)) ⊆ K) →
    (∀ θ ∈ A, ∀ x, jnorm d f (θ, x) ≤ 1) →
    ContDiffOn ℝ r (fun θ => w θ (fun x => f (θ, x))) A ∧
      ∀ θ ∈ A, jnorm r (fun θ' => w θ' (fun x => f (θ', x))) θ ≤ C

/-- Background hypotheses. The `*_high` clauses are internal, not requiring
limited costs; they allow us to return internally smooth densities. -/
structure Good (s : Scene Θ I) (k d : ℕ) : Prop where
  open_Ω : IsOpen s.Ω
  open_T : IsOpen s.T
  launch : s.z ∈ s.Ω
  open_A : IsOpen s.A
  base : s.θ₀ ∈ s.A
  regular : ∀ x ∈ s.Ω, Regular s.g x
  coef : Tame (loss k d) (s.A ×ˢ s.Ω) s.p
  principal : ∀ x ∈ s.Ω, ∃ c : ℝ, 0 < c ∧
    ‖(s.p (s.θ₀, x)).a - c • (s.g x)⁻¹‖ ≺ 1
  linear : Ev (∀ θ ∈ s.A, ∀ f g, Test s.Ω f → Test s.Ω g → ∀ a b : ℂ,
    s.w θ (a • f + b • g) = a * s.w θ f + b * s.w θ g)
  crude : ∀ K, IsCompact K → K ⊆ s.Ω →
    ∃ C : ℝ, Ev (Estimate s.A K s.w (k + 1) d C)
  crude_high : ∀ K, IsCompact K → K ⊆ s.Ω →
    Ev (∀ r : ℕ, ∃ d C, Estimate s.A K s.w r d C)
  terminal : Ev (∀ θ ∈ s.A, ∀ f, Test (s.Ω ∩ s.T) f → s.w θ f = 0)
  eqn : Ev (∀ θ ∈ s.A, ∀ f, Test s.Ω f →
    s.w θ (act (fun x => s.p (θ, x)) f) =
      ∫ r in s.lo θ..s.hi θ, s.src θ r ⬝ᵥ f (s.path θ r))
  arc : ∀ (θ : Hy Θ), Ev (θ ∈ s.A) →
    Ev (s.lo θ ≤ s.hi θ) ∧ s.lo θ ≲ 1 ∧ s.hi θ ≲ 1 ∧
    Tame (loss k d) (Icc (s.lo θ) (s.hi θ)) (s.path θ) ∧
    Tame (loss k d) (Icc (s.lo θ) (s.hi θ)) (s.src θ)
  arc_high : Ev (∀ r : ℕ, ∃ C, ∀ θ ∈ s.A, ∀ t ∈ Icc (s.lo θ) (s.hi θ),
    jnorm r (s.path θ) t ≤ C ∧ jnorm r (s.src θ) t ≤ C)

/-- Meetings of the ray with the limiting source arc are transverse.
No meetings at arc endpoints. -/
def Transverse (s : Scene Θ I) (q : V 3) (t : ℝ) : Prop :=
  ∀ t' ∈ Icc t (s.z 0),
    let e := ray s.g (s.z 0) (sp s.z, q) t'
    ∀ (θ : Hy Θ), ‖θ - s.θ₀‖ ≺ 1 →
      ∀ (r : Hy ℝ), Ev (r ∈ Icc (s.lo θ) (s.hi θ)) →
        ‖s.path θ r - tx t' e.1‖ ≺ 1 →
          Ev (r ∈ Ioo (s.lo θ) (s.hi θ)) ∧
          1 ≲ cov s.g t' e ⬝ᵥ deriv (s.path θ) r

/-- Source-free near launch. -/
def Clear (s : Scene Θ I) : Prop :=
  ∃ U, IsOpen U ∧ s.z ∈ U ∧ Ev (∀ θ ∈ s.A, ∀ f, Test U f →
    s.w θ (act (fun x => s.p (θ, x)) f) = 0)

/-- Good incidence conditions for a backward cone from the launch vertex. -/
def FromVertex (s : Scene Θ I) : Prop :=
  ∀ q : V 3, q ≠ 0 →
    ∃ t, Exits s.g s.Ω s.T s.z q t ∧ s.Transverse q t ∧
      ∀ r ∈ Ico t (s.z 0), Lens s.g (s.z 0) (sp s.z, q) r

/-- Launch along an arc with three label coordinates. The first is optical
along a certain ray exiting backwards, in the limit. -/
structure Along (s : Scene Θ I) (k d : ℕ)
    (label : Hy (Θ × V 4 → V 3)) (L : V 4 → V 3) : Prop where
  local_limit : ∃ U, IsOpen U ∧ s.z ∈ U ∧
    Tame (loss k d) (s.A ×ˢ U) label ∧
    ∀ x ∈ U, ‖label (s.θ₀, x) - L x‖ ≺ 1
  gram (ξ : V 3) : sp ξ ≠ 0 →
    let n := grad (fun x => ξ ⬝ᵥ L x) s.z
    0 < bil (s.g s.z)⁻¹ n n
  optical :
    let phase := fun x => L x 0
    let q := sp (grad phase s.z)
    ∃ t, Exits s.g s.Ω s.T s.z q t ∧ s.Transverse q t ∧
      ∃ U, IsOpen U ∧
        (∀ r ∈ Icc t (s.z 0), tx r (ray s.g (s.z 0) (sp s.z, q) r).1 ∈ U) ∧
        ContDiffOn ℝ 2 phase U ∧ (∀ x ∈ U, Optical s.g phase x)

/-- Localized contact source, parametrized by the optical coordinate,
straightened to the axis. Transverse normalization at the contact uses the
actual principal coefficients. -/
structure Touch (s : Scene Θ I) (k d : ℕ)
    (label : Hy (Θ × V 4 → V 3)) (L : V 4 → V 3)
    (J : Set ℝ) (edge : Hy (Θ × ℝ → V 4)) (b : Hy (Θ × ℝ → I → ℂ)) : Prop where
  open_J : IsOpen J
  mem : L s.z 0 ∈ J
  center : sp (L s.z) = 0
  edge_tame : Tame (loss k d) (s.A ×ˢ J) edge
  b_tame : Tame (loss k d) (s.A ×ˢ J) b
  straight : ∃ U, IsOpen U ∧ s.z ∈ U ∧ Ev (∀ θ ∈ s.A, ∀ r ∈ J,
    let x := edge (θ, r)
    x ∈ U → label (θ, x) = tx r 0 ∧ ∀ ξ : V 3,
      let n := grad (fun y => ξ ⬝ᵥ label (θ, y)) x
      bil (s.p (θ, x)).a n n = sp ξ ⬝ᵥ sp ξ)
  eqn : ∃ U, IsOpen U ∧ s.z ∈ U ∧ Ev (∀ θ ∈ s.A, ∀ f, Test U f →
    s.w θ (act (fun x => s.p (θ, x)) f) =
      ∫ r in J, b (θ, r) ⬝ᵥ f (edge (θ, r)))

/-- `F` is the pushed density in label space for the cutoff `χ`. -/
def IsDensity (s : Scene Θ I) (label : Hy (Θ × V 4 → V 3)) (B : Set Θ)
    (χ : Hy (Θ × V 4 → I → ℂ)) (F : Hy (Θ × V 3 → ℂ)) : Prop :=
  Ev (∀ θ ∈ B, MeasureTheory.Integrable (fun y => F (θ, y)) ∧
    ∀ φ : V 3 → ℂ, Test univ φ →
      s.w θ (fun x => φ (label (θ, x)) • χ (θ, x)) =
        ∫ y, F (θ, y) * φ y)

/-- Remainder after subtracting the contact singularity. -/
def rem (edge : Θ × ℝ → V 4) (b : Θ × ℝ → I → ℂ)
    (χ : Θ × V 4 → I → ℂ) (F : Θ × V 3 → ℂ) (q : Θ × V 3) : ℂ :=
  let z := (q.1, q.2 0)
  F q + (Real.log (rad (sp q.2)) / (2 * Real.pi)) • (b z ⬝ᵥ χ (q.1, edge z))

end Scene

class API : Prop where
  /-- Regularity near a receiver vertex. -/
  vertex {Θ I : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
      [FiniteDimensional ℝ Θ] [Fintype I]
      {s : Scene Θ I} {k d : ℕ} :
    s.Good k d → s.FromVertex → s.Clear →
    ∃ B, IsOpen B ∧ s.θ₀ ∈ B ∧ B ⊆ s.A ∧
    ∃ U, IsOpen U ∧ s.z ∈ U ∧ U ⊆ s.Ω ∧
      ∃ F : Hy (Θ × V 4 → I → ℂ),
        Tame k (B ×ˢ U) F ∧ Ev (∀ θ ∈ B, ∀ f, Test U f →
          s.w θ f = ∫ x, F (θ, x) ⬝ᵥ f x)
  /-- Pushed density, regular in the non-contact case. -/
  arc {Θ I : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
      [FiniteDimensional ℝ Θ] [Fintype I]
      {s : Scene Θ I} {k d : ℕ} {label : Hy (Θ × V 4 → V 3)} {L : V 4 → V 3} :
    s.Good k d → s.Along k d label L → s.Clear →
    ∃ B, IsOpen B ∧ s.θ₀ ∈ B ∧ B ⊆ s.A ∧
    ∃ U, IsOpen U ∧ s.z ∈ U ∧ U ⊆ s.Ω ∧
      ∀ (χ : Hy (Θ × V 4 → I → ℂ)),
      Tame (loss k d) (s.A ×ˢ univ) χ →
      Ev (∀ θ ∈ s.A, tsupport (fun x => χ (θ, x)) ⊆ U) →
      ∃ F : Hy (Θ × V 3 → ℂ),
        s.IsDensity label B χ F ∧ Tame k (B ×ˢ univ) F
  /-- Pushed density and differentiated contact asymptotics. -/
  contact {Θ I : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
      [FiniteDimensional ℝ Θ] [Fintype I]
      {s : Scene Θ I} {k d : ℕ} {label : Hy (Θ × V 4 → V 3)} {L : V 4 → V 3}
      {J : Set ℝ} {edge : Hy (Θ × ℝ → V 4)} {b : Hy (Θ × ℝ → I → ℂ)} :
    s.Good k d → s.Along k d label L → s.Touch k d label L J edge b →
    ∃ B, IsOpen B ∧ s.θ₀ ∈ B ∧ B ⊆ s.A ∧
    ∃ U, IsOpen U ∧ s.z ∈ U ∧ U ⊆ s.Ω ∧
      ∀ (χ : Hy (Θ × V 4 → I → ℂ)),
      Tame (loss k d) (s.A ×ˢ univ) χ →
      Ev (∀ θ ∈ s.A, tsupport (fun x => χ (θ, x)) ⊆ U) →
      ∃ F : Hy (Θ × V 3 → ℂ), s.IsDensity label B χ F ∧
        Ev (ContDiffOn ℝ ∞ F (B ×ˢ {y | sp y ≠ 0})) ∧
        ∀ (θ : Hy Θ), Ev (θ ∈ B) → ∀ (y : Hy (V 3)),
          Ev (sp y ≠ 0 ∧ y 0 ∈ J) → ‖y‖ ≲ 1 →
          ∀ j ≤ k,
            ‖sp y‖ ^ j * jnorm j (Scene.rem edge b χ F) (θ, y) ≲ 1 ∧
            (0 < j → ‖sp y‖ ≺ 1 →
              ‖sp y‖ ^ j * jnorm j (Scene.rem edge b χ F) (θ, y) ≺ 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard
