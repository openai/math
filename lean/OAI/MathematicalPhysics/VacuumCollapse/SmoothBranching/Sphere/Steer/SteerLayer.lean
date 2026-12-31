module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO.SO

/-!
# Steering: layer rank interface (SB Ab1.5)

At either horizon, frame readings in radial gauge are given directly
by h_ss/2, h_ss'/2, h_sA (primes = x derivatives). All frames used, so
these are functions on SO. The controllability argument works on one
finite angular band at a time (`good n`).

`LayerGauge` specifies the final collar estimates required of the
linear radial solver (direct stress to metric). `Profile` specifies
the localization required of direct stresses. The rank assertion
then has no spacetime hypotheses. We don't need the solver defined
on any nonphysical stress; rather we approximate suitable stresses
in a weak (continuous) norm, so no bounds on their derivatives enter.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev Trio := ℝ × ℝ × V 2

/-- Read a triple in a moving angular frame. -/
def framed (v : V 3 → Trip) (g : SO) : Trio :=
  let w := v (SO.ang g)
  (w.1, w.2.1, (SO.up g)ᵀ *ᵥ w.2.2)

theorem framed_add (v w : V 3 → Trip) : framed (v+w) = framed v + framed w := by
  funext g
  simp only [framed, Pi.add_apply, Prod.fst_add, Prod.snd_add, mulVec_add]
  rfl

theorem framed_smul (r : ℝ) (v : V 3 → Trip) : framed (r • v) = r • framed v := by
  funext g
  simp only [framed, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, mulVec_smul]
  rfl

def frameMap : (V 3 → Trip) →ₗ[ℝ] (SO → Trio) where
  toFun := framed
  map_add' := framed_add
  map_smul' := framed_smul

/-- Polynomial framed readings (degree ≤ n). -/
def good (n : ℕ) : Submodule ℝ (SO → Trio) :=
  polySpace rotCoord n Trio ⊓ frameMap.range

theorem mem_good {n : ℕ} {f : SO → Trio} :
    f ∈ good n ↔ APoly n f ∧ ∃ v, framed v = f := Iff.rfl

instance (n : ℕ) : FiniteDimensional ℝ (good n) :=
  Submodule.finiteDimensional_of_le (show good n ≤ polySpace rotCoord n Trio from inf_le_left)

namespace Layer

/-- Distance `z = σ (x-x0)` on the incoming side.
`σ = -1` at I (ordinary radial variable),
`σ = +1` at E (reversed radial coordinate, centered at double). -/
def strip (σ x0 l : ℝ) : Set ℝ :=
  {x | σ * (x - x0) ∈ Icc 0 l}

/-- Covariant components in product frame, radial coordinate x. -/
abbrev Field := ℝ → SO → Mat 4 4

def idx (i : Fin 2) : Fin 4 := i.succ.succ

def tr (m : Mat 4 4) : ℝ := m 2 2 + m 3 3

def dx (h : Field) : Field := fun x g => deriv (fun t => h t g) x

def response (h : Field) (x : ℝ) (g : SO) : Trio :=
  (h x g 0 0 / 2, dx h x g 0 0 / 2, fun i => h x g 0 (idx i))

def AngBound (s : Set ℝ) (T : Field) (Q : ℝ) : Prop :=
  ∀ x ∈ s, ∀ g i j, |T x g (idx i) (idx j)| ≤ Q

/-- Grouped bounds on h,h' and regular components of h'. -/
def Bounds (s : Set ℝ) (h : Field) (H D R U : ℝ) : Prop :=
  ∀ x ∈ s, ∀ g, ‖h x g‖ ≤ H ∧ ‖dx h x g‖ ≤ D ∧
    |dx h x g 0 0| ≤ R ∧ (∀ i, |dx h x g 0 (idx i)| ≤ R) ∧
    |tr (dx h x g)| ≤ U

/--
Bounds required of the radial solver, when direct T is small (size p)
through the past up to the edge `x0 + σ*l`.

Here T is scaled with any Einstein factor included; `a = 1-q'(x0)`.
In `eqs`, K accounts for propagated and sourced radiation. We allow a
semi-global bound Q on the angular block **on the strip only**. Linearity
of the solver is not needed.
-/
structure LayerGauge (σ x0 l a C p : ℝ) (T h : Field) : Prop where
  diff : ∀ x ∈ strip σ x0 l, ∀ g,
    DifferentiableAt ℝ (fun t => h t g) x ∧ DifferentiableAt ℝ (fun t => dx h t g) x
  bounded : ∃ D, ∀ x ∈ strip σ x0 l, ∀ g, ‖dx h x g‖ ≤ D
  edge : ∀ g, ‖h (x0+σ*l) g‖ ≤ C*p ∧ ‖dx h (x0+σ*l) g‖ ≤ C*p
  eqs : ∀ H D R U Q : ℝ,
    0 ≤ H → 0 ≤ D → 0 ≤ R → 0 ≤ U → 0 ≤ Q →
    Bounds (strip σ x0 l) h H D R U → AngBound (strip σ x0 l) T Q →
    let K := p + H + l*D
    ∀ x ∈ strip σ x0 l, ∀ g,
      ‖dx h x g‖ ≤ C * (K + R + U + Q) ∧
      |tr (dx (dx h) x g) + 2*T x g 1 1| ≤ C * (K + D) ∧
      (∀ i, |dx (dx h) x g 0 (idx i) + 2*T x g 1 (idx i)| ≤ C * (K + D)) ∧
      |dx (dx h) x g 0 0 - a * tr (dx h x g) + 2*T x g 1 0| ≤ C * (K + R)

/--
Localized direct stress profile required for a scalar A and vector b
(already in frames). Scale `t > 0` small; energy scale `δ=t^10`.
Only sign and size matter. In particular there is no continuity
requirement on the three positive profiles.
-/
structure Profile (σ x0 t C : ℝ) (A : SO → ℝ) (b : SO → V 2) (T : Field) : Prop where
  ang : AngBound (strip σ x0 (t^19)) T (C*t^20)
  force : ∀ x ∈ strip σ x0 (t^19),
    ∃ u ∈ Icc 0 C, ∃ v ∈ Icc 0 (C*t^10), ∃ w ∈ Icc 0 (C*t^20),
      (σ * (x-x0) ≤ t^20/C → t^10/C ≤ v ∧ t^20/C ≤ w) ∧
      ∀ g, |T x g 1 1 - u * A g| ≤ C*t^5 ∧
        (∀ i, |T x g 1 (idx i) - v * b g i| ≤ C*t^15) ∧
        |T x g 1 0 + σ*w * A g| ≤ C*t^25

/-- Polynomial scalar-vector target. -/
def Target (n : ℕ) (A : SO → ℝ) (b : SO → V 2) : Prop :=
  (fun g => (A g, 0, b g)) ∈ good n

class RankAPI : Prop where
  /-- Surjectivity onto all polynomial readings follows from the
  localized stimuli and the strip estimates. -/
  rank {σ x0 a C : ℝ} (hσ : σ = -1 ∨ σ = 1) (ha : 0 < a) (hC : 0 < C)
    {n : ℕ} (M : Submodule ℝ (SO → Trio)) (hm : M ≤ good n)
    (reach : ∀ A b, Target n A b → ∃ c, 1 ≤ c ∧ ∃ᶠ t in 𝓝[>] (0:ℝ),
      ∃ T h, Profile σ x0 t c A b T ∧
        LayerGauge σ x0 (t^19) a C (t^100) T h ∧ response h x0 ∈ M) :
      M = good n

end Layer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer
