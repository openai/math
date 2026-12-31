module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.Collection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.Damping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowC
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisDeep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.GateEinsteinScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The expanding solution and smooth gate passage — Einstein interfaces

This file contains:

1. The low-order input for the Einstein passage, and the passage statement
   (`GateAPI`), including the local normalization formulas.
2. General past jet tracking tools.
3. The expanding auxiliary solver statement (`Aux.EinsteinAPI`).
4. Proof of the passage statement including normalization.

## Smooth vacuum passage on a gate

Compare Aj2.1, Ic2. This interface takes the *low order* ancient auxiliary
solution from Ai2.1 (creased case: Ic2.2), including smooth finite-slab
approximants, and yields smooth vacuum on any target contained strictly
in the gate. It applies on the gate only, so the equations are the local
reduced ones with no feedback.

* `Gate.Input Λ D S G g`: cosmological constant Λ, target D, local settings S,
  physical metric G, normalized metric g.
* `Gate.GateAPI.run`: smoothness, Slow growth (normalized derivatives),
  gauge constraint and vacuum (Ric = Λ g).

The only attenuation test is on explicitly defined first-order wave
coefficients at the limiting station (`metricCoeff`, `constraintCoeff`).
The proof derives all wave equations and estimates needed by the abstract
energy theorem from the *physical* reduced Einstein equation.

The normalization formulas are also used separately (`NFAPI`). These are
formulas for the wave residual `Ein.FΛ` and constraint `Ein.C` in terms of
a normalized symmetric metric u, related to physical metric g by
`g = exp σ • u`. Compared with the direct definition of these expressions,
we eliminate all reference to σ, using only dσ, Λ exp σ, and derivatives
thereof (cf. Ha2). Thus for bounded parameters we have a wave
equation with uniformly controlled coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

@[expose] public section

section
namespace Gate

open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open _root_.Filter _root_.Set

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open PDE

local notation "X" => V 4
local notation "M" => Mat 4 4

namespace Einstein

/-! ## Symmetric metric components -/

def symSub : Submodule ℝ (Mat 4 4) where
  carrier := {m | m.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := Matrix.IsSymm.add
  smul_mem' := fun c _ h => Matrix.IsSymm.smul h c

def Sym : Type := symSub

instance : NormedAddCommGroup Sym := inferInstanceAs (NormedAddCommGroup symSub)
instance : NormedSpace ℝ Sym := inferInstanceAs (NormedSpace ℝ symSub)
instance : FiniteDimensional ℝ Sym := inferInstanceAs (FiniteDimensional ℝ symSub)

def full : Sym →L[ℝ] Mat 4 4 := symSub.subtypeL

def pack : Mat 4 4 →L[ℝ] Sym := symmMat.codRestrict symSub isSymm_symmMat

theorem pack_full (m : Sym) : pack (full m) = m :=
  Subtype.ext (symmMat_of_isSymm m.property)

theorem full_symm (m : Sym) : (full m).IsSymm := m.property

theorem full_pack {m : M} (h : m.IsSymm) : full (pack m) = m :=
  symmMat_of_isSymm h

theorem full_injective : Function.Injective full := fun _ _ => Subtype.ext

theorem norm_full (m : Sym) : ‖full m‖ = ‖m‖ := rfl

theorem isometry_full : Isometry full := fun _ _ => rfl

/-! ## Normalized wave coefficients -/

/-- Parameters: one jet of settings, current Λ exp σ, one jet of
dσ where σ is twice the
log length scale. -/
abbrev Param := Jet1 Ein.Settings × ℝ × Jet1 X

abbrev Sample := Param × Jet1 Sym

def params (S : X → Ein.Settings) (σ ℓ : X → ℝ) (x : X) : Param :=
  ((S x, grad S x), ℓ x, (grad σ x, grad (grad σ) x))

def sample (p : X → Param) (u : X → Sym) (x : X) : Sample :=
  (p x, u x, grad u x)

def phys (σ : X → ℝ) (u : X → Sym) (x : X) : M :=
  Real.exp (σ x) • full (u x)

def invMetric (m : Sym) : M := (full m)⁻¹

/-- Physical metric derivatives in units where σ vanishes at the point. -/
def first (z : Sample) (i : Fin 4) : M :=
  full (z.2.2 i) + z.1.2.2.1 i • full z.2.1

/-- Correction to ∂ᵢ∂ⱼ. -/
def second (z : Sample) (i j : Fin 4) : M :=
  z.1.2.2.1 i • full (z.2.2 j) + z.1.2.2.1 j • full (z.2.2 i) +
    (z.1.2.2.2 i j + z.1.2.2.1 i * z.1.2.2.1 j) • full z.2.1

/-- Normalized metric wave RHS. -/
def rhs (z : Sample) : Sym :=
  pack (Ein.P z.1.1.1 z.1.1.2 (full z.2.1) (first z) -
    ∑ i, ∑ j, invMetric z.2.1 i j • second z i j) - (2 * z.1.2.1) • z.2.1

def constraint (z : Sample) : X := Ein.gauge z.1.1.1 (full z.2.1) (first z)

def Qnormalized (z : Sample) : Ein.SourceVars →L[ℝ] X :=
  Ein.Q z.1.1.1 z.1.1.2 (full z.2.1) (first z)

class NFAPI : Prop where
  invMetric_cd {u} (h : (full u).det ≠ 0) : ContDiffAt ℝ ∞ invMetric u
  rhs_cd {z : Sample} (h : (full z.2.1).det ≠ 0) : ContDiffAt ℝ ∞ rhs z
  constraint_cd {z : Sample} (h : (full z.2.1).det ≠ 0) : ContDiffAt ℝ ∞ constraint z
  Qnormalized_cd {z : Sample} (h : (full z.2.1).det ≠ 0) : ContDiffAt ℝ ∞ Qnormalized z

  FΛ_eq (S : X → Ein.Settings) {Λ : ℝ} {σ ℓ : X → ℝ} {u x}
      (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x)
      (hℓ : ℓ x = Λ * Real.exp (σ x)) :
      Ein.FΛ Λ S (phys σ u) x =
        full (wavePrincipal (invMetric (u x)) u x - rhs (sample (params S σ ℓ) u x))

  C_eq (S : X → Ein.Settings) (ℓ : X → ℝ) {σ u x}
      (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x) :
      Ein.C S (phys σ u) x = constraint (sample (params S σ ℓ) u x)

  constraint_wave (Λ : ℝ) (ℓ : X → ℝ) {S σ u x}
      (hS : ContDiffAt ℝ 2 S x)
      (hσ : ContDiffAt ℝ 3 σ x) (hu : ContDiffAt ℝ 3 u x)
      (h : (full (u x)).det ≠ 0) :
      let c := Ein.C S (phys σ u)
      let f := Ein.FΛ Λ S (phys σ u)
      wavePrincipal (invMetric (u x)) c x =
        Qnormalized (sample (params S σ ℓ) u x) ((c x, grad c x), (f x, grad f x))

/-! ## Profile coefficients -/

/-- Partial derivative of `rhs` in metric derivative variables. -/
def metricDrift (z : Sample) : Jet1 Sym →L[ℝ] Sym :=
  (fderiv ℝ rhs z).comp ((0 : Jet1 Sym →L[ℝ] Param).prod
    ((0 : Jet1 Sym →L[ℝ] Sym).prod (ContinuousLinearMap.snd ℝ _ _)))

/-- Constraint wave RHS with no source. -/
def constraintDrift (z : Sample) : Jet1 X →L[ℝ] X :=
  (Qnormalized z).comp (ContinuousLinearMap.inl ℝ _ _)

def mkCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Sample → Jet1 E →L[ℝ] E) (z : Sample) : Coeff E :=
  (invMetric z.2.1, (fun i => fderiv ℝ invMetric z.2.1 (z.2.2 i)), A z)

def metricCoeff : Sample → Coeff Sym := mkCoeff metricDrift

def constraintCoeff : Sample → Coeff X := mkCoeff constraintDrift

/-! ## Low-order input -/

/-- The limiting field on the whole ancient band or an approximant
on its finite slab. -/
def Member (R : Region) (b : Band) (v : X → Sym) (u : ℕ → X → Sym) (w : X → Sym)
    (x : X) : Prop :=
  (w = v ∧ x ∈ R.band b.hi 0) ∨ (∃ n, w = u n ∧ x ∈ b.zone R 0 n)

/-- Certificate:
* v: normalized metric (low regularity)
* u: smooth approximants on finite slabs
* z: limiting station samples.

Only v must solve the exact reduced equation; approximant residuals may be
nonzero, with normalized jets of subexponential growth. We ask pointwise
convergence of u on the open gate (no rates), and C¹-level comparison
to z on the deep tail (no rates).
-/
structure Approximation (Λ : ℝ) (R : Region) (b : Band) (S : X → Ein.Settings) (σ ℓ : X → ℝ)
    (v : X → Sym) (u : ℕ → X → Sym) (z : X → Sample) : Prop where
  regular : ∀ x ∈ R.band b.hi 0, ContDiffAt ℝ ∞ S x ∧ ContDiffAt ℝ ∞ σ x
  potential : ∀ x ∈ R.band b.hi 0, ∀ᶠ y in 𝓝 x, ℓ y = Λ * Real.exp (σ y)
  bounded : ∃ C, ∀ x ∈ R.band b.hi 0, jnorm 1 (params S σ ℓ) x ≤ C
  slow : ∀ m, Slow (principal (R.band b.hi 0)) (fun x => x 0) (jnorm m (params S σ ℓ))

  lo : Tendsto b.lo atTop atBot
  smooth : ∀ n x, x ∈ b.zone R 0 n → ContDiffAt ℝ ∞ (u n) x
  feed : ∀ m, SlowOn (b.feed R) (fun n => jnorm m (u n))
  lim : ∀ x ∈ R.target b.hi, Tendsto (fun n => u n x) atTop (𝓝 (v x))

  cd : ∀ w x, Member R b v u w x → ContDiffAt ℝ 12 w x
  low : ∃ C, ∀ w x, Member R b v u w x → jnorm 12 w x ≤ C
  solves : ∀ x ∈ R.band b.hi 0, ∀ᶠ y in 𝓝 x, Ein.FΛ Λ S (phys σ v) y = 0
  residual : ∀ m, SlowOn (b.zone R 0)
    (fun n => jnorm m (Ein.FΛ Λ S (phys σ (u n))))
  compact : ∃ K : Set Sample, IsCompact K ∧ (∀ s ∈ K, Sliced (full s.2.1)) ∧
    ∀ w x, Member R b v u w x → sample (params S σ ℓ) w x ∈ K
  outflow : ∀ w x, Member R b v u w x → x ∉ R.inflow →
    ∀ h, (Cone.ofSlice (full (w x))).causal h → fderiv ℝ R.rho x h ≤ 0
  inflow : ∀ x ∈ R.band b.hi 0, x ∈ R.inflow → ∀ᶠ y in 𝓝 x, Ein.C S (phys σ v) y = 0

  compare : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ w x, Member R b v u w x → x 0 ≤ T →
    dist (sample (params S σ ℓ) w x) (z x) ≤ ε
  metric : Profile R (metricCoeff ∘ z)
  constraint : Profile R (constraintCoeff ∘ z)

end Einstein

/-! ## Smooth passage theorem -/

open Einstein

/-- Low-order input, with target in the strict gate. -/
def Input (Λ : ℝ) (D : Set X) (S : X → Ein.Settings) (G g : X → M) : Prop :=
  ∃ R b σ ℓ v u z, Approximation Λ R b S σ ℓ v u z ∧
    (∃ r, 0 < r ∧ D ⊆ R.band b.hi r) ∧
    ∀ x ∈ D, G =ᶠ[𝓝 x] phys σ v ∧ g =ᶠ[𝓝 x] (fun y => full (v y))

structure Output (Λ : ℝ) (D : Set X) (S : X → Ein.Settings) (G g : X → M) : Prop where
  smooth (x) : x ∈ D → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ G y
  norm_smooth (x) : x ∈ D → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y
  slow (m : ℕ) : Slow (principal D) (fun x => x 0) (iteratedFDeriv ℝ m g)
  constraint (x) : x ∈ D → ∀ᶠ y in 𝓝 x, Ein.C S G y = 0
  ric (x) : x ∈ D → ∀ᶠ y in 𝓝 x, Coord.ricci G y = Λ • G y

class GateAPI : Prop where
  run : ∀ {Λ D S G g}, Input Λ D S G g → Output Λ D S G g

end Gate
end

/-!
# Jet estimates on time windows

For use in transporting growth estimates to normalized equation coefficients,
and in verifying growth and boundedness hypotheses of the gate.
-/

open scoped FastInstances

section

open _root_.Filter _root_.Set ContinuousLinearMap
open scoped Topology _root_.ContDiff

variable {E F G I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter I} {t : I → ℝ} {n : ℕ∞ω} {x : I → E} {f : I → E → F}

theorem Slow.bound_zero {H : Type*} [SeminormedAddCommGroup H] {z : I → H}
    (h : Slow l (fun _ => 0) z) : ∃ C, ∀ᶠ i in l, ‖z i‖ ≤ C := by
  simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using h.bound zero_lt_one

theorem SlowJet.slow_jnorm (hf : SlowJet n l t f x) (m : ℕ) (hm : m ≤ n) :
    Slow l t (fun i => jnorm m (f i) (x i)) := by
  let g (j : Fin (m + 1)) (i) := ‖iteratedFDeriv ℝ j.val (f i) (x i)‖
  have h : Slow l t (fun i => ∑ j, g j i) :=
    slow_sum (f := g) fun j _ => (hf.jet j ((Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans hm)).norm
  refine h.of_le_real (.of_forall fun i => ?_)
  rw [Real.norm_of_nonneg (jnorm_nonneg ..), jnorm_le_iff]
  exact fun j hj => Finset.single_le_sum (f := fun k => g k i)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin _))

theorem SlowJet.of_slow_jnorm
    (h : ∀ᶠ i in l, ContDiffAt ℝ n (f i) (x i))
    (g : ∀ m : ℕ, m ≤ n → Slow l t (fun i => jnorm m (f i) (x i))) :
    SlowJet n l t f x :=
  ⟨h, fun j hj => (g j hj).of_le_real (.of_forall fun _ => iteratedFDeriv_le_jnorm le_rfl)⟩

theorem SlowJet.of_jnorm_bound (m : ℕ)
    (h : ∀ᶠ i in l, ContDiffAt ℝ m (f i) (x i))
    {C : ℝ} (g : ∀ᶠ i in l, jnorm m (f i) (x i) ≤ C) :
    SlowJet m l t f x :=
  ⟨h, fun _ hj => Slow.of_bound (g.mono fun _ hi =>
    (iteratedFDeriv_le_jnorm (Nat.cast_le.mp hj)).trans hi)⟩

theorem SlowJet.jnorm_bound {m : ℕ} (hf : SlowJet m l (fun _ => 0) f x) :
    ∃ C, ∀ᶠ i in l, jnorm m (f i) (x i) ≤ C := by
  obtain ⟨C, h⟩ := (hf.slow_jnorm m le_rfl).bound_zero
  exact ⟨C, h.mono fun _ hi => (le_abs_self _).trans hi⟩

theorem SlowJet.add {g : I → E → F} (hf : SlowJet n l t f x) (hg : SlowJet n l t g x) :
    SlowJet n l t (fun i y => f i y + g i y) x :=
  (hf.prodMk hg).clm (fst ℝ F F + snd ℝ F F)

theorem SlowJet.preClm (L : G →L[ℝ] E) {y : I → G}
    (hf : SlowJet n l t f (fun i => L (y i))) :
    SlowJet n l t (fun i z => f i (L z)) y := by
  refine .of_slow_jnorm (hf.smooth.mono fun _ h => h.comp _ L.contDiff.contDiffAt)
    fun m hm => ((slow_const (max 1 ‖L‖ ^ m)).mul (hf.slow_jnorm m hm)).of_le_real
      (hf.smooth.mono fun i h => ?_)
  rw [Real.norm_of_nonneg (jnorm_nonneg ..)]
  exact jnorm_comp_clm L (h.of_le hm)

theorem slowJet_fixed_compact {g : E → F} {K : Set E}
    (hK : IsCompact K) (hg : ∀ y ∈ K, ContDiffAt ℝ n g y) (hx : ∀ᶠ i in l, x i ∈ K) :
    SlowJet n l t (fun _ => g) x := by
  refine ⟨hx.mono fun _ => hg _, fun j hj => ?_⟩
  obtain ⟨C, h⟩ := hK.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j g)
    fun y hy => ((hg _ hy).continuousAt_iteratedFDeriv hj).continuousWithinAt
  exact Slow.of_bound (hx.mono fun _ => h _)

@[elab_without_expected_type]
theorem SlowJet.postCompact {g : F → G} {K : Set F} (hf : SlowJet n l t f x)
    (hK : IsCompact K) (hg : ∀ y ∈ K, ContDiffAt ℝ n g y) (hx : ∀ᶠ i in l, f i (x i) ∈ K) :
    SlowJet n l t (fun i y => g (f i y)) x :=
  hf.andThen (slowJet_fixed_compact hK hg hx)

def gradRead {d : ℕ} :
    (V d →L[ℝ] F) →L[ℝ] (Fin d → F) :=
  pi fun j => apply ℝ F (Pi.single j 1)

theorem SlowJet.grad {d : ℕ} {f : I → V d → F} {x : I → V d} {m : ℕ∞ω}
    (hf : SlowJet n l t f x) (h : m + 1 ≤ n) :
    SlowJet m l t (fun i => grad (f i)) x :=
  (hf.fderiv_right h).clm gradRead

end

section
namespace Gate.Auxiliary

open _root_.Filter _root_.Set PDE
open scoped _root_.ContDiff Topology

local notation "X" => V 4

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convergence of fixed-order jets, as either sequence index or negative
cycle number grows. -/
def Approaches (k : ℕ) (P : ℝ) (f : ℕ → X → E) (f₀ : X → E) : Prop :=
  ∀ x, TendsCAt k deep (fun n y => f n.1 (tx (n.2 * P) 0 + y)) f₀ x

/-- Growth of all jets into the past. -/
def SlowPast (P : ℝ) (f : X → E) : Prop :=
  ∀ x, SlowCAt (atBot : Filter ℤ) (fun n => n) (fun n y => f (tx (n * P) 0 + y)) x

end

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : ℝ} {k j : ℕ} {f : ℕ → X → E} {f₀ : X → E}

/-- Regular input fields. -/
structure Tracks (k : ℕ) (P : ℝ) (f : ℕ → X → E) (f₀ : X → E) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  space : ∀ i, PerOn univ (f i)
  bi : BiPer P f₀
  approaches : Approaches k P f f₀
  slow : ∀ᶠ i in atTop, SlowPast P (f i)

lemma Approaches.of_le (h : Approaches k P f f₀) (hj : j ≤ k) :
    Approaches j P f f₀ := fun x =>
  (h x).of_le (Nat.cast_le.mpr hj)

lemma Tracks.of_le (h : Tracks k P f f₀) (hj : j ≤ k) :
    Tracks j P f f₀ :=
  ⟨h.smooth, h.space, h.bi, h.approaches.of_le hj, h.slow⟩

lemma Tracks.prodMk {g : ℕ → X → F} {g₀} (h : Tracks k P f f₀) (i : Tracks k P g g₀) :
    Tracks k P (fun n x => (f n x, g n x)) (fun x => (f₀ x, g₀ x)) :=
  ⟨fun n => (h.smooth n).prodMk (i.smooth n), fun n => (h.space n).prodMk (i.space n),
    h.bi.prodMk i.bi, fun x => (h.approaches x).prodMk (i.approaches x),
    (h.slow.and i.slow).mono fun _ t x => (t.1 x).prodMk (t.2 x)⟩

lemma Tracks.clm (h : Tracks k P f f₀) (L : E →L[ℝ] F) :
    Tracks k P (fun i x => L (f i x)) (fun x => L (f₀ x)) :=
  ⟨fun i => L.contDiff.comp (h.smooth i), fun i => (h.space i).comp _,
    h.bi.comp L,
    fun x => (h.approaches x).andThen L.contDiff.contDiffAt.tendsCAt,
    h.slow.mono fun _ t x => (t x).clm L⟩

lemma Tracks.fderiv (h : Tracks k P f f₀) (hj : j + 1 ≤ k) :
    Tracks j P (fun i => fderiv ℝ (f i)) (fderiv ℝ f₀) := by
  have hj' : (j : ℕ∞ω) + 1 ≤ k := by exact_mod_cast hj
  refine ⟨fun i => (h.smooth i).fderiv_right le_rfl, fun i => (h.space i).fderiv isOpen_univ,
    h.bi.fderiv, fun x => ?_, h.slow.mono fun _ t x => ?_⟩
  · simp only [← fderiv_comp_add_left]
    exact (h.approaches x).fderiv_right hj'
  · simp only [← fderiv_comp_add_left]
    exact (t x).fderiv_right

lemma Tracks.grad (h : Tracks k P f f₀) (hj : j + 1 ≤ k) :
    Tracks j P (fun i => grad (f i)) (grad f₀) :=
  (h.fderiv hj).clm gradRead

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma bi_cycle (h : BiPer P f₀) (n : ℤ) (x : X) :
    f₀ (tx (n * P) 0 + x) = f₀ x := by
  have e : (tx (n * P) 0 : X) = n • tx P 0 := by
    ext i; cases i using Fin.cases <;> simp
  rw [e, add_comm]
  exact h.time.zsmul n x

lemma tracks_fixed (h : BiPer P f₀) (c : ContDiff ℝ ∞ f₀) :
    Tracks k P (fun _ => f₀) f₀ := by
  refine ⟨fun _ => c, fun _ => h.space, h, fun x => ?_, .of_forall fun _ x => ?_⟩
  · simp only [bi_cycle h]
    exact (c.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.tendsCAt
  · simp only [bi_cycle h]
    exact c.slowCAt

private def shift (P : ℝ) (n : ℤ) : X := tx (n * P) 0
private def sliceRep (P : ℝ) (x : X) : X := reduce4 x - shift P (cycle P (x 0))

private lemma sliceRep_mem (hP : 0 < P) (x : X) :
    sliceRep P x ∈ slabReps (Icc 0 P) := by
  unfold sliceRep shift
  constructor
  · change (_ - _ : X) 0 ∈ Icc 0 P
    rw [Pi.sub_apply, reduce4_time, tx_zero]
    exact Ico_subset_Icc_self (phase_mem hP _)
  · have h : sp (reduce4 x - shift P (cycle P (x 0))) = reduce (sp x) := by
      rw [← sp_reduce4]
      ext i; simp [sp, shift]
    unfold shift at h
    rw [mem_ofPred_eq, h]
    exact norm_reduce_le _

private lemma reduce4_jnorm {g : X → E} (h : PerOn univ g) (x : X) (k : ℕ) :
    jnorm k g (reduce4 x) = jnorm k g x := by
  obtain ⟨n, hn⟩ := exists_reduce4 x
  rw [hn, ← jnorm_comp_add_right]
  exact jnorm_congr (.of_forall fun y => h.add_latt4 trivial n)

private lemma rep_jnorm {g : X → E} (h : PerOn univ g) (x : X) (k : ℕ) (P : ℝ) :
    jnorm k (fun y => g (shift P (cycle P (x 0)) + y)) (sliceRep P x) = jnorm k g x := by
  rw [jnorm_comp_add_left, sliceRep, add_sub_cancel, reduce4_jnorm h]

/-- Joint launch/time depth without restricting space. -/
def past : Filter (ℕ × X) := comap (fun p => (p.1, p.2 0)) deepTime

lemma eventually_past {p : ℕ → X → Prop} (h : ∀ᶠ v in past, p v.1 v.2) :
    ∀ᶠ i in atTop, ∀ x, p i x := by
  have q := eventually_deeper.mp (eventually_comap.mp h)
  exact q.1.mono fun i hi x => hi (x 0) (i,x) rfl

lemma eventually_past_launch {p : ℕ → X → Prop} (h : ∀ᶠ v in past, p v.1 v.2) (i) :
    ∃ T, ∀ x, x 0 ≤ T → p i x := by
  obtain ⟨T, q⟩ := eventually_atBot.mp
    ((eventually_deeper.mp (eventually_comap.mp h)).2 i)
  exact ⟨T, fun x hx => q _ hx (i,x) rfl⟩

lemma tendsto_past_time : Tendsto (fun v => (v.1, v.2 0)) past deepTime :=
  tendsto_comap

private lemma sliceRep_tendsto (hP : 0 < P) :
    Tendsto (fun v => ((v.1, cycle P (v.2 0)), sliceRep P v.2))
      past (deep ×ˢ 𝓝ˢ (slabReps (Icc 0 P))) := by
  refine ((tendsto_cycle_deep hP).comp tendsto_past_time).prodMk ?_
  refine Tendsto.mono_right ?_ principal_le_nhdsSet
  exact tendsto_principal.mpr (.of_forall fun _ => sliceRep_mem hP _)

private lemma Tracks.tends (h : Tracks k P f f₀) :
    TendsCOn k deep (fun i x => f i.1 (shift P i.2 + x)) f₀ (slabReps (Icc 0 P)) :=
  fun x _ => h.approaches x

lemma Tracks.bound (h : Tracks k P f f₀) (hP : 0 < P) :
    ∃ C, ∀ᶠ i in atTop, ∀ x, jnorm k (f i) x ≤ C := by
  obtain ⟨C, g⟩ := h.tends.jnorm_bounded (isCompact_slabReps isCompact_Icc) le_rfl
  refine ⟨C, eventually_past ?_⟩
  filter_upwards [(sliceRep_tendsto hP).eventually g] with v hv
  rwa [rep_jnorm (h.space _)] at hv

lemma Tracks.tendsto_dist (h : Tracks k P f f₀) (hP : 0 < P) :
    Tendsto (fun v => dist (f v.1 v.2) (f₀ v.2)) past (𝓝 0) := by
  have ht := h.tends.tendsto_jnorm_sub (isCompact_slabReps isCompact_Icc) le_rfl
  refine squeeze_zero (fun _ => dist_nonneg) (fun v => ?_) (ht.comp (sliceRep_tendsto hP))
  have d := h.bi.space.reduce4 (x := v.2) trivial
  dsimp only [Function.comp_apply]
  refine le_trans ?_ (norm_le_jnorm _ _ _)
  have b := (bi_cycle h.bi (cycle P (v.2 0)) (sliceRep P v.2)).symm
  change _ = f₀ (shift P _ + _) at b
  rw [Pi.sub_apply, b, sliceRep, add_sub_cancel, d, (h.space _).reduce4 trivial, dist_eq_norm]

lemma Tracks.regular (h : Tracks k P f f₀) :
    ContDiff ℝ k f₀ :=
  contDiff_iff_contDiffAt.mpr fun x => (h.approaches x).contDiffAt

lemma Tracks.compact (h : Tracks k P f f₀) (hP : 0 < P) :
    IsCompact (range f₀) :=
  h.bi.isCompact_range hP h.regular.continuous

lemma Tracks.approaches_close (h : Tracks k P f f₀) (hP : 0 < P)
    {g : ℕ → X → E} (hg : ∀ i, ContDiff ℝ k (g i))
    (close : Tendsto (fun v => jnorm k (g v.1 - f v.1) v.2) past (𝓝 0)) :
    Approaches k P g f₀ := by
  intro x
  have t : Tendsto (fun z => (z.1.1, shift P z.1.2 + z.2)) (deep ×ˢ 𝓝 x) past := by
    rw [past, tendsto_comap_iff]
    simp only [Function.comp_def, shift, Pi.add_apply, tx_zero]
    exact (tendsto_deepTime_prod hP (x 0)).comp
      (tendsto_id.prodMap ((continuous_apply 0).tendsto x))

  have d : TendsCAt k deep (fun n y => (g n.1 - f n.1) (shift P n.2 + y)) 0 x := by
    refine .of_tendsto_jnorm (.of_forall fun z => ?_) ?_
    · have hf : ContDiff ℝ k (f z.1.1) :=
        (h.smooth _).of_le (WithTop.coe_le_coe.mpr le_top)
      exact (((hg z.1.1).sub hf).comp (contDiff_const (c := shift P z.1.2) |>.add contDiff_id)).contDiffAt
    simp only [jnorm_comp_add_left]
    have z := close.comp t
    dsimp only [Function.comp_def] at z
    exact z
  simpa only [shift, Pi.sub_apply, Pi.zero_apply, zero_add, sub_add_cancel] using
    d.add (h.approaches x)

private lemma abs_cycle (hP : 0 < P) (t : ℝ) :
    |(cycle P t : ℝ)| ≤ P⁻¹ * |t| + 1 := by
  obtain ⟨a,b⟩ := mem_cycle hP t
  rw [← mul_le_mul_iff_right₀ hP, mul_add, mul_one, mul_inv_cancel_left₀ hP.ne',
    ← abs_of_pos hP, ← abs_mul, abs_of_pos hP, mul_comm]
  exact abs_le.mpr ⟨by linarith only [b, neg_le_abs t], by linarith only [a, hP, le_abs_self t]⟩

private lemma SlowPast.tail (hP : 0 < P) (h : SlowPast P f₀) (p : PerOn univ f₀) (k : ℕ) :
    Slow (comap (fun x => x 0) atBot) (fun x => x 0) (jnorm k f₀) := by
  let K := slabReps (Icc 0 P)
  have z : Slow (atBot ×ˢ 𝓝ˢ K) (fun z : ℤ × X => z.1)
      (fun z => jnorm k (fun y => f₀ (shift P z.1 + y)) z.2) :=
    Slow.compact (isCompact_slabReps isCompact_Icc)
      fun x _ => (h x).slowJet.slow_jnorm k (WithTop.coe_le_coe.mpr le_top)
  have t : Tendsto (fun x => (cycle P (x 0), sliceRep P x)) (comap (fun x => x 0) atBot)
      (atBot ×ˢ 𝓝ˢ K) := by
    refine ((tendsto_cycle hP).comp tendsto_comap).prodMk ?_
    exact Tendsto.mono_right (tendsto_principal.mpr (.of_forall (sliceRep_mem hP)))
      principal_le_nhdsSet
  exact ((z.comp t).congr (.of_forall fun x => rep_jnorm p x k P)).time_le
    (inv_pos.mpr hP) (.of_forall fun x => abs_cycle hP (x 0))

lemma SlowPast.jnorm_slow (hP : 0 < P) (h : SlowPast P f₀) (p : PerOn univ f₀)
    (d : ContDiff ℝ ∞ f₀) (T : ℝ) (k : ℕ) :
    Slow (principal {x | x 0 ≤ T}) (fun x => x 0) (jnorm k f₀) := by
  rw [slow_principal_iff]
  intro ε he
  obtain ⟨C,c,z⟩ := slow_iff'.mp (h.tail hP p k) ε he
  obtain ⟨t, ht⟩ := eventually_atBot.mp (eventually_comap.mp z)
  obtain ⟨D,w⟩ := (isCompact_slabReps (isCompact_Icc (a := t) (b := T))).exists_bound_of_continuousOn
    (f := jnorm k f₀) (d.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_jnorm.continuousOn
  have pos := c.trans_le (le_max_left C D)
  refine ⟨max C D, pos, fun x hx => ?_⟩
  rcases le_total (x 0) t with a|a
  · exact (ht _ a x rfl).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)
  · have hx' := w (reduce4 x) (reduce4_mem_slabReps ⟨a, hx⟩)
    rw [reduce4_jnorm p] at hx'
    exact hx'.trans ((le_max_right _ _).trans (le_mul_of_one_le_right pos.le
      (Real.one_le_exp (mul_nonneg he.le (abs_nonneg _)))))

end Gate.Auxiliary
end

/-!
# Ancient auxiliary metric on the expanding chamber

Interface corresponding to Ai2.1 (creased case Ic2.2). The construction
solves the local reduced equation with small residual across a fixed thickening
of the core. We give a *finite* regularity output with the stronger gate input,
so that smoothness on the gate is obtained via `Gate.GateAPI`.

One first fixes the station, regularity index `k`, core (e.g., closed pre-side)
and rays (source ray and, for A, the sink ray). The attenuation tests concern
only these rays, while the escape assumptions refer to causal paths in the core.
Then one may choose a sufficiently small width `w`, the gate and prospective
prototypes. The prototype solves approximately on width w, exactly in an
inflow buffer; output solves exactly on width w/2 with exact match in the buffer.

We take spatially periodic extensions of the normalized metrics, etc., as input.
There are **no** equation, escape or attenuation requirements on these extensions
outside the core and its specified collars. For approximation we use a monotone
envelope `δ`, not detailed rate estimates.
-/

set_option genInjectivity false
set_option genSizeOf false

namespace Gate.Auxiliary

open _root_.Filter _root_.Set PDE Einstein
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4

/-- Periodic reference with log length scale `t`, settings `S`,
normalized metric `g`. Core `K`, rays with frequency rates; `src`
designates the neutral source ray. -/
structure Site where
  P : ℝ
  g : X → M
  S : X → Ein.Settings
  K : Set X
  rays : Set ((ℝ → X) × ℝ)
  src : ℝ → X

def stationScale (x : X) : ℝ := 2 * x 0

def stationSample (g : X → M) (S : X → Ein.Settings) : X → Sample :=
  sample (params S stationScale 0) (pack ∘ g)

/-- Ray attenuation test, at frequency rate `χ`: for every periodic
representative `ξ`. We test both systems even if no constraint test
is needed on a non-source ray. -/
def Damped (m : ℕ) (P : ℝ) (g : X → M) (S : X → Ein.Settings)
    (γ : ℝ → X) (χ : ℝ) : Prop :=
  let q := fun x => (g x)⁻¹
  ∀ ξ, Hamilton P q (grad q) γ ξ (-χ) →
    ∀ j ≤ m, Damping P (metricCoeff ∘ stationSample g S) γ ξ (-χ) j ∧
      Damping P (constraintCoeff ∘ stationSample g S) γ ξ (-χ) j

structure CoreGeometry (P : ℝ) (K : Set X) (g : X → M)
    (rays : Set ((ℝ → X) × ℝ)) : Prop where
  finite : rays.Finite
  sep : ∀ r ∈ rays, ∀ s ∈ rays, r ≠ s → ∀ t, r.1 t ≠ s.1 t
  hamilton : ∀ γ χ, (γ, χ) ∈ rays →
    ∃ ξ, Hamilton P (fun x => (g x)⁻¹) (grad fun x => (g x)⁻¹) γ ξ (-χ)
  mem : ∀ γ χ, (γ, χ) ∈ rays → ∀ t, γ t ∈ K
  collects : Collects g K rays

structure Station (k : ℕ) (s : Site) : Prop where
  order : 40 ≤ k
  period_pos : 0 < s.P
  per : BiPer s.P s.g
  settings_per : BiPer s.P s.S
  cd : ContDiff ℝ 2 s.g
  settings_sm : ContDiff ℝ ∞ s.S
  sliced : ∀ x, Sliced (s.g x)
  source : (s.src, 0) ∈ s.rays
  geometry : CoreGeometry s.P s.K s.g s.rays
  ramps : Ramps s.P s.K (fun x => (s.g x)⁻¹)
  damping : ∀ γ χ, (γ, χ) ∈ s.rays → Damped (k+4) s.P s.g s.S γ χ

/-- Variable log scale (`σ` is twice log length), prototype normalized
metric `g`, error budget `δ`. We solve at a given cosmological constant `Λ`
on the past range of interest; to the future we allow it to be tapered off
(`μ`) with no vacuum claim there. -/
structure Row where
  σ : X → ℝ
  g : X → M
  δ : ℝ → ℝ
  Λ : ℝ
  μ : X → ℝ

def Row.physical (p : Row) (g : X → M) (x : X) : M :=
  Real.exp (p.σ x) • g x

def Row.dσ (p : Row) : X → X := grad p.σ

def Row.lam (p : Row) (x : X) : ℝ := p.μ x * Real.exp (p.σ x)

def Row.residual (p : Row) (s : Site) (g : X → M) (x : X) : M :=
  Ein.FΛ (p.μ x) s.S (p.physical g) x

/-- Readiness for a sequence of prototypes. Buffer radius `b`; time cutoff
`o` for the buffer match, gate and untapered cosmological constant. -/
structure Ready (k : ℕ) (s : Site) (w : ℝ) (R : Region) (b o : ℝ) (p : ℕ → Row) : Prop where
  radius : b ∈ Ioo 0 (1/2)
  temporal : ∀ x, rad (sp x) = b →
    (Cone.ofSlice (s.g x)).temporal (grad (fun y => rad (sp y)) x)
  gate : GateChoice s.P s.g s.src s.K (w/2) b R

  pos : ∀ i t, 0 < (p i).δ t
  mono : ∀ i, Monotone (p i).δ
  small : Tendsto (fun it => (p it.1).δ it.2) deepTime (𝓝 0)
  mu : ∀ i x, x 0 < o → (p i).μ x = (p i).Λ

  smooth : ∀ i, ContDiff ℝ ∞ (p i).σ
  metric : Tracks (k+6) s.P (fun i => (p i).g) s.g
  scale : Tracks (k+6) s.P (fun i => (p i).dσ) (grad stationScale)
  potential : Tracks (k+6) s.P (fun i => (p i).lam) 0
  symm : ∀ᶠ i in atTop, ∀ x, ((p i).g x).IsSymm

  residual : ∀ᶠ i in atTop, ∀ x ∈ Metric.thickening w s.K,
    jnorm (k+4) ((p i).residual s (p i).g) x ≤ (p i).δ (x 0) ^ 2
  exact : ∀ᶠ i in atTop, ∀ x ∈ Metric.thickening w s.K, x 0 < o → rad (sp x) ≤ b →
    (p i).residual s (p i).g x = 0 ∧ Ein.C s.S ((p i).physical (p i).g) x = 0

/-- Successful exactification and gate input. -/
structure Success (s : Site) (w : ℝ) (R : Region) (b o : ℝ)
    (p : Row) (g : X → M) : Prop where
  sliced : ∀ x, Sliced (g x)
  solves : ∀ x ∈ Metric.thickening (w/2) s.K, p.residual s g x = 0
  buffer : ∀ x, x 0 < o → rad (sp x) ≤ b → g x = p.g x
  input : ∀ r : ℝ, 0 < r → ∀ D ⊆ R.band o r, Gate.Input p.Λ D s.S (p.physical g) g

structure Solver where
  solve : Row → X → M
  good : Row → Prop

/-- For any ready sequence, the solver returns a sequence converging on the
deep tail, eventually good and successful. -/
structure Result (k : ℕ) (s : Site) (w : ℝ) (R : Region) (b o : ℝ)
    (p : ℕ → Row) (a : Solver) : Prop where
  cd : ∀ i, ContDiff ℝ k (a.solve (p i))
  space : ∀ i, PerOn univ (a.solve (p i))
  close : ∀ i x, jnorm k (a.solve (p i) - (p i).g) x ≤ (p i).δ (x 0)
  approach : Approaches k s.P (fun i => a.solve (p i)) s.g
  success : ∀ᶠ i in atTop, a.good (p i) ∧ Success s w R b o (p i) (a.solve (p i))

structure Valid (k : ℕ) (s : Site) (w : ℝ) (a : Solver) : Prop where
  result {R b o p} : Ready k s w R b o p → Result k s w R b o p a
  /-- Continuity through good prototypes (no deep-tail limit in this clause). -/
  tends {p : ℕ → Row} {q : Row} :
    (∀ i, a.good (p i)) → a.good q →
    TendsCOn k atTop (fun i => (p i).g) q.g univ →
    TendsCOn 1 atTop (fun i => (p i).dσ) q.dσ univ →
    TendsCOn 0 atTop (fun i => (p i).lam) q.lam univ →
    TendsCOn k atTop (fun i => a.solve (p i)) (a.solve q) univ

class EinsteinAPI : Prop where
  solver : ∀ k s, Station k s → ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ a, Valid k s w a

end Gate.Auxiliary

end

/-!
# Vacuum passage at a gate

Here we prove the passage result by the wave estimates (see
`SmoothBranching.Gate.Wave`), first deriving the normalization formulas.

* The regime check (including deep-tail convergence to periodic profiles)
  is common to both systems: normalized wave coefficients are continuous
  functions of our samples.
* The constraint wave has zero forcing and its field is already uniformly
  bounded through one derivative, enough for the order zero energy argument
  for uniqueness. This gives vacuum, not requiring full smoothness.
* For smoothing, we use approximants. We feed the equation residual in as
  an explicit prescribed forcing (not to be estimated in terms of high
  derivatives, but treated as data). This doesn't affect the attenuation
  test. Coefficient jets in the wave equation can then be estimated directly
  by subexponential calculus. This verifies all hypotheses of
  `Approx.smoothing`.

## Normalization formulas

We freeze the unit of length so that σ vanishes at the computation point,
use homogeneity of the residual and constraint, then just compute the
derivatives in terms of normalized variables.
-/

namespace Gate.Einstein

open _root_.Filter _root_.Set PDE
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4

section Freeze

variable (S : X → Ein.Settings) (ℓ : X → ℝ) {σ : X → ℝ} {u : X → Sym} {x : X}

private lemma phys_symm : (phys σ u x).IsSymm := (full_symm _).smul _

private lemma phys_cd {k : ℕ∞ω} (hσ : ContDiffAt ℝ k σ x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (phys σ u) x :=
  hσ.exp.fun_smul (full.contDiff.contDiffAt.fun_comp x hu)

private lemma grad_exp (h : DifferentiableAt ℝ σ x) :
    grad (fun y => Real.exp (σ y)) x = Real.exp (σ x) • grad σ x := by
  rw [grad_comp_deriv (Real.hasDerivAt_exp _).differentiableAt h, Real.deriv_exp]

private lemma grad_phys (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x) :
    grad (phys σ u) x = Real.exp (σ x) • first (sample (params S σ ℓ) u x) := by
  unfold phys
  have d : DifferentiableAt ℝ (fun y => full (u y)) x := full.differentiableAt.comp x hu
  rw [grad_smul hσ.exp d, grad_clm full hu, grad_exp hσ]
  funext i
  simp only [first, sample, params, Pi.add_apply, Pi.smul_apply, smul_assoc, smul_add]

private def frozen (σ : X → ℝ) (u : X → Sym) (x y : X) : M :=
  (Real.exp (σ x))⁻¹ • phys σ u y

private lemma frozen_symm (y) : (frozen σ u x y).IsSymm := phys_symm.smul _

private lemma frozen_self : frozen σ u x x = full (u x) :=
  inv_smul_smul₀ (Real.exp_pos _).ne' _

private lemma grad_frozen (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x) :
    grad (frozen σ u x) x = first (sample (params S σ ℓ) u x) := by
  unfold frozen
  rw [grad_const_smul, grad_phys S ℓ hσ hu, inv_smul_smul₀ (Real.exp_pos _).ne']

private lemma diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (h : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by decide)

private lemma diff_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (h : ContDiffAt ℝ 2 f x) (j) :
    DifferentiableAt ℝ (pd j f) x :=
  (h.pd j (show (1 : ℕ∞ω) + 1 ≤ 2 from le_rfl)).differentiableAt (by decide)

private lemma frozen_second (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x) (i j) :
    pd i (pd j (frozen σ u x)) x =
      full (pd i (pd j u) x) + second (sample (params S σ ℓ) u x) i j := by
  have h : pd j (frozen σ u x) =ᶠ[𝓝 x]
      (Real.exp (σ x))⁻¹ • (fun y => Real.exp (σ y) •
        (full (pd j u y) + pd j σ y • full (u y))) := by
    filter_upwards [hσ.eventually (by decide), hu.eventually (by decide)] with y hs hv
    change grad (frozen σ u x) y j = _
    unfold frozen
    rw [grad_const_smul, grad_phys S ℓ (diff hs) (diff hv)]
    rfl
  have d : DifferentiableAt ℝ (fun y => full (u y)) x :=
    full.differentiableAt.comp x (diff hu)
  have e : DifferentiableAt ℝ (fun y => full (pd j u y)) x :=
    full.differentiableAt.comp x (diff_pd hu j)
  have dexp : pd i (fun y => Real.exp (σ y)) x = Real.exp (σ x) * pd i σ x :=
    congrFun (grad_exp (diff hσ)) i
  have ds := diff_pd hσ j
  refine (congrFun (grad_congr h) i).trans ?_
  unfold grad
  rw [pd_const_smul, pd_fun_smul (diff hσ).exp (e.fun_add (ds.fun_smul d)),
    pd_fun_add e (ds.fun_smul d), pd_fun_smul ds d, pd_clm_comp full (diff_pd hu j),
    pd_clm_comp full (diff hu), dexp, mul_smul, ← smul_add,
    inv_smul_smul₀ (Real.exp_pos _).ne']
  simp only [second, sample, params]
  unfold grad
  rw [pd_pi (diff_pd hσ), add_smul, mul_smul, smul_add]
  exact rearrange _ _ _ _ _
where
  rearrange (a b c d e : M) : a + b + (c + (d + e)) = c + (a + e + (d + b)) := by
    ac_rfl

private lemma full_rhs (z : Sample) :
    full (rhs z) =
      Ein.P z.1.1.1 z.1.1.2 (full z.2.1) (first z) -
        (∑ i, ∑ j, invMetric z.2.1 i j • second z i j) -
        (2 * z.1.2.1) • full z.2.1 := by
  unfold rhs
  rw [map_sub, map_smul]
  congr 1
  refine full_pack ((Ein.P_symm ..).sub ?_)
  change _ ∈ symSub
  refine symSub.sum_mem fun i _ => symSub.sum_mem fun j _ => symSub.smul_mem _ ?_
  exact symSub.add_mem (symSub.add_mem (symSub.smul_mem _ (full_symm _))
    (symSub.smul_mem _ (full_symm _))) (symSub.smul_mem _ (full_symm _))

private lemma F_frozen (Λ : ℝ) :
    Ein.FΛ (Λ * Real.exp (σ x)) S (frozen σ u x) = Ein.FΛ Λ S (phys σ u) := by
  have h : Ein.F S (frozen σ u x) = Ein.F S (phys σ u) :=
    Ein.F_smul (inv_pos.mpr (Real.exp_pos _)) S (phys σ u)
  funext y
  rw [Ein.FΛ, Ein.FΛ, h,
    symmMat_of_isSymm (frozen_symm y), symmMat_of_isSymm phys_symm]
  unfold frozen
  rw [← mul_assoc, mul_smul, smul_inv_smul₀ (Real.exp_pos _).ne']

private lemma C_frozen : Ein.C S (frozen σ u x) = Ein.C S (phys σ u) :=
  Ein.C_smul (inv_pos.mpr (Real.exp_pos _)) S (phys σ u)

private lemma FΛ_eq {Λ : ℝ} (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x)
    (hℓ : ℓ x = Λ * Real.exp (σ x)) :
    Ein.FΛ Λ S (phys σ u) x =
      full (wavePrincipal (invMetric (u x)) u x - rhs (sample (params S σ ℓ) u x)) := by
  rw [← F_frozen S (x := x), ← hℓ, Ein.FΛ,
    symmMat_of_isSymm (frozen_symm x), Ein.F, grad_frozen S ℓ (diff hσ) (diff hu), frozen_self,
    map_sub, full_rhs]
  simp only [wavePrincipal, frozen_second S ℓ hσ hu, smul_add, Finset.sum_add_distrib,
    map_sum, map_smul]
  exact rearrange _ _ _ _
where
  rearrange (a b c d : M) : a + b - c + d = a - (c - b - d) := by
    abel

private lemma C_eq (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x) :
    Ein.C S (phys σ u) x = constraint (sample (params S σ ℓ) u x) := by
  rw [← C_frozen S (x := x), Ein.C, grad_frozen S ℓ hσ hu, frozen_self]
  rfl

private lemma constraint_wave [Ein.Reduction] (Λ : ℝ)
    (hS : ContDiffAt ℝ 2 S x)
    (hσ : ContDiffAt ℝ 3 σ x) (hu : ContDiffAt ℝ 3 u x)
    (h : (full (u x)).det ≠ 0) :
    let c := Ein.C S (phys σ u)
    let f := Ein.FΛ Λ S (phys σ u)
    wavePrincipal (invMetric (u x)) c x =
      Qnormalized (sample (params S σ ℓ) u x) ((c x, grad c x), (f x, grad f x)) := by
  have hg : Coord.IsMetricAt 3 (frozen σ u x) x :=
    ⟨contDiffAt_const.fun_smul (phys_cd hσ hu), .of_forall frozen_symm,
      by rwa [frozen_self]⟩
  have w := Ein.box_CΛ (Λ * Real.exp (σ x)) hS hg
  rw [F_frozen, C_frozen, grad_frozen S ℓ (hσ.differentiableAt (by decide))
    (hu.differentiableAt (by decide)), frozen_self] at w
  exact w

end Freeze

/-! ## Smoothness -/

private lemma cd_inv {m} (h : (full m).det ≠ 0) : ContDiffAt ℝ ∞ invMetric m :=
  full.contDiff.contDiffAt.matrix_inv h

private lemma cd_id (z : Sample) : ContDiffAt ℝ ∞ (fun z => z) z := contDiffAt_id

private lemma cd_full (z : Sample) : ContDiffAt ℝ ∞ (fun z => full z.2.1) z :=
  full.contDiff.contDiffAt.fun_comp z (cd_id z).snd.fst

private lemma cd_parts (z : Sample) :
    ContDiffAt ℝ ∞ first z ∧ ∀ i j, ContDiffAt ℝ ∞ (fun z => second z i j) z := by
  have p := (cd_id z).fst.snd.snd
  have a := contDiffAt_pi.mp p.fst
  have b i : ContDiffAt ℝ ∞ (fun z => full (z.2.2 i)) z :=
    full.contDiff.contDiffAt.fun_comp z (contDiffAt_pi.mp (cd_id z).snd.snd i)
  have c i := contDiffAt_pi.mp (contDiffAt_pi.mp p.snd i)
  refine ⟨contDiffAt_pi.mpr fun i => ?_, fun i j => ?_⟩
  · exact (b i).add ((a i).fun_smul (cd_full z))
  · exact (((a i).fun_smul (b j)).add ((a j).fun_smul (b i))).add
      (((c i j).add ((a i).mul (a j))).fun_smul (cd_full z))

private lemma cd_rhs {z : Sample} (h : (full z.2.1).det ≠ 0)
    (hp : ContDiffAt ℝ ∞
      (fun z : Sample => Ein.P z.1.1.1 z.1.1.2 (full z.2.1) (first z)) z) :
    ContDiffAt ℝ ∞ rhs z := by
  have cm := (cd_inv h).fun_comp z (cd_id z).snd.fst
  have c : ContDiffAt ℝ ∞
      (fun z => ∑ i, ∑ j, invMetric z.2.1 i j • second z i j) z :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (cm.matrix_elem i j).fun_smul ((cd_parts z).2 i j)
  have a : ContDiffAt ℝ ∞ (fun z => 2 * z.1.2.1) z :=
    contDiffAt_const.mul (cd_id z).fst.snd.fst
  exact (pack.contDiff.contDiffAt.fun_comp z (hp.sub c)).sub
    (a.fun_smul (cd_id z).snd.fst)

public theorem makeNFAPI [Ein.Reduction] : NFAPI where
  invMetric_cd := cd_inv
  rhs_cd {z} h := cd_rhs h (Ein.P_cd (cd_id z).fst.fst.fst (cd_id z).fst.fst.snd
    (cd_full z) (cd_parts z).1 h)
  constraint_cd {z} h := Ein.gauge_cd (cd_id z).fst.fst.fst (cd_full z) (cd_parts z).1 h
  Qnormalized_cd {z} h := Ein.Q_cd (cd_id z).fst.fst.fst (cd_id z).fst.fst.snd
    (cd_full z) (cd_parts z).1 h
  FΛ_eq S {_ _ ℓ} := FΛ_eq S ℓ
  C_eq := C_eq
  constraint_wave Λ ℓ {S} := constraint_wave S ℓ Λ

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.Einstein.makeNFAPI

/-! ## Profile coefficient helpers -/

variable [NFAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public lemma cd_metricDrift {z : Sample} (h : (full z.2.1).det ≠ 0) :
    ContDiffAt ℝ ∞ metricDrift z := by
  unfold metricDrift
  exact ((NFAPI.rhs_cd h).fderiv_right (by decide)).clm_comp contDiffAt_const

public lemma cd_constraintDrift {z : Sample} (h : (full z.2.1).det ≠ 0) :
    ContDiffAt ℝ ∞ constraintDrift z := by
  unfold constraintDrift
  exact (NFAPI.Qnormalized_cd h).clm_comp contDiffAt_const

public lemma cd_mkCoeff {a : Sample → Jet1 E →L[ℝ] E}
    {z : Sample} (h : (full z.2.1).det ≠ 0) (ha : ContDiffAt ℝ ∞ a z) :
    ContDiffAt ℝ ∞ (mkCoeff a) z := by
  have d := NFAPI.invMetric_cd h
  have p := (cd_id z).snd
  exact (d.fun_comp z p.fst).prodMk ((contDiffAt_pi.mpr fun i =>
    ((d.fderiv_right (by decide)).fun_comp z p.fst).clm_apply
      (contDiffAt_pi.mp p.snd i)).prodMk ha)

public lemma mkCoeff_sample (a : Sample → Jet1 E →L[ℝ] E) (p : X → Param)
    {w : X → Sym} {x} (h : (full (w x)).det ≠ 0) (hw : DifferentiableAt ℝ w x) :
    mkCoeff a (sample p w x) =
      (invMetric (w x), grad (fun x => invMetric (w x)) x, a (sample p w x)) := by
  rw [grad_comp ((NFAPI.invMetric_cd h).differentiableAt (by decide)) hw]
  rfl

/-! ## Passage on a gate -/

namespace Approximation

variable {Λ : ℝ} {R : Region} {b : Band} {S : X → Ein.Settings} {σ ℓ : X → ℝ}
    {v : X → Sym} {u : ℕ → X → Sym} {z : X → Sample}
    (h : Approximation Λ R b S σ ℓ v u z)

local notation "π" => params S σ ℓ
local notation "snap" => sample π
local notation "band" => R.band b.hi 0
local notation "zone" => b.zone R 0

include h

omit [NFAPI] in
private lemma sliced {w x} (hx : Member R b v u w x) : Sliced (full (w x)) :=
  let ⟨_, _, hs, hk⟩ := h.compact; hs _ (hk w x hx)

private lemma regime (A : Sample → Jet1 E →L[ℝ] E)
    (ha : ∀ s : Sample, (full s.2.1).det ≠ 0 → ContDiffAt ℝ ∞ A s)
    (hp : Profile R (mkCoeff A ∘ z))
    {ι : Type} {d : ι → Set X} {w : ι → X → Sym} {a : ι → X → Jet1 E →L[ℝ] E}
    (mem : ∀ i, ∀ x ∈ d i, Member R b v u (w i) x)
    (drift : ∀ i, ∀ x ∈ d i, a i x = A (snap (w i) x)) :
    Regime R d (fun i x => invMetric (w i x)) a := by
  obtain ⟨K, hK, hs, mk⟩ := h.compact
  have sw i x hx := h.sliced (mem i x hx)
  have c : ∀ s ∈ K, ContinuousAt (mkCoeff A) s := fun s hk =>
    (cd_mkCoeff (hs s hk).det_ne (ha s (hs s hk).det_ne)).continuousAt
  have eq i x (hx : x ∈ d i) :
      coeff (fun y => invMetric (w i y)) (a i) x = mkCoeff A (snap (w i) x) := by
    rw [coeff, drift i x hx, mkCoeff_sample _ _ (sw i x hx).det_ne
      ((h.cd _ _ (mem i x hx)).differentiableAt (by decide))]
  constructor
  · exact fun i x hx =>
      ((NFAPI.invMetric_cd (sw i x hx).det_ne).of_le (by decide)).fun_comp x
        ((h.cd _ _ (mem i x hx)).of_le (by decide))
  · refine ⟨_, hK.image_of_continuousOn (fun s hk => (c s hk).continuousWithinAt), ?_,
      fun i x hx => (eq i x hx).symm ▸ mem_image_of_mem _ (mk _ _ (mem i x hx))⟩
    rintro _ ⟨s, hk, rfl⟩
    exact ⟨(hs s hk).inv, (hs s hk).inv_neg⟩
  · refine ⟨_, hp, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, u⟩ := Metric.mem_uniformity_dist.mp
      (hK.uniformContinuousAt_of_continuousAt _ c (Metric.dist_mem_uniformity hε))
    obtain ⟨T, ht⟩ := h.compare _ (half_pos hδ)
    refine ⟨T, fun i x hx t => ?_⟩
    rw [eq i x hx]
    exact le_of_lt (u ((ht _ _ (mem i x hx) t).trans_lt (half_lt_self hδ))
      (mk _ _ (mem i x hx)))
  · intro i x hx
    rw [waveCone, invMetric, (sw i x hx).inv_inv]
    exact h.outflow _ _ (mem i x hx)

section
omit [NFAPI]

private lemma pi_cd (x) (hx : x ∈ band) : ContDiffAt ℝ ∞ π x := by
  obtain ⟨hs, hd⟩ := h.regular x hx
  have hℓ : ContDiffAt ℝ ∞ ℓ x :=
    (contDiffAt_const.mul hd.exp).congr_of_eventuallyEq (h.potential x hx)
  have a := hd.grad (k := ∞) (by decide)
  exact (hs.prodMk (hs.grad (by decide))).prodMk
    (hℓ.prodMk (a.prodMk (a.grad (by decide))))

private lemma phys_det {w x} (hx : Member R b v u w x) :
    (phys σ w x).det ≠ 0 := by
  rw [phys, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') (h.sliced hx).det_ne

private lemma v_cd (x) (hx : x ∈ band) : ContDiffAt ℝ 12 v x :=
  h.cd v x (.inl ⟨rfl, hx⟩)
end

/-! ### Constraint wave -/

local notation "C" => Ein.C S (phys σ v)

private lemma c_bound : ∃ m, ∀ x ∈ band, ‖(C x, grad C x)‖ ≤ m := by
  let l := principal band
  have vj : SlowJet 12 l (fun _ => 0) (fun _ => v) id := by
    obtain ⟨_, hk⟩ := h.low
    exact .of_jnorm_bound 12 (eventually_principal.mpr h.v_cd)
      (eventually_principal.mpr fun x hx => hk v x (.inl ⟨rfl, hx⟩))
  have pj : SlowJet 1 l (fun _ => 0) (fun _ => π) id :=
    .of_jnorm_bound 1 (eventually_principal.mpr fun x hx => (h.pi_cd x hx).of_le (by decide))
      (eventually_principal.mpr h.bounded.choose_spec)
  have sj : SlowJet 1 l (fun _ => 0) (fun _ => snap v) id :=
    pj.prodMk ((vj.of_le (by decide)).prodMk (vj.grad (by decide)))
  obtain ⟨k, hk, hs, mk⟩ := h.compact
  have cj : SlowJet 1 l (fun _ => 0) (fun _ => C) id := by
    have := sj.postCompact hk
      (fun s h => (NFAPI.constraint_cd (hs s h).det_ne).of_le (by decide))
      (eventually_principal.mpr fun x hx => mk v x (.inl ⟨rfl, hx⟩))
    refine this.congr (eventually_principal.mpr fun x hx => ?_)
    have d : ContDiffAt ℝ 12 σ x := (h.regular x hx).2.of_le (by decide)
    filter_upwards [d.eventually (by decide), (h.v_cd x hx).eventually (by decide)]
      with y hy hv
    exact (NFAPI.C_eq S ℓ (hy.differentiableAt (by decide))
      (hv.differentiableAt (by decide))).symm
  obtain ⟨m, hm⟩ := ((cj.of_le (m := 0) (by decide)).prodMk
    (cj.grad (by decide))).slow.bound_zero
  exact ⟨m, eventually_principal.mp hm⟩

private lemma ancient :
    Ancient R b.hi (fun x => invMetric (v x))
      (fun x => constraintDrift (snap v x)) C := by
  have mem x (hx : x ∈ band) : Member R b v u v x := .inl ⟨rfl, hx⟩
  refine ⟨?_, h.c_bound, ?_, ?_, h.regime constraintDrift
    (fun _ => cd_constraintDrift) h.constraint (fun _ => mem) (fun _ _ _ => rfl)⟩
  · intro x hx
    obtain ⟨hs, hd⟩ := h.regular x hx
    exact Ein.C_regular (hs.of_le (by decide))
      (phys_cd (hd.of_le (by decide)) ((h.v_cd x hx).of_le (by decide)))
      (h.phys_det (mem x hx))
  · intro x hx hin
    have e : C =ᶠ[𝓝 x] (fun _ => 0) := h.inflow x hx hin
    exact Prod.ext e.eq_of_nhds ((grad_congr e).trans (grad_const ..))
  · intro x hx
    obtain ⟨hs, hd⟩ := h.regular x hx
    have e : Ein.FΛ Λ S (phys σ v) =ᶠ[𝓝 x] (fun _ => 0) := h.solves x hx
    have q := NFAPI.constraint_wave Λ ℓ (hs.of_le (by decide)) (hd.of_le (by decide))
      ((h.v_cd x hx).of_le (by decide)) (h.sliced (mem x hx)).det_ne
    dsimp only at q
    rw [grad_congr e, grad_const, e.eq_of_nhds] at q
    exact q

/-! ### Metric wave -/

local notation "r" => fun n => Ein.FΛ Λ S (phys σ (u n))
local notation "q" => fun (_ : ℕ) (a : X × Sym) => invMetric (Prod.snd a)
local notation "F" =>
  fun n (a : X × Jet1 Sym) => rhs (π (Prod.fst a), Prod.snd a) + pack (r n (Prod.fst a))
local notation "j" => fun n x => ((u n x, grad (u n) x) : Jet1 Sym)
local notation "l" => principal (Set.ofPred fun p : ℕ × X => Prod.snd p ∈ zone (Prod.fst p))
local notation "time" => fun p : ℕ × X => Prod.snd p 0

omit h [NFAPI] in
private lemma in_band {n x} (hx : x ∈ zone n) : x ∈ band := ⟨hx.1.2, hx.2⟩

omit h [NFAPI] in
private lemma member {n x} (hx : x ∈ zone n) : Member R b v u (u n) x :=
  .inr ⟨n, rfl, hx⟩

private lemma q_slow :
    SlowJet ∞ l time (fun p => q p.1) (fun p => (p.2, u p.1 p.2)) := by
  obtain ⟨k, hk, hs, mk⟩ := h.compact
  refine SlowJet.preClm (ContinuousLinearMap.snd ℝ X Sym) ?_
  refine slowJet_fixed_compact (hk.image continuous_snd.fst) ?_
    (eventually_principal.mpr fun p hx =>
      mem_image_of_mem _ (mk _ _ (member hx)))
  rintro _ ⟨s, h, rfl⟩
  exact NFAPI.invMetric_cd (hs s h).det_ne

omit [NFAPI] in
private lemma residual_slow : SlowJet ∞ l time (fun p => r p.1) Prod.snd := by
  refine .of_slow_jnorm (eventually_principal.mpr ?_) fun m _ => h.residual m
  rintro ⟨n, x⟩ hx
  obtain ⟨hs, hd⟩ := h.regular x (in_band hx)
  have g := phys_cd hd (h.smooth n x hx)
  exact (Ein.F_regular hs g (h.phys_det (member hx))).add
    (contDiffAt_const.fun_smul (symmMat.contDiff.contDiffAt.fun_comp x g))

private lemma F_slow :
    SlowJet ∞ l time (fun p => F p.1) (fun p => (p.2, j p.1 p.2)) := by
  let y (p : ℕ × X) := (p.2, j p.1 p.2)
  obtain ⟨k, hk, hs, mk⟩ := h.compact
  have pj : SlowJet ∞ l time (fun _ a => π a.1) y := by
    refine SlowJet.preClm (ContinuousLinearMap.fst ℝ X (Jet1 Sym)) ?_
    have pj : SlowJet ∞ (principal band) (fun x => x 0) (fun _ => π) id :=
      .of_slow_jnorm (eventually_principal.mpr h.pi_cd) fun m _ => h.slow m
    exact pj.reindex (a := Prod.snd)
      (tendsto_principal_principal.mpr fun _ hx => in_band hx)
  have jj : SlowJet ∞ l time (fun _ => Prod.snd) y :=
    SlowJet.preClm (f := fun _ => id) (ContinuousLinearMap.snd ℝ X (Jet1 Sym))
      (slowJet_fixed_compact (hk.image continuous_snd) (fun _ _ => contDiffAt_id)
        (eventually_principal.mpr fun _ hx => mem_image_of_mem _ (mk _ _ (member hx))))
  have rhs_slow := (pj.prodMk jj).postCompact hk
    (fun s h => NFAPI.rhs_cd (hs s h).det_ne)
    (eventually_principal.mpr fun _ hx => mk _ _ (member hx))
  have res := SlowJet.preClm (y := y) (ContinuousLinearMap.fst ℝ X (Jet1 Sym))
    (h.residual_slow.clm pack)
  exact rhs_slow.add res

private lemma F_cd (n x) (hx : x ∈ zone n) : ContDiffAt ℝ ∞ (F n) (x, j n x) :=
  eventually_principal.mp h.F_slow.smooth (n, x) hx

private lemma drift_eq (n x) (hx : x ∈ zone n) :
    driftCoeff (F n) (u n) x = metricDrift (snap (u n) x) := by
  have d := ((h.F_cd n x hx).differentiableAt (by decide)).hasFDerivAt
  have e := ((NFAPI.rhs_cd (z := snap (u n) x)
    (h.sliced (member hx)).det_ne).differentiableAt (by decide)).hasFDerivAt
  have d' := d.comp (j n x) ((hasFDerivAt_const x _).prodMk (hasFDerivAt_id _))
  have e' := e.comp (j n x) ((hasFDerivAt_const (π x) _).prodMk (hasFDerivAt_id _))
  have eq := d'.unique (e'.add_const (pack (r n x)))
  exact ContinuousLinearMap.ext fun c =>
    DFunLike.congr_fun eq (0, c.2)

private lemma approx : Approx b R q F u where
  lo := h.lo
  tame := by
    refine ⟨h.smooth, ?_, h.feed⟩
    obtain ⟨_, hLow⟩ := h.low
    exact Slow.of_bound (eventually_principal.mpr fun _ hx =>
      (Real.norm_of_nonneg (jnorm_nonneg ..)).trans_le (hLow _ _ (member hx)))
  smooth_q n x hx := eventually_principal.mp h.q_slow.smooth (n, x) hx
  smooth_F := h.F_cd
  slow_q m := h.q_slow.slow_jnorm m (WithTop.coe_le_coe.mpr le_top)
  slow_F m := h.F_slow.slow_jnorm m (WithTop.coe_le_coe.mpr le_top)
  wave n x hx := by
    have d : ContDiffAt ℝ 2 σ x := (h.regular x (in_band hx)).2.of_le (by decide)
    have e : ContDiffAt ℝ 2 (u n) x := (h.smooth n x hx).of_le (by decide)
    filter_upwards [d.eventually (by decide), e.eventually (by decide),
      h.potential x (in_band hx)] with y hd he hp
    rw [NFAPI.FΛ_eq S hd he hp, pack_full]
    exact (add_sub_cancel ..).symm
  regime := h.regime metricDrift (fun _ => cd_metricDrift) h.metric
    (fun _ _ => member) h.drift_eq

end Approximation

/-! ### Conclude -/

public theorem makeGateAPI [Ein.Reduction] [BulkAPI] [EnergyAPI] [CommAPI] [BootAPI] :
    GateAPI where
  run {Λ D S G g} input := by
    obtain ⟨R, b, σ, ℓ, v, u, z, h, ⟨r, hr, hD⟩, hg⟩ := input
    have sub : D ⊆ R.target b.hi := fun _ hx =>
      ⟨(hD hx).1, hr.trans_le (hD hx).2⟩
    have mem : R.target b.hi ⊆ R.band b.hi 0 := fun _ hx => ⟨hx.1, hx.2.le⟩
    have op : IsOpen (R.target b.hi) :=
      (isOpen_lt (continuous_apply 0) continuous_const).inter
        (isOpen_lt continuous_const R.smooth.continuous)
    have vsm := h.approx.smoothing h.lim
    have smooth (x) (hx : x ∈ D) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ G y := by
      filter_upwards [op.eventually_mem (sub hx), (hg x hx).1.eventuallyEq_nhds] with y hy e
      exact (phys_cd (h.regular y (mem hy)).2 (vsm.smooth y hy)).congr_of_eventuallyEq e
    have c (x) (hx : x ∈ D) : ∀ᶠ y in 𝓝 x, Ein.C S G y = 0 := by
      filter_upwards [op.eventually_mem (sub hx), (hg x hx).1.eventuallyEq_nhds] with y hy e
      exact (Ein.C_congr .rfl e).trans (h.ancient.uniqueness y hy)
    refine ⟨smooth, ?_, ?_, c, ?_⟩
    · intro x hx
      filter_upwards [op.eventually_mem (sub hx), (hg x hx).2.eventuallyEq_nhds] with y hy e
      exact (full.contDiff.contDiffAt.fun_comp y (vsm.smooth y hy)).congr_of_eventuallyEq e
    · have vj : SlowJet ∞ (principal D) (fun x => x 0) (fun _ => v) id :=
        .of_slow_jnorm (eventually_principal.mpr fun x hx => vsm.smooth x (sub hx))
          fun m _ => (vsm.slow m r hr).mono (principal_mono.mpr hD)
      have gj : SlowJet ∞ (principal D) (fun x => x 0) (fun _ => g) id :=
        (vj.clm full).congr (eventually_principal.mpr fun x hx => (hg x hx).2.symm)
      exact fun m => gj.jet m (WithTop.coe_le_coe.mpr le_top)
    · intro x hx
      filter_upwards [op.eventually_mem (sub hx), (hg x hx).1.eventuallyEq_nhds,
        (c x hx).eventually_nhds, smooth x hx] with y hy e hc hs
      have metric : Coord.IsMetricAt 2 G y :=
        ⟨hs.of_le (by decide), e.mono (fun z ez => ez.symm ▸ phys_symm),
          e.eq_of_nhds.symm ▸ h.phys_det (.inl ⟨rfl, mem hy⟩)⟩
      apply (Ein.ricci_iff Λ ((h.regular y (mem hy)).1.of_le (by decide)) metric hc).mpr
      rw [Ein.FΛ, Ein.F_congr .rfl e, e.eq_of_nhds]
      exact (h.solves y (mem hy)).self_of_nhds

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.Einstein.makeGateAPI

end Gate.Einstein

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
