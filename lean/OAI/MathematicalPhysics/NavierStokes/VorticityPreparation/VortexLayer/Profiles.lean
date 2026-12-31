module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartDefs
public import OAI.Analysis.Calculus.JetBounds.Definition
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Profiles before launch and observations at the endpoint

Language common to the layer proofs (Paper I §39).

* Planar target profiles and their carrier lists (we carry additive
  markings through frequency interactions)
* Observation in a vertically displaced chart
* Local Fourier representations, weighted according to the markings
* Jet norms for anisotropic derivative tests
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer

open scoped FastVector

/-! ## Input carriers and targets -/

section
open scoped Pointwise

/-- A signed carrier list, including zero. `probe` is the integer-valued
marking m and its additive extension on all the sums in use.
Frequencies are angular. -/
structure Carriers where
  base : Finset ℝ
  probe : ℝ → ℤ

def Carriers.sums (Λ : Carriers) (l : ℕ) : Finset ℝ := l • Λ.base

/-- Conditions on the carriers through length `l`.

`P` polices the number of sums and the size of input frequencies. -/
structure CarrierOK (Λ : Carriers) (κ P : ℝ) (l : ℕ) : Prop where
  zero_mem : 0 ∈ Λ.base
  neg_mem {a : ℝ} : a ∈ Λ.base → -a ∈ Λ.base
  freq (a : ℝ) : a ∈ Λ.base → |a| ≤ P
  card : (Λ.sums l).card ≤ P
  gap_base {a b : ℝ} : a ∈ Λ.base → b ∈ Λ.base → a ≠ b → κ ^ 3 ≤ |a - b|
  gap {a b : ℝ} : a ∈ Λ.sums l → b ∈ Λ.sums l → a ≠ b → κ ^ 2 ≤ |a - b|
  probe_base {a : ℝ} : a ∈ Λ.base → |Λ.probe a| ≤ 1
  probe_zero : Λ.probe 0 = 0
  probe_neg {a : ℝ} : a ∈ Λ.sums l → Λ.probe (-a) = -Λ.probe a
  probe_add {i j : ℕ} {a b : ℝ} : i + j ≤ l → a ∈ Λ.sums i → b ∈ Λ.sums j →
    Λ.probe (a + b) = Λ.probe a + Λ.probe b

/-- Envelope tuple. Values off `Λ.base` can be ignored. We take real part to
build the real profile, so do not require conjugate symmetry. -/
abbrev Target := ℝ → R3 → ℂ

def wave (a : ℝ) (x : R3) : ℂ :=
  Complex.exp (Complex.I * ↑(a * x 0))

def profile (Λ : Carriers) (f : Target) (x : R3) : ℝ :=
  ∑ a ∈ Λ.base, (f a x * wave a x).re

/-- Bounds on target envelopes for the full ascent. Here `A` denotes the
weight and `P`, `P'` the allowances; `k` gives the order of control on
mixed derivatives. The horizontal rate has some slack for switching
from partial to Fréchet derivatives. For the pure-derivative input
conditions of the direct version see `Target.Good` in `Statement`. -/
structure Target.Bounds (f : Target) (Λ : Carriers) (σ κ P A : ℝ) (k : ℕ) (P' : ℝ) : Prop where
  horiz (a : ℝ) (ha : a ∈ Λ.base) (z : ℝ) (j : ℕ) :
    JetBoundOn j σ (κ ^ (-0.98051 : ℝ)) (fun X => f a (put X z)) Set.univ
      (P / A ^ (Λ.probe a).natAbs)
  mixed (a : ℝ) (ha : a ∈ Λ.base) : JetBoundOn k 1 1 (f a) Set.univ P'
end

/-! ## Observation at comparison depth

This encodes the tuple in Definition "Fields in the final charts"
(Paper I). We incorporate the norm weight throughout, i.e. multiply
the displacement and its derivatives also by `R^.05`.
-/

abbrev Obs := ℝ × R3 × R3

/-- Read out the weighted displacement, displacement gradient,
and vorticity. The point `y` is in *flat label* coordinates.
Vorticity is pulled back by the volume chart but not by the graph
(the graph only changes the evaluation point). -/
def observe (R : ℝ) (F ω : R3 → R3) (θ : R3 → ℝ) (x : R3) : Obs :=
  let c := R ^ (0.05 : ℝ)
  let gradScaled := put (R ^ 3 • hor (grad θ x)) (partialDeriv 2 θ x)
  let y := x + θ x • ez
  let flat := (fderiv ℝ F y).inverse (ω (F y))
  (c * (R ^ 3 * θ x), c • gradScaled, vertScale (R ^ 3) flat)

/-- Physical graph chart. -/
def onGraph (F : R3 → R3) (θ : R3 → ℝ) (x : R3) : R3 :=
  F (x + θ x • ez)

/-- `δ` is the displacement of the transported longitude in physical space.
On each vertical line, adding `θ` inverts adding `δ ∘ F`. Typically `S`
is a cylinder; then both changes keep us in `S` as label maps.

We record differentiability also, to make fderiv in the observation
meaningful; for change of variables, use these properties on an open
neighborhood of the set being integrated over. -/
structure Graphing (F : R3 → R3) (S : Set R3) (δ θ : R3 → ℝ) : Prop where
  diff_delta : ∀ x ∈ S, DifferentiableAt ℝ δ (F x)
  diff_theta : ∀ x ∈ S, DifferentiableAt ℝ θ x
  inverse_delta : ∀ x ∈ S, θ x + δ (F (x + θ x • ez)) = 0
  inverse_theta : ∀ x ∈ S, δ (F x) + θ (x + δ (F x) • ez) = 0

/-- Inverse displacement of a vertical shear. Used where the inverse exists uniquely. -/
def invShift (d : R3 → ℝ) (x : R3) : ℝ :=
  -d (Function.invFun (fun y => y + d y • ez) x)

/-! ## Local horizontal Fourier representations -/

open scoped Real RealInnerProductSpace

/-- Coefficient tables. At each height a wave has the form
`cos(k·X) • c.re - sin(k·X) • c.im`. -/
abbrev WaveTable (E : Type*) := R2 → ℝ → E × E

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace WaveTable

def synth (c : WaveTable E) (ks : Finset R2) (x : R3) : E :=
  ∑ k ∈ ks,
    (Real.cos ⟪k, hor x⟫ • (c k (x 2)).1 +
     Real.cos (⟪k, hor x⟫ + π / 2) • (c k (x 2)).2)

/-- Bound coefficients on the whole line, including vertical derivatives at
scale `d`. Include horizontal derivative costs through order `h`. -/
def Bounds (c : WaveTable E) (ks : Finset R2) (probe : R2 → ℤ)
    (d : ℝ) (h : ℕ) (A P : ℝ) : Prop :=
  ∀ k ∈ ks, JetBoundOn h 1 d (c k) Set.univ (P / A ^ (probe k).natAbs / (1 + ‖k‖) ^ h)

end WaveTable

/-! ## Jet norms -/

/-- Jet bound through order `k` with each third-coordinate derivative
multiplied by `d`. We use the jet norm (`Calculus.JetBounds.Definition`, at σ = r = 1);
any of the usual norms on derivative tensors could be used here since the
order is fixed before the other parameters.
-/
def DJetAt (k : ℕ) (d : ℝ) (f : R3 → E) (x : R3) (A : ℝ) : Prop :=
  JetBoundAt k 1 1 (fun y => f (x + vertScale d y)) 0 A

def DJetOn (k : ℕ) (d : ℝ) (f : R3 → E) (s : Set R3) (A : ℝ) : Prop :=
  ∀ x ∈ s, DJetAt k d f x A

/-! ## Elementary facts -/

open scoped Pointwise

namespace Carriers

variable (Λ : Carriers)

@[simp]
lemma sums_zero : Λ.sums 0 = {0} := zero_nsmul _

@[simp]
lemma sums_one : Λ.sums 1 = Λ.base := one_nsmul _

lemma sums_add (i j : ℕ) : Λ.sums (i + j) = Λ.sums i + Λ.sums j := add_nsmul _ _ _

lemma add_mem {i j : ℕ} {a b : ℝ} (ha : a ∈ Λ.sums i) (hb : b ∈ Λ.sums j) :
    a + b ∈ Λ.sums (i + j) := by
  rw [Λ.sums_add]
  exact Finset.add_mem_add ha hb

@[elab_as_elim]
lemma sums_induction {motive : ℕ → ℝ → Prop}
    (zero : motive 0 0)
    (add : ∀ i a b, a ∈ Λ.sums i → b ∈ Λ.base → motive i a → motive (i + 1) (a + b))
    {l : ℕ} {a : ℝ} (ha : a ∈ Λ.sums l) : motive l a := by
  induction l generalizing a with
  | zero =>
    simp only [sums_zero, Finset.mem_singleton] at ha
    rw [ha]
    exact zero
  | succ i ih =>
    rw [sums_add, sums_one] at ha
    obtain ⟨a, ha', b, hb, rfl⟩ := Finset.mem_add.mp ha
    exact add i a b ha' hb (ih ha')

end Carriers

namespace CarrierOK

variable {Λ : Carriers} {κ P : ℝ} {l : ℕ} (h : CarrierOK Λ κ P l)
include h

lemma zero_sums (i : ℕ) : 0 ∈ Λ.sums i := by
  induction i with
  | zero => simp
  | succ i ih =>
    simpa only [zero_add] using Λ.add_mem ih (show 0 ∈ Λ.sums 1 from Λ.sums_one.symm ▸ h.zero_mem)

lemma sums_mono {i j : ℕ} (hij : i ≤ j) : Λ.sums i ⊆ Λ.sums j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  intro a ha
  simpa only [add_zero] using Λ.add_mem ha (h.zero_sums k)

lemma base_sub {i : ℕ} (hi : 1 ≤ i) : Λ.base ⊆ Λ.sums i :=
  Λ.sums_one ▸ h.sums_mono hi

lemma neg_sums {i : ℕ} {a : ℝ} (ha : a ∈ Λ.sums i) : -a ∈ Λ.sums i := by
  refine Λ.sums_induction ?_ ?_ ha
  · simp
  · intro j b c _ hc ih
    rw [neg_add]
    exact Λ.add_mem ih (Λ.sums_one.symm ▸ h.neg_mem hc)

lemma abs_le {i : ℕ} {a : ℝ} (ha : a ∈ Λ.sums i) : |a| ≤ i * P := by
  refine Λ.sums_induction ?_ ?_ ha
  · simp
  · intro j b c _ hc ih
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (h.freq c hc))

end CarrierOK

lemma profile_add (Λ : Carriers) (f g : Target) :
    profile Λ (f + g) = profile Λ f + profile Λ g := by
  funext x
  simp [profile, add_mul, Finset.sum_add_distrib]

lemma profile_smul (Λ : Carriers) (c : ℝ) (f : Target) :
    profile Λ (c • f) = c • profile Λ f := by
  funext x
  simp only [profile, Pi.smul_apply, mul_assoc, Complex.real_smul, Complex.re_ofReal_mul,
    smul_eq_mul, Finset.mul_sum]

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
