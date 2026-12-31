module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfCaps

/-!
# Initial statistical fields for the Rf slab

Cf. Rf1,3,4,7. Definitions `Blocks`, `value`, `Seed`.

A `Grade` is a piece of a field A, Z, H, V, W in homogeneous Wick chaos.
Tensor coefficients have one spatial Fourier output and `Grade.deg` noise
ports. Only the noise degree and labeling are included in the data; not
a tree expansion or internal dyad labels. We can evolve each grade directly.
Band profiles and orientation prices below are designed to be stable along
such evolution. (Endpoint pairing/gain requirements on the seeds are separate
assumptions.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra

set_option backward.isDefEq.respectTransparency.types false in
inductive Grade
  | a | z | h1 | h3 | v1 | v3 | w1 | w3 | w5
  deriving DecidableEq, Fintype

namespace Grade

/-- Noise labels. One copy of K per free slot; no symmetrization.
For H³ the *first* slot is the single one (from the standalone A). -/
@[instance_reducible] def lbl (b : Grade) (K : Type) : Type :=
  match b with
  | a | h1 | v1 | w1 => K
  | z => K × K
  | h3 | v3 | w3 => K × K × K
  | w5 => K × K × K × K × K

variable {K : Type}

instance (b : Grade) [Fintype K] : Fintype (b.lbl K) :=
  match b with
  | a | h1 | v1 | w1 => (inferInstance : Fintype K)
  | z => (inferInstance : Fintype (K × K))
  | h3 | v3 | w3 => (inferInstance : Fintype (K × K × K))
  | w5 => (inferInstance : Fintype (K × K × K × K × K))

def deg : Grade → ℕ
  | a | h1 | v1 | w1 => 1
  | z => 2
  | h3 | v3 | w3 => 3
  | w5 => 5

def slots (b : Grade) : b.lbl K ≃ (Fin b.deg → K) :=
  match b with
  | a | h1 | v1 | w1 => slots1
  | z => slots2
  | h3 | v3 | w3 => slots3
  | w5 => slots5

/-- Wick evaluation in one grade. -/
abbrev wick {E : Type} [AddCommMonoid E] [Module ℝ E]
    (b : Grade) [Fintype K] (g : K → ℝ) : (b.lbl K → E) →ₗ[ℝ] E :=
  wickEval b.slots g

/-- Mask on noise slots. -/
def port (b : Grade) : b.lbl Bool → Mask (b.lbl K) :=
  match b with
  | a | h1 | v1 | w1 => mask
  | z => fun m => mask2 m.1 m.2
  | h3 | v3 | w3 => fun m => mask3 m.1 m.2.1 m.2.2
  | w5 => fun m => mask5 m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2

end Grade

scoped instance (priority := 450) (b : Grade) {K : Hy Type} [Testable K] :
    Testable (b.lbl K) := by
  cases b <;> unfold Grade.lbl <;> exact inferInstance

abbrev Blocks (I K : Type) := (b : Grade) → b.lbl K → FSeq 3 I

section

variable {I K : Type}

/-- Assemble one array for each grade. -/
def Blocks.mk
    (a : K → FSeq 3 I) (z : K × K → FSeq 3 I)
    (h1 : K → FSeq 3 I) (h3 : K × K × K → FSeq 3 I)
    (v1 : K → FSeq 3 I) (v3 : K × K × K → FSeq 3 I)
    (w1 : K → FSeq 3 I) (w3 : K × K × K → FSeq 3 I)
    (w5 : K × K × K × K × K → FSeq 3 I) : Blocks I K
  | .a => a
  | .z => z
  | .h1 => h1
  | .h3 => h3
  | .v1 => v1
  | .v3 => v3
  | .w1 => w1
  | .w3 => w3
  | .w5 => w5

variable [Fintype K]

/-- Total realized value of statistical fields. -/
def value (g : K → ℝ) : Blocks I K →ₗ[ℝ] FSeq 3 I :=
  ∑ b : Grade, (b.wick g).comp (LinearMap.proj b)

theorem value_apply (g : K → ℝ) (F : Blocks I K) :
    value g F = ∑ b : Grade, b.wick g (F b) :=
  LinearMap.sum_apply ..

set_option backward.isDefEq.respectTransparency.types false in
theorem Grade.sum {M : Type*} [AddCommMonoid M] (f : Grade → M) :
    ∑ b, f b =
      f .a + f .z + (f .h1 + f .h3) + (f .v1 + f .v3) + (f .w1 + f .w3 + f .w5) := by
  rw [show Finset.univ (α := Grade) = {.a, .z, .h1, .h3, .v1, .v3, .w1, .w3, .w5} from by decide]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, add_assoc]

theorem value_eq (g : K → ℝ) (F : Blocks I K) :
    value g F =
      wick1 g (F .a) + wick2 g (F .z) +
      (wick1 g (F .h1) + wick3 g (F .h3)) +
      (wick1 g (F .v1) + wick3 g (F .v3)) +
      (wick1 g (F .w1) + wick3 g (F .w3) + wick5 g (F .w5)) :=
  (value_apply _ _).trans (Grade.sum _)

attribute [irreducible] value

theorem map_value {J : Type} (L : FSeq 3 I →ₗ[ℝ] FSeq 3 J) (g : K → ℝ) (F : Blocks I K) :
    L (value g F) = value g (fun b i => L (F b i)) := by
  rw [value_apply, value_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_wickEval ..

theorem real_value (g : K → ℝ) {F : Blocks I K}
    (h : ∀ b i, vflipConj (F b i) = F b i) : vflipConj (value g F) = value g F := by
  simp only [map_value, h]

theorem supported_value (g : K → ℝ) {F : Blocks I K} {S : Set (Λ 3 × I)}
    (h : ∀ b i, Supported S (F b i)) : Supported S (value g F) := by
  rw [value_apply]
  apply supported_sum
  intro b _
  rw [Grade.wick, wickEval_apply]
  exact supported_sum fun i _ k hk => by rw [Pi.smul_apply, h b i k hk, smul_zero]

theorem continuous_value (g : K → ℝ) : Continuous (value (I := I) g) := by
  change Continuous fun F => value g F
  simp only [value_apply, Grade.wick, wickEval_apply]
  refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun i _ => ?_
  have h : Continuous (fun F : Blocks I K => F b) := continuous_apply b
  exact (continuous_pi_iff.mp h i).const_smul (wickWeight g (b.slots i))

/-- H¹ plus partially realized H³ with its single slot left open. -/
def hSingle (g : K → ℝ) (F : Blocks I K) (i : K) : FSeq 3 I :=
  F .h1 i + wick2 g (fun j => F .h3 (i, j))

end

/-! ## Prices -/

/-- Base fee for A. -/
def baseFee (N : ℝ) := N ^ (-1.5 : ℝ)

namespace Grade

/-- The orientations of the noise and spatial ports on which we control a grade.
`x` or a component of `m` true means an **output**. -/
def Need (b : Grade) : (m : b.lbl Bool) → (x : Bool) → Prop :=
  match b with
  | a | h1 | v1 => fun m x => m ≠ x
  | z => fun m x => m.1 ≠ x ∨ m.2 ≠ x
  | v3 => fun m x => m.1 ≠ x ∨ m.2.1 ≠ x ∨ m.2.2 ≠ x
  | h3 => fun m x => m.1 ≠ x ∨ m.2.1 ≠ m.2.2
  | w1 => fun m x => m = false ∧ x = true
  | w3 => fun m x => m = (false, false, false) ∧ x = true
  | w5 => fun m x => m = (false, false, false, false, false) ∧ x = true

/-- Fee at dyad p. -/
def fee (b : Grade) (N p : ℝ) : b.lbl Bool → Bool → ℝ :=
  match b with
  | a => fun _ _ => baseFee N
  | z => fun m _ => if m.1 = m.2 then baseFee N / p else baseFee N / N
  | h1 => fun _ _ => baseFee N * N ^ (-0.73 : ℝ)
  | h3 => fun m x =>
      if m.1 = x then baseFee N * N ^ (-0.46 : ℝ) else baseFee N * N ^ (-0.73 : ℝ)
  | v1 | v3 => fun _ _ => baseFee N * N ^ (-0.94 : ℝ)
  | w1 | w3 | w5 => fun _ _ => baseFee N * N ^ (-1.19 : ℝ)

def floorFreq (b : Grade) (N : ℝ) : ℝ :=
  match b with
  | a | h1 | h3 => N
  | z | v1 | v3 | w1 | w3 | w5 => N ^ (0.46 : ℝ)

/-- Near hard frequencies or on the soft band according to grade. -/
def ActiveDyad [Freq] (b : Grade) (p : Hy ℝ) : Prop :=
  b.floorFreq Freq.N ≲ₛ p ∧ p ≲ₛ Freq.N

end Grade

variable [Freq] {I : Type} {P K : Hy Type}

local notation "N" => Freq.N

/-- Dyadic tails and mask prices. -/
structure SoftProfile (b : Grade) (f : Family (P → b.lbl K → FSeq 3 I)) : Prop where
  tail (p : Hy ℝ) : Dyad p → ¬ b.ActiveDyad p →
    ∀ (u : Family P) (j : Family (b.lbl K)), Dust (lpBand p (f u j))
  cost (p : Hy ℝ) (m : b.lbl Bool) (x : Bool) : Dyad p → b.Need m x →
    Open subpow ((b.port m).prod (mask x))
      (fun u jk => lpBand p (f u jk.1) jk.2) (b.fee N p m x)

/-- The sharper requirement on A. The dyadic open fee has rapid decay. -/
def SharpProfile (f : Family (P → K → FSeq 3 I)) : Prop :=
  ∀ (p : Hy ℝ), Dyad p → ∀ (x : Bool) (j : ℕ),
    Open sharp (mask2 (!x) x)
      (fun u ik => lpBand p (f u ik.1) ik.2) (baseFee N / wt N p ^ j)

/-- Rf initial statistical fields with an open parameter P.
Further pairing requirements are imposed separately, only on the chosen parameter. -/
structure Seed (F : Family (P → Blocks I K)) : Prop where
  real : Ev (∀ u b i, vflipConj (F u b i) = F u b i)
  supp : Ev (∀ u b i, Supported (fball (N ^ 2 / 2)) (F u b i))
  soft (b : Grade) : SoftProfile b (fun u => F u b)
  sharpA : SharpProfile (fun u => F u .a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
