module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryStress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords

/-!
# Stress jets in conformally flat coordinates

ADn1. We represent jets in any conformally flat local chart on the
cylinder. If the cylinder metric reads `a^2 • eta`, use components
of `a • τ`. Recall the weight -1 convention: the Ward identities for
the latter are the flat trace and divergence identities. This gives
jet coordinates and equations in one convention throughout. Explicitly,
for a symmetric tensor in such a chart, `g = a^2 η`,

* tr_η(a τ) = a³ tr_g τ
* div_η(a τ) = a³ (div_g τ + (d log a) tr_g τ)

so that requiring the two identities through orders `m` and `m-1`
is unchanged.

Jets are arrays of ordinary partial derivatives (not Taylor coefficients);
symmetry in the differentiation indices is required, as well as symmetry
of the tensor. `Ward m` is the linear space of admissible jets, including
`m = 0`. We say "flat" for the fixed Minkowski matrix `eta 3`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-- Local parameterization and scale. Only used at points of the open domain. -/
structure Screen where
  D : Set (V 3)
  e : V 3 → cyl
  factor : V 3 → ℝ

structure Screen.Valid (S : Screen) : Prop where
  isOpen : IsOpen S.D
  cd : CdOn (flat 3) cyl ∞ S.e S.D
  cd_factor : ContDiffOn ℝ ∞ S.factor S.D
  positive : ∀ x ∈ S.D, 0 < S.factor x
  det : ∀ x ∈ S.D, (jac (flat 3) cyl S.e x).det ≠ 0
  conformal : ∀ x ∈ S.D,
    pull (cylMetric (S.e x)) (jac (flat 3) cyl S.e x) = S.factor x ^ 2 • eta 3

def Screen.read (S : Screen) (τ : cyl → Mat 3 3) (x : V 3) : Mat 3 3 :=
  S.factor x • pull (τ (S.e x)) (jac (flat 3) cyl S.e x)

/-- Diagonal entries of the inverse metric. -/
def sign (i : Fin 3) : ℝ := eta 3 i i

/-- Differential identities (flat convention). -/
structure WardFlat (n : ℕ∞ω) (D : Set (V 3)) (T : V 3 → Mat 3 3) : Prop where
  isOpen : IsOpen D
  cd : ContDiffOn ℝ n T D
  symm : ∀ x ∈ D, (T x).IsSymm
  trace : ∀ x ∈ D, ∑ i, sign i * T x i i = 0
  div : ∀ x ∈ D, ∀ j, ∑ i, sign i * pd i T x i j = 0

def HasAtlas : Prop :=
  ∀ q : cyl, ∃ S : Screen, S.Valid ∧ q ∈ S.e '' S.D

class AtlasAPI : Prop where
  atlas : HasAtlas

class WardAPI : Prop where
  read {n : ℕ∞ω} {D τ} {S : Screen} :
    1 ≤ n → n ≤ ∞ → IsStress n D τ → S.Valid → WardFlat n (S.D ∩ S.e ⁻¹' D) (S.read τ)

/-! ## Jet space -/

abbrev Slot (k : ℕ) := (Fin k → Fin 3) → Mat 3 3
abbrev Pages (m : ℕ) := (k : Fin (m+1)) → Slot k.val

def jet (m : ℕ) (T : V 3 → Mat 3 3) (x : V 3) : Pages m :=
  fun _ l => pds (List.ofFn l) T x

def Screen.jet (S : Screen) (m : ℕ) (τ : cyl → Mat 3 3) (x : V 3) : Pages m :=
  Record.jet m (S.read τ) x

namespace Slot

def Div : {k : ℕ} → Slot k → Prop
  | 0, _ => True
  | k+1, A => ∀ (l : Fin k → Fin 3) j, ∑ i, sign i * A (Fin.snoc l i) i j = 0

structure Admissible {k : ℕ} (A : Slot k) : Prop where
  perm : ∀ (σ : Equiv.Perm (Fin k)) l, A (l ∘ σ) = A l
  symm : ∀ l, (A l).IsSymm
  trace : ∀ l, ∑ i, sign i * A l i i = 0
  div : Div A

variable {k : ℕ} {A B : Slot k}

theorem Admissible.zero : Admissible (0 : Slot k) where
  perm _ _ := rfl
  symm _ := Matrix.isSymm_zero
  trace _ := by simp
  div := by cases k <;> simp [Div]

theorem Admissible.add (h : Admissible A) (h' : Admissible B) : Admissible (A+B) where
  perm σ l := by rw [Pi.add_apply, Pi.add_apply, h.perm, h'.perm]
  symm l := (h.symm l).add (h'.symm l)
  trace l := by
    simp only [Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib,
      h.trace, h'.trace, add_zero]
  div := by
    cases k with
    | zero => trivial
    | succ k =>
      intro l j
      simp only [Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      rw [h.div l j, h'.div l j, add_zero]

theorem Admissible.smul (h : Admissible A) (r : ℝ) : Admissible (r • A) where
  perm σ l := by rw [Pi.smul_apply, Pi.smul_apply, h.perm]
  symm l := (h.symm l).smul r
  trace l := by
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm (sign _) r, ← Finset.mul_sum]
    rw [h.trace, mul_zero]
  div := by
    cases k with
    | zero => trivial
    | succ k =>
      intro l j
      simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
        mul_left_comm (sign _) r, ← Finset.mul_sum]
      rw [h.div l j, mul_zero]

end Slot

/-- The space of admissible jets through order `m`. -/
def Ward (m : ℕ) : Submodule ℝ (Pages m) where
  carrier := {A | ∀ k, Slot.Admissible (A k)}
  add_mem' h h' k := (h k).add (h' k)
  zero_mem' _ := Slot.Admissible.zero
  smul_mem' r _ h k := (h k).smul r

lemma mem_ward {m : ℕ} {A : Pages m} :
    A ∈ Ward m ↔ ∀ k, Slot.Admissible (A k) := Iff.rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
