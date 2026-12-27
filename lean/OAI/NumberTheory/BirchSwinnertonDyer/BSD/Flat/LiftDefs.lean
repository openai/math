module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Gate
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Complex.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

open Filter

variable {P K : Type} [Field K]

/-- An integral tensor. -/
def Ten.Integral (t : Ten P K) : Prop :=
  ∀ i, IsIntegral ℤ (t.val i)

/-- `0,±1` coefficients. The gate API gives local factorizations. -/
abbrev Ker.Digital {b c : Box P} (k : Ker b c K) : Prop :=
  k.In (Gate.digital K)

namespace Lift

/-- Archimedean bound, entrywise, at all embeddings. -/
def Small {I : Type} (r : ℝ) (u : I → K) : Prop :=
  ∀ i (σ : K →+* ℂ), ‖σ (u i)‖ ≤ r

def Whole {I : Type} (u : I → K) : Prop :=
  ∀ i, IsIntegral ℤ (u i)

/-- Error modulo algebraic integers. -/
def Torus {I : Type} (r : ℝ) (u : I → K) : Prop :=
  ∃ v, Whole (u - v) ∧ Small r v

/-- The array `u` is (approximately, modulo algebraic integers) a
sum of ≤ `D` elements of `S`. -/
def Combo {I : Type} (S : (I → K) → Prop) (D r : ℝ) (u : I → K) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : J → I → K),
    (Fintype.card J : ℝ) ≤ D ∧ (∀ j, S (f j)) ∧ Torus r (u - ∑ j, f j)

/-- Scalar multiple of a digital restriction. -/
def Term (x : Ten P K) (b : Box P) (u : b.I → K) : Prop :=
  ∃ (k : Ker x.toBox b K) (s : K), k.Digital ∧ u = s • k.act x.val

/-- Single-power criterion with given term-count and precision budgets. -/
def Approx (x t : Ten P K) (D r : ℝ) : Prop :=
  ∀ s : K, Combo (Term x t.toBox) D r (s • t.val)

end Lift

/-- Modular supply, torus variant. -/
def Ten.Supplies (x t : Ten P K) : Prop :=
  (t.NZ → x.NZ) ∧ ∀ c : ℝ, 1 < c → ∀ e : ℝ, 0 < e →
    ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, Lift.Approx (x^n) (t^n) (c^N) (e^N)

/-- A modular tensor functional respects supply. -/
structure TF.Modular (F : TF P K) : Prop where
  triv : F.Triv
  mono {x t : Ten P K} : x.Supplies t → F t ≤ F x

lemma TF.isClosed_setOf_modular :
    IsClosed {F : TF P K | F.Modular} := by
  rw [show {F : TF P K | F.Modular} =
    {F : TF P K | F.Triv} ∩ ⋂ (x : Ten P K) (t : Ten P K) (_ : x.Supplies t), {F : TF P K | F t ≤ F x} from ?_]
  · exact (isClosed_eq continuous_logVal continuous_const).inter
      (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply _) (continuous_apply _))
  · ext
    simp only [Set.mem_inter_iff, _root_.Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨h.triv, fun _ _ ↦ h.mono⟩, fun h ↦ ⟨h.1,h.2 _ _⟩⟩

/-- There is a modular functional with the target distance geometry. -/
def HasFlat (P K : Type) [Dist P] [Field K] : Prop :=
  ∃ F : TF P K, F.Modular ∧ F.dist = dist

namespace Ten

variable {x y : Ten P K}

lemma Integral.mul (hx : x.Integral) (hy : y.Integral) :
    (x * y).Integral := fun i ↦ (hx i.1).mul (hy i.2)

lemma Integral.smul (hx : x.Integral) {a : K} (ha : IsIntegral ℤ a) :
    (a • x).Integral := fun i ↦ ha.mul (hx i)

lemma Integral.pi {L : Type} [Finite L] {t : L → Ten P K} (ht : ∀ i, (t i).Integral) :
    (Ten.pi t).Integral := by
  let := Fintype.ofFinite L
  intro i
  rw [pi_val, finprod_eq_prod_of_fintype]
  exact IsIntegral.prod _ fun l _ ↦ ht l _

lemma Integral.pow (hx : x.Integral) (n : ℕ) : (x^n).Integral :=
  Integral.pi (fun _ : Fin n ↦ hx)

lemma Integral.push {Q : Type} (hx : x.Integral) (f : P → Q) :
    (x.push f).Integral := hx

lemma integral_wire (p q : P) (I : Type) [Finite I] :
    (wire K p q I).Integral := by
  classical
  intro i
  rw [wire_val]
  split
  · exact isIntegral_one
  · exact isIntegral_zero

end Ten

namespace Lift

/-! ### Template descriptions

For the generic wire template statement in AR (see `Lift.templates`).
-/

variable {J : Type}

/-- Sum in a box, each term a 2-power times a digital restriction
of a chosen alternative. Can use unit menu for correction terms. -/
structure ListSum (b : Box P) (src : J → Ten P ℚ) where
  n : ℕ
  cost : Fin n → ℤ
  sel : Fin n → J
  k : (i : Fin n) → Ker (src (sel i)).toBox b ℚ
  digital : ∀ i, (k i).Digital

namespace ListSum

variable {b : Box P} {src : J → Ten P ℚ} (s : ListSum b src)

def raw (i : Fin s.n) : b.I → ℚ := (s.k i).act (src (s.sel i)).val

def val : b.I → ℚ :=
  ∑ i : Fin s.n, ((2:ℚ) ^ s.cost i) • s.raw i

end ListSum

/-- AR Wire Template data at fixed power m.
Budget `r > 1` is multiplicative per unit m. -/
structure Template (t : Ten P ℚ) (x : J → Ten P ℚ)
    (M lo hi m : ℕ) (r : ℝ) where
  cheap : ListSum (t^m).toBox (fun word : Fin m → J ↦ Ten.pi (fun i ↦ x (word i)))
  low : ListSum (t^m).toBox (fun _ : Unit ↦ 1)
  high : ListSum (t^m).toBox (fun _ : Unit ↦ 1)
  expand : (t^m).val = cheap.val + low.val + high.val
  cheap_n : (cheap.n : ℝ) ≤ r ^ m
  low_n : low.n ≤ 2 ^ (M * m)
  high_n : high.n ≤ 2 ^ (M * m)
  cheap_cost : ∀ i, cheap.cost i ∈ Set.Ico (-((lo:ℤ)+M)*m) ((hi:ℤ)*m)
  low_cost : ∀ i, low.cost i ∈ Set.Icc (-((lo:ℤ)+M)*m) ((-(lo:ℤ))*m)
  high_cost : ∀ i, high.cost i ∈ Set.Icc ((hi:ℤ)*m) (((hi:ℤ)+M)*m)
  low_small : ∀ i, |low.val i| ≤ (2 ^ (lo * m))⁻¹

/-! ### Lifting condition -/

/-- Modular error through `m` bits. -/
def Error {I : Type} (m : ℕ) (u : I → K) : Prop :=
  ∃ p : I → K, Whole p ∧ Small ((2^m)⁻¹) (u - (2:K)^m • p)

/-- Hypothesis of diagonal lifting. Fix a rate `c` high enough,
and a lower bound `j` high enough, to obtain one block. -/
def Liftable [Finite P] (x t : Ten P K) : Prop :=
  ∀ c : ℕ, 0 < c → ∀ j : ℕ, 0 < j →
    ∃ (n : ℕ) (_ : j ≤ n) (u : (t^n).I → K),
      Error (c*n) ((t^n).val - u) ∧
      (∃ d : ℕ, 0 < d ∧ d^j ≤ 2^(n*n) ∧ Whole ((d:K) • u)) ∧
      ∀ F : TF P K, F.Modular → F.Normalized → F ((t^n).toBox.tensor u) ≤ F (x^n)

end Lift
namespace Lift

lemma whole_rat {I : Type} (u : I → ℚ) : Whole u ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = u i :=
  forall_congr' fun _ ↦ IsIntegrallyClosed.isIntegral_iff

lemma error_rat {I : Type} {m : ℕ} {u : I → ℚ}
    (h : ∀ i, ∃ z : ℤ, |u i - 2^m * (z : ℚ)| ≤ (2^m)⁻¹) : Error m u := by
  choose z hz using h
  refine ⟨(fun i ↦ z i), (whole_rat _).mpr (fun i ↦ ⟨_,rfl⟩), fun i σ ↦ ?_⟩
  set x : ℚ := u i - 2^m * (z i : ℚ)
  change ‖σ x‖ ≤ _
  rw [show σ x = (x:ℂ) by simp]
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  have h : (↑|x|:ℝ) ≤ ↑((2^m : ℚ)⁻¹) := Rat.cast_le.mpr (hz i)
  push_cast at h; exact h

end Lift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
