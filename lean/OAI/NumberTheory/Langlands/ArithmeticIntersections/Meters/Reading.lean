module

public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.PlacesDefs
public import OAI.NumberTheory.Langlands.LabelFinite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Physical reading requests

Each requests an installation at every rate (Paper 1
`realization:physical-installation`, with strengthened hypothesis scope and conclusion
as in `realization:T:cost`).

For the activation condition we use the involution formulation of pairwise residue
activation. Width is specified in radius. Catalyst bands use the `Digit` convention:
half-open in *log-frequency* (left-open).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open _root_.NumberField

/-- There is a pairing with distinct residues at every finite place. -/
def PairActive {F : GField} {ι : Type} (y : ι → 𝓞 F) : Prop :=
  ∀ v : FinPlace F, ∃ f : ι → ι, Function.Involutive f ∧
    ∀ i, y i - y (f i) ∉ v.asIdeal

structure Reading where
  lab : Lab finiteKit
  F : GField
  y : lab → 𝓞 F
  active : PairActive y
  a : ℝ
  b : ℝ
  a_pos : 0 < a
  lt : a < b
  le : b ≤ 2 * a

namespace Reading

variable (r : Reading)

lemma b_pos : 0 < r.b := lt_trans r.a_pos r.lt

def width : ℝ := Real.log (r.b / r.a)
def nu : ℝ := 1 / r.a - 1 / r.b
def tau : ℝ := 1 - r.a / r.b

lemma tau_pos : 0 < r.tau := sub_pos.mpr ((div_lt_one r.b_pos).mpr r.lt)

lemma tau_le_half : r.tau ≤ 1/2 := by
  unfold tau
  have : 1/2 ≤ r.a / r.b := (le_div_iff₀ r.b_pos).mpr (by linarith [r.le])
  linarith

lemma width_pos : 0 < r.width := Real.log_pos ((one_lt_div r.a_pos).mpr r.lt)

lemma width_le : r.width ≤ Real.log 2 :=
  Real.log_le_log (div_pos r.b_pos r.a_pos) ((div_le_iff₀ r.a_pos).mpr r.le)

lemma nu_eq : r.nu = r.tau / r.a := by
  have := r.a_pos
  have := r.b_pos
  unfold tau nu
  field_simp

lemma nu_pos : 0 < r.nu := (r.nu_eq).symm ▸ div_pos r.tau_pos r.a_pos

end Reading

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

/-!
# Height bills for physical readings

The full family of bounds of `realization:F:cost`, at rate one, in **dual form**
(`measurements:P:aff`): require the bound for *every* dual charge (b ≥ 0); no need
to select an optimal charge or even take an infimum. For the log disk excess use
any nonnegative upper bound `H`, to permit loose estimates and to simplify
transport. Thus one can in particular take the actual disk excess. See `Narrow`
for the absolute-constant narrow-band consequences.

-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open _root_.NumberField Polynomial

/-- Disk test data. Use all embeddings at infinity, counting complex places twice. -/
structure Gauge (r : Reading) where
  c : ℝ
  lower : r.tau ≤ c
  upper : c ≤ 1 / 2
  K : GField
  inc : r.F ≤ K
  Q : Polynomial K
  monic : Q.Monic
  deg : 0 < Q.natDegree
  integral : ∀ j, IsIntegral ℤ (Q.coeff j)
  D : (K →+* ℂ) → ℝ
  radius : 0 ≤ favg D
  H : (K →+* ℂ) → r.lab → ℝ
  b : (K →+* ℂ) → r.lab → ℝ
  H_nonneg σ x : 0 ≤ H σ x
  b_nonneg σ x : 0 ≤ b σ x
  disk (σ : K →+* ℂ) (x : r.lab) (z : ℂ) :
    ‖z - σ (GField.incl inc (r.y x))‖ ≤ (1 + 5 * c^2) * Real.exp (D σ) →
      ‖(Q.map σ).eval z‖ ≤ Real.exp (Q.natDegree * (D σ + H σ x))

namespace Gauge

variable {r : Reading} (g : Gauge r)

lemma pos : 0 < g.c := lt_of_lt_of_le r.tau_pos g.lower

def penalty : ℝ := favg (fun σ => favg (g.b σ) + Psi.charge (g.H σ) (g.b σ))

def bill : ℝ :=
  (r.tau * favg g.D + g.penalty / g.c + 10 * g.c * Real.log (1 / g.c)) / r.a

lemma penalty_nonneg : 0 ≤ g.penalty := favg_nonneg fun σ =>
  add_nonneg (favg_nonneg <| g.b_nonneg σ) (Psi.charge_nonneg ..)

lemma bill_nonneg : 0 ≤ g.bill := by
  have : 0 ≤ Real.log (1 / g.c) :=
    Real.log_nonneg ((one_le_div g.pos).mpr (g.upper.trans <| by norm_num))
  exact div_nonneg (add_nonneg
    (add_nonneg (mul_nonneg r.tau_pos.le g.radius)
      (div_nonneg g.penalty_nonneg g.pos.le))
    (mul_nonneg (mul_nonneg (by norm_num) g.pos.le) this)) r.a_pos.le

/-- The identity gauge. -/
def unit (r : Reading) (c : ℝ) (lo : r.tau ≤ c) (hi : c ≤ 1 / 2)
    (D : (r.F →+* ℂ) → ℝ) (hD : 0 ≤ favg D)
    (H b : (r.F →+* ℂ) → r.lab → ℝ) (hH : ∀ σ x, 0 ≤ H σ x)
    (hb : ∀ σ x, 0 ≤ b σ x)
    (hd : ∀ (σ : r.F →+* ℂ) x, (1 + 5 * c^2) * Real.exp (D σ) + ‖σ (r.y x)‖ ≤
      Real.exp (D σ + H σ x)) : Gauge r where
  c := c
  lower := lo
  upper := hi
  K := r.F
  inc := le_rfl
  Q := X
  monic := monic_X
  deg := by simp
  integral j := by
    rw [coeff_X]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  D := D
  radius := hD
  H := H
  b := b
  H_nonneg := hH
  b_nonneg := hb
  disk σ x z h := by
    have he : GField.incl (le_refl r.F) (r.y x) = r.y x :=
      r.F.emb.injective <| GField.emb_incl ..
    rw [he] at h
    simpa using (norm_le_norm_sub_add z _).trans ((add_le_add_left h _).trans (hd σ x))

instance (r : Reading) : Nonempty (Gauge r) := by
  refine ⟨unit r (1/2) r.tau_le_half le_rfl (fun _ => 0) (favg_nonneg fun _ => le_rfl)
    (fun σ x => 3 + ‖σ (r.y x)‖) (fun _ _ => 0)
    (by intros; positivity) (fun _ _ => le_rfl) ?_⟩
  intro σ x
  rw [Real.exp_zero]
  exact le_trans (by linarith : _ ≤ 0 + (3 + ‖σ (r.y x)‖) + 1) (Real.add_one_le_exp _)

end Gauge

/-- Full physical height bounds at unit rate. -/
def Reading.budget (r : Reading) : Set ℝ := Set.range (fun g : Gauge r => g.bill)

lemma Reading.budget_nonempty (r : Reading) : r.budget.Nonempty := Set.range_nonempty _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

/-!
# Narrow-band cost estimates
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Real

def Reading.Y (r : Reading) (D : (r.F →+* ℂ) → ℝ) (σ : r.F →+* ℂ) (x : r.lab) : ℝ :=
  posLog (‖σ (r.y x)‖ * exp (-D σ))

def Reading.Moment (r : Reading) (D : (r.F →+* ℂ) → ℝ) : Prop :=
  ∀ σ, favg (fun x => r.Y D σ x ^ 2) ≤ 1

/-- Derived bounds at unit rate (`realization:T:cost`). -/
class Narrow : Prop where
  coarse (r : Reading) (D) : r.Moment D →
    ∃ c ∈ r.budget, c ≤ r.nu * favg D + 100 / r.a
  narrow (r : Reading) (D) : r.Moment D →
    ∃ c ∈ r.budget, c ≤ r.nu * favg D + 100 / r.a *
      r.tau ^ (1/3 : ℝ) * (log (exp 1 / r.tau)) ^ (2/3 : ℝ)
  narrow_exact (r : Reading) (D) : (∀ σ x, r.Y D σ x = 0) →
    ∃ c ∈ r.budget, c ≤ r.nu * favg D + 100 / r.a * r.tau * log (exp 1 / r.tau)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
