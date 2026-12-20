module
public import OAI.NumberTheory.BSD.C02.Fiscal.Cash

/-!
# The sharp archimedean estimate: interface

A final test is made of records and strictly-positive-size matrix observations
(no sensors). It can read an exposed symbol (`X`) and a private fresh letter
(`Y`). We start from any valid background exposing such a symbol at zero.
Apply a simultaneous positive scaling to the final test.

For large scale s the archimedean increment is bounded by the slope extrapolated
from even larger scale, **plus the matrix charge**. Uniform in the background,
its alphabets etc. This permits taking limits in the background and using
cruder uniform bounds on the archimedean excess at the larger scale.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Config

open RankCircuits hiding Config
open Filter

variable {S : Scene} {K α β : Type} [Field K]

section
variable {O : Objects} {x y : Config O S K α}

def Final (x : Config O S K α) : Prop :=
  x.sensors = 0 ∧ ∀ z ∈ x.matrices, 0 < z.size

lemma Final.good (h : x.Final) : x.Good :=
  ⟨by simp [h.1], fun _ hz => (h.2 _ hz).le⟩

@[simp] lemma final_zero : (0 : Config O S K α).Final := by simp [Final]

@[simp] lemma final_add : (x + y).Final ↔ x.Final ∧ y.Final := by
  simp [Final, or_imp, forall_and, and_and_and_comm]

lemma Final.add (hx : x.Final) (hy : y.Final) : (x + y).Final :=
  final_add.mpr ⟨hx, hy⟩

@[simp] lemma final_record {p : S.Site} {B : Type*} {f : α → B} :
    (record (O := O) (K := K) p f).Final := by simp [Final]

@[simp] lemma final_matrix {w : O.payload} {f : α → O.X w} {c s : ℝ} :
    (matrix (O := O) (S := S) (K := K) w f c s).Final ↔ 0 < s := by
  simp [Final, matrix]

@[simp] lemma final_pull (f : β → α) : (pull f x).Final ↔ x.Final := by
  simp [Final, pull]

@[simp] lemma final_shift (c) : (shift c x).Final ↔ x.Final := by
  simp [Final, shift]

lemma final_scale {c : ℝ} (hc : 0 < c) : (scale c x).Final ↔ x.Final := by
  simp [Final, scale, mul_pos_iff_of_pos_left hc]

@[simp] lemma final_sum {I : Type*} (s : Finset I) (w : I → Config O S K α) :
    (∑ i ∈ s, w i).Final ↔ ∀ i ∈ s, (w i).Final := by
  classical
  induction s using Finset.induction_on <;> simp [*]

end

/-- Total matrix charge for a configuration (used for final tests). -/
def charge (σ : Arch K) : Config (.cash K) S K α →+ ℝ where
  toFun x := (x.matrices.map fun z => Cash.charge z.val σ).sum
  map_zero' := by simp
  map_add' _ _ := by simp

section
variable (σ : Arch K) {x : Config (.cash K) S K α}

@[simp] lemma charge_record {B : Type*} (p : S.Site) (f : α → B) :
    charge σ (record p f) = 0 := by simp [charge]

@[simp] lemma charge_matrix (w : Cash K) (f : α → w.X) (c s : ℝ) :
    charge σ (matrix (S := S) w f c s) = w.charge σ := by simp [charge, matrix]

@[simp] lemma charge_pull (f : β → α) :
    charge σ (pull f x) = charge σ x := by simp [charge, pull]

@[simp] lemma charge_scale (c : ℝ) : charge σ (scale c x) = charge σ x := by
  simp [charge, scale]

@[simp] lemma charge_shift (c : ℝ) : charge σ (shift c x) = charge σ x := by
  simp [charge, shift]

end

variable [NumberField K]

/-- Archimedean increment in a fresh test. -/
def Costs.archInc (P : Costs (.cash K) S K) (σ : Arch K) {X Y : Type} [Finite Y] [Nonempty Y]
    [Finite α] [Nonempty α] (x : Config (.cash K) S K α) (f : α → X)
    (T : Config (.cash K) S K (X × Y)) (s : ℝ) : ℝ :=
  P.cost (.arch σ) (Config.pull (@Prod.fst α Y) x +
    Config.pull (Prod.map f id) (Config.scale s T)) - P.cost (.arch σ) x

/-- Sharp Archimedean comparison with matrix charge, uniform in background. -/
def Costs.Exact (P : Costs (.cash K) S K) : Prop :=
  ∀ (σ : Arch K) {X Y : Type} [Finite Y] [Nonempty Y]
    (T : Config (.cash K) S K (X × Y)), T.Final →
    ∃ C : ℝ, ∀ᶠ s in atTop, ∀ r : ℝ, 1 ≤ r →
      ∀ {α : Type} [Finite α] [Nonempty α] (x : Config (.cash K) S K α) (f : α → X),
      x.Valid → x.Holds 0 f →
      (Config.pull (@Prod.fst α Y) x + Config.pull (Prod.map f id) T).Valid →
      P.archInc σ x f T s ≤ (P.archInc σ x f T (r * s) + C) / r + charge σ T

end OAI.NumberTheory.BSD.C02.Mill.Config
