module

public import OAI.NumberTheory.Langlands.Fr.Clasp.ClaspGeometry
public import OAI.NumberTheory.Langlands.Fr.RibbonFare
public import OAI.NumberTheory.Langlands.Fr.Ribbon.RibbonSum
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Bill calculations for binary temperatures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fr.Clasp

open Matrix Digit LatticeModifications.Period MeasureTheory
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type}
variable {r : ℝ → Clasp p ι α} {c : α → Cell p ι}
variable {g b : GL ι ℚ_[p]} {T B h k : ℝ}
variable {d d' : α → ι → ℝ}

local notation "rs" => (fun u => Clasp.joined (r u))
local notation "topR" => (fun u => Clasp.first (r u))
local notation "ctr" => (fun u => Clasp.mid (r u))
local notation "bill" => Ribbon.bill rs (cells c)
local notation "P" => physical p (Rel g b)
local notation "sh" => shell r c g b

/-- Indicator of hot steps. -/
def light (_ : ℝ) (a : Bool × α) (_ : ι) : ℝ := if a.1 then 1 else 0

/-- Offset in temperature units. -/
def shift (d : α → ι → ℝ) (u : ℝ) (a : Bool × α) (i : ι) := Real.exp u * d a.2 i

lemma join_sum (x : Clasp p ι α) (c : α → Cell p ι)
    (f : Bool × α → ι → ℝ) :
    x.joined.sum (cells c) f =
    x.head.sum c (fun a => f (true,a)) + x.tail.sum c (fun a => f (false,a)) := by
  simp [joined, Ribbon.sum, cells, head, tail, Function.comp_def]

variable (r c) in
/-- Quadratic cost of the offset, summing over all cells. -/
def energy (d : α → ι → ℝ) := bill (fun u a i => shift d u a i ^ 2)

lemma moment_eq :
    moment r c d = bill (fun u a i => light u a i * shift d u a i) := by
  simp [moment, Ribbon.bill, join_sum, light, shift, Ribbon.sum_zero, Ribbon.sum_mul_left]

lemma rest_eq :
    rest r c d = bill (fun u a i => (1 - light u a i) * shift d u a i) := by
  simp [rest, Ribbon.bill, join_sum, light, shift, Ribbon.sum_zero, Ribbon.sum_mul_left]

lemma energy_smul (s : ℝ) : energy r c (s • d) = s ^ 2 * energy r c d := by
  rw [energy, energy, ← Ribbon.bill_mul_left]
  apply Ribbon.bill_congr
  intros
  simp only [shift, Pi.smul_apply, smul_eq_mul]
  ring

@[simp] lemma energy_zero : energy r c 0 = 0 := by
  simpa using energy_smul (r:=r) (c:=c) (d:=0) 0

@[simp] lemma moment_zero : moment r c 0 = 0 := by simp [moment_eq, shift, Ribbon.bill_zero]

namespace Based

variable (hr : Based r c g b T B h k)
include hr

lemma integrable {f : ℝ → Bool × α → ι → ℝ} (hf : ∀ a i, Continuous (fun u => f u a i)) :
    Ribbon.Billable rs (cells c) f :=
  Ribbon.billable_of_continuous hr.ribbon.step _ hf

lemma offset : moment r c d + rest r c d = bill (shift d) := by
  rw [moment_eq, rest_eq, ← Ribbon.bill_add]
  · apply Ribbon.bill_congr
    intros
    ring
  all_goals apply hr.integrable; unfold light shift; fun_prop

lemma affine_moment (t : ℝ) :
    moment r c (d + t • d') = moment r c d' * t + moment r c d := by
  rw [moment_eq, moment_eq, moment_eq, mul_comm _ t, ← Ribbon.bill_mul_left, ← Ribbon.bill_add]
  · apply Ribbon.bill_congr
    intros
    simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  all_goals apply hr.integrable; unfold light shift; fun_prop

variable [DegreeAPI p]

lemma light_bill : bill light = rate g ctr - rate g topR := by
  unfold rate height
  rw [sub_sub_sub_cancel_right, ← integral_sub
    (integrable_deg (hr.step.map mid)) (integrable_deg (hr.step.map first))]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have e := (hr.fit u hu).head.deg_last
  rw [join_sum]
  change (r u).head.sum c (fun _ _ => 1) + (r u).tail.sum c (fun _ _ => 0) = _
  rw [Ribbon.sum_zero, add_zero]
  exact (sub_eq_of_eq_add' e).symm

lemma cost_bill (t : ℝ) :
    bill (temp d t) = t * (rate g ctr - rate g topR) + bill (shift d) := by
  rw [← hr.light_bill, ← Ribbon.bill_mul_left, ← Ribbon.bill_add]
  · apply Ribbon.bill_congr
    rintro u _ ⟨_|_,a⟩ _ i _ <;> simp [light, temp, shift]
  · apply hr.integrable; unfold light; fun_prop
  · apply hr.integrable; unfold shift; fun_prop

lemma sq_bill (t : ℝ) :
    bill (fun u a i => temp d t u a i ^ 2) =
      t^2 * (rate g ctr - rate g topR) + (2*t * moment r c d + energy r c d) := by
  rw [← hr.light_bill, moment_eq, energy,
    ← Ribbon.bill_mul_left, ← Ribbon.bill_mul_left]
  rw [← Ribbon.bill_add, ← Ribbon.bill_add]
  · apply Ribbon.bill_congr
    rintro u _ ⟨_|_,a⟩ _ i _ <;> simp [light, temp, shift]
    ring
  all_goals
    apply hr.integrable
    try unfold light
    try unfold shift
    fun_prop

variable [RibbonAPI p]

omit [DegreeAPI p] in
lemma cal {t : ℝ} (hd : Spaced r c h d) (ht : t ∈ Set.Icc B T) :
    Ribbon.Calibrated rs (cells c) g b t (temp d t) :=
  (RibbonAPI.exactness (hr.ribbon.shorten ht.2)).cal (hr.weights hd ht.1)

omit [DegreeAPI p] in
lemma window {t : ℝ} (hd : Spaced r c h d) (ht : t ∈ Set.Icc B T) :
    (P).Window 0 t (sh d t) :=
  Clasp.window (eqOn d t) (hr.cal hd ht).window

lemma cost {t : ℝ} (hd : Spaced r c h d) (ht : t ∈ Set.Icc B T) :
    (P).cost (sh d t) = rate g ctr * t + bill (shift d) := by
  rw [cost_congr (eqOn d t), (hr.cal hd ht).cost, hr.cost_bill]
  change rate g topR * t + _ = _
  ring

lemma norm {t : ℝ} (hd : Spaced r c h d) (ht : t ∈ Set.Icc B T) :
    (P).dSq (sh d t) (P).std =
      rate g ctr*t^2 + 2*moment r c d*t + energy r c d := by
  rw [dSq_congr (eqOn d t) (fun _ _ => rfl), (hr.cal hd ht).norm, hr.sq_bill]
  change rate g topR * _ + _ = _
  ring

lemma metric {s t : ℝ}
    (hd : Spaced r c h d) (ht : t ∈ Set.Icc B T)
    (hd' : Spaced r c h d') (hs : s ∈ Set.Icc B T) :
    (P).dSq (sh d t) (sh d' s) =
      rate g ctr*(t-s)^2 + 2*moment r c (d-d')*(t-s) + energy r c (d-d') := by
  have e : (fun u a i => (temp d t u a i - temp d' s u a i)^2)
      = (fun u a i => temp (d-d') (t-s) u a i ^ 2) := by
    funext u a i
    simp only [temp, Pi.sub_apply]
    split <;> ring
  rw [dSq_congr (eqOn d t) (eqOn d' s),
    (RibbonAPI.exactness hr.ribbon).metric ht.2 hs.2
      (hr.weights hd ht.1) (hr.weights hd' hs.1), e, hr.sq_bill]
  change rate g topR * _ + _ = _
  ring

lemma dSq {t : ℝ} (ht : t ∈ Set.Icc B T)
    (hd : Spaced r c h d) (hd' : Spaced r c h d') :
    (P).dSq (sh d t) (sh d' t) = energy r c (d-d') := by
  simp [hr.metric hd ht hd' ht]

end Based
end OAI.NumberTheory.Langlands.Fr.Clasp
