module

public import OAI.NumberTheory.BSD.C05.Flags.Basic
public import OAI.NumberTheory.BSD.Prob.Degree.Basic

/-!
# Grading scalar degrees

For a finite family of degrees `D`, `Degree.pi D` is the product system, with
additive ranks (not normalized) and additive degrees. Given instead one degree
`D` and `hg : D.GradingRegular g` (an exhaustion with regular endpoints), the
associated graded system `D.graded hg` is the product of the interval systems
`D.cell hg i`. Grading cuts from the original lattice weakly increases degree,
by supermodularity.

Here regularity of a grading doesn't require any growth condition after grading,
only regularity of endpoint cuts. See later files for flags and energy.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.Degree

/-! ## Semicontinuity of finite sums -/

lemma usc_add {X : Type*} [TopologicalSpace X] {f g : X → WithBot ℝ}
    (hf : UpperSemicontinuous f) (hg : UpperSemicontinuous g) :
    UpperSemicontinuous (fun x => f x + g x) := by
  have split (a b : WithBot ℝ) (r : ℝ) (h : a + b < r) :
      ∃ t : ℝ, a < t ∧ b < ((r - t : ℝ) : WithBot ℝ) := by
    induction a <;> induction b
    · exact ⟨0, by simp, by simp⟩
    · rename_i b
      exact ⟨r-b-1, by simp, WithBot.coe_lt_coe.mpr (by linarith)⟩
    · rename_i a
      exact ⟨a+1, WithBot.coe_lt_coe.mpr (by simp), by simp⟩
    · rename_i a b
      rw [← WithBot.coe_add, WithBot.coe_lt_coe] at h
      exact ⟨(r+a-b)/2, WithBot.coe_lt_coe.mpr (by linarith),
        WithBot.coe_lt_coe.mpr (by linarith)⟩
  intro x r h
  induction r with
  | bot => exact (not_lt_bot h).elim
  | coe r =>
    obtain ⟨t, ht, ht'⟩ := split _ _ _ h
    filter_upwards [hf x _ ht, hg x _ ht'] with y hy hy'
    calc
      f y + g y ≤ ↑t + g y := add_le_add hy.le le_rfl
      _ < ↑t + ↑(r - t : ℝ) := WithBot.add_lt_add_of_le_of_lt (by simp) le_rfl hy'
      _ = ↑r := by rw [← WithBot.coe_add, add_sub_cancel]

lemma usc_sum {X : Type*} [TopologicalSpace X] {ι : Type*} {f : ι → X → WithBot ℝ}
    (hf : ∀ i, UpperSemicontinuous (f i)) (s : Finset ι) :
    UpperSemicontinuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const.upperSemicontinuous
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact usc_add (hf i) ih

lemma exists_small_errors (ι : Type*) [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∑ _i : ι, δ < ε := by
  refine ⟨ε / (Fintype.card ι + 1), by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc]
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-! ## Products -/
section Pi

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]
variable (D : ∀ i, Degree (M i))

/-- Product system with sum length and sum degree. -/
def pi : Degree (LatPi M) :=
  of (fun x => ∀ i, (D i).reg (x i))
    (fun x => ∑ i, (D i).d (x i))
    (fun i => (D i).reg_bot) (fun i => (D i).reg_top)
    (fun ha hb i => (D i).reg_inf (ha i) (hb i))
    (fun ha hb i => (D i).reg_sup (ha i) (hb i))
    (by simp)
    (fun ha hb => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => (D i).supermod (ha i) (hb i))
    (by
      choose C hC using fun i => (D i).bdd
      exact ⟨∑ i, C i, fun x hx => Finset.sum_le_sum fun i _ => hC i _ (hx i)⟩)

@[simp] lemma reg_pi {x : LatPi M} :
    (pi D).reg x ↔ ∀ i, (D i).reg (x i) := Iff.rfl

lemma d_pi {x : LatPi M} (hx : (pi D).reg x) :
    (pi D).d x = ∑ i, (D i).d (x i) := by
  classical
  exact ite_eq_left hx

@[simp] lemma d_pi_top :
    (pi D).d ⊤ = ∑ i, (D i).d ⊤ :=
  d_pi D (pi D).reg_top

lemma extd_pi (x : LatPi M) :
    (pi D).extd x = ∑ i, (D i).extd (x i) := by
  classical
  by_cases hx : (pi D).reg x
  · rw [extd_eq _ hx, d_pi _ hx, WithBot.coe_sum]
    exact Finset.sum_congr rfl fun i _ => ((D i).extd_eq (hx i)).symm
  · rw [extd_not _ hx]
    rw [reg_pi] at hx
    obtain ⟨i, hi⟩ := not_forall.mp hx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), extd_not _ hi, WithBot.bot_add]

lemma closed_pi (h : ∀ i, (D i).Closed) : (pi D).Closed := by
  rw [closed_iff_usc, funext (extd_pi D)]
  exact usc_sum (fun i => (h i).usc.comp (WProd.uniformContinuous_apply i).continuous) _

lemma call_pi (t : ℝ) : (pi D).call t = ∑ i, (D i).call t := by
  have obj (x : LatPi M) (hx : (pi D).reg x) :
      (pi D).d x - t * len x = ∑ i, ((D i).d (x i) - t * len (x i)) := by
    simp [d_pi _ hx, WProd.len_eq, Finset.mul_sum, Finset.sum_sub_distrib]
  apply le_antisymm
  · apply call_le
    intro x hx
    rw [obj x hx]
    exact Finset.sum_le_sum fun i _ => (D i).le_call (hx i) t
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hsum⟩ := exists_small_errors ι hε
    have approx (i : ι) : ∃ x, (D i).reg x ∧
        (D i).call t - δ < (D i).d x - t * len x := by
      by_contra! hh
      exact (sub_lt_self _ hδ).not_ge ((D i).call_le hh)
    choose x hx hx' using approx
    let y : LatPi M := WProd.mk x
    have hy : (pi D).reg y := hx
    calc
      ∑ i, (D i).call t ≤ ∑ i, ((D i).d (x i) - t * len (x i) + δ) :=
        Finset.sum_le_sum fun i _ => sub_le_iff_le_add.mp (hx' i).le
      _ ≤ (pi D).call t + ε := by
        rw [Finset.sum_add_distrib]
        exact add_le_add ((obj y hy).symm.trans_le ((pi D).le_call hy t)) hsum.le

end Pi

variable {L : Type*} [RankLat L] (D : Degree L)

/-! ## Means -/

/-- Degree of the whole divided by length (zero if trivial). -/
def mean : ℝ := D.d ⊤ / total L

/-- Subtract the mean slope. -/
def center : Degree L := D.shift (-D.mean)

lemma mean_mul_total : D.mean * total L = D.d ⊤ := by
  by_cases h : total L = 0
  · rw [h, mul_zero, len_eq_zero.mp h, d_bot]
  exact div_mul_cancel₀ _ h

lemma total_mul_mean : total L * D.mean = D.d ⊤ :=
  (mul_comm ..).trans D.mean_mul_total

@[simp] lemma reg_center : D.center.reg = D.reg := rfl

lemma d_center {x} (hx : D.reg x) :
    D.center.d x = D.d x - D.mean * len x := by
  rw [center, d_shift _ hx, neg_mul]
  rfl

@[simp] lemma d_center_top : D.center.d ⊤ = 0 := by
  rw [d_center _ D.reg_top, show len (⊤ : L) = total L from rfl, mean_mul_total, sub_self]

lemma Closed.center {D : Degree L} (h : D.Closed) : D.center.Closed :=
  h.shift _

/-! ## Graded systems -/

variable {g : Grading L}

/-- Regular endpoints (all vertices regular). -/
def GradingRegular (g : Grading L) : Prop :=
  ∀ i, D.reg (g.lo i) ∧ D.reg (g.hi i)

/-- Degree on one step of the grading. -/
def cell (hg : D.GradingRegular g) (i : g.I) : Degree (g.Cell i) :=
  D.interval (hg i).1 (hg i).2

/-- Associated graded system. -/
def graded (hg : D.GradingRegular g) : Degree g.Gr :=
  pi (D.cell hg)

/-- Mean slope on a step (intended on regular endpoints). -/
def cellMean (g : Grading L) (i : g.I) : ℝ :=
  (D.d (g.hi i) - D.d (g.lo i)) / total (g.Cell i)

variable {i : g.I}

@[simp] lemma reg_cell {hg : D.GradingRegular g} {x : g.Cell i} :
    (D.cell hg i).reg x ↔ D.reg (x : L) := Iff.rfl

lemma d_cell {hg : D.GradingRegular g} {x : g.Cell i} (hx : D.reg (x : L)) :
    (D.cell hg i).d x = D.d x - D.d (g.lo i) :=
  D.d_interval hx

@[simp] lemma d_cell_top (hg : D.GradingRegular g) (i : g.I) :
    (D.cell hg i).d ⊤ = D.d (g.hi i) - D.d (g.lo i) :=
  D.d_cell (hg i).2

@[simp] lemma mean_cell (hg : D.GradingRegular g) (i : g.I) :
    (D.cell hg i).mean = D.cellMean g i := by
  rw [mean, d_cell_top, cellMean]

lemma cellMean_mul_total (g : Grading L) (i : g.I) :
    D.cellMean g i * total (g.Cell i) = D.d (g.hi i) - D.d (g.lo i) := by
  by_cases h : total (g.Cell i) = 0
  · have : g.hi i = g.lo i := congrArg Subtype.val (len_eq_zero.mp h)
    rw [h, mul_zero, this, sub_self]
  exact div_mul_cancel₀ _ h

lemma Closed.cell {D : Degree L} (h : D.Closed) (hg : D.GradingRegular g) (i : g.I) :
    (D.cell hg i).Closed :=
  h.interval _ _

@[simp] lemma reg_graded {hg : D.GradingRegular g} {x : g.Gr} :
    (D.graded hg).reg x ↔ ∀ i, D.reg (x i : L) := Iff.rfl

lemma d_graded {hg : D.GradingRegular g} {x : g.Gr} (hx : (D.graded hg).reg x) :
    (D.graded hg).d x = ∑ i, (D.d (x i) - D.d (g.lo i)) := by
  rw [graded, d_pi _ hx]
  exact Finset.sum_congr rfl fun i _ => D.d_cell (hx i)

@[simp] lemma d_graded_top (hg : D.GradingRegular g) :
    (D.graded hg).d ⊤ = D.d ⊤ := by
  simp only [graded, d_pi_top, d_cell_top, g.tele, d_bot, sub_zero]

lemma Closed.graded {D : Degree L} (h : D.Closed) (hg : D.GradingRegular g) :
    (D.graded hg).Closed :=
  closed_pi _ (h.cell hg)

lemma reg_grade (hg : D.GradingRegular g) {x : L} (hx : D.reg x) :
    (D.graded hg).reg (g.grade x) :=
  fun i => D.reg_sup (hg i).1 (D.reg_inf (hg i).2 hx)

/-- Grading weakly increases degree. -/
lemma d_le_grade (hg : D.GradingRegular g) {x : L} (hx : D.reg x) :
    D.d x ≤ (D.graded hg).d (g.grade x) := by
  rw [d_graded _ (D.reg_grade hg hx)]
  calc
    D.d x = ∑ i, (D.d (g.hi i ⊓ x) - D.d (g.lo i ⊓ x)) := by
      simpa using (g.tele (fun y => D.d (y ⊓ x))).symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      change _ ≤ D.d (g.lo i ⊔ (g.hi i ⊓ x)) - _
      have hh := D.supermod (hg i).1 (D.reg_inf (hg i).2 hx)
      rw [← inf_assoc, inf_eq_left.mpr (g.le i)] at hh
      linarith only [hh]

end OAI.NumberTheory.BSD.Degree
