module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Statement
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Partition
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Tune

/-! Rent for complete histories.

The functional on cuts is defined so that its increments for a test
measure *savings* on an upper bound. It is submodular monotone.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {g n k : ℕ}

/-- Full central history choices. -/
abbrev Cells (g k : ℕ) := Axis g → Fin k

/-- Lower simplex score on central cells (also for probe cells when one
axis isn't in this sum; we use the slack proportional to total dimension). -/
def credit (g : ℕ) {ι : Type*} [Fintype ι] (x : ι → Fin k) : ℝ :=
  max (1 - 2 * (g + 1 : ℝ) * η k - ∑ i, ((x i).val + 1 : ℝ) / k) 0

lemma credit_mem (g : ℕ) {ι : Type*} [Fintype ι] (x : ι → Fin k) :
    credit g x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_max_right .., max_le (sub_le_self _ (by positivity) |>.trans ?_) zero_le_one⟩
  unfold η; exact sub_le_self _ (by positivity)

variable {L : Type 1} [RankLat L]

structure Rent (c : L → ℝ) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  mono : Monotone c
  cap {s : Step L} : s.Valid → s.diff c ≤ w * s.rank
  submod (x y) : c (x ⊓ y) + c (x ⊔ y) ≤ c x + c y

/-- Credit central cells' rent, weighted by the lower scores,
and divide by the mass parameter. -/
def tax (n : ℕ) (j : Scale g) (c : L → ℝ) (s : Cells g k → Step L) : ℝ :=
  (∑ x, credit g x * (s x).diff c) / mass n j

variable {j : Scale g} {c : L → ℝ} {w : ℝ}

lemma Rent.diff_nonneg (h : Rent c w) {s : Step L} (v : s.Valid) : 0 ≤ s.diff c :=
  sub_nonneg.mpr (h.mono v)

lemma Rent.tax_nonneg (h : Rent c w) (hn : 0 < n) {s : Cells g k → Step L}
    (v : ∀ x, (s x).Valid) : 0 ≤ tax n j c s :=
  div_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (credit_mem g x).1 (h.diff_nonneg (v x))) (mass_pos hn j).le

lemma Rent.tax_le (h : Rent c w) (hn : 0 < n) {s : Cells g k → Step L}
    (v : ∀ x, (s x).Valid)
    (m : ∑ x, credit g x * (s x).rank ≤ mass n j) :
    tax n j c s ≤ w := by
  refine (div_le_iff₀ (mass_pos hn j)).mpr
    (le_trans ?_ (mul_le_mul_of_nonneg_left m h.nonneg))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by
    rw [mul_left_comm w]
    exact mul_le_mul_of_nonneg_left (h.cap (v x)) (credit_mem g x).1

lemma Rent.marginal (h : Rent c w) {x y} (le : x ≤ y) (z) :
    c (y ⊔ z) - c y ≤ c (x ⊔ z) - c x := by
  have e := h.submod y (x ⊔ z)
  rw [← sup_assoc, sup_eq_left.mpr le] at e
  linarith only [e, h.mono (show x ≤ y ⊓ (x ⊔ z) from le_inf le le_sup_left)]

lemma Rent.mono_width (h : Rent c w) {z : ℝ} (le : w ≤ z) : Rent c z :=
  ⟨h.nonneg.trans le, h.mono, fun v => (h.cap v).trans
    (mul_le_mul_of_nonneg_right le v.rank_nonneg), h.submod⟩

variable [FlagTheory.{1}]

def saving (f : F L) (b : ℝ) (x : L) := b * len x - bill f x

lemma diff_saving (s : Step L) (f : F L) (b : ℝ) :
    s.diff (saving f b) = b * s.rank - s.diff (bill f) := by
  unfold Step.rank Step.diff saving
  ring

lemma full_saving (one : total L = 1) (f : F L) (b : ℝ) :
    Step.full.diff (saving f b) = b - len f := by
  rw [diff_saving, Step.full_rank, one, mul_one, Step.full_diff]

lemma saving_rent {a b : ℝ} (ab : a ≤ b) {f : F L} (cap : InCap a b f) :
    Rent (saving f b) (b - a) := by
  constructor
  · exact sub_nonneg.mpr ab
  · intro x y le
    have v : (Step.mk x y).Valid := le
    apply sub_nonneg.mp
    change 0 ≤ (Step.mk x y).diff (saving f b)
    rw [diff_saving, ← Step.diff_anchor]
    exact sub_nonneg.mpr (v.diff_mono cap.2)
  · intro s v
    rw [diff_saving, sub_mul, ← s.diff_anchor a]
    exact sub_le_sub le_rfl (v.diff_mono cap.1)
  · intro x y
    unfold saving
    linear_combination bill_sup f x y + b * (len_val x y)

lemma Tracks.tax_bound (hn : 0 < n)
    {p : Finset (Step L)} {t : Set (F L)} (h : Tracks p t)
    {f u v : F L} {b : ℝ} (hf : f ∈ t) (avg : len f = mass n j)
    {s : Cells g k → Step L} (inj : Function.Injective s) (mem : ∀ x, s x ∈ p)
    (solid : ∀ x, (s x).Solid f (credit g x))
    (uv : u ≤ v) (cap : v ≤ anchor b) :
    ∑ r ∈ p, r.earn f u ≤ mass n j * (b - tax n j (saving v b) s) := by
  apply (Finset.sum_le_sum (fun r _ => r.earn_mono f uv)).trans
  apply (h.sum_earn_le hf cap inj mem (credit_mem g) solid).trans
  rw [avg, mul_comm b, mul_sub, tax, mul_div_cancel₀ _ (mass_pos hn j).ne']
  simp only [diff_saving, le_refl]

end OAI.NumberTheory.BSD.RADCOM.Find.Search
