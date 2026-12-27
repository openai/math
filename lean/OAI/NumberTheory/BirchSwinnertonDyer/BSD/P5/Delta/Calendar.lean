module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

noncomputable section

/-- The large period and the auxiliary vertex. -/
structure Calendar (ι : Type) where
  o : ι
  l : ℝ
  big : 1 ≤ l

namespace Calendar

variable {ι : Type} (k : Calendar ι)

lemma pos : 0 < k.l := zero_lt_one.trans_le k.big

abbrev Time : Type := Set.Ico 0 k.l
abbrev Sky : Type := ι → k.Time

/-- Correction from absolute to relative winding. -/
def offset (i : ι) (r : k.Sky) : ℤ :=
  if (r i : ℝ) < r k.o then 1 else 0

def theta (i : ι) (r : k.Sky) : ℝ :=
  (r i : ℝ) - r k.o + k.offset i r * k.l

@[simp] lemma offset_o (r : k.Sky) : k.offset k.o r = 0 := by simp [offset]
@[simp] lemma theta_o (r : k.Sky) : k.theta k.o r = 0 := by simp [theta]

lemma offset_eq (i : ι) (r : k.Sky) : k.offset i r = 0 ∨ k.offset i r = 1 := by
  unfold offset; split <;> simp

lemma theta_mem (i : ι) (r : k.Sky) : k.theta i r ∈ Set.Ico 0 k.l := by
  have h1 := (r i).property.1
  have h2 := (r i).property.2
  have h3 := (r k.o).property.1
  have h4 := (r k.o).property.2
  unfold theta offset
  split <;> constructor <;> push_cast <;> linarith

lemma measurable_val (i : ι) :
    Measurable (fun r : k.Sky ↦ (r i : ℝ)) :=
  measurable_subtype_coe.comp (measurable_pi_apply i)

lemma measurable_offset (i : ι) : Measurable (k.offset i) :=
  Measurable.ite (measurableSet_lt (k.measurable_val i) (k.measurable_val k.o))
    measurable_const measurable_const

lemma measurable_theta (i : ι) : Measurable (k.theta i) := by
  have h : Measurable (fun z : ℤ ↦ (z:ℝ) * k.l) := measurable_of_countable _
  exact ((k.measurable_val i).sub (k.measurable_val k.o)).add (h.comp (k.measurable_offset i))

/-- Lifted time. -/
def time (m : ι → ℤ) (r : k.Sky) (i : ι) : ℝ :=
  k.theta i r + m i * k.l

lemma measurable_time (m : ι → ℤ) (i : ι) :
    Measurable (fun r ↦ k.time m r i) :=
  (k.measurable_theta i).add measurable_const

/-- Spoke winding at the lifted times, relative to absolute phase coordinates. -/
def winding (m : ι → ℤ) (r : k.Sky) (i j : ι) : ℤ :=
  m i - m j + k.offset i r - k.offset j r

lemma sub_time (m : ι → ℤ) (r : k.Sky) (i j : ι) :
    k.time m r i - k.time m r j =
      k.theta i r - k.theta j r + ((m i - m j : ℤ) : ℝ) * k.l := by
  unfold time; push_cast; ring

lemma sub_time_abs (m : ι → ℤ) (r : k.Sky) (i j : ι) :
    k.time m r i - k.time m r j =
      (r i : ℝ) - r j + k.winding m r i j * k.l := by
  unfold time winding theta; push_cast; ring

lemma offset_congr {r s : k.Sky} {i : ι} (ho : r k.o = s k.o) (hi : r i = s i) :
    k.offset i r = k.offset i s := by simp [offset, hi, ho]

lemma theta_congr {r s : k.Sky} {i : ι} (ho : r k.o = s k.o) (hi : r i = s i) :
    k.theta i r = k.theta i s := by simp [theta, hi, ho, k.offset_congr ho hi]

abbrev Bin := Fin (⌊1000 * k.l⌋₊ + 1)
abbrev Cell (I : Finset ι) := I → k.Bin

def base (a : k.Bin) : ℝ := (a.val : ℝ) / 1000

def top (a : k.Bin) : ℝ := min (k.base a + 1 / 1000) k.l

def range (a : k.Bin) : Set ℝ := Set.Ico (k.base a) (k.top a)

lemma range_subset (a : k.Bin) : k.range a ⊆ Set.Ico 0 k.l :=
  Set.Ico_subset_Ico (by unfold base; positivity) (min_le_right ..)

def cell (I : Finset ι) (r : k.Sky) : k.Cell I :=
  fun i ↦ ⟨⌊1000 * k.theta i r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (k.theta_mem i r).2.le (by norm_num)))⟩

def region {I : Finset ι} (c : k.Cell I) : Set k.Sky := {r | k.cell I r = c}

variable {I J : Finset ι}

lemma cell_eq_iff (r : k.Sky) (i : I) (a : k.Bin) :
    k.cell I r i = a ↔ k.theta i r ∈ k.range a := by
  have h := (k.theta_mem i r).2
  have hlo := (k.theta_mem i r).1
  change _ ↔ k.base a ≤ _ ∧ _ < min (k.base a + 1 / 1000) k.l
  rw [lt_min_iff, and_iff_left h, Fin.ext_iff]
  unfold base cell
  rw [Nat.floor_eq_iff (by positivity)]
  exact and_congr (by constructor <;> intro <;> linarith)
    (by constructor <;> intro <;> linarith)

lemma mem_region {r : k.Sky} {c : k.Cell I} :
    r ∈ k.region c ↔ ∀ i, k.theta i r ∈ k.range (c i) :=
  funext_iff.trans (forall_congr' fun i ↦ k.cell_eq_iff r i (c i))

lemma measurable_region (c : k.Cell I) : MeasurableSet (k.region c) := by
  have : k.region c = ⋂ i : I, k.theta i ⁻¹' k.range (c i) :=
    by ext; simp only [Set.mem_iInter, Set.mem_preimage, mem_region]
  rw [this]
  exact MeasurableSet.iInter fun i ↦ (k.measurable_theta i) measurableSet_Ico

abbrev restr (h : I ⊆ J) (c : k.Cell J) : k.Cell I :=
  fun i ↦ c ⟨i, h i.property⟩

lemma region_mono (h : I ⊆ J) (c : k.Cell J) :
    k.region c ⊆ k.region (k.restr h c) :=
  fun _ hr ↦ congrArg (k.restr h) hr

/-- Detect equality of two lifts. -/
lemma unique {x : ℝ} {m n : ℤ}
    (h : |(x + m * k.l) - (x + n * k.l)| < k.l) : m = n := by
  rw [abs_lt] at h
  rcases lt_trichotomy m n with lt|eq|gt
  · have : (m:ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt lt
    have := mul_le_mul_of_nonneg_right this k.pos.le
    exfalso; linarith
  · exact eq
  · have : (n:ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt gt
    have := mul_le_mul_of_nonneg_right this k.pos.le
    exfalso; linarith

lemma theta_of_lift {r : k.Sky} {i : ι} {m : ι → ℤ}
    (h : k.time m r i - k.time m r k.o ∈ Set.Ico 0 k.l) :
    k.theta i r = k.time m r i - k.time m r k.o := by
  rw [sub_time, theta_o, sub_zero] at *
  have h' := k.theta_mem i r
  have e : m i - m k.o = 0 := by
    apply k.unique (x := k.theta i r)
    rw [Int.cast_zero, abs_lt]
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  rw [e]; simp

section axes

variable [DecidableEq ι]

/-- Active axes, including the origin. -/
def active (I : Finset ι) := insert k.o I

lemma active_o : k.o ∈ k.active I := Finset.mem_insert_self ..
lemma active_sub : I ⊆ k.active I := Finset.subset_insert ..

lemma active_mono (h : I ⊆ J) : k.active I ⊆ k.active J :=
  Finset.insert_subset_insert k.o h

lemma active_iff {i : ι} : i ∈ k.active I ↔ i = k.o ∨ i ∈ I := Finset.mem_insert

lemma cell_congr {r s : k.Sky} (h : ∀ i ∈ k.active I, r i = s i) :
    k.cell I r = k.cell I s := by
  funext i
  apply Fin.ext
  dsimp [cell]
  rw [k.theta_congr (h _ k.active_o) (h i (k.active_sub i.property))]

def baseAt (c : k.Cell I) (i : ι) : ℝ :=
  if h : i ∈ I then k.base (c ⟨i, h⟩) else 0

def center (c : k.Cell I) (m : ι → ℤ) (i : ι) : ℝ := k.baseAt c i + m i * k.l

lemma theta_bounds {r : k.Sky} {c : k.Cell I} (h : r ∈ k.region c)
    {i : ι} (hi : i ∈ k.active I) :
    k.theta i r ∈ Set.Ico (k.baseAt c i) (k.baseAt c i + 1 / 1000) := by
  unfold baseAt; split
  · have t := (k.mem_region.mp h) ⟨i, by assumption⟩
    exact ⟨t.1, t.2.trans_le (min_le_left ..)⟩
  · rw [(k.active_iff.mp hi).resolve_right (by assumption), theta_o]
    norm_num

lemma sub_time_close {r : k.Sky} {c : k.Cell I} (h : r ∈ k.region c)
    {i j : ι} (hi : i ∈ k.active I) (hj : j ∈ k.active I) (m : ι → ℤ) :
    |(k.time m r i - k.time m r j) - (k.center c m i - k.center c m j)| < 1 / 1000 := by
  have a := k.theta_bounds h hi
  have b := k.theta_bounds h hj
  unfold time center
  rw [abs_lt]; constructor <;> linarith only [a.1, a.2, b.1, b.2]

lemma sub_center (c : k.Cell I) (m : ι → ℤ) (i j : ι) :
    k.center c m i - k.center c m j =
      k.baseAt c i - k.baseAt c j + ((m i - m j : ℤ) : ℝ) * k.l := by
  unfold center; push_cast; ring

lemma near_center {r : k.Sky} {c : k.Cell I} (h : r ∈ k.region c)
    {i j : ι} (hi : i ∈ k.active I) (hj : j ∈ k.active I)
    {m n : ι → ℤ}
    (near : |(k.time m r i - k.time m r j) - (k.center c n i - k.center c n j)|
      ≤ k.l - 1 / 1000) :
    m i - m j = n i - n j := by
  apply k.unique (x := k.baseAt c i - k.baseAt c j)
  rw [← sub_center, ← sub_center, abs_lt]
  have a := k.sub_time_close h hi hj m
  rw [abs_lt] at a
  rw [abs_le] at near
  constructor <;> linarith only [a, near]

lemma unique_time {r s : k.Sky} {c : k.Cell I}
    (hr : r ∈ k.region c) (hs : s ∈ k.region c)
    {i j : ι} (hi : i ∈ k.active I) (hj : j ∈ k.active I)
    {m n : ι → ℤ}
    (near : |(k.time m r i - k.time m r j) - (k.time n s i - k.time n s j)|
      ≤ k.l - 2 / 1000) :
    m i - m j = n i - n j := by
  apply k.near_center hr hi hj
  have b := k.sub_time_close hs hi hj n
  rw [abs_lt] at b
  rw [abs_le] at *
  constructor <;> linarith only [b, near]

end axes
end Calendar
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
