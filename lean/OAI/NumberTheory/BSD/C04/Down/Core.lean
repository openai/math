module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory
namespace OAI.NumberTheory.BSD.C04

abbrev Age (ι : Type) := ℝ × (ι → ℝ)

variable {ι : Type}

def ageBox (h : ℝ) (a : ι → ℝ) : Set (Age ι) :=
  Ioo 0 h ×ˢ (Set.univ.pi fun i ↦ Ioo 0 (a i))

lemma mem_ageBox {h : ℝ} {a : ι → ℝ} {x : Age ι} :
    x ∈ ageBox h a ↔ x.1 ∈ Ioo 0 h ∧ ∀ i, x.2 i ∈ Ioo 0 (a i) := by
  simp [ageBox, Set.mem_pi]

/-- Normalized volume on a single axis. -/
def axisMeasure (h : ℝ) : Measure ℝ :=
  ENNReal.ofReal h⁻¹ • volume.restrict (Ioo 0 h)

instance (h : ℝ) : IsFiniteMeasure (axisMeasure h) := by
  refine ⟨?_⟩
  rw [axisMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top

def ageMeasure [Fintype ι] (h : ℝ) (a : ι → ℝ) : Measure (Age ι) :=
  (axisMeasure h).prod (.pi fun i ↦ axisMeasure (a i))

instance [Fintype ι] (h : ℝ) (a : ι → ℝ) : IsFiniteMeasure (ageMeasure h a) := by
  unfold ageMeasure
  infer_instance

namespace Age

open Classical in
/-- Strict level of a decreasing score. Defaults to empty set if not decreasing. -/
def above (f : Age ι → ℝ) (s : ℝ) : LowerSet (Age ι) :=
  if h : Antitone f then ⟨{x | s < f x}, fun _ _ e t ↦ lt_of_lt_of_le t (h e)⟩ else ⊥

lemma mem_above {f : Age ι → ℝ} (hf : Antitone f) {x : Age ι} {s : ℝ} :
    x ∈ above f s ↔ s < f x := by
  rw [above, dite_eq_left hf]; rfl

open Classical in
/-- Weak level of a decreasing score. Defaults to empty set if not decreasing. -/
def atLeast (f : Age ι → ℝ) (s : ℝ) : LowerSet (Age ι) :=
  if h : Antitone f then ⟨{x | s ≤ f x}, fun _ _ e t ↦ le_trans t (h e)⟩ else ⊥

lemma mem_atLeast {f : Age ι → ℝ} (hf : Antitone f) {x : Age ι} {s : ℝ} :
    x ∈ atLeast f s ↔ s ≤ f x := by
  rw [atLeast, dite_eq_left hf]; rfl

/-- `u < t`. -/
def uPrefix (t : ℝ) : LowerSet (Age ι) :=
  ⟨{x | x.1 < t}, fun _ _ e m ↦ lt_of_le_of_lt e.1 m⟩

/-- `yᵢ < t`. -/
def yPrefix (i : ι) (t : ℝ) : LowerSet (Age ι) :=
  ⟨{x | x.2 i < t}, fun _ _ e m ↦ lt_of_le_of_lt (e.2 i) m⟩

@[simp] lemma mem_uPrefix {t : ℝ} {x : Age ι} : x ∈ uPrefix t ↔ x.1 < t := .rfl
@[simp] lemma mem_yPrefix {t : ℝ} {x : Age ι} {i : ι} :
    x ∈ yPrefix i t ↔ x.2 i < t := .rfl

end Age

variable [Fintype ι]

def profileScore (t : ℝ) (β : ι → ℝ) (x : Age ι) : ℝ :=
  max (t - x.1 - ∑ i, max (β i) 0 * x.2 i) 0

lemma profileScore_nonneg (t : ℝ) (β : ι → ℝ) (x : Age ι) :
    0 ≤ profileScore t β x := le_max_right _ _

lemma profileScore_antitone (t : ℝ) (β : ι → ℝ) :
    Antitone (profileScore t β) := by
  intro x y h
  exact max_le_max (sub_le_sub (sub_le_sub le_rfl h.1) (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (h.2 i) (le_max_right _ _))) le_rfl

/-- Positive locus of a profile. -/
def profileSupport (t : ℝ) (β : ι → ℝ) : LowerSet (Age ι) :=
  Age.above (profileScore t β) 0

@[ext]
structure DownRep (h : ℝ) (a : ι → ℝ) (L : Type*) [RankLat L] where
  cut : LowerSet (Age ι) → L
  cut_sup (s t) : cut (s ⊔ t) = cut s ⊔ cut t
  cut_inf (s t) : cut (s ⊓ t) = cut s ⊓ cut t
  len_cut (s) : len (cut s) = len (cut ⊤) * (ageMeasure h a).real s

namespace DownRep

variable {h : ℝ} {a : ι → ℝ} {L : Type*} [RankLat L]

instance : Zero (DownRep h a L) :=
  ⟨⟨fun _ ↦ ⊥, by simp, by simp, by simp⟩⟩

instance : Inhabited (DownRep h a L) := ⟨0⟩

@[simp] lemma zero_cut (s) : (0 : DownRep h a L).cut s = ⊥ := rfl

variable [FTh L]

/-- Represent a decreasing score by a flag. Negative scores clamped to zero;
if not decreasing the dummy behavior gives the zero flag. -/
def flag (D : DownRep h a L) (f : Age ι → ℝ) : F L :=
  assemble (F L) fun s ↦ if s ≤ 0 then ⊤ else D.cut (Age.atLeast f s)

def profile (D : DownRep h a L) (t : ℝ) (β : ι → ℝ) : F L :=
  D.flag (profileScore t β)

end DownRep

end OAI.NumberTheory.BSD.C04
