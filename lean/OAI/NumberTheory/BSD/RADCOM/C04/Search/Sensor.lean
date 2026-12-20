module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Decode

/-! A weighted collection of steps used for an observation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.M.Gauss Set MeasureTheory

universe u

structure Sensor (L : Type u) (ι : Type*) where
  Cell : Type
  [fintype : Fintype Cell]
  factor : Cell → ι
  slot : Cell → Step L
  wt : Cell → ℝ

attribute [instance] Sensor.fintype

variable {L R : Type u} [RankLat L] [RankLat R] {ι : Type*}

namespace Sensor

variable (s : Sensor L ι)

/-- Sum of (rank × weight²); variance additionally divides by factor count. -/
def energy : ℝ := ∑ i, s.wt i ^ 2 * (s.slot i).rank

structure OnTape (p : ι → Finset (Step L)) : Prop where
  range (i) : s.wt i ∈ Icc (0 : ℝ) 1
  mem (i) : s.slot i ∈ p (s.factor i)
  apart {i j} : i ≠ j → s.factor i = s.factor j → (s.slot i).Apart (s.slot j)

def Apart (t : Sensor L ι) : Prop :=
  ∀ i j, s.factor i = t.factor j → (s.slot i).Apart (t.slot j)

variable [FlagTheory.{u}]

def Solid (f : F L) : Prop :=
  ∀ i, (s.slot i).Solid f (s.wt i)

def Dark (f : F L) : Prop :=
  ∀ i, (s.slot i).Dark f

def Same (f g : F L) : Prop :=
  ∀ i, (s.slot i).Same f g

def value : RV (Keys L ι) :=
  ∑ i, s.wt i • incr (s.factor i) (s.slot i)

def Marked (q : Set (Keys L ι)) : Prop :=
  ∀ i, (s.slot i).Marked (s.factor i) q

variable {s}

lemma Marked.meas {q} (h : s.Marked q) : Measurable[fields q] s.value := by
  show Measurable[fields q] (fun ω => s.value ω)
  simp only [value, RV.sum_eval, RV.smul_eval]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (h i).meas

lemma marked_inter {α : Type*} {q : α → Set (Keys L ι)}
    (h : ∀ a, s.Marked (q a)) : s.Marked (⋂ a, q a) :=
  fun i => ⟨mem_iInter.mpr fun a => (h a i).1, mem_iInter.mpr fun a => (h a i).2⟩

namespace OnTape

variable {D : Decoder L ι} (h : s.OnTape D.p)
include h

lemma valid (i) : (s.slot i).Valid := (D.tracks _).step (h.mem i)

lemma marked : s.Marked D.keys := fun i => D.marked (h.mem i)

variable [Fintype ι] {T : Tape L R ι} (W : Plane T.lift) (hw : D.keys ⊆ W.keys)
include hw

lemma cov_zero {t : Sensor L ι} (k : t.OnTape D.p) (apart : s.Apart t) :
    W.c s.value t.value = 0 := by
  unfold value
  rw [Model.c_sum_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Model.c_sum_right]
  exact Finset.sum_eq_zero fun j _ => by
    rw [Model.c_smul_left, Model.c_smul_right,
      incr_zero W ((h.marked i).mono hw) ((k.marked j).mono hw)
        (h.valid i) (k.valid j) (apart i j), mul_zero, mul_zero]

lemma var : W.c s.value s.value = s.energy / Fintype.card ι := by
  unfold value energy
  rw [Model.c_sum_left, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Model.c_sum_right, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Model.c_smul_left, Model.c_smul_right,
      incr_var W ((h.marked i).mono hw) (h.valid i)]
    ring
  · intro j _ ne
    rw [Model.c_smul_left, Model.c_smul_right,
      incr_zero W ((h.marked i).mono hw) ((h.marked j).mono hw)
        (h.valid i) (h.valid j) (h.apart ne.symm), mul_zero, mul_zero]

variable {f g : F L}

lemma cov (hf : f ∈ D.targets) :
    W.c s.value (D.score f) =
      (∑ i, s.wt i * (s.slot i).diff (bill f)) / Fintype.card ι := by
  rw [value, Model.c_sum_left, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Model.c_smul_left, D.cross W hw (h.mem i) hf, mul_div_assoc]

lemma dark (hf : f ∈ D.targets) (d : s.Dark f) : W.c s.value (D.score f) = 0 := by
  rw [h.cov W hw hf, Finset.sum_eq_zero, zero_div]
  intro i _
  rw [(d i).diff (h.valid i) ((D.tracks (s.factor i)).cap _ hf), mul_zero]

lemma same (hf : f ∈ D.targets) (hg : g ∈ D.targets) (e : s.Same f g) :
    W.c s.value (D.score f) = W.c s.value (D.score g) := by
  rw [h.cov W hw hf, h.cov W hw hg]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [(e i).diff (h.valid i) ((D.tracks (s.factor i)).cap _ hf)
      ((D.tracks (s.factor i)).cap _ hg)]

lemma solid (hf : f ∈ D.targets) (g : s.Solid f) :
    s.energy / Fintype.card ι ≤ W.c s.value (D.score f) := by
  rw [h.cov W hw hf]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => ?_)) (by positivity)
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((g i).diff (h.range i) (h.valid i) ((D.tracks (s.factor i)).cap _ hf)) (h.range i).1

end OnTape
end Sensor
end OAI.NumberTheory.BSD.RADCOM.Find.Search
