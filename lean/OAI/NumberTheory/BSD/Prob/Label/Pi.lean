module

public import OAI.NumberTheory.BSD.Prob.Label.StageDefs
import OAI.NumberTheory.BSD.Prob.Label.Basic
import OAI.NumberTheory.BSD.Cat.CutPi

/-!
# Finite direct sum of labels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR MeasureTheory

variable {G : Stage} [G.Full] {ι : Type} [Finite ι] {X : ι → G.Obj}

namespace Cell

def pi (p : (i : ι) → Cell (X i).Cut) : Cell (G.pi X).Cut where
  yes := Cut.pi fun i => (p i).yes
  no := Cut.pi fun i => (p i).no
  inf_eq_bot := by simp [← Cut.pi_inf, inf_eq_bot]
  sup_eq_top := by simp [← Cut.pi_sup, sup_eq_top]

@[simp] lemma yes_pi (p : (i : ι) → Cell (X i).Cut) :
    (pi p).yes = Cut.pi (fun i => (p i).yes) := rfl

@[simp] lemma no_pi (p : (i : ι) → Cell (X i).Cut) :
    (pi p).no = Cut.pi (fun i => (p i).no) := rfl

@[simp] lemma pi_top : Cell.pi (fun i => (⊤ : Cell (X i).Cut)) = ⊤ := by ext <;> simp
@[simp] lemma pi_bot : Cell.pi (fun i => (⊥ : Cell (X i).Cut)) = ⊥ := by ext <;> simp

lemma pi_compl (p : (i : ι) → Cell (X i).Cut) :
    pi (fun i => (p i)ᶜ) = (pi p)ᶜ := rfl

lemma pi_mono {p q : (i : ι) → Cell (X i).Cut} (h : ∀ i, p i ≤ q i) :
    pi p ≤ pi q :=
  ⟨Cut.pi_mono fun i => (h i).1, Cut.pi_mono fun i => (h i).2⟩

lemma preserves_pi {p : (i : ι) → Cell (X i).Cut} {U : (i : ι) → (X i).Cut}
    (h : ∀ i, (p i).Preserves (U i)) : (pi p).Preserves (Cut.pi U) := by
  rw [Preserves, yes_pi, no_pi, ← Cut.pi_inf, ← Cut.pi_inf, ← Cut.pi_sup]
  exact congrArg Cut.pi (funext h)

lemma comm_pi {p q : (i : ι) → Cell (X i).Cut} (h : ∀ i, (p i).Comm (q i)) :
    (pi p).Comm (pi q) :=
  ⟨preserves_pi fun i => (h i).1, preserves_pi fun i => (h i).2⟩

end Cell

namespace Label

variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (x : (i : ι) → Label (X i).Cut α)

def pi : Label (G.pi X).Cut α where
  mass := Measure.sum fun i => (x i).mass
  raw s hs := Cell.pi fun i => (x i).raw s hs
  len_raw {s} hs := by
    cases nonempty_fintype ι
    rw [Cell.yes_pi, Cut.len_pi,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => len_nonneg _),
        Measure.sum_apply _ hs, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => (x i).len_raw hs
  raw_mono h := Cell.pi_mono fun i => (x i).raw_mono h
  raw_univ := by simp [raw_univ]
  raw_compl hs := congrArg Cell.pi (funext fun i => (x i).raw_compl hs)

lemma mass_pi_sum : (pi x).mass = Measure.sum (fun i => (x i).mass) := rfl

lemma cell_pi_meas {s : Set α} (hs : MeasurableSet s) :
    (pi x).cell s = Cell.pi fun i => (x i).cell s := by
  simp only [← raw_eq _ hs]
  rfl

@[simp] lemma cell_pi (s : Set α) :
    (pi x).cell s = Cell.pi fun i => (x i).cell s := by
  have hle : Cell.pi (fun i => (x i).cell s) ≤ (pi x).cell s := by
    let t := toMeasurable (pi x).mass s
    have ht : MeasurableSet t := measurableSet_toMeasurable ..
    rw [show (pi x).cell s = (pi x).cell t by simp [t], cell_pi_meas x ht]
    exact Cell.pi_mono fun i => (x i).cell_mono (subset_toMeasurable ..)
  cases nonempty_fintype ι
  refine (Cell.eq_of_le_of_len hle ?_).symm
  rw [Cell.yes_pi,Cut.len_pi]
  simp only [yes_cell, len_ev, Measure.real, mass_pi_sum, Measure.sum_apply_of_countable,
    tsum_fintype]
  exact (ENNReal.toReal_sum (fun i _ => measure_ne_top (x i).mass _)).le

@[simp] lemma ev_pi (s : Set α) :
    (pi x).ev s = Cut.pi (fun i => (x i).ev s) := by
  simp [ev]

lemma preserves_pi {U : (i : ι) → (X i).Cut}
    (h : ∀ i, (x i).Preserves (U i)) : (pi x).Preserves (Cut.pi U) := by
  intro s
  rw [cell_pi]
  exact Cell.preserves_pi (fun i => h i s)

lemma comm_pi {y : (i : ι) → Label (X i).Cut β} (h : ∀ i, (x i).Comm (y i)) :
    (pi x).Comm (pi y) := by
  intro s t
  rw [cell_pi,cell_pi]
  exact Cell.comm_pi (fun i => h i s t)

lemma intertwines_eval (i : ι) : (pi x).Intertwines (Obj.eval X i) (x i) := by
  intro s _
  simp

lemma intertwines_single [DecidableEq ι] (i : ι) :
    (x i).Intertwines (Obj.single X i) (pi x) := by
  intro s _
  rw [ev_pi]
  exact Cut.single_map_le_pi (fun i => (x i).ev s) i

lemma intertwines_into_pi {Y : G.Obj} (y : Label Y.Cut α) (f : Y ⟶ₒ G.pi X) :
    y.Intertwines f (pi x) ↔ ∀ i, y.Intertwines ((Obj.eval X i).comp f) (x i) := by
  simp only [Intertwines, ev_pi, Cut.le_pi, Hom.comp_map]
  exact ⟨fun h i s hs => h s hs i, fun h s hs i => h i s hs⟩

lemma intertwines_out_pi [DecidableEq ι] {Y : G.Obj} (y : Label Y.Cut α)
    (f : G.pi X ⟶ₒ Y) :
    (pi x).Intertwines f y ↔ ∀ i, (x i).Intertwines (f.comp (Obj.single X i)) y := by
  simp only [Intertwines, ev_pi, f.gc _ _, Cut.pi_le, Hom.comp_map]
  exact ⟨fun h i s hs => h s hs i, fun h s hs i => h i s hs⟩

lemma intertwines_piMap {Y : ι → G.Obj} (y : (i : ι) → Label (Y i).Cut α)
    (f : (i : ι) → X i ⟶ₒ Y i) :
    (pi x).Intertwines (Hom.piMap f) (pi y) ↔ ∀ i, (x i).Intertwines (f i) (y i) := by
  simp only [Intertwines,ev_pi,Cut.piMap_map_pi,Cut.pi_le_pi]
  exact ⟨fun h i s hs => h s hs i, fun h s hs i => h i s hs⟩

lemma eq_pi {y : Label (G.pi X).Cut α} (h : ∀ i, y.Intertwines (Obj.eval X i) (x i)) :
    y = pi x := by
  have hle : ∀ s, MeasurableSet s → y.ev s ≤ (pi x).ev s := by
    intro s hs
    rw [ev_pi,Cut.le_pi]
    exact fun i => h i s hs
  apply Label.ext
  intro s hs
  have hc := hle _ hs.compl
  rw [← no_cell _ hs, ← no_cell _ hs] at hc
  apply eq_of_len (hle s hs)
  rw [← yes_cell, ← yes_cell]
  linarith [len_mono hc, (y.cell s).len_add, ((pi x).cell s).len_add]

end Label
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.Label
open ShaFiniteness ShaFiniteness.Stage MeasureTheory

@[simp] lemma mass_pi {G : Stage} [G.Full] {ι : Type} [Fintype ι] {X : ι → G.Obj}
    {α : Type*} [MeasurableSpace α] (x : (i : ι) → Label (X i).Cut α) :
    (pi x).mass = ∑ i, (x i).mass := by
  rw [mass_pi_sum, Measure.sum_fintype]

end OAI.NumberTheory.BSD.Label
