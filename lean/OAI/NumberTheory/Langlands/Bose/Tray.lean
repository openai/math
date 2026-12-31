module

public import OAI.NumberTheory.Langlands.Bose.ReadProof
public import OAI.NumberTheory.Langlands.Bose.LabelReads
public import OAI.NumberTheory.Langlands.Bose.ReadLaw.LensReads
public import OAI.NumberTheory.Langlands.Tensor.Support
import OAI.NumberTheory.Langlands.Tensor.Diag
import OAI.NumberTheory.Langlands.Tensor.Sheet.Product
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! # Label trays -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology


structure Stage.Calibrated {K} [Field K] (σ : Stage Space K) : Prop where
  eu : σ.Euclidean
  width : ∀ t, σ.p.width σ.τ t = meanWidth t

namespace Tray

variable {K L : Type} [Field K] [Fintype L]

def back (K L : Type) [Field K] [Fintype L] : Back Space K (L → K) :=
  .singleton ⟨⟨fun v => ∑ l, v l, by simp [Finset.sum_add_distrib]⟩,
    by simp [Finset.mul_sum]⟩

def sale (σ : Stage Space K) (x : Sheet Space (L → K)) :=
  bill σ.p (back K L) x

theorem sale_eq (σ : Stage Space K) (x : Sheet Space (L → K)) :
    sale σ x = σ.p.cost (x.map fun v => ∑ l, v l) := by
  rw [sale, bill, back, Back.applyTo, Sheet.singleton_zipWith];rfl

variable {σ : Stage Space K} {t : Finset Space}

theorem sale_labels [Nonempty L] (cal : σ.Calibrated) (ht : t.Nonempty) :
    sale σ (labels t (id : L → L)) =
      ↑(meanWidth t * Real.log (Nat.card L)) := by
  classical
  have : Nonempty (↥t) := ht.to_subtype
  rw [sale_eq, labels, t.prod_subtype (p := (· ∈ t)) (F := inferInstance) (fun _ => Iff.rfl)]
  simp only [label, id_eq, Sheet.prod_mk, Sheet.map_mk, σ.sheet.cost_mk]
  have e : σ.p.total (.zero (.diag t ht)) (fun _ : L => 1) =
      ↑(meanWidth t * Real.log (Nat.card L)) := by
    rw [σ.sheet.raw, σ.law.diag_one, σ.na, cal.width]
    rw [add_zero]; rfl
  rw [← e]
  symm
  refine σ.sheet.pad (fun l _ => l) ⟨?_, ?_, ?_⟩ (by simp)
  · simp
    exact fun x a b => ⟨fun h hx => h x hx rfl, by rintro h y hy rfl; exact h hy⟩
  · intro l; simp [ht.card_pos.ne']
  · intro i hi
    simp
    refine Finset.sum_eq_zero (fun x _ => ?_)
    obtain ⟨j, g⟩ := not_forall.mp (show ¬∀ j, x = i j from fun e => hi ⟨x, funext e⟩)
    exact Finset.prod_eq_zero (by simp : j ∈ t.attach) (ite_eq_right g)

theorem sale_union (hd : σ.Euclidean) (x : Sheet Space (L → K)) (t u : Finset Space)
    [DecidableEq Space] :
    sale σ (labels t id * labels u id * x) = sale σ (labels (t ∪ u) id * x) := by
  let H := Stage.readLaw hd (back K L)
  refine le_antisymm (Free.under ?_ (H.labels_del _ _) x)
    (Free.under ?_ ((H.labels_del _ _).del_mul (H.labels_del _ _)) x)
  · exact (H.labels_iff.mpr (fun _ h => H.label_mem (Finset.mem_union_left _ h) _)).mul
      (H.labels_iff.mpr (fun _ h => H.label_mem (Finset.mem_union_right _ h) _))
  · refine H.labels_iff.mpr (fun _ h => ?_)
    rcases Finset.mem_union.mp h with h|h
    · exact (H.label_mem h _).right _
    · exact (H.label_mem h _).left _

theorem read (hd : σ.Euclidean) (ht : t.Nonempty)
    {y : L → K} (hy : ∀ l, σ.τ.abs (y l) ≤ 1) :
    Read σ (back K L) (labels t id) y (suppFun t) := by
  let H := Stage.readLaw hd (back K L)
  have hc (l) : σ.τ.charge (y l) ≤ ↑(-0/σ.b) := by
    simpa [Tariff.charge_le_iff] using hy l
  simpa using H.labels_read ht (H.labels_self t id) y (fun _ _ h => congrArg y h) 0 hc

variable {ι : Type} [Fintype ι]

def layout {R} [CommRing R] (t : Finset Space) (b : ℝ)
    (l : ι → Lens Space) (y : ι → L → R) :=
  labels t id * ∏ i, (l i).sheet b (y i)

def gain (b : ℝ) (t : Finset Space) (f : Space → ℝ) :=
  ∫ z, f z - suppFun t z ∂beta b

theorem upper [Nonempty L] (cal : σ.Calibrated) (ht : t.Nonempty)
    {l : ι → Lens Space} {f : ι → Space → ℝ}
    (up : ∀ i, (l i).Upgrade (suppFun t) (f i))
    {y : ι → L → K} (hy : ∀ i j, σ.τ.abs (y i j) ≤ 1) :
    sale σ (layout t σ.b l y) ≤
      ↑(meanWidth t * Real.log (Nat.card L) + ∑ i, gain σ.b t (f i)) := by
  rw [EReal.coe_add, ← sale_labels cal ht]
  exact (Pays.finset_prod (d := fun i => gain σ.b t (f i)) (f := fun i => (l i).sheet σ.b (y i))
    (fun i _ =>
    (Stage.readLaw cal.eu _).upgrade_pay (up i) (read cal.eu ht (hy i)))).le

end Tray
end OAI.NumberTheory.Langlands.Bose
