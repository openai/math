module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Freight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Box

/-!
# From the joint rank estimate to the rectangle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable [Linear ℂ C] [CostLinear ℂ C] [ShrinkRank C]
variable [Linear ℝ C] [HasTower C]

open Fare Real

lemma Loads.rectangle {X : EntCat C} {W : X ⟶ X} {h : ℝ} {r : ℝ≥0∞}
    (w : Loads W h r) (z : ℂ) {q : X.seq.ι → ℝ} {f : X.seq.base.tower ⟶ X.seq.base.tower}
    (e : Emits (W.mat.eval z) q q f) :
    ShrinkRank.rk (rect X.seq.base f h) ≤ r := by
  let A := X.seq.shortSet h
  refine le_trans ?_ (w.bound (fun a : A => a.1) (fun _ => z) (fun _ => 0)
    (fun a => X.seq.base.rProj q a.1) (fun b : A => b.1) (fun b => X.seq.base.rIn q b.1)
    (fun b => (le_abs_self _).trans (((X.seq.toShape.mem_shortSet ..).mp b.2).le)))
  refine le_of_eq (congrArg ShrinkRank.rk ?_)
  simp only [specimen_head, EntCat.eval_map_mat]
  rw [rect_eq_sum e, Finset.sum_product, Finset.sum_comm]
  rw [← Finset.sum_attach]
  refine Finset.sum_congr (by simp [A]) fun _ _ => ?_
  rw [← Finset.sum_attach]
  simp [A]

variable [TowerCost C] [CostLinear ℝ C]

theorem Freight.rectangle {I : Type*} {X : I → EntCat C} {T N : I → ℝ}
    {W : ∀ i, X i ⟶ X i} {r : C → ℝ≥0∞}
    (f : Freight T N W) (c : Coach r T N W) : c.Rectangle := by
  obtain ⟨a,p,w⟩ := f
  refine ⟨a,p, log 2, log_pos (by norm_num), fun s h hh =>
    ((w s.i h hh).rectangle _ (packed_emits c s)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [sub_eq_add_neg, exp_add, ← neg_mul]
  unfold wagon
  gcongr
  exact min_le_left ..


end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
