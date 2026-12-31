module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Raise
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar

/-!
Posted pieces and fees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {X Y Z : Raw p Ls} {r : Ribbon}
variable {d b τ : ℝ} {F G : Plane → ℝ}

variable [Engine] [Nontrivial N] [Good M]

/-- Additive subgroup of raws live at zero with given posted profile. -/
def funds (M : Model D.rawData) [Good M] (a : Apt N) (w : World D) (F : Plane → ℝ) :
    AddSubgroup (Raw p Ls) where
  carrier := {X | w.Live 0 X ∧ Posted M a w X F}
  zero_mem' := ⟨World.live_zero, fun _ => by rw [val_zero,level_zero]; exact le_top⟩
  add_mem' := by
    rintro X Y ⟨lx,hx⟩ ⟨ly,hy⟩
    refine ⟨Data.Live.add (d := D.rawData) lx ly,fun q => ?_⟩
    rw [Good.val_add (M := M) lx ly]
    exact (le_min (hx q) (hy q)).trans (level_add ..)
  neg_mem' := by
    rintro X ⟨l,h⟩
    refine ⟨Data.Live.neg (d := D.rawData) l,fun q => ?_⟩
    rw [← zero_sub X,val_sub World.live_zero l,val_zero,zero_sub,level_neg]
    exact h q

lemma Rides.sum {ι : Type*} {Z : ι → Raw p Ls} {S : Finset ι}
    (h : ∀ i ∈ S, Rides w (Z i) r d) :
    Rides w (∑ i ∈ S, Z i) r d := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact ⟨fun _ _ => World.val_zero,fun _ _ => World.val_zero⟩
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma fee_shrinks (r : Ribbon) (f : Rate F) (hx : w.Live 0 X) (h : w ≤ v) :
    fee a (M.val v 0 X) F r.cell ≤ fee a (M.val w 0 X) F r.cell := by
  rw [← Good.map_val h hx]
  exact integral_mono (approximate r.nc (f.int r) a _).1 (approximate r.nc (f.int r) a _).1
    (fun _ => excess_anti (level_map ..) _)

omit [Engine] [Nontrivial N] [Good M] in
lemma Posted.fee_zero (h : Posted M a w X F) (C : Cell Plane) :
    fee a (M.val w 0 X) F C = 0 := by
  unfold fee
  simp only [excess_zero (h _),integral_zero]

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
