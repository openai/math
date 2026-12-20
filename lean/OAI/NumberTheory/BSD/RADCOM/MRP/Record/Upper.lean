module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Motion
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackFlag
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.GradeFlag
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ArrFlag
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt

/-!
# Motion for upper triangular automorphisms

On split flags, the motion dominates that of the diagonal blocks.
Indeed those blocks act after grading, and grading contracts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


namespace Sheet.Stack
open Arr Ob
variable [C.Length] [C.Complete] [Fintype J] [LinearOrder J]
variable (X : C.Stack J)
variable {f} (hf : f :ₒ X.total ⟶ X.total) (hi : f.Iso)
variable {g : J → C.Arr}
  (hg : ∀ i, g i :ₒ X.part i ⟶ X.part i) (hj : ∀ i, (g i).Iso)
  (hd : ∀ i, X.pr i ⊚ f ⊚ X.inc i = g i)
  (hz : ∀ i j, i < j → X.pr j ⊚ f ⊚ X.inc i = (X.part i).zero (X.part j))
include hf hi hg hj hd hz

private theorem upper_cut {U : J → C.Cut} (hu : ∀ i, U i ≤ (X.part i).full) :
    X.gradedCut (f.map (X.box U)) = X.box (fun i => (g i).map (U i)) := by
  symm
  apply eq_of_len_eq
  · refine X.box_mono fun i => ?_
    rw [← hd, map_comp, gradeCut]
    apply map_mono
    apply le_inf
    · rw [map_comp]
      exact map_mono _ (X.map_inc_le_box U i)
    · refine (X.le_mask_iff (by wt)).mpr (fun j h => ?_)
      rw [← map_comp, hz i j (lt_of_not_ge h)]
      simp
  · rwₒ [X.len_gradedCut, hi.mono.len_map, X.len_box, X.len_box]
    exact Finset.sum_congr rfl fun i _ => (hj i).mono.len_map (by wt)

theorem upper_motion (G : ∀ i, (X.part i).Flag) :
    ∑ i, (g i).motion (G i) ^ 2 ≤ f.motion (X.boxFlag G) ^ 2 := by
  have e : X.gradedFlag (f.pushFlag X.total (X.boxFlag G)) =
      X.boxFlag (fun i => (g i).pushFlag (X.part i) (G i)) :=
    atCut_ext fun t => by
      simp_rw [atCut_gradedFlag, (hi.via hf).cut, atCut_boxFlag, fun i => ((hj i).via (hg i)).cut]
      exact X.upper_cut hf hi hg hj hd hz (fun i => (G i).atCut_le _)
  have h := X.via_gradedFlag.dist_map_sq_le (X.boxFlag G) (f.pushFlag X.total (X.boxFlag G))
  rw [e, gradedFlag_boxFlag, dist_boxFlag_sq, one_mul] at h
  exact h

end Sheet.Stack
end OAI.NumberTheory.BSD.RADCOM
