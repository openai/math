module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Ride
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Motion
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackFlag
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorStack
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ArrFlag

/-!
# Spectral calculation for riders

When riders are sector-dependent signs on each component of a side
decomposition, the squared motion is a weighted sum of squared sign motions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


namespace Sheet.Stack
open Arr Ob
variable {Λ : Type} [Finite Λ] [Fintype J] (X : C.Stack Λ)

theorem motion_diag [C.Length] [C.Complete] (S : C.Stack J)
    {f : J → C.Arr} (hf : ∀ j, f j :ₒ S.part j ⟶ S.part j) (hi : ∀ j, (f j).Iso)
    (G : ∀ j, (S.part j).Flag) :
    (S.diag S f).motion (S.boxFlag G) ^ 2 = ∑ j, (f j).motion (G j) ^ 2 := by
  have e : (S.diag S f).pushFlag S.total (S.boxFlag G) =
      S.boxFlag fun j => (f j).pushFlag (S.part j) (G j) :=
    ofCuts_eq fun _ => by
      simp_rw [atCut_boxFlag, map_diag_box S S hf, fun j => ((hi j).via (hf j)).cut]
  simp_rw [motion, e, dist_boxFlag_sq]

variable [C.Tensor]

theorem ride_inc_eigen {A B : C.Ob} {k} (hk : k :ₒ B ⟶ A)
    {f : Λ → C.Arr} (hf : ∀ s, f s :ₒ A ⟶ A) {b : Λ → ZMod 2}
    (he : ∀ s, (f s).EigenSign k.im (b s)) :
    X.ride A A f ⊚ k * X.total.id = k * X.diagSign b := by
  rw [← X.ride_const hk, ← X.ride_comp (fun _ => hk) hf, ride, diagSign,
    ← tensorLeft_diag X X (by intro; split <;> wt) hk]
  congr 1
  funext s
  rw [(eigenSign_im (by wt)).mp (he s)]
  split
  · rfl
  · simp

variable [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]

theorem motion_ride_eigen {A : C.Ob} (S : C.Stack J) (h : S.total = A)
    {f : Λ → C.Arr} (hf : ∀ s, f s :ₒ A ⟶ A) {b : J → Λ → ZMod 2}
    (he : ∀ j s, (f s).EigenSign (S.inc j).im (b j s))
    (F : X.total.Flag) :
    (X.ride A A f).motion (A.rFlag X.total F) ^ 2 =
      ∑ j, (S.part j).rk * X.dispSign F (b j) ^ 2 := by
  subst A
  let Y := S.tensorRight X.total
  let g j := (S.part j).id * X.diagSign (b j)
  have hg (j) : g j :ₒ Y.part j ⟶ Y.part j := by unfold g Y; wt
  have e : X.ride S.total S.total f = Y.diag Y g := by
    refine Y.inc_ext (X.ride_on ..) (Y.diag_on ..) (fun j => ?_)
    rw [diag_inc Y Y hg]
    unfold Y g
    rwₒ [tensorRight_inc, X.ride_inc_eigen (S.inc_on j) hf (he j), ← comp_mul_comp, comp_id, id_comp]
  rw [e, ← S.tensorRight_box_rFlag]
  refine (Y.motion_diag hg (by intro; unfold g; wt) _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact motion_rFlag _ (X.diagSign_on _) (X.iso_diagSign _) F

end Sheet.Stack
end OAI.NumberTheory.BSD.RADCOM
