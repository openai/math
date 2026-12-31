module

public import OAI.NumberTheory.Langlands.EN.Replication
public import OAI.NumberTheory.Langlands.EN.SwapBound
import OAI.NumberTheory.Langlands.EN.RepGroup.RepCenter
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.Motion.MotionKit
import Mathlib.Tactic.Linarith

/-!
# Replication implies splitting and the swap criterion
-/

public section

namespace OAI.NumberTheory.Langlands.EN.RepApprox

open Lab

variable {K : LabelKit} {V : Type} {W : World K V} {s b F}

theorem swapBound (h : RepApprox W s b F) (p : RefSite V) (hp : p ∈ s) :
    SwapBound (W.geo p) := by
  intro A B x e he
  apply le_of_forall_pos_le_add
  intro ε hε
  let y := push (.swap ..) x
  obtain ⟨R, _, hr, _, hr'⟩ := h (ε/2) (half_pos hε)
    Unit (fun _ => p) (fun _ => B.prod A) (fun _ => y)
    Unit (fun _ => p) (fun _ => hp) (fun _ => A) (fun _ => B) (fun _ => x)
  let d := 2 * dist (push e (x ⊗ₑ x)) (x ⊗ₑ x)
  have : dist (R.center p x) x ≤ d + ε/2 :=
    R.dist_center_le p _ _ fun g => ((R.lawful g p).dist_by_swap x e he).trans
      (add_le_add le_rfl (hr () g))
  have h₁ : dist (splitProj x) (R.center p x) ≤ ε/2 := (dist_comm ..).trans_le (hr' ())
  exact (dist_triangle _ (R.center p x) _).trans <|
    (add_le_add h₁ this).trans <| by unfold d; linarith


theorem toSplit (h : RepApprox W s b F) (p : RefSite V) (hp : p ∈ s) :
    Split (W.geo p) := by
  constructor
  intro A B C D x y
  let z := push (.shuffle A B C D) (x ⊗ₑ y)
  suffices hz : splitProj z = push (.shuffle ..) (splitProj x ⊗ₑ splitProj y) by
    unfold splitProj at hz
    rw [push_shuffle] at hz
    exact Prod.ext (tens_inj.mp hz).1 (tens_inj.mp hz).2
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let τ : Option Bool → (Σ U : Lab K, Σ V : Lab K, State (W.geo p) (U.prod V))
    | some true => ⟨_,_,x⟩
    | some false => ⟨_,_,y⟩
    | none => ⟨_,_,z⟩
  obtain ⟨R, _, _, _, hr⟩ := h (ε/3) (by linarith)
    Unit (fun _ => p) (fun _ => A.prod B) (fun _ => x)
    _ (fun _ => p) (fun _ => hp) (fun i => (τ i).1)
    (fun i => (τ i).2.1) (fun i => (τ i).2.2)
  have hz : dist (splitProj z) (R.center p z) ≤ ε/3 := (dist_comm ..).trans_le (hr none)
  refine (dist_triangle _ (R.center p z) _).trans ?_
  nth_rw 2 [R.center_shuffle p x y]
  rw [dist_push]
  have hxy := (dist_tens_le (R.center p x) (R.center p y) (splitProj x) (splitProj y)).trans
    (add_le_add (hr (some true)) (hr (some false)))
  exact (add_le_add hz hxy).trans (by linarith)

end OAI.NumberTheory.Langlands.EN.RepApprox

