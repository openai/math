module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Win
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Collect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Canvas.Settle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Rails.Fare

/-!
Affording the harvest after taxation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Reel

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {rte : Wind.Route} {D : Stage p N (.fixed L)}
variable {X : Reel r t a rte D.c} {w : World D} {B : ℝ}

open World

def soaked (D : Stage p N (.fixed L)) (X : Reel r t a rte D.c) (B : ℝ) : World D where
  k k := (X.x k).soaked B
  good := .of_forall fun k => (X.x k).soaked_good B

lemma dock_soaked (hu : D.U = Wind.mix) : X.Docked (X.soaked D B) B :=
  dock hu (.of_forall fun _ => Kit.sub_add)

lemma Docked.legal (h : X.Docked w B) : w.Legal (fun k => (X.x k).harvest) := by
  refine Legal.extend (.of_forall fun k _ h => ?_) h.le
  obtain ⟨⟨i,s,j⟩,he⟩ := Set.mem_iUnion.mp h
  have ho : ((X.x k).station B).Open ((X.x k).U i s j) :=
    ⟨_, ((X.x k).live_U ..).here⟩
  exact ho.legal_full _ he

variable [Engine] [Nontrivial N] [ProfileAPI]

lemma Docked.harvest (h : X.Docked w B)
    (hh : ∀ i s j, w.High a (X.page.U i s j) (fun _ => 0)) :
    w.Has (fun k => (X.x k).harvest) := by
  have eq : (fun k => (X.x k).harvest) =
      ⨆ z : Run.Slot I J, D.full (0,0) (X.page.U z.1 z.2.1 z.2.2) 0 := by
    funext k
    rw [iSup_apply]; rfl
  rw [eq]
  apply has_iSup
  rintro ⟨i,s,j⟩
  refine (h.rails_u i s j).full (a := a) ?_ ?_
  · cases s <;> simp [Config.lo,Config.hi,X.hr.near_pos]
  · refine High.read_on ?_ (h.ready.u i s j) (X.hr.not_wing s) (h.ready.side i s j)
    simpa [Assembly.vert] using hh i s j

lemma harvest (X : Reel r t a rte D.c) (hu : D.U = Wind.mix) (B) :
    (X.soaked D B).Afford (fun k => (X.x k).harvest) (r.budget B) := by
  have h := dock_soaked (X := X) (B := B) hu
  have hp := h.wet hu (.of_stock (.of_forall fun _ => Set.subset_union_right))
  exact of_bid (Canvas.settle h.ready hp) h.legal fun _ hv => (h.extend hv).harvest

end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
