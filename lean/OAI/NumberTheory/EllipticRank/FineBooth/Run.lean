module

public import OAI.NumberTheory.EllipticRank.FineBooth.Lifetime

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA hiding Solo
open Growth ScaleSeq Arena Harp Hearth Tally Dynamo

set_option synthInstance.maxSize 4096
variable {z : Archive}

open Zoom

variable (f : Fuel) (x : (V z).Pt)

open Classical in
def update (Y : Foot → (V z).Pt) (u : Foot) : (V z).Pt :=
  let v := ival u
  if final.On v then
    (cost z (final.tag 0 f v)).prox (final.dist 0 v) (fun p => Y (foot (final.wire v p)))
  else x

@[legal] theorem legal_update : Legal (@update z) := by unfold update; legal

def run (v : Site) := frozen (update f x) (foot v)

private theorem contracts {b} (nn : 0 ≤ b) (bx : x.box b) :
    Contracts (update f x) b (fun v => life (ival v) + 1) where
  nonneg := nn
  box _ hY v := by
    simp only [update]
    split
    · exact (Loss.stable _ _).box _ (fun _ => hY _)
    exact bx
  lo v := by cash [life_nn (ival v)]
  strict Y Z k pos ub u := by
    let v := ival u
    simp only [update]; split
    · rename_i t
      refine lt_of_le_of_lt ((Loss.stable _ _).d _ _) ?_
      have a : (final.dist 0 v).E (fun p => (Y (foot (final.wire v p))).d
              (Z (foot (final.wire v p)))) ≤
          ((final.dist 0 v).E (fun p => life (final.wire v p))+1) * k := by
        focus_sum
        intro i
        simpa only [final_good.foot_wire t] using ub (foot (final.wire (ival u) i))
      cash [life_step t]
    simp only [Pt.d_self]
    cash [life_nn v]

section
variable {I : NSA.Obj.{3}} {f : I → Fuel} {x : I → (V z).Pt}

@[rich] theorem rich_update {y : I → Foot → (V z).Pt}
    (h : Petit f) (hx : Richly x) (hy : Richly y) :
    Richly (fun i => update (f i) (x i) (y i)) := by
  unfold update; rich

@[rich] theorem rich_run {v : I → Site} (h : Petit f) (hx : Richly x) (hv : Petit v) :
    Richly (fun i => run (f i) (x i) (v i)) := by
  obtain ⟨b,p,t⟩ := Pt.bounded_large (by legal) hx.legal
  exact (Contracts.family (fun i => update (f i) (x i)) b p _
    (by rich) (by rich) (fun i => contracts _ _ p (t i)) (by rich)).1.eval
      (k:=fun i => foot (v i)) (by rich)
end

@[legal] theorem legal_run : Legal (@run z) := by
  legal_intro P f hf x hx v hv
  apply plot_iff_legal.mpr
  apply Richly.legal
  rich

private theorem fixed (v) :
    run f x v = update f x (frozen (update f x)) (foot v) := by
  obtain ⟨b,p,t⟩ := x.exists_box
  exact congrFun ((contracts f x p t).fixed (by legal) (by legal) (by rich)).1 _

theorem run_box (v) {b} (p : 0 ≤ b) (t : x.box b) : (run f x v).box b :=
  ((contracts f x p t).fixed (by legal) (by legal) (by rich)).2 _

theorem run_off {v} (t : ¬final.On v) : run f x v = x := by
  rw [fixed]
  simp [update,final_good.foot_iff,t]

theorem run_on {v} (t : final.On v) :
    run f x v =
      (cost z (final.tag 0 f v)).prox (final.dist 0 v) (fun p => run f x (final.wire v p)) := by
  conv_lhs => rw [fixed]
  simp only [update]
  rw [atFoot (final_good.mem t),ite_eq_left t]
  rfl

theorem run_d (y : (V z).Pt) (v) : (run f x v).d (run f y v) ≤ x.d y := by
  apply principle (fun v => (run f x v).d (run f y v)) (by legal)
  · intro v t; rw [run_off f x t,run_off f y t]
  intro v t
  rw [run_on f x t,run_on f y t]
  exact (Loss.stable _ _).d ..

theorem run_fits (v) {g} (p : x.Fits g) : (run f x v).Fits g :=
  let ⟨a,t,m,u⟩ := p.bound
  ⟨a,m,run_box _ _ _ t u⟩

theorem shift_run (s : Shift z) (v) : s.act (run f x v) = run f (s.act x) v := by
  have k := principle (fun v => (s.act (run f x v)).d (run f (s.act x) v)) (by legal) 0
    (fun v t => by rw [run_off f x t,run_off f _ t,Pt.d_self])
    (fun v t => by
      rw [run_on f x t,shift_prox,run_on f (s.act x) t]
      exact (Loss.stable _ _).d ..)
  rw [← Pt.d_eq_zero]
  cash [k v]

theorem down_run [z.Ukulele] (p : x.Fits topS) (v) :
    down (run f x v) = z.harp.run final 0 f (down x) v := by
  symm
  refine congrFun (z.harp.run_eq _ _ final_good damp_zero
    (fun v => down.map' (run f x v) (run_fits _ _ _ p)) (by legal) ?_ ?_) v
  · intro u t; rw [Arena.Obj.Drop.map',run_off _ _ t]
  intro u t
  simp only [Arena.Obj.Drop.map']
  rw [run_on _ _ t]
  exact down_prox _ _ _ (fun _ => run_fits _ _ _ p)
