module

public import OAI.NumberTheory.Langlands.BlochKato.SR.BrineCost
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Chart comparisons
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Screen

variable (T)

theorem hang_zero (o i x) :
    T.hang o i x 0 = T.ins i (T.bedJoin o) x 1 := by
  rw [hang,twig,neg_zero,warm_zero,T.ins_eq]

namespace Running

open Probability.Langlands

variable {T} (h : T.Running)
include h

theorem chart_dist (a : T.R) (P Q) :
    Tendsto (fun i => dist (T.chart i a P) (T.chart i a Q)) T.U.f
      (𝓝 (Real.sqrt (speed n) * dist P Q)) :=
  h.pat.weighs.metric a.stack P Q

theorem realignBulb (a : T.R) (t) :
    Tendsto (fun i => dist (warm (T.chart i a 1) (-t)) (T.chart i a (ballQ t))) T.U.f (𝓝 0) := by
  have e := h.pat.weighs.thermal a.stack 1 (-t)
  simpa only [neg_neg, Cov.scale_one] using! e

theorem bulb_ins {b c} (j : Join a b c) (x : ∀ i, T.W i a) (t u) :
    Tendsto (fun i => dist (warm (T.ins i j (x i) (ballQ t)) u)
        (T.ins i j (warm (x i) u) (ballQ (t-u)))) T.U.f (𝓝 0) := by
  refine (h.pat.weighs.thermal b.stack (ballQ t) u).congr fun i => ?_
  rw [ins,ins, ← push_warm,warm_tens,dist_push,dist_tens_tens_left]
  unfold ballQ
  rw [Cov.scale_diag,add_comm,sub_eq_add_neg]

theorem bulb_meter (o r) :
    Tendsto (fun i => dist (T.tempCell i o r) (T.rule i o r)) T.U.f (𝓝 0) := by
  refine (h.realignBulb (T.metKit o) r).congr fun i => ?_
  rw [rule,tempCell,tempCell,ballQ_zero,dist_comm]

theorem bulb_hang (o t) (x : ∀ i, T.W i (T.bedPart (!o))) :
    Tendsto (fun i => dist (T.hang o i (x i) t)
        (T.ins i (T.bedJoin o) (x i) (ballQ t))) T.U.f (𝓝 0) := by
  refine (h.realignBulb (T.bedPart o) t).congr fun i => ?_
  rw [hang,ins_eq,wing,Tack.dist_merge_right]; rfl

end Running
end Screen

theorem Venue.Good.bulb_call {A : Venue T} (h : A.Good) (o r) (x : ∀ i, T.W i a) :
    Tendsto (fun i => A.stakeJ o i (x i) r - A.call o i (x i) r) T.U.f (𝓝 0) :=
  squeeze_zero_norm (fun i => h.probe_z o (A.honey i a o) (x i) _ _) (h.toRunning.bulb_meter o r)

namespace Root
variable {A : Venue T} (r : Root A)

theorem seat_brine (o i) :
    |A.brine o i (r.seat i T.bed) 0 - A.call o i (r.seat i T.bed) 0| ≤ T.twigFee o i := by
  rw [← r.seat_ins (T.bedJoin o), ← T.hang_zero]
  exact r.good.shear_hang ..

end Root
end OAI.NumberTheory.Langlands.BlochKato.SR
