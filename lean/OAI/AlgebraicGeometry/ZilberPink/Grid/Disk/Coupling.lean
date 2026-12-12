module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Disk.Center
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.BoundaryComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceDiskProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.SpeedProofs

/-!
Disk witnesses and endpoint estimates for transversality.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PairedDisks
open OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.CAT Vec Metric
open scoped OAI.NumberTheory.Transcendence.Schanuel
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceDiskLaws.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Flat.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Meter.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Laws.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.MoreSpeed.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

abbrev Slot (e : Engine) := ComplexState e.arena ScaleCap Unit

def graph {e : Engine} (x y : Slot e) (z : ℂ) := x.graphValue y z

def velocity (e : Engine) := Real.exp (e.k ^ (3/2:ℝ))

structure Tune (e : Engine) (P : ℝ) (x y : Slot e) (c : ℂ) (u : C(Circle,PairRoll e)) : Prop where
  center : dist (graph x y c) (wCenter u)^2 ≤ P
  rim (z) : ∃ w, ‖w‖ ≤ P ∧ u z = graph x y w

theorem joint_construction :
    ∃ P : ℕ, ∀ e, ↑P ≤ e.k → ∀ x y x' y' : Slot e, Edge x y → Edge y' x' →
      gauge.X x y ≤ 1000 * (1 + 50^2) → gauge.Y y' x' ≤ 1000 * (1 + 50^2) →
      OrbitBound (pair x y) (velocity e) → OrbitBound (pair x' y') (velocity e) →
      ∃ u v, Tune e P x y 0 u ∧ Tune e P x' y' 1 v ∧
        ∀ j, ∃ z w p h, (2:ℝ)^p ≤ e.k^4 ∧ Gaussian p h ∧
          dist (u w) (graph x y h) ≤ P ∧ dist (v w) (graph x' y' h) ≤ P ∧
          2 * hub e j u v ≤ toll e j (u z) (v z) + toll e j (u w) (v w) + 1 := by
  obtain ⟨R,hR,give⟩ := ThetaGates.CoincidenceDiskLaws.pair 2 (by decide) (1/2) (by norm_num)
  obtain ⟨t,gift⟩ := Filter.eventually_atTop.mp give
  obtain ⟨C,hC,flat⟩ := Flat.graphs R (zero_lt_one.trans_le hR)
  obtain ⟨P,hP⟩ := exists_nat_ge (max (max R t) (C * (1000 * (1 + 50^2))))
  rw [max_le_iff,max_le_iff] at hP
  refine ⟨P,?_⟩
  intro e he x y x' y' xy x'y' low low' speed speed'
  obtain ⟨m,lo,hi⟩ := ThetaGates.CoincidenceDiskLaws.topPower 2 (by decide) e.k e.fuel.k_one
  obtain ⟨p,f,g,_,hf,hg,f0,g0,bf,bg,_,small,_,_,cost⟩ :=
    gift _ (hP.1.2.trans he) m lo hi
  obtain ⟨u,yu,du⟩ := (flat Meter.canonical xy).1 f hf bf
  obtain ⟨v,yv,dv⟩ := (flat Meter.canonical x'y').2 g hg bg
  rw [f0,one_mul] at du
  rw [g0,one_mul] at dv
  have hz (z : Circle) : (z:ℂ) ∈ closedBall 0 1 := sphere_subset_closedBall z.prop
  have n {w : ℂ} (hw : w ∈ closedBall 0 R) : ‖w‖ ≤ P :=
    (mem_closedBall_zero_iff.mp hw).trans hP.1.1
  refine ⟨u,v,⟨du.trans ((mul_le_mul_of_nonneg_left low hC.le).trans hP.2),
    fun z => ⟨_,n (bf (hz z)),yu z⟩⟩,
    ⟨dv.trans ((mul_le_mul_of_nonneg_left low' hC.le).trans hP.2),
    fun z => ⟨_,n (bg (hz z)),yv z⟩⟩,fun j => ?_⟩
  obtain ⟨z,w,ok,d⟩ := boundary e j u v _ cost
  simp only [Set.mem_ofPred_eq,not_not,Nat.cast_ofNat] at ok
  obtain ⟨a,b,h,h'⟩ := ok
  have close {x y : Slot e} (s : OrbitBound (pair x y) (velocity e))
      {h j : ℂ} (d : dist j h ≤ R * Real.exp (-(e.k ^ (3/2:ℝ)))) :
      dist (graph x y j) (graph x y h) ≤ P := by
    refine (OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence.lip
      (MoreSpeed.atA.pair_shear s) _ _).trans
      ((mul_le_mul_of_nonneg_left d (Real.exp_pos _).le).trans ?_)
    rw [mul_left_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    exact hP.1.1
  refine ⟨z,w,p,_,by simpa using small,⟨a,b,rfl⟩,?_,?_,d⟩
  · rw [yu]; exact close speed h
  rw [yv]; exact close speed' h'

end OAI.AlgebraicGeometry.ZilberPink.Grid.PairedDisks
