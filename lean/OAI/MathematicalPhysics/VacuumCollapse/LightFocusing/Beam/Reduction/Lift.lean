module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Braid
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ConstraintFolio
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionPhaseGL

/-!
# Initial slice geometry for the Palatini lift

* Regularity of the background slice data.
* Identification of the ADM spatial frequency parameters with the positive
  branch in the background coframe (using that its spatial block starts at
  identity in auxiliary components).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Lift

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave Matrix SmoothBranching.Micro Birth SmoothBranching.DeckStat SmoothBranching.Stat.Rf

open SmoothBranching SmoothBranching.Extensions

section

variable {m : Mat 4 4} (h : Adapt m) (e : sliceMetric m = 1)
include h e

lemma tail_ident {E : Type} [AddCommGroup E] [Module ℝ E] (a : Frm E) :
    tail (pull₁ m a) = tail a := by
  have g (i j : Fin 3) : m i.succ j.succ = (1 : Mat 3 3) i j :=
    congrFun (congrFun e i) j
  funext j
  have hor (j : Fin 3) : m 0 j.succ = 0 := congrFun h.hor j
  simp [tail, pull₁, push, sum4_eq, Fin.sum_univ_succ, hor, g, Matrix.one_apply]

lemma root_ident [FeedbackAPI] {ξ} (k : ξ ≠ 0) :
    rad ξ = F.size m true ξ ∧ dir ξ = F.normal m true ξ := by
  let t := F.size m true ξ
  let n := F.normal m true ξ
  have p := F.size_pos h k
  have u : rad n = 1 := by
    apply rad_eq_one.mpr
    simpa only [CEFE.dot, sum3_eq, dotProduct] using
      F.normal_unit (σ := true) h.toTimeFrame k
  have g := congrArg tail (F.freq_eq (σ := true) h.toTimeFrame k)
  rw [F.root_join, tail_join, Wave.freq, tail_ident h e] at g
  change t • tail (join 1 n) = ξ at g
  rw [tail_join] at g
  change rad ξ = t ∧ dir ξ = n
  rw [← g, rad_smul, abs_of_pos p, u, mul_one, dir_smul p, dir_eq u]
  exact ⟨rfl, rfl⟩

end

variable {Y : Mfd 3} [Pack Y] (b : Auxiliary Y)

def base : Constraint.Pair := Coord.sliceData b.G 0

structure Proper (d : Constraint.Pair) : Prop where
  valid : Constraint.Valid d
  cd : ContDiff ℝ ∞ d
  per : TPer d

lemma proper_base [SecondAPI] : Proper (base b) where
  valid :=
    let h (x) : (Coord.sliceData b.G 0).ValidAt x :=
      Coord.validAt_sliceData ((b.G_regular _).of_le (by decide)) (b.sliced _)
    ⟨fun x => ⟨(h x).pos.isSymm, (h x).symm⟩, fun x => (h x).pos⟩
  cd := contDiff_iff_contDiffAt.mpr fun _ =>
    Coord.contDiffAt_sliceData ((b.G_regular _).of_le (by decide)) (b.sliced _)
  per := b.data_per 0

def h (x : V 3) := (base b x).1

lemma chol (x) : cholesky (h b x) = b.F x := (b.F_chol x).symm

lemma co (x η) : Plane.co (h b x) η = b.ξ x η := by rw [Plane.co, chol]; rfl

variable {x η : V 3}

local notation "hm" => h b x
local notation "B₀" => b.F x
local notation "m₀" => b.m (tx 0 x)
local notation "ξ₀" => b.ξ x η
local notation "τ" => Plane.size hm η
local notation "ν" => Plane.normal hm η

lemma sync_branch [FeedbackAPI] (k : η ≠ 0) :
    τ = F.size m₀ true ξ₀ ∧ ν = F.normal m₀ true ξ₀ := by
  rw [Plane.size, Plane.normal, co]
  exact root_ident (b.m_adapt _) (b.m_init _) (b.ξ_ne x k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Lift
