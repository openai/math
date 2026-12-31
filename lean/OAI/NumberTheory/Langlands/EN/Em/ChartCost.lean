module

public import OAI.NumberTheory.Langlands.LocalState
public import OAI.NumberTheory.Langlands.EN.Joint
import OAI.NumberTheory.Langlands.FlagGrade
import OAI.NumberTheory.Langlands.EN.WorldCost
import Mathlib.Topology.Order.Lattice

/-!
# Sorting costs on a chart

Supermodularity of negative cost on any lattice chart for completed emitters,
from joint grading.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.EN.Em

open Langlands

open Langlands.ALab

variable {K : LabelKit}
section
variable {G : Geo K} {A : ALab K}

theorem pair_closed {B : ALab K} {x y}
    (hx : x ∈ closedEm G A) (hy : y ∈ closedEm G B) :
    x ⊗ₑ y ∈ closedEm G (A.prod B) := by
  refine closure_minimal ?_ (isClosed_closure.preimage
    (continuous_id.tens (continuous_const (y := y)))) hx
  rintro _ ⟨x, rfl⟩
  refine closure_minimal ?_ (isClosed_closure.preimage
    ((continuous_const (y := x.state)).tens continuous_id)) hy
  rintro _ ⟨y, rfl⟩
  exact (x.pair y).mem_closedEm

variable [EmCore G]

theorem quot_dup {x} (hx : x ∈ closedEm G A) :
    (Flag.diff A).quot (x ⊗ₑ x) = x := by
  refine closure_minimal ?_ (isClosed_eq ((Flag.diff A).continuous_quot.comp
    (continuous_id.tens continuous_id)) continuous_id) hx
  rintro _ ⟨x, rfl⟩
  exact congrArg state (by simpa using quot_diff x x)

theorem ker_dup {x} (hx : x ∈ closedEm G A) :
    (Flag.diff A).ker (x ⊗ₑ x) = x := by
  refine closure_minimal ?_ (isClosed_eq ((Flag.diff A).continuous_ker.comp
    (continuous_id.tens continuous_id)) continuous_id) hx
  rintro _ ⟨x, rfl⟩
  exact congrArg state (by simpa using ker_diff x x)

variable {X : Type} [MetricSpace X] [Lattice X] [Zero X]
  {e : Em G A → X} {d : X → State G A.lab}

theorem Chart.sort_quot [ContinuousInf X] (h : Chart e d) (x y : X) :
    (Flag.diff A).quot (d x ⊗ₑ d y) = d (x ⊓ y) := by
  refine h.dense.induction_on₂
    (isClosed_eq ((Flag.diff A).continuous_quot.comp
      ((h.continuous.comp continuous_fst).tens (h.continuous.comp continuous_snd)))
      (h.continuous.comp (continuous_fst.inf continuous_snd))) ?_ x y
  intro a b
  rw [← h.map_inf, h.decode_apply, h.decode_apply, h.decode_apply]
  rfl

theorem Chart.sort_ker [ContinuousSup X] (h : Chart e d) (x y : X) :
    (Flag.diff A).ker (d x ⊗ₑ d y) = d (x ⊔ y) := by
  refine h.dense.induction_on₂
    (isClosed_eq ((Flag.diff A).continuous_ker.comp
      ((h.continuous.comp continuous_fst).tens (h.continuous.comp continuous_snd)))
      (h.continuous.comp (continuous_fst.sup continuous_snd))) ?_ x y
  intro a b
  rw [← h.map_sup, h.decode_apply, h.decode_apply, h.decode_apply]
  rfl

end

variable {V : Type} {W : World K V} [GoodWorld W] [EmCoreTheorem] [EmJointTheorem]
variable {X : Type} [MetricSpace X] [Lattice X] [Zero X] [ContinuousSup X] [ContinuousInf X]
variable {A : ALab K}

/-- Sorting does not increase the sum, in chart coordinates. -/
theorem Chart.cost_sort {e : Em W.gen A → X} {d : X → State W.gen A.lab}
    (h : Chart e d)
    {S : RefSpec V} (hs : S.Valid W.wt) {z} (hz : W.ClosedRefs S A z)
    (x y : X) :
    W.cost S z (d (x ⊓ y)) + W.cost S z (d (x ⊔ y)) ≤ W.cost S z (d x) + W.cost S z (d y) := by
  have hz' : W.ClosedRefs S (A.prod A) (fun i => z i ⊗ₑ z i) :=
    fun i => pair_closed (hz i) (hz i)
  have ht := W.cost_grade_joint S hs (.diff A) hz' (d x ⊗ₑ d y)
  have q : W.refQuot S (.diff A) (fun i => z i ⊗ₑ z i) = z :=
    funext fun i => quot_dup (hz i)
  have k : W.refKer S (.diff A) (fun i => z i ⊗ₑ z i) = z :=
    funext fun i => ker_dup (hz i)
  rwa [World.cost_tens, h.sort_quot, h.sort_ker, q, k] at ht

end OAI.NumberTheory.Langlands.EN.Em
