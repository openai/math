module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Placement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarInstalled

-- internal

/-! # Exact carrier periodicity

This does not require the cutoff or geometry estimates: translation
simply relabels copies of each charge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

variable [Epoch] [Cur]

public structure CarrierPeriodic : Prop where
  phase (n : ℤ) (q : Far.Charge) : Function.Periodic (carrier.phase q) (X.cons (mark n) 0)
  mask (n : ℤ) (q : Far.Charge) : Function.Periodic (carrier.mask q) (X.cons (mark n) 0)
  radius (n : ℤ) (q : Far.Charge) : Function.Periodic (carrier.radius q) (X.cons (mark n) 0)

-- begin internal

namespace Placement

open Far

private lemma ray_shift (d : Duct) (s : ℝ) (x : X 4) :
    x + X.cons s 0 ∈ ray (d.shift s) ↔ x ∈ ray d := by
  simp only [ray, Set.mem_image, times, Set.mem_Icc]
  rw [← (Equiv.addRight s).exists_congr_right]
  simp only [Equiv.coe_addRight]
  apply exists_congr
  intro t
  rw [show X.cons (t + s) (0 : X 3) = X.cons t 0 + X.cons s 0 by rw [← X.cons_add, add_zero]]
  rw [Duct.shift_emb, add_left_inj]
  dsimp only [Duct.shift]
  rw [add_right_comm d.stop, add_le_add_iff_right, add_le_add_iff_right]

private lemma core_shift (q : Charge) (i n : ℤ) (x : X 4) :
    x + X.cons (mark n) 0 ∈ core q (i + n) ↔ x ∈ core q i := by
  cases q <;> simp [core, event_add, duct_add_mark, ray_shift]

private lemma tube_shift (v : Vertex) (i n : ℤ) (a : Addr) :
    tube v (i + n) a = (tube v i a).shift (mark n) := by
  unfold tube localTube birth
  split
  · exact duct_add_mark ..
  rw [add_sub_right_comm, duct_add_mark]

private lemma raw_shift (q : Charge) (i n : ℤ) (x : X 4) :
    raw q (i + n) (x + X.cons (mark n) 0) = raw q i x := by
  cases q <;> simp [raw, form, tube_shift, duct_add_mark, Duct.shift_phase]

private lemma zone_shift (q : Charge) (n : ℤ) (x : X 4) :
    x + X.cons (mark n) 0 ∈ zone q ↔ x ∈ zone q := by
  simp only [zone, Set.mem_iUnion]
  exact ((Equiv.addRight n).exists_congr fun i => (core_shift q i n x).symm).symm

end Placement

open Placement

-- end internal

public theorem carrierPeriodic : CarrierPeriodic := /-impl-/ by
  have b : 0 < buffer := Real.rpow_pos_of_pos H.pos _
  constructor
  · intro n q x
    change phase q _ = phase q x
    unfold phase
    rw [← (Equiv.addRight n).tsum_eq]
    refine tsum_congr fun i => ?_
    simp only [Equiv.coe_addRight, raw_shift]
    congr 1
    apply fog_shift_eq (mul_pos (by norm_num) b)
    intro z _
    rw [add_right_comm, core_shift]
  · intro n q
    exact fog_periodic b (zone_shift q n)
  · intro n q x
    have g : (· + X.cons (mark n) 0) ⁻¹' zone q = zone q := Set.ext (zone_shift q n)
    have h := Set.image_preimage_eq (zone q) (add_right_surjective (X.cons (mark n) 0))
    rw [g] at h
    change radius q _ = radius q x
    unfold radius
    rw [← Metric.infDist_image (x := x) (isometry_add_right (X.cons (mark n) 0)), h]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
