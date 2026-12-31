module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.SlotCapacity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.OwesBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Capacity estimate via slot evaluations
-/


public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter TimeGroup
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

variable {k : KernelSource R G} {F : Filter (Profile G)} {w : ℝ} {z : TimeGroup G}

namespace Good

variable [T2Space G] [SecondCountableTopology G] [R.Ambient] [FocusSlopeAPI]
    {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    (hk : k.Good s m) (hw : 0 < w) (hF : F ≤ k.focusing w z)
include hk hw hF

variable [DeviationAPI] {X : R.C}

/-- Evaluation kernel has no capacity, at parameter the moment. -/
theorem eventually_ker_eval (hx : NeutralObj X) :
    ∀ᶠ f in F, R.capacity f.moment (k.slotProj w f ▷ₐ X).ker.obj = 0 := by
  have := hx.isBundle
  have a := aims_of_le hF
  filter_upwards [a.lsc, a.rational hk.toRankLaws hw tendsto_const_nhds] with f hf hr
  have e : (k.slotProj w f ▷ₐ X).ker = (tRight X).sub ((k.T w).sat (k.ker w f)) :=
    ((R.exact_right X).sub_eq_ker_proj _).symm
  rw [e, R.capacity_tRight, hx.capacity_tensor_left, hr.capacity_sat,
    hk.focusSlope.slope hf hw.le, zero_mul]

theorem obs_bound [F.NeBot] {S : Sb X} {U : Sb ((k.T w).obj ⊗ₒ X)}
    (h : k.Obs F w S U) :
    R.rk U.obj ≤ k.mult * R.capacity (w * scale z) S.obj / scale z := by
  have lhs := (aims_of_le hF).moment_div_mass.mul_const (R.rk U.obj)
  rw [le_div_iff₀' (scale_pos z)]
  refine le_of_forall_pos_le_add fun ε he ↦ ?_
  have rhs := (hk.tendsto_capacity_moment_slot hw hF S.obj).add_const ε
  apply le_of_tendsto_of_tendsto lhs rhs
  filter_upwards [h.owes ε he, hk.eventually_ker_eval hw hF h.ambient, (aims_of_le hF).mass_pos]
    with f hf hk hp
  rw [k.cage_slotProj] at hf
  have hb := hf.bound hk
  rw [h.neutral.chi, R.capacity_tLeft] at hb
  rw [div_mul_eq_mul_div, div_le_iff₀' hp, mul_add, mul_div_cancel₀ _ hp.ne']
  exact hb

end Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
