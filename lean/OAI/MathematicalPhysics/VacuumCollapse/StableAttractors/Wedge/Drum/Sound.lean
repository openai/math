module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Thickness of the core within the cove

The regular part of a tail differentiates through the closed lower part
of the cove. To see this, we exhibit a contraction moving angularly
inward by dilation and vertically toward the negative middle of the
cove, proving thickness even with the axis excised.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Sound

set_option autoImplicit false

public section

open Set Filter Topology

variable {D : Drum} (hd : D.Sound) {x : X 4}
include hd

theorem core_cove (hx : x ∈ D.cove D.tail) :
    x ∈ D.core ↔ D.v x ≤ D.lo (D.θ x) :=
  hd.core_on_cove (hd.cove_mono (by linarith only [hd.tail_pos]) hx)

private theorem lo_contract (θ : X 2) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    s * D.lo θ ≤ D.lo (adil D.b s θ) := by
  have wt : Weights D.b := hd.weights
  simp only [Drum.lo, barrier, wt.rho_adil hs.1.le, ← mul_assoc]
  have p := wt.rho_nonneg θ
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.rpow_le_rpow (mul_nonneg hs.1.le p)
    (mul_le_of_le_one_left p hs.2.le) wt.barrierExp_pos.le) _) (mul_nonneg hs.1.le p)

private theorem section_interior (hr : D.ρ x < D.tail)
    (hv : |D.v x| < (D.upper - D.lower + 2)*D.tail)
    (hl : D.v x < D.lo (D.θ x)) :
    x ∈ interior (D.cove D.tail ∩ D.core) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [
    (isOpen_lt hd.ρ_reg.continuous continuous_const).mem_nhds hr,
    (isOpen_lt D.v_reg.continuous.abs continuous_const).mem_nhds hv,
    (isOpen_lt D.v_reg.continuous (hd.lo_reg.continuous.comp D.θ_reg.continuous)).mem_nhds hl]
    with y hr hv hl
  have c : y ∈ D.cove D.tail := ⟨le_of_lt hr, le_of_lt hv⟩
  exact ⟨c, (core_cove hd c).mpr (le_of_lt hl)⟩

private theorem section_thick (hx : x ∈ D.cove D.tail ∩ D.core) :
    x ∈ closure (interior (D.cove D.tail ∩ D.core)) := by
  let c := (D.upper - D.lower + 2)*D.tail
  have cp : 0 < c := mul_pos (add_pos hd.width_pos zero_lt_two) hd.tail_pos
  let z (s : ℝ) := D.pt (x 0) (s * D.v x - (1-s) * (c/2)) (adil D.b s (D.θ x))
  have e : z 1 = x := by simp [z]
  rw [← e]
  have cont : ContinuousAt z 1 := by unfold z Drum.pt adil; fun_prop (disch := norm_num)
  apply mem_closure_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  have p := mul_pos (sub_pos.mpr hs.2) (half_pos cp)
  refine section_interior hd ?_ ?_ ?_
  · unfold z
    rw [Drum.ρ_pt, Weights.rho_adil hd.weights hs.1.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.1.1 hs.1.le)
      (mul_lt_of_lt_one_left hd.tail_pos hs.2)
  · unfold z
    rw [Drum.v_pt]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul, abs_of_pos hs.1, abs_of_pos p]
    have : s * |D.v x| ≤ s * c := mul_le_mul_of_nonneg_left hx.1.2 hs.1.le
    change _ < c
    linarith only [this, p]
  · unfold z
    rw [Drum.v_pt, Drum.θ_pt]
    exact lt_of_lt_of_le (sub_lt_self _ p)
      ((mul_le_mul_of_nonneg_left ((core_cove hd hx.1).mp hx.2) hs.1.le).trans
        (lo_contract hd _ hs))

theorem core_thick_punct (hx : x ∈ D.cove D.tail ∩ D.core) :
    x ∈ closure (interior ((D.cove D.tail ∩ D.core) ∩ D.punct)) := by
  refine closure_mono ?_ (section_thick hd hx)
  conv_rhs => rw [interior_inter, D.isOpen_punct.interior_eq]
  exact subset_inter subset_rfl ((interior_mono
    (inter_subset_right.trans hd.core_subset_wedge)).trans hd.interior_punct_wedge)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Sound
