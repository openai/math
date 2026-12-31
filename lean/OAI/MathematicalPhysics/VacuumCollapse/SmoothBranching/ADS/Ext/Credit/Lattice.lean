module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac

/-!
# Period group for activation

We preserve a package of periods including mixing time/spin shifts and
spectator shifts. Since the temporal period condition includes a
fast scalar condition, we can choose arbitrary sufficiently high
frequencies while retaining all periods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

variable [Zoom]

/-- Use qualified name `Credit.Lattice` at call sites. -/
structure Lattice where
  f : K
  slow : K
  mz : K

namespace Lattice

variable (g : Lattice)

/-- Spectator shift `v → v'`, time shift `t`, axial angle shift `z`. -/
structure Jump (v v' t z : K) : Prop where
  round : Round g.f g.slow (v' - v) t
  axial : IntK (g.mz * z / (2 * K.pi))

structure Good (b : ℝ) : Prop where
  fast_pos : 0 < g.f
  fast : Price (-b) g.f
  slow : Price (-b) g.slow
  mz_pos : 0 < g.mz
  mz : Price (-b) g.mz
  mz_int : IntK g.mz

variable {g} {v v' v'' t t' z z' : K}

theorem Jump.refl : g.Jump v v 0 0 := by
  constructor
  · rw [sub_self]; exact Round.zero
  · rw [mul_zero, zero_div]; exact IntK.zero

theorem Jump.symm (h : g.Jump v v' t z) : g.Jump v' v (-t) (-z) := by
  constructor
  · rw [← neg_sub v' v]; exact h.round.neg
  · rw [mul_neg, neg_div]; exact h.axial.neg

theorem Jump.trans (h : g.Jump v v' t z) (h' : g.Jump v' v'' t' z') :
    g.Jump v v'' (t+t') (z+z') := by
  constructor
  · rw [← sub_add_sub_cancel v'' v' v, add_comm (v'' - v')]; exact h.round.add h'.round
  · rw [mul_add, add_div]; exact h.axial.add h'.axial

/-- Lock in the periods in choosing a high frequency. -/
theorem Good.exists_frequency {b r : ℝ} (hg : g.Good b) (hr : b < r) :
    ∃ ω : K, 0 < ω ∧ ExactPrice (-r) ω ∧
      ∀ ⦃v v' t z⦄, g.Jump v v' t z → IntK (ω * t) := by
  let k := g.f / (2 * K.pi)
  have hk : Price (-b) k := by
    have h2 : ExactPrice 0 (2 : K) := by
      simpa only [map_ofNat] using ExactPrice.real two_ne_zero
    simpa using hg.fast.div (h2.mul ExactPrice.pi_const).low
  have hne : k ≠ 0 := div_ne_zero hg.fast_pos.ne' (mul_ne_zero two_ne_zero K.pi_ne_zero)
  obtain ⟨n, hn, he⟩ := IntK.exists_nearest (mon (-r) / k)
  have h0 : Price 0 (mon (-r) / k - n) :=
    Price.one.of_abs_le <| (he.trans (one_half_lt_one ..).le).trans (le_abs_self _)
  have high : High (-r) (mon (-r) - n * k) := by
    have := h0.mul hk
    rw [zero_add, sub_mul, div_mul_cancel₀ _ hne] at this
    exact this.high (neg_lt_neg hr)
  refine ⟨n * k, ?_, ?_, fun _ _ _ _ h => ?_⟩
  · exact sub_lt_self_iff _ |>.mp ((le_abs_self _).trans_lt high.abs_lt_mon)
  · simpa using (ExactPrice.mon _).sub high
  · rw [mul_assoc, show k = g.f / (2 * K.pi) from rfl, div_mul_eq_mul_div]
    exact hn.mul h.round.fast

end Lattice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit
