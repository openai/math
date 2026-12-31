module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Pose

/-!
# Choosing lattice size and label cutoff

Having bounds from the membrane estimates and primary layout, choose a
sufficiently slowly growing `Loom.L`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

noncomputable section

open ZoomCalc
open WGeo

variable [Request] [Design] [Block]

private theorem integer_size {p : ℝ} (hp : 0 < p) :
    ∃ x : K, IntK x ∧ 0 < x ∧ ExactPrice (-p) x := by
  obtain ⟨z, hz, hl, hr⟩ := IntK.exists_floor (mon (-p))
  refine ⟨z+1, hz.add .one, (mon_pos _).trans hr, ?_⟩
  have h : Price 0 ((z+1) - mon (-p)) :=
    Price.one.of_le (sub_nonneg.mpr hr.le) (sub_le_iff_le_add.mpr (by
      rw [add_comm z]
      exact add_le_add le_rfl hl))
  simpa using (ExactPrice.mon (-p)).add (h.high (neg_neg_of_pos hp))

variable [Book] [Mem.Limit] [Fence]

private theorem choose_loom : ∃ _l : Loom, Mem.Tied ∧ Fenced := by
  have h : (c 65 : ℝ) < Jj := Nat.cast_lt.mpr ((Slot.lt_step _).trans_le
    (c_step (by decide) (by decide) (by decide)))
  obtain ⟨R, hr, hr₁, hr₂⟩ := integer_size (Nat.cast_pos.mpr (c_pos (q := 65) (by decide)))
  obtain ⟨s, hs, hs₁, hs₂⟩ := integer_size (sub_pos.mpr h)
  have hpos : 0 < 2 * R := mul_pos (by norm_num) hr₁
  let M := min K.logSize (min Mem.Limit.cap Fence.cap)
  have hlarge (x : ℝ) : K.real x < M - 1 :=
    lt_sub_iff_add_lt.mpr (by
      rw [← map_one K.real, ← map_add]
      exact lt_min (K.real_lt_logSize _) (lt_min (Mem.Limit.large _) (Fence.large _)))
  have hlt : M - 1 < M := sub_lt_self _ one_pos
  let : Loom := {
    nclr := 2 * book.n + 8
    nclr_ge := Nat.le_add_left _ _
    R := R
    R_int := hr
    R_pos := hr₁
    R_price := hr₂
    N := s * (2 * R)
    N_int := hs.mul ((by simpa using IntK.natCast 2 : IntK (2 : K)).mul hr)
    N_pos := mul_pos hs₁ hpos
    N_price := by
      have htwo : ExactPrice 0 (2 : K) := by
        rw [← map_ofNat K.real 2]
        exact ExactPrice.real (show (2 : ℝ) ≠ 0 by norm_num)
      have e : -Jj = -(Jj - c 65) + (0 + -(c 65 : ℝ)) := by ring
      rw [e]
      exact hs₂.mul (htwo.mul hr₂)
    N_div := by rw [mul_div_cancel_right₀ _ hpos.ne']; exact hs
    L := M - 1
    L_large := hlarge
    L_price := ExactPrice.logSize.price.of_le
      (by simpa using (hlarge 0).le) (hlt.le.trans (min_le_left ..))
  }
  obtain ⟨ha, hb⟩ := lt_min_iff.mp (hlt.trans_le (min_le_right ..))
  exact ⟨inferInstance, ⟨ha⟩, ⟨hb, Nat.lt_add_of_pos_right (by decide)⟩⟩

@[instance_reducible]
public def selectLoom : Loom := choose_loom.choose

public theorem selectTied : @Mem.Tied _ _ _ selectLoom _ := choose_loom.choose_spec.1
public theorem selectFenced : @Fenced _ _ _ _ selectLoom _ := choose_loom.choose_spec.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.selectLoom SmoothBranching.ADS.Wave.selectTied
  SmoothBranching.ADS.Wave.selectFenced

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
