module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Locker

/-!
# Locker tension drop
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac Topology

variable {R : Arith} {V T : R.Bundle}


namespace Locker

open NumberTheory.Langlands

variable [R.Coherent] {S : Scalar R} {c : V.Cut} (d : Locker S c)

/-- Left endpoint. -/
def heel : (V.tensor d.T).Cut := d.box ⊓ north V d.s
/-- Right endpoint tested on x. -/
def flap (x : V.Cut) : (V.tensor d.T).Cut := d.box ⊓ crate x d.s

lemma heel_paid : Paid d.heel := (Paid.clear d.clear).inf (d.paid.north V)

lemma heel_le : d.heel ≤ d.box := inf_le_left
lemma heel_flap (x : V.Cut) : d.heel ≤ d.flap x := inf_le_inf_left _ le_sup_right
lemma flap_le (x : V.Cut) : d.flap x ≤ d.box := inf_le_left

variable {y : (V.tensor d.T).Cut}

lemma north_heel (lo : d.heel ≤ y) (hi : y ≤ d.box) :
    y ⊓ north V d.s = d.heel :=
  le_antisymm (inf_le_inf_right _ hi) (le_inf lo inf_le_right)

lemma north_le : north V d.s ≤ d.heel ⊔ east d.T c := by
  have h := inf_sup_assoc_of_le d.box (show tile c d.s ≤ north V d.s from
    tile_inf c d.s ▸ inf_le_right)
  rw [d.space, inf_top_eq, inf_comm] at h
  exact h.symm.le.trans (sup_le_sup le_rfl (by rw [tile_inf]; exact inf_le_left))

variable [R.NeutralTensor]

lemma all_neutral : (V.tensor d.T).Neutral := d.main.tensor d.neutral

lemma pay (lo : d.heel ≤ y) (hy : Paid y) :
    d.L * slack d.s * slack c ≤ fee y + d.L * (rk y - rk d.heel) := by
  have le : north V d.s ≤ y ⊔ east d.T c := d.north_le.trans (sup_le_sup lo le_rfl)
  have clear := clear_east d.transverse d.neutral
  have low := (d.roof _ (hy.sup (.clear clear)) le).trans
    (hy.fee_sup (.clear clear) d.all_neutral)
  rw [fee_clear clear, add_zero] at low
  have hinc : y ⊓ crate c d.s ≥ d.heel := le_inf lo (inf_le_right.trans le_sup_right)
  have h := rk_sup_add_rk_inf y (crate c d.s)
  have hs : y ⊔ crate c d.s = y ⊔ east d.T c := by
    rw [crate, ← sup_assoc, sup_eq_left.mpr le]
  rw [hs] at h
  have hu : slack (crate c d.s) ≤ slack (y ⊔ east d.T c) + (rk y - rk d.heel) := by
    unfold slack
    linarith [rk_mono hinc]
  rw [slack_crate] at hu
  linarith [mul_le_mul_of_nonneg_left hu d.Lpos.le]

lemma drop {x : V.Cut} (hx : Paid x) :
    d.L * slack d.s * slack c - fee (d.flap x) ≤
    tension d.heel (d.flap x) 0 - tension d.heel (d.flap x) d.L := by
  have hp : Paid (d.flap x) := (Paid.clear d.clear).inf (hx.crate d.paid)
  have l := tension_ge d.heel_paid hp (d.heel_flap x) le_rfl 0
  have r := d.pay (demand_mem (d.heel_flap x) d.L).1
    (demand_paid d.heel_paid (d.heel_flap x) d.L)
  unfold tension lever at *
  linarith

lemma drop_box : tension d.heel d.box 0 - tension d.heel d.box d.L ≤ fee d.heel :=
  tension_diff_le d.all_neutral d.heel_paid d.heel_le _

end Locker

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
