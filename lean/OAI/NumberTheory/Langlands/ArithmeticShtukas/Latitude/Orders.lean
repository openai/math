module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Ordered.Order

/-!
# Common tariff cards
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Clearance Filter

variable {Leg : Type} [Fintype Leg]
variable {P : PanelData} {n : ℕ} {D : Domain (P.clock n Leg)}

omit [Fintype Leg] in
lemma eventually_rat_gt (z : ℝ) : ∀ᶠ w : ℚ in atTop, z < w := by
  obtain ⟨q, hq⟩ := exists_rat_gt z
  filter_upwards [eventually_ge_atTop q] with w hw
  exact hq.trans_le (by exact_mod_cast hw)

/-- Any sufficiently high low slope, followed by any sufficiently high pricing slope. -/
theorem Ordered.eventually (h : D.Good) :
    ∀ᶠ g in atTop, ∀ᶠ C in atTop, Ordered D ⟨g,C⟩ := by
  obtain ⟨p, hp⟩ := h.priceSheet
  filter_upwards [eventually_gt_atTop (1 : ℚ), eventually_rat_gt p.gmin] with g g1 gmin
  filter_upwards [eventually_gt_atTop (1 : ℚ), eventually_rat_gt (2*g/D.σ)] with C c1 wide
  exact ⟨g1, c1, p, hp, zero_lt_one.trans g1, zero_lt_one.trans c1, gmin.le,
    (div_lt_iff₀ h.pos).mp wide⟩

theorem Ordered.common {I : Type*} [Finite I] {d : I → Domain (P.clock n Leg)}
    (h : ∀ i, (d i).Good) (b : ℝ) :
    ∃ t : TariffCard, (∀ i, Ordered (d i) t) ∧ b ≤ t.g := by
  have all : ∀ᶠ g in atTop, ∀ i, ∀ᶠ C in atTop, Ordered (d i) ⟨g,C⟩ :=
    eventually_all.mpr fun i => Ordered.eventually (h i)
  obtain ⟨g,o,gb⟩ := (all.and (eventually_rat_gt b)).exists
  obtain ⟨C, orders⟩ := (eventually_all.mpr o).exists
  exact ⟨_,orders,gb.le⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
