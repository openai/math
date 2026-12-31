module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Calibration

/-!
# Ordering a tariff card

We accept any tariff card meeting an existential certificate,
so do not need distinguished prices. The aperture threshold
g can be chosen arbitrarily large after any finite set of high
thresholds; this matters when activating primary missions. Secondary
donors acquired after choosing a tariff card do not have to activate
as primary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Clearance

variable {Leg : Type} [Fintype Leg]
variable {c : ClockData Leg} {D : Domain c}

/-- Uniform clearance for `D`, with a little harmless built-in slack. -/
structure Ordered (D : Domain c) (t : TariffCard) : Prop where
  g_large : 1 < t.g
  C_large : 1 < t.C
  cert : ∃ p : PriceSheet D, p.Good ∧ p.Offers t

namespace Ordered
variable {t : TariffCard} (o : Ordered D t)

theorem after {P : PanelData} {n : ℕ} {D : Domain (P.clock n Leg)}
    (h : D.Good) (g : ℝ) : ∃ t : TariffCard, Ordered D t ∧ g ≤ t.g := by
  obtain ⟨p, hp⟩ := h.priceSheet
  obtain ⟨t, ho, hg, hc⟩ := p.cofinal h (max 1 g) 1
  rw [max_lt_iff] at hg
  exact ⟨t, ⟨by exact_mod_cast hg.1, by exact_mod_cast hc, p, hp, ho⟩, hg.2.le⟩

theorem after_all {P : PanelData} {n : ℕ} {D : Domain (P.clock n Leg)} {I : Type*} [Finite I]
    (h : D.Good) (g : I → ℝ) : ∃ t : TariffCard, Ordered D t ∧ ∀ i, g i ≤ t.g := by
  obtain ⟨b, hb⟩ := (Set.finite_range g).bddAbove
  obtain ⟨t, ht, le⟩ := after h b
  exact ⟨t, ht, fun i => (hb (Set.mem_range_self i)).trans le⟩

include o

lemma domain : D.Good := by
  obtain ⟨_, hp, _⟩ := o.cert
  exact hp.domain

lemma g_pos : 0 < t.g := zero_lt_one.trans o.g_large
lemma C_pos : 0 < t.C := zero_lt_one.trans o.C_large

lemma large : D.μ < t.C := by
  obtain ⟨_, hp, ht⟩ := o.cert
  exact ht.large hp

lemma bar_pos : 0 < t.bar := by unfold TariffCard.bar; linarith [o.C_pos]

lemma wide {x : ℝ} (le : D.σ ≤ x) : 2 * (t.g : ℝ) < t.C * x := by
  obtain ⟨_, _, ht⟩ := o.cert
  exact ht.wide_at le

lemma wide_rat {x : ℚ} (le : D.σ ≤ x) : t.g < t.C * x := by
  have hz : (0 : ℝ) < t.g := by exact_mod_cast o.g_pos
  have : (t.g : ℝ) < t.C * (x : ℝ) := by linarith [o.wide le]
  exact_mod_cast this

lemma raise_C {x : ℚ} (le : t.C ≤ x) : Ordered D ⟨t.g, x⟩ := by
  obtain ⟨p, hp, ht⟩ := o.cert
  have le' : (t.C : ℝ) ≤ x := by exact_mod_cast le
  exact ⟨o.g_large, o.C_large.trans_le le, p, hp, ht.g_pos, ht.C_pos.trans_le le,
    ht.le, ht.wide.trans_le (mul_le_mul_of_nonneg_right le' hp.domain.pos.le)⟩

/-- A card paid up front can be used with smaller compacta at individual
donors (keeping σ). -/
lemma restrict {K} (hc : IsCompact K) (s : K ⊆ D.K) : Ordered {D with K} t := by
  obtain ⟨p, hp, ht⟩ := o.cert
  have g := hp.domain
  obtain ⟨δ, pos, buf, h⟩ := hp.buffer
  exact ⟨o.g_large, o.C_large, ⟨p.gmin⟩, {
    domain := ⟨g.pos, hc, fun _ hz => g.basic _ (s hz)⟩
    pos := hp.pos
    base := hp.base
    fuel := fun _ _ hz => hp.fuel _ _ (s hz)
    buffer := ⟨δ, pos, fun _ hz => buf _ (s hz), h⟩
  }, ht.g_pos, ht.C_pos, ht.le, ht.wide⟩

end Ordered

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
