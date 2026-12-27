module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Costs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Races

/-!
# Charging the switch to each link

If inactive throughout a link, pay for it outright. Otherwise
credits agree and moves are valid. Spend according to the two
licenses, via the corresponding d₁ comparisons; on pair links,
take advantage of quick arc control.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits
open P2 P2.H SharedCat P2.SimpleScore
open Classical

variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k}
variable {K₀ K K' : Level} {h : K₀ ≤ K} {h' : K ≤ K'} {p : Nat.Primes}
variable {V M : A.C} [Neutral V] [Neutral M]
variable {Q : Pins K p → SimpleScore (Cut V)} {d : Drum s p K'}
variable {U : d.Point → Gate V M} {Y : SimpleScore (Cut M)}
variable (L : Loaded s Q h h' d U Y)
variable {c : Cubby s h} {T : Tape A} [T.Base]
variable (q : c.Links T h') (l : Link h h') (σ : Branch h)

namespace Link

lemma factor_le (s : Stage k) : 4 / s.P ≤ 2 := by
  have h : 2 ≤ s.P := by
    rw [← s.cast_base]
    exact_mod_cast (show 2 ≤ s.base from s.one_lt_base)
  exact (div_le_iff₀ s.P_pos).mpr (by linarith only [h])

lemma duration_le (s : Stage k) {κ : ℝ} (hk : resource K l.place ≤ κ) :
    l.dur s ≤ 2*κ :=
  mul_le_mul (factor_le s) hk l.pos.le (by norm_num)

end Link

namespace Loaded

def credit := L.toll.credit l.place σ

lemma credit_nonneg : 0 ≤ L.credit l σ := L.toll.nonneg ..

section license

variable {σ} {κ : ℝ}
variable (hk : L.toll.License l.place σ κ (OrbitSmall h h' l.place))
include hk

lemma arcErr_le : s.arcErr ≤ L.credit l σ := by
  refine le_trans (Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le ?_) hk.le_credit
  linarith only [Nat.cast_nonneg (α := ℝ) k.u]

lemma arcRate_le (hbig : 2 < l.cell.card) :
    s.arcRate * l.dur s / κ ≤ 2 * L.credit l σ := by
  have hkpos := l.pos.trans_le hk.depth
  have hr : resource K l.place / κ ≤ L.credit l σ := by
    rcases hk.small_or with h|h
    · exact (not_le.mpr hbig (l.cell_card_le h)).elim
    · exact h.trans (mul_le_of_le_one_left (L.toll.nonneg ..)
        (Real.rpow_le_one_of_one_le_of_nonpos s.one_lt_P.le (by norm_num)))
  rw [Link.dur, Stage.drag, ← mul_assoc, mul_div_assoc]
  apply mul_le_mul _ hr (div_nonneg l.pos.le hkpos.le) (by norm_num)
  have ha : s.arcRate ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos s.one_lt_P.le (neg_nonpos.mpr k.a_pos.le)
  exact (mul_le_of_le_one_left (by positivity) ha).trans (Link.factor_le s)

end license

/-- A share of the gain budget. -/
def pledge (c : Cubby s h) :=
  (c.m * (l.depth s A).cost) * (24*s.L*L.credit l σ)

lemma pledge_nonneg (c : Cubby s h) : 0 ≤ L.pledge l σ c :=
  mul_nonneg (mul_nonneg c.m_pos.le (l.depth s A).cost_nonneg)
    (mul_nonneg (by positivity) (L.credit_nonneg ..))

private lemma inactive (ha : ∀ σ ∈ l.cell, ¬ L.toll.Active l.place σ) :
    L.delta q l ≤ ∑ σ ∈ l.cell, L.pledge l σ c := by
  refine (L.delta_le q l).trans ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (q.deg_le l) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro σ hs
  have hc : 1 ≤ L.credit l σ := not_lt.mp (fun hc => ha σ hs ⟨l.pos,hc⟩)
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 24) s.L_pos.le).trans
      (le_mul_of_one_le_right (by positivity) hc))
    (mul_nonneg c.m_pos.le (l.depth s A).cost_nonneg)

lemma beside_eq {σ τ} (he : L.move σ = L.move τ)
    {C : A.C} (a : SimpleScore (Subobject C)) :
    L.beside σ a = L.beside τ a := by
  have hz : L.shade σ = L.shade τ := by rw [shade, shade, he]
  unfold beside
  congr 1

section

variable (ha : ∀ σ ∈ l.cell, L.toll.Active l.place σ)
include ha

private lemma active_pair (hp : l.cell.card = 2) :
    L.delta q l ≤ ∑ σ ∈ l.cell, L.pledge l σ c := by
  obtain ⟨σ, τ, hne, hp⟩ := Finset.card_eq_two.mp hp
  have hs : σ ∈ l.cell := by simp [hp]
  have ht : τ ∈ l.cell := by simp [hp]
  have he := q.epi_pair l σ τ hp
  have := q.epi_pair l τ σ (hp.trans (Finset.pair_comm ..))
  refine (L.pair q l σ τ hp).trans ?_
  rcases L.test (ha σ hs) (l.linked hs ht) with he|⟨κ,hk,hz⟩
  · rw [L.beside_eq he, d₁_self]
    exact Finset.sum_nonneg (fun _ _ => L.pledge_nonneg ..)
  refine (hz.quick (L.rational_shade σ) (L.rational_shade τ) (l.dur_pos s)
    (l.duration_le s hk.depth) (q.kill l) _ (q.climbs_mid l σ τ hne hp hk.depth)).trans ?_
  refine (mul_le_mul_of_nonneg_right (q.deg_le l)
    (mul_nonneg (by norm_num) s.arcErr_pos.le)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro φ hφ
  have hc : L.credit l σ = L.credit l φ := L.flat (ha σ hs) (l.linked hs hφ)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (by linarith only [s.one_lt_L])
      ((L.arcErr_le l hk).trans_eq hc) s.arcErr_pos.le (by positivity))
    (mul_nonneg c.m_pos.le (l.depth s A).cost_nonneg)

private lemma active_other (hp : l.cell.card ≠ 2) :
    L.delta q l ≤ ∑ σ ∈ l.cell, L.pledge l σ c := by
  obtain ⟨τ, ht⟩ := l.nonempty
  refine (L.rough q l τ ((L.valid (ha τ ht)).zone _)).trans ?_
  apply Finset.sum_le_sum
  intro σ hs
  by_cases he : L.move σ = L.move τ
  · rw [L.beside_eq he, d₁_self]
    exact L.pledge_nonneg ..
  have hbig : 2 < l.cell.card := by
    have hne : σ ≠ τ := fun h => he (congrArg L.move h)
    have : ({σ,τ} : Finset (Branch h)).card ≤ l.cell.card :=
      Finset.card_le_card (Finset.insert_subset hs (Finset.singleton_subset_iff.mpr ht))
    exact lt_of_le_of_ne (by simpa [hne] using this) (Ne.symm hp)
  obtain ⟨κ,hk,hz⟩ := (L.test (ha σ hs) (l.linked hs ht)).resolve_left he
  refine (hz.rough (L.rational_shade σ) (L.rational_shade τ) (l.dur_pos s)
    (l.duration_le s hk.depth) (q.kill_im l σ) (q.glow l σ)).trans ?_
  have he' : 20*s.arcErr + s.arcRate*l.dur s/κ ≤ 24*s.L*L.credit l σ := by
    refine le_trans (b := 22*L.credit l σ) ?_ ?_
    · linarith only [L.arcErr_le l hk, L.arcRate_le l hk hbig]
    · exact mul_le_mul_of_nonneg_right (by linarith only [s.one_lt_L]) (L.credit_nonneg ..)
  exact (mul_le_mul_of_nonneg_left he' (Torsion.deg_nonneg inferInstance)).trans
    (mul_le_mul_of_nonneg_right (q.image_deg_le l σ)
      (mul_nonneg (by positivity) (L.credit_nonneg ..)))

end

lemma charge : L.delta q l ≤ ∑ σ ∈ l.cell, L.pledge l σ c := by
  by_cases h0 : ∃ σ ∈ l.cell, L.toll.Active l.place σ
  · obtain ⟨σ,hs,ha⟩ := h0
    have hall (φ) (hφ : φ ∈ l.cell) : L.toll.Active l.place φ :=
      ⟨l.pos, (L.flat ha (l.linked hs hφ)).symm.trans_lt ha.2⟩
    by_cases hp : l.cell.card = 2
    · exact L.active_pair q l hall hp
    · exact L.active_other q l hall hp
  · exact L.inactive q l (fun σ hs ha => h0 ⟨σ,hs,ha⟩)

include q in
lemma gain_le :
    c.gain T (L.F c T) - c.gain T (L.G c T) ≤
      c.μ * (24*s.L * (4/s.P) * s.P^(1.05:ℝ)) := by
  rw [q.gain_eq _ (L.rational_F c T), q.gain_eq _ (L.rational_G c T),
    ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun l _ => L.charge q l)).trans ?_
  let w := 24*s.L * (4/s.P)
  let f (u : Place K') (σ) :=
    c.m * (w * (K'.mass u * resource K u * L.toll.credit u σ))
  have he (l : Link h h') (σ) : L.pledge l σ c = f l.place σ := by
    rw [pledge, credit, l.cost_depth, Link.dur, Stage.drag]
    unfold f w
    ring
  simp_rw [he]
  rw [Link.sum h' f, Finset.sum_comm, ← c.sum_m_mul]
  apply Finset.sum_le_sum
  intro σ _
  unfold f
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (L.toll.budget σ _) (by unfold w; positivity))
    c.m_pos.le

end Loaded

private lemma numerical (k : Knob) :
    ∀ᶠ s in k.life,
      24*s.L * (4/s.P) * s.P^(1.05:ℝ) +
        (3*s.L * s.P^(0.6-10*k.a) +
          s.θ * (s.L^(-20:ℝ) + s.P^(-300:ℝ)*(3*s.L) + 1/s.P))
        ≤ s.θ*s.L^(-11:ℝ) := by
  races

variable (A)

theorem gain_ok_impl (k : Knob) :
    ∀ᶠ s in k.life, s.GainOK A := by
  filter_upwards [numerical k] with s hs
  intro K₀ K K' h h' p V M _ _ Q d U Y L c T _ q
  refine (add_le_add (L.gain_le q) (L.costs_le c T)).trans ?_
  rw [← mul_add, mul_assoc c.μ]
  exact mul_le_mul_of_nonneg_left hs c.μ_pos.le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
