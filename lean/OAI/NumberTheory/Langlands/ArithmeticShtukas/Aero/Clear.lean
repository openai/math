module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pilot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Span
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Clearance for finitely many tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Filter Topology

variable (q p : Pole g K) (b : Spark g)

abbrev Legal (t : Extreme.Station g.d.High) := t.Valid p.d.p q.d.p 1

structure Aligned (s : Extreme.Station g.d.High) : Prop where
  legal : Legal q p s
  chamber : (q.atLag s.l b).All (g.clock.Chamber p.d.p (g.d.highFold s.k))

variable {b}

lemma aligned_zero (hb : b.Short) : Aligned q p b 0 where
  legal := ⟨le_rfl, monotone_const, le_rfl, monotone_const,
    by simp [Extreme.Station.δ, Extreme.Station.time]⟩
  chamber := by
    simp [Pole.atLag, Pole.lag]
    intro i
    exact (hb.short i).range.chamber (Lists.half_le_log p.d.p.property.one_lt)

section

variable {I : Type} {s : I → Extreme.Station g.d.High} {L : Filter I}

lemma lag_gap (h : Extreme.Returns p.d.p q.d.p L s) :
    Tendsto (fun i => q.lag (s i).l - p.lag (s i).k) L (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  rintro (j | j)
  · simp [Pole.lag, tendsto_const_nhds]
  · simpa [Extreme.Station.δ, Extreme.Station.time, Pole.lag] using (h.gap j).neg

lemma eventually_aligned (h : Extreme.Returns p.d.p q.d.p L s) (hb : b.Short) :
    ∀ᶠ i in L, Aligned q p b (s i) := by
  suffices e : ∀ᶠ i in L, (q.atLag (s i).l b).All
      (g.clock.Chamber p.d.p (g.d.highFold (s i).k)) by
    exact ((h.eventually_valid one_pos).and e).mono fun _ a => ⟨a.1, a.2⟩
  simp only [Pole.atLag, Spark.atTurn_all]
  refine b.eventually_all fun a => ?_
  have L' : Tendsto (fun i => g.clock.fold p.d.p (g.d.highFold (s i).k)
      (g.clock.shift (q.lag (s i).l) (b.colors a))) L (𝓝 (b.colors a)) := by
    simp only [g.clock.fold_shift_eq_shift]
    have e := g.clock.continuous_shift.continuousAt.tendsto.comp
      ((lag_gap q p h).prodMk_nhds (tendsto_const_nhds (x := b.colors a)))
    simpa only [g.clock.shift_zero] using! e
  filter_upwards [L'.eventually ((hb.short a).range.mono
    (Lists.half_le_log p.d.p.property.one_lt)).eventually] with i hi
  exact ⟨hi.regular.strict, hi.spread⟩

end

variable {q p}

private lemma runway {G : Galaxy g K} (v : ℝ → Vista g K)
    (fr : ∀ r, (v r).Fresh q.d) (big : ∀ r, r < (v r).B)
    {k : g.d.High → ℤ} (hn : 0 ≤ k) (hm : Monotone k) :
    ∀ᶠ r in atTop, q.Runway G k (v r) := by
  have site j (h : 0 ≤ j) (m : Monotone j) : ∀ᶠ r in atTop, q.Site j (v r) := by
    have : ∀ᶠ r in atTop, ∀ i, 1/2 + q.lag j i + 1 ≤ r :=
      eventually_all.mpr fun i => eventually_ge_atTop _
    filter_upwards [this] with r hr
    exact ⟨fr r, h, m, fun i => le_sub_iff_add_le.mpr ((hr i).trans (big r).le)⟩
  have : ∀ᶠ r in atTop, ∀ l ∈ (q.spanChoice G).basis, q.Site (k + l) (v r) :=
    (eventually_all_finite (q.spanChoice G).basis.finite_toSet).mpr fun l hl =>
      site _ (add_nonneg hn ((q.spanChoice G).nonneg l hl))
        (hm.add ((q.spanChoice G).mono l hl))
  exact ((site k hn hm).and this).mono fun _ h => ⟨h.1, h.2⟩

namespace Pilot

structure Flight (a : Pilot q p) (b : Spark g) (Y X : Galaxy g K)
    (T : Finset (Extreme.Station g.d.High)) : Prop where
  valid : a.Valid b
  left : q.Runway Y a.s.l a.v
  right : p.Runway X a.s.k a.v
  tests : ∀ t ∈ T, q.Runway Y t.l a.v ∧ p.Runway X t.k a.v

variable {T : Finset (Extreme.Station g.d.High)}

lemma Flight.full {Y X : Galaxy g K} {a : Pilot q p}
    (h : a.Flight b Y X T) : a.Full Y X :=
  ⟨h.left.full, h.right.full⟩

lemma fly [HasDonors g K] {s : Extreme.Station g.d.High} (Y X : Galaxy g K)
    (hne : q.d.p ≠ p.d.p) (hb : b.Short) (hs : Aligned q p b s)
    (hT : ∀ t ∈ T, Legal q p t) :
    ∃ a : Pilot q p, a.s = s ∧ a.Flight b Y X T := by
  choose d hf hb' hs' using HasDonors.exists g K 1 (insert q.d.p (insert p.d.p g.S₀))
  simp only [Finset.mem_insert, not_or] at hf
  let a (r) : Pilot q p := ⟨s, d r⟩
  have ok r : (a r).v.OK := ⟨(hf r).2.2, hs' r⟩
  have fq r : (a r).v.Fresh q.d := ⟨ok r, q.good, (hf r).1⟩
  have fp r : (a r).v.Fresh p.d := ⟨ok r, p.good, (hf r).2.1⟩
  have test (t) (ht : Legal q p t) :
      ∀ᶠ r in atTop, q.Runway Y t.l (a r).v ∧ p.Runway X t.k (a r).v :=
    (runway _ fq hb' ht.nonneg_l ht.mono_l).and
      (runway _ fp hb' ht.nonneg_k ht.mono_k)
  obtain ⟨r, ⟨hr, hr'⟩, ht⟩ := ((test s hs.legal).and
    ((eventually_all_finite T.finite_toSet).mpr (fun t ht => test t (hT t ht)))).exists
  refine ⟨a r, rfl, ⟨⟨hne, hr.site, hr'.site⟩, hb, ?_⟩, hr, hr', ht⟩
  intro i
  have ⟨hv, hc⟩ := Vista.cut_fits.mp (hr.site.fits hb i)
  refine ⟨hv, fun j hj => ?_⟩
  rcases List.mem_cons.mp hj with rfl | hj'
  · exact Or.inl hc
  rcases List.mem_singleton.mp hj' with rfl
  exact Or.inl (hs.chamber i)

end Pilot
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
