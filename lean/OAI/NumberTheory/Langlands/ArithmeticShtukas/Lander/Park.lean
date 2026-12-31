module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Landing in two chambers
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {s : Stage g.d.N} {I : Type} {u : UFrame I}
  {x y : Lander g K s I} {v : I → Vista g K}

lemma Parks.helper_ref (h : x.Parks y u v) :
    ∃ z, Tendsto (fun i => (v i).r - y.lag i) u.f (𝓝 z) := by
  obtain ⟨a, ha⟩ := h.ref
  obtain ⟨δ, _, _, _, hδ⟩ := h.offset
  exact ⟨_, by simpa only [Pi.sub_apply, sub_add_sub_cancel] using ha.add hδ⟩

lemma Parks.remote_ok (h : x.Parks y u v) : (x.remote y v).OK u where
  visits := by
    simpa [remote] using And.intro h.primary.visit h.helper.visit
  ne := List.cons_ne_nil _ _
  few := le_rfl
  distinct := by simpa [remote, List.pairwise_cons, visit] using h.distinct
  split := Or.inr ⟨y.visit, List.mem_cons_of_mem _ List.mem_cons_self, h.split⟩
  ref := by
    intro visit hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.ref
    rcases List.mem_singleton.mp hv with rfl
    exact h.helper_ref

lemma OK.nonneg (h : x.OK u) : ∀ᶠ i in u.f, ∀ j, 0 ≤ x.turns i j :=
  h.escapes.eventually_nonneg.mono fun _ hk _ => hk _

lemma OK.mono (h : x.OK u) : ∀ᶠ i in u.f, Monotone (x.turns i) := h.visit.mono

lemma OK.stop_ok (h : x.OK u) : ∀ᶠ i in u.f, (x.stop i).OK := by
  filter_upwards [h.nonneg, h.mono] with i kn km
  have : g.d.Alcove (x.fold i) := Lists.alcove_highFold kn km
  exact ⟨h.visit.good, this, this, Or.inl rfl⟩

lemma Parks.host_ok (h : x.Parks y u v) : ∀ᶠ i in u.f, (x.host y v i).OK := by
  filter_upwards [h.vista, h.left, h.right, h.primary.stop_ok, h.helper.stop_ok]
    with i hv hl hr hx hy
  refine ⟨hv, ?_, ?_, le_rfl, ?_⟩
  · simpa [host] using And.intro hx hy
  · simp [host, AbsPlan.visits, List.pairwise_cons]
    exact ⟨⟨hl.distinct, hr.distinct⟩, h.distinct⟩
  · intro visit hvisit ne
    rcases List.mem_cons.mp hvisit with rfl | h'
    · exact (ne rfl).elim
    rcases List.mem_singleton.mp h' with rfl
    exact (ne rfl).elim

variable {t : g.clock.Color}

/-- Primary launch fits into clearing range. -/
lemma Parks.fits (h : x.Parks y u v) (ht : g.d.Short g.clock t) (hr : g.clock.RatLen t) :
    ∀ᶠ i in u.f, (v i).Fits (x.launch i t) := by
  filter_upwards [h.left, h.primary.nonneg, h.primary.mono] with i hl kn km
  refine ⟨⟨ht.range.regular.shift_highLag kn km x.d.p, ?_⟩,
    hr.shift_lag x.d.p.property.pos (x.fold i)⟩
  rintro ⟨j | j, k⟩
  · exact (add_lt_add_left (ht.range.lt _) _).trans_le (hl.room j)
  · exact isEmptyElim j

lemma fold_launch (x : Lander g K s I) (i t) :
    g.clock.fold x.d.p (x.fold i) (x.launch i t) = t :=
  g.clock.fold_shift ..

lemma primary_color (x : Lander g K s I) (u : UFrame I) (ht : g.d.Short g.clock t) :
    x.visit.Color u (fun i => x.launch i t) := by
  refine ⟨_, ht.range.mono (Lists.half_le_log x.d.p.property.one_lt), ?_⟩
  change Tendsto (fun i => g.clock.fold x.d.p (x.fold i) (x.launch i t)) _ _
  simp only [fold_launch]
  exact tendsto_const_nhds

/-- Shift of primary relative to helper seen on clocks. -/
lemma helper_launch (x y : Lander g K s I) (i t) :
    g.clock.fold y.d.p (y.fold i) (x.launch i t) =
      g.clock.shift (x.lag i - y.lag i) t :=
  g.clock.fold_shift_eq_shift ..

lemma Meets.helper_color (h : x.Meets y u) (ht : g.d.Short g.clock t) :
    y.visit.Color u (fun i => x.launch i t) := by
  obtain ⟨δ, nonneg, mono, bound, hδ⟩ := h.offset
  refine ⟨_, ⟨ht.range.regular.shift nonneg mono, ?_⟩, ?_⟩
  · rintro ⟨(j | j) | j, k⟩
    · rw [ClockData.shift_apply, ClockData.extend_inl, Lists.highOnly_inl, add_zero]
      exact (ht.range.lt _).trans_le (Lists.half_le_log y.d.p.property.one_lt)
    · exact (add_lt_add_left (ht.range.lt _) _).trans_le (bound j)
    · exact isEmptyElim j
  · change Tendsto (fun i => g.clock.fold y.d.p (y.fold i) (x.launch i t)) _ _
    simp only [helper_launch]
    exact g.clock.continuous_shift.continuousAt.tendsto.comp
      (hδ.prodMk_nhds tendsto_const_nhds)

lemma Meets.remote_color (h : x.Meets y u) (v : I → Vista g K)
    (ht : g.d.Short g.clock t) :
    (x.remote y v).Color u (fun i => x.launch i t) := by
  simpa [remote, LongPlan.Color] using And.intro (primary_color x u ht) (h.helper_color ht)

lemma Parks.host_fits (h : x.Parks y u v) (ht : g.d.Short g.clock t) (hr : g.clock.RatLen t) :
    ∀ᶠ i in u.f, (x.host y v i).Fits (x.launch i t) := by
  obtain ⟨c, hc, hc'⟩ := h.helper_color ht
  filter_upwards [hc'.eventually hc.eventually, h.fits ht hr] with i hi hf
  refine ⟨hf, ?_⟩
  intro stop hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact Or.inl (ht.chamber_shift x.d.p.property.one_lt _)
  rcases List.mem_singleton.mp hs with rfl
  exact Or.inl ⟨hi.regular.strict, hi.spread⟩

variable {J : Type} {w : UFrame J}

lemma OK.map (h : x.OK u) (r : w.Reindex u) : (x.map r).OK w :=
  ⟨⟨h.visit.good, fun j => (h.visit.tendsto j).comp r.tendsto,
    r.tendsto.eventually h.visit.mono, r.tendsto.eventually h.visit.restores⟩, h.escapes.reindex r⟩

lemma Meets.map (h : x.Meets y u) (r : w.Reindex u) :
    (x.map r).Meets (y.map r) w := by
  obtain ⟨δ, h₁, h₂, h₃, hδ⟩ := h.offset
  exact ⟨h.primary.map r, h.helper.map r, h.split, h.distinct, δ, h₁, h₂, h₃, hδ.comp r.tendsto⟩

lemma Room.map {a : Vista g K} {f : J → I} {j : J} (h : x.Room (f j) a) :
    (x.map f).Room j a :=
  ⟨h.distinct, h.room⟩

lemma Parks.map (h : x.Parks y u v) (r : w.Reindex u) :
    (x.map r).Parks (y.map r) w (v ∘ r) := by
  obtain ⟨z, hz⟩ := h.ref
  exact ⟨h.toMeets.map r, r.tendsto.eventually h.vista,
    (r.tendsto.eventually h.left).mono (fun _ => Room.map),
    (r.tendsto.eventually h.right).mono (fun _ => Room.map),
    z, hz.comp r.tendsto⟩

variable [HasDonors g K]

/-- A common clearing wide enough for any finite list and additional itineraries
(dictating lower bound `B`). -/
lemma clearing_exists (xs : Finset (Lander g K s I)) (i : I)
    (B : ℝ) (S : Finset Nat.Primes) (r : g.d.Leg → ℝ) :
    ∃ a : Vista g K, a.OK ∧ B < a.B ∧ a.clear.p ∉ S ∧ a.r = r ∧
      ∀ x ∈ xs, x.Room i a := by
  let m (z : Lander g K s I × g.d.Leg) := 1/2 + z.1.lag i z.2
  obtain ⟨b, hb⟩ := ((xs ×ˢ (Finset.univ : Finset g.d.Leg)).finite_toSet.image m).bddAbove
  obtain ⟨d, hS, hd, hf⟩ := HasDonors.exists g K 1
    (S ∪ g.S₀ ∪ xs.image (fun x => x.d.p)) (max B b)
  obtain ⟨hd, hd'⟩ := max_lt_iff.mp hd
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hS
  refine ⟨⟨r, d⟩, ⟨hS.1.2, hf⟩, hd, hS.1.1, rfl, fun x hx => ⟨Ne.symm (hS.2 x hx), fun j => ?_⟩⟩
  exact le_trans (hb ⟨(x, j), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩) hd'.le

/-- Same clearing with common reference taken from the helper plus any converging offset. -/
lemma exists_parks (u : UFrame I) (xs : Finset (Lander g K s I))
    (hm : ∀ x ∈ xs, x.Meets y u) (r : I → g.d.Leg → ℝ)
    (hr : ∃ z, Tendsto (r - y.lag) u.f (𝓝 z)) :
    ∃ v : I → Vista g K, (∀ i, (v i).r = r i) ∧ ∀ x ∈ xs, x.Parks y u v := by
  classical
  choose v hv _ _ he hd using fun i => clearing_exists (insert y xs) i 0 ∅ (r i)
  refine ⟨v, he, fun x hx => ⟨hm x hx, .of_forall hv,
    .of_forall (fun i => hd i x (Finset.mem_insert_of_mem hx)),
    .of_forall (fun i => hd i y (Finset.mem_insert_self ..)), ?_⟩⟩
  obtain ⟨z, hz⟩ := hr
  obtain ⟨δ, _, _, _, hδ⟩ := (hm x hx).offset
  exact ⟨_, by simpa only [Pi.sub_apply, sub_sub_sub_cancel_right, he] using hz.sub hδ⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander
