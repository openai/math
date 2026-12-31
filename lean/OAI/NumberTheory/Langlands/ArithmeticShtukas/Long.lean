module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plans
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Long plans: reindexing, singleton plans and convergence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I J : Type} {u : UFrame I} {w : UFrame J}
  {p : LongPlan g K I} {v : LongVisit g K I}
  {t t' : I → g.clock.Color}

namespace LongVisit

def map (v : LongVisit g K I) (f : J → I) : LongVisit g K J :=
  ⟨v.d, v.k ∘ f⟩

def stop (v : LongVisit g K I) (i : I) : Visit g K :=
  .high v.d (v.k i)

lemma OK.map (h : v.OK u) (r : w.Reindex u) : (v.map r).OK w :=
  ⟨h.good, fun j => (h.tendsto j).comp r.tendsto, r.tendsto.eventually h.mono,
    r.tendsto.eventually h.restores⟩

lemma Color.congr (h : v.Color u t) (e : t =ᶠ[u.f] t') : v.Color u t' := by
  obtain ⟨_, hr, ht⟩ := h
  exact ⟨_, hr, ht.congr' (e.mono fun _ => congrArg _)⟩

lemma Color.map (h : v.Color u t) (r : w.Reindex u) : (v.map r).Color w (t ∘ r) := by
  obtain ⟨_, hr, ht⟩ := h
  exact ⟨_, hr, ht.comp r.tendsto⟩

lemma OK.nonneg (h : v.OK u) : ∀ᶠ i in u.f, 0 ≤ v.k i :=
  eventually_all.mpr fun j => (h.tendsto j).eventually (eventually_ge_atTop 0)

lemma Color.range (h : v.Color u t) :
    ∀ᶠ i in u.f, g.d.Range g.clock v.d.P (g.clock.fold v.d.p (v.fold i) (t i)) := by
  obtain ⟨_, hr, ht⟩ := h
  exact ht.eventually hr.eventually

lemma OK.regular (h : v.OK u) (ht : v.Color u t) : ∀ᶠ i in u.f, g.d.Regular g.clock (t i) := by
  filter_upwards [ht.range, h.nonneg, h.mono] with i hr hn hm
  have hi := hr.regular.shift_highLag hn hm v.d.p
  rw [← Lists.lag_highFold, fold, ClockData.shift_fold] at hi
  exact hi

/-- Clocks converge relative to reference. -/
lemma Color.rel (h : v.Color u t) {r : I → g.d.Leg → ℝ}
    (hr : ∃ s, Tendsto (r - v.lag) u.f (𝓝 s)) :
    ∃ s, Tendsto (fun i => g.clock.shift (-r i) (t i)) u.f (𝓝 s) := by
  obtain ⟨_, _, ht⟩ := h
  obtain ⟨_, hr⟩ := hr
  have e (i) : -(v.fold i).lag v.d.p + -(r i - v.lag i) = -r i := by
    change -v.lag i + _ = _
    abel
  have h : Tendsto (fun i => g.clock.shift (-(r i - v.lag i)) _) u.f (𝓝 _) :=
    g.clock.continuous_shift.continuousAt.tendsto.comp (hr.neg.prodMk_nhds ht)
  exact ⟨_, by simpa only [ClockData.fold, ClockData.shift_shift, e] using h⟩

end LongVisit

namespace LongPlan

def map (p : LongPlan g K I) (f : J → I) : LongPlan g K J :=
  ⟨p.r ∘ f, p.visits.map (fun x => x.map f)⟩

lemma OK.exists (h : p.OK u) : ∃ v, v ∈ p.visits :=
  List.exists_mem_of_ne_nil _ h.ne

lemma OK.map (h : p.OK u) (r : w.Reindex u) : (p.map r).OK w where
  visits := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact (h.visits x hx).map r
  ne := by simpa [LongPlan.map] using h.ne
  few := by simpa [LongPlan.map] using h.few
  distinct := List.pairwise_map.mpr h.distinct
  split := by
    rcases h.split with hl | ⟨x, hx, hs⟩
    · left; simpa [LongPlan.map] using hl
    · exact Or.inr ⟨x.map r, List.mem_map.mpr ⟨x, hx, rfl⟩, hs⟩
  ref := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    obtain ⟨z, hz⟩ := h.ref x hx
    exact ⟨z, hz.comp r.tendsto⟩

lemma Color.congr (h : p.Color u t) (e : t =ᶠ[u.f] t') : p.Color u t' :=
  fun v hv => (h v hv).congr e

lemma Color.map (h : p.Color u t) (r : w.Reindex u) : (p.map r).Color w (t ∘ r) := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
  exact (h x hx).map r

lemma OK.rel (h : p.OK u) (ht : p.Color u t) :
    ∃ s, Tendsto (fun i => g.clock.shift (-p.r i) (t i)) u.f (𝓝 s) := by
  obtain ⟨v, hv⟩ := h.exists
  exact (ht v hv).rel (h.ref v hv)

/-- One commitment. -/
def solo (r : I → g.d.Leg → ℝ) (v : LongVisit g K I) : LongPlan g K I :=
  ⟨r, [v]⟩

variable {r : I → g.d.Leg → ℝ}

lemma solo_ok (h : v.OK u) (hr : ∃ s, Tendsto (r - v.lag) u.f (𝓝 s)) :
    (solo r v).OK u := by
  refine ⟨?_, List.cons_ne_nil _ _, Nat.le_succ _, ?_, Or.inl le_rfl, ?_⟩
  · simpa [solo] using h
  · simp [solo]
  · simpa [solo] using hr

lemma solo_color : (solo r v).Color u t ↔ v.Color u t := by simp [solo, Color]

lemma OK.solo (h : p.OK u) (hv : v ∈ p.visits) : (solo p.r v).OK u :=
  solo_ok (h.visits v hv) (h.ref v hv)

lemma Color.solo (h : p.Color u t) (hv : v ∈ p.visits) : (solo p.r v).Color u t :=
  solo_color.mpr (h v hv)

end LongPlan
end OAI.NumberTheory.Langlands.ArithmeticShtukas
