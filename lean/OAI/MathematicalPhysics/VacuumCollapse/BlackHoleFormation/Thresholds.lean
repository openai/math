module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Experiment.Valid
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalInvariant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.MainNewsUnique

/-!
# Uniqueness of thresholds

This is useful because for continuity we need not make any continuous choice of
gauges as the background perturbation varies. Compare two possible realizations
at a single background by universality of the retarded solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

public section
open SmoothBranching
open Set

variable {j : ℕ}

namespace Solution.Valid
variable {s s' : Solution} {f : News} {b B C b' B' C' : ℝ}

lemma visible_iff (h : s.Valid j f b B C) : s.R ⊆ s.sky.visible ↔ b ≤ B := by
  refine ⟨fun hs => le_of_not_gt fun hb => ?_, h.visible⟩
  obtain ⟨x, hx⟩ := (h.interior_black hb).mono interior_subset
  exact hx.2 (hs hx.1)

/-- Point is below or at contact iff curvature is unbounded on visibility. -/
lemma unbounded_iff (h : s.Valid j f b B C) :
    ¬ BddAbove (s.g.kretsch '' s.sky.visible) ↔ b ≤ C := by
  constructor
  · contrapose!
    intro k
    obtain ⟨K, m⟩ := h.bounded k
    refine ⟨K, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (m x hx)).2
  · rintro k ⟨K, m⟩
    have e := h.emission.emits true
    obtain ⟨t, gt, ht⟩ := ((h.emission.high true K).and_eventually
      (Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT e.neg))).exists
    exact gt.not_ge (m ⟨_, (h.exposed k true t ht _ (.refl (e.mem _ ht))).1, rfl⟩)

lemma compare [InvariantAPI] (h : s.Valid j f b B C) (h' : s'.Valid j f b' B' C') :
    (b ≤ B → b' ≤ B') ∧ (b ≤ C → b' ≤ C') := by
  obtain ⟨_, _, hr, _⟩ := h.retarded
  obtain ⟨_, _, hr', _⟩ := h'.retarded
  obtain ⟨F, G, hF, hG, h₁, h₂⟩ := hr.equiv hr'
  obtain ⟨hv, hk⟩ := InvariantAPI.equiv h.mg.toRegular h'.mg.toRegular hF.1 hG.1 ⟨h₁, h₂⟩
    h.attachment h'.attachment
  constructor
  · rw [← h.visible_iff, ← h'.visible_iff, ← hv]
    exact fun hs _ hx => ⟨_, hs (hG.1.mapsTo hx), h₂ hx⟩
  · rw [← h.unbounded_iff, ← h'.unbounded_iff, hk]
    exact id

end Solution.Valid

namespace Experiment.Valid
variable {l : ℝ} {D : Set (V 3)} {f : ℝ × V 3 → News} {e e' : Experiment} {y : V 3}

lemma compare [InvariantAPI] (h : e.Valid j l D f) (h' : e'.Valid j l D f)
    (hy : y ∈ D) : e.B y ≤ e'.B y ∧ e.C y ≤ e'.C y := by
  obtain ⟨hb, hbc, hc⟩ := h.order _ hy
  have pair (b : ℝ) (hb : b ∈ Ioo l 1) :=
    (h.solutions (b, y) ⟨hb, hy⟩).compare (h'.solutions _ ⟨hb, hy⟩)
  exact ⟨(pair _ ⟨hb, hbc.trans hc⟩).1 le_rfl,
    (pair _ ⟨hb.trans hbc, hc⟩).2 le_rfl⟩

lemma thresholds [InvariantAPI] (h : e.Valid j l D f) (h' : e'.Valid j l D f)
    (hy : y ∈ D) : e.B y = e'.B y ∧ e.C y = e'.C y :=
  let ⟨hb, hc⟩ := h.compare h' hy
  let ⟨hb', hc'⟩ := h'.compare h hy
  ⟨hb.antisymm hb', hc.antisymm hc'⟩

end Experiment.Valid

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
