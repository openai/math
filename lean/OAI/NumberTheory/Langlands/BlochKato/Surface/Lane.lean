module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.AxisMaps

/-!
# Lanes

A lane is the divisor part for one prime on one axis. It is an
order summand, just as the whole relative part is.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Surface

open _root_.MeasureTheory Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (B : Surface G)
variable (i : Bool) (p : Nat.Primes)

/-- Inclusion. -/
def lane : LHom (Mask (B.m p)) B.D := (B.axis i).comp (B.prime p)

/-- Projection. -/
def strip : LHom B.D (Mask (B.m p)) := (B.depth p).comp (B.side i)

lemma lane_eq (t) : B.lane i p t = B.axis i (B.prime p t) := rfl

lemma strip_eq (d) : B.strip i p d = B.depth p (B.side i d) := rfl

@[simp] lemma strip_lane (t) : B.strip i p (B.lane i p t) = t := by simp [lane_eq, strip_eq]

lemma strip_lane_ne {j q} (hne : i ≠ j ∨ p ≠ q) (t) :
    B.strip i p (B.lane j q t) = 0 := by
  by_cases h : i = j
  · subst j
    simp [lane_eq, strip_eq, hne.resolve_left (not_not.mpr rfl)]
  simp [lane_eq, strip_eq, h]

@[simp] lemma age_lane (t) : B.age (B.lane i p t) = 0 := B.age_axis _ _

@[simp] lemma strip_rel (f) : B.strip i p (B.rel f) = 0 := by simp [strip_eq]

@[simp] lemma deg_lane (t) :
    B.D.deg (B.lane i p t) = wp i (∫ z, t z ∂phaseMeasure G p) 0 := by simp [lane_eq]

lemma le_proj {d e : B.D} :
    d ≤ e ↔ B.age d ≤ B.age e ∧ ∀ j q, B.strip j q d ≤ B.strip j q e :=
  by simp only [B.le_iff, B.axis_le, strip_eq]

lemma rel_le {d} (hd : 0 ≤ d) {f} : B.rel f ≤ d ↔ f ≤ B.age d := by
  rw [B.le_proj, B.age_rel]
  exact and_iff_left fun j q => by rw [strip_rel]; exact (B.strip j q).nonneg hd

lemma lane_le {d} (hd : 0 ≤ d) {t} : B.lane i p t ≤ d ↔ t ≤ B.strip i p d := by
  constructor
  · intro h
    simpa using (B.strip i p).monotone h
  intro h
  rw [B.le_proj, age_lane]
  refine ⟨B.age.nonneg hd, fun j q => ?_⟩
  by_cases he : j ≠ i ∨ q ≠ p
  · rw [B.strip_lane_ne _ _ he]
    exact (B.strip j q).nonneg hd
  obtain ⟨rfl,rfl⟩ := not_or.mp he |>.imp not_not.mp not_not.mp
  simpa

lemma rel_only {d} (hd : 0 ≤ d) {f} (h : d ≤ B.rel f) : B.rel (B.age d) = d := by
  refine le_antisymm ((B.rel_le hd).mpr le_rfl) ?_
  rw [B.le_proj, B.age_rel]
  exact ⟨le_rfl, fun j q => by simpa using (B.strip j q).monotone h⟩

lemma lane_only {d} (hd : 0 ≤ d) {t} (h : d ≤ B.lane i p t) :
    B.lane i p (B.strip i p d) = d := by
  refine le_antisymm ((B.lane_le i p hd).mpr le_rfl) ?_
  rw [B.le_proj]
  refine ⟨by simpa using B.age.monotone h, fun j q => ?_⟩
  by_cases he : j ≠ i ∨ q ≠ p
  · simpa only [B.strip_lane_ne _ _ he] using (B.strip j q).monotone h
  obtain ⟨rfl,rfl⟩ := not_or.mp he |>.imp not_not.mp not_not.mp
  simp

lemma rel_inf {d} (hd : 0 ≤ d) {f} (hf : 0 ≤ f) :
    d ⊓ B.rel f = B.rel (B.age d ⊓ f) := by
  simpa using (B.rel_only (le_inf hd (B.rel.nonneg hf)) inf_le_right).symm

lemma lane_inf {d} (hd : 0 ≤ d) {t} (ht : 0 ≤ t) :
    d ⊓ B.lane i p t = B.lane i p (B.strip i p d ⊓ t) := by
  simpa using (B.lane_only i p (le_inf hd ((B.lane i p).nonneg ht)) inf_le_right).symm

end OAI.NumberTheory.Langlands.BlochKato.Surface
