module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Fold

/-!
# Twin matching through lag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass

open LatticeModifications Supply Gig Latitude Clearance
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

variable {p : Pass g K I} {s : Sign} {fc : Col → g.clock.Color}
variable {Pr : Price g K} {U : UFrame I} {c : County g K I} {x : Ramp g.clock I}

namespace Hot
variable (h : p.Hot Pr U c x s fc)
include h

theorem left_sub : s.pair.fx ⊆ x.shape :=
  Finset.subset_union_left.trans h.subset

theorem right_sub : s.pair.fy ⊆ x.shape :=
  Finset.subset_union_right.trans h.subset

theorem hubs : p.fold fc s.right = p.hub s fc :=
  h.shot.folds_agree h.shot (h.right_sub s.right.2) (h.left_sub s.left.2)
    (h.shot.tunes.hubs.mono fun _ e => e.symm)

theorem folds (a) (ha : a ∈ x.shape) :
    Tendsto (fun i => g.clock.shift (-p.v.lag i) (x.colors i a)) U.f
      (𝓝 (p.fold fc a)) :=
  h.shot.folds a ha

/-- For room movement by widening one may compare tablet hues on
intersection without identifying counties, reference gauges, or drifts;
retaining a common sponsor is enough. -/
theorem hue_agree {q : Pass g K I} {u : Sign} {gc : Col → g.clock.Color}
    {c' : County g K I} {y : Ramp g.clock I}
    (k : q.Hot Pr U c' y u gc) (eq : p.v = q.v)
    {a b} (ha : a ∈ x.shape) (hb : b ∈ y.shape)
    (e : ∀ᶠ i in U.f, x.colors i a = y.colors i b) :
    p.fold fc a = q.fold gc b := by
  have hq : Shot U c' y (u.tablet gc) p.v q.d := by rw [eq]; exact k.shot
  exact h.shot.folds_agree hq ha hb e

/-- The same twin bijection copies hues at the limit and in years. -/
theorem copies {X : s.pair.fx → ℚ} {Y : s.pair.fy → ℚ}
    (r : p.Red U x s fc X Y) :
    ∃ e : s.pair.fx ≃ s.pair.fy, (∀ a, X a = Y (e a)) ∧
      (∀ a : s.pair.fx, p.fold fc a = p.fold fc (e a)) ∧
      ∀ᶠ i in U.f, ∀ a : s.pair.fx, x.colors i a = x.colors i (e a) := by
  obtain ⟨e,xy,cop⟩ := r.copies
  exact ⟨e,xy, fun a =>
    h.shot.folds_agree h.shot (h.left_sub a.2) (h.right_sub (e a).2)
      (cop.mono fun _ f => f a), cop⟩

theorem hub_rat : g.clock.RatLen (p.hub s fc) :=
  h.shot.rational

theorem hub_balmy : Balmy p.D (p.hub s fc) :=
  h.mild _ (Finset.subset_union_left s.left.2)

theorem hi_pos : 0 < p.hi :=
  lt_of_lt_of_le (by exact_mod_cast h.ordered.g_pos) h.lo

end Hot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass
