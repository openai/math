module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Arcs.Conclusion
public import OAI.NumberTheory.Langlands.BlochKato.Price.Slide.Samples
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Embeds
import OAI.NumberTheory.Langlands.BlochKato.Price.ArcProof
import OAI.NumberTheory.Langlands.BlochKato.Price.Slide.Bend
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire
import OAI.NumberTheory.Langlands.BlochKato.Price.ProfileProof
import OAI.NumberTheory.Langlands.BlochKato.Price.PathMain
import OAI.NumberTheory.Langlands.BlochKato.Price.Soft
import OAI.NumberTheory.Langlands.BlochKato.Price.SoftTags
import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Final
import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.VenueClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.RealizerClosure

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Slide

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K]
  {s : Set I} {P : Pre O K s}

open Real

private theorem ready (q : Charge P) : Ready q where
  tag hp α _ _ := by
    rw [q.h_mark_sum hp _ Finset.univ_nonempty _ (code α).injective.injOn]
    have h : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Finset.card_univ, Nat.card_eq_fintype_card, Real.rpow_def_of_pos h]
    rw [mul_comm]
  add hp _ _ hx hy := by
    rw [mul_comm _ (log 2), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (q.add_le_soft hp hx hy).trans (soft_le (q.width_nonneg hp) (q.nn _) (q.nn _))

/-- `price:geometry:coupling`. -/
public theorem coupling [DecidableEq I] (q : Charge P) : Coupling q :=
  (ready q).coupling

end Slide

namespace Arcs

variable (k : Type) [NormedField k] [IsUltrametricDist k]

/-- `price:foundations:segment`. -/
public theorem segmentLaw : SegmentLaw k := by
  have := spaceAPI
  exact segment_of_bend (Slide.bend fun R => Slide.ready R.charge)

/-- `price:arcs:main`. -/
public theorem arcLaw : ArcLaw k := by
  have := spaceAPI
  have := pathAPI
  have := venueRealizer
  have := Trim.trimAPI
  exact arc_of_segment (segmentLaw k) TwoPositions.classification
    TwoPositions.commonExtensions_of

variable {k} {I : Type} {s : Set I}

/-- Busemann inequality (`price:geometry:busemann`), in any room. -/
public theorem room_busemann (R : Room k s) (a b c d x y : s) {t : ℝ}
    (hx : Spot R.profile a b x t) (hy : Spot R.profile c d y t) :
    R.profile.dist x y ≤ (1 - t) * R.profile.dist a c + t * R.profile.dist b d := by
  simpa using Slide.bend_room R (Slide.ready _) a b c d x y le_rfl hx hy

end Arcs

open scoped Ac

variable {k : Type} [NormedField k] [IsUltrametricDist k]
  {C : Venue (o k)} {T : Set ℝ} {s : ℝ}

/-- Add any simultaneous licenses to a compatible realization
in a perfect room — such as the one returned by `Arcs.arcLaw`. -/
public theorem Room.Hosts.add_licenses {D : Room k T} {r : ℝ → ℝ → Rank C}
    (h : D.Hosts C r s) (g : D.Perfect) {J : Type}
    {t : J → Set ℝ} (L : ∀ j, Room k (t j))
    (ne : ∀ j, (t j).Nonempty) (sub : ∀ j, t j ⊆ T)
    (le : ∀ j, (L j).profile ≤ D.profile) :
    ∃ E : Room k T, E.Hosts C r s ∧ E.Perfect ∧ E.profile = D.profile ∧
      D.Embeds E ∧ ∀ j, (L j).Embeds E := by
  have := phaseAPI
  have := profileAPI
  let t' (j : Option J) := j.elim T t
  let L' : ∀ j, Room k (t' j)
    | none => D
    | some j => L j
  obtain ⟨E, eq, emp⟩ := PhaseAPI.simultaneous g.space L'
    (by rintro (_ | j); exact g.space.nonempty; exact ne _)
    (by rintro (_ | j); exact Set.Subset.rfl; exact sub _)
    (by rintro (_ | j); exact le_rfl; exact le _)
  have p : D.Embeds E := emp none
  obtain ⟨F, f⟩ := p
  refine ⟨E, h.after F, ⟨by rw [eq]; exact g.space, ?_⟩, eq, ⟨F, f⟩, fun j => emp (some j)⟩
  intro p hp u hu hq
  exact ProfileAPI.attains F (hu.mono hp.2) (g.attains hp hu hq) (by rw [eq])

end OAI.NumberTheory.Langlands.BlochKato.Price
