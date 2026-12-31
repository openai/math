module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.RayLaws
public import OAI.NumberTheory.Langlands.BlochKato.Monomial

/-!
# Rider identity

Changing the track in a window on the specialized prefix only
changes loss by the corresponding change at that prefix.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {A U V : ℝ → F} {p : Nat.Primes} {s : ℝ}

lemma track_le (ha : F.Track p s A) (t) : A t ≤ F.free.val := by
  obtain ⟨_,_,_,h⟩ := ha.bounds
  exact (h t).trans (F.triangle_le ..)

/-- Track bounds in a window. -/
lemma window (ha : F.Track p s A) :
    ∃ a b, a ≤ b ∧ F.rail p s a ≤ A ∧ A ≤ F.rail p s b := by
  obtain ⟨a,b,h,k⟩ := ha.bounds
  exact ⟨min a b,b,min_le_right ..,(F.rail_mono p s (min_le_left ..)).trans h,k⟩

lemma inf_rider (lo : U ≤ A) (hi : A ≤ V) (x) :
    A ⊓ F.rider U V x = F.rider U A x := by
  funext t
  rw [Pi.inf_apply, rider, rider, inf_comm, sup_inf_assoc_of_le _ (lo t),
    inf_right_comm, inf_eq_right.mpr (hi t)]

lemma rider_loss (g : Gap F) (hab : U ≤ A) (ha : F.Track p s A) (x) (t) :
    g F.free.val (F.rider U A x t) + g (F.free.tip x) (U t) =
      g (F.free.tip x) (A t) + g F.free.val (U t) := by
  have cap : F.free.tip x ⊓ A t = A t ⊓ F.rep x := by
    rw [tip, inf_right_comm, inf_eq_right.mpr (track_le ha _)]
  have e := g.split' (show A t ⊓ F.rep x ≤ F.free.val from
    inf_le_left.trans (track_le ha _)) (U t)
  rw [rider, sup_comm, g.split (F.free.tip x) (hab t), cap, e, add_left_comm]

variable {R : Radar F} {L : PointLift (legMeasure G p)}

lemma Day.gap_trail (h : Day R p s L) (ha : F.Track p s A) (hu : F.Track p s U) :
    ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z (A t) (U t)) 0 ((R.ray p s z).gapAt A U) := by
  filter_upwards [h.height_trail (ha.inf hu),h.height_trail ha] with z hi ha'
  refine (hi.drop ha' (Eventually.of_forall fun t => ?_)).cast (sub_self _) ?_
  · rw [Pi.inf_apply, add_comm, ← (R.j p z).inf (A t)]
    exact ((R.j p z).add (track_le ha _) inf_le_left).symm
  · simp [Scope.gapAt,Radar.ray, sub_eq_add_neg,add_comm]

end OAI.NumberTheory.Langlands.BlochKato.Transverse
