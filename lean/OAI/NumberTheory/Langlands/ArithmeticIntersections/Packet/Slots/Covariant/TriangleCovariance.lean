module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuCovariance
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TestTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Covariance of triangle ranks from menus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι κ υ : Type} {S : RankPP Mat}

namespace Slots

variable {A : Slots G ι S} {P Q P' Q' : Chart G ι}

namespace Covariant

variable [S.Complete]

theorem size_tri (h : A.Covariant) (e : P.wire ≠ Q.wire) (e' : P'.wire ≠ Q'.wire)
    (z w : TimeGroup G) (hp : P.width = scale z * P'.width)
    (hq : Q.width = scale w * Q'.width) (f : Profile G) :
    (A.box P Q).size (A.tri P Q f) =
      (scale z * scale w) * (A.box P' Q').size (A.tri P' Q' ((f.right z⁻¹).zoom w)) := by
  have eq {κ : Type} [Fintype κ] (i : κ → ι) (s t : κ → Strip G) :
      (A.box P Q).size (A.sampler P Q i s t) =
        (scale z * scale w) * (A.box P' Q').size
          (A.sampler P' Q' i (fun k => (s k).zoom z) (fun k => (t k).zoom w)) := by
    unfold sampler
    rw [h e e' z w hp hq]
    simp only [MP.zoom_single, Strip.profile_zoom]
  have r := mul_pos (scale_pos z) (scale_pos w)
  apply le_antisymm
  · apply size_tri_le
    intro κ _ i s t ht
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ r.le
    apply Ivl.size_mono
    apply sampler_le_tri
    simpa only [test_zoom_right, test_zoom_left]
  · rw [← le_div_iff₀' r]
    apply size_tri_le
    intro κ _ i s t ht
    have surj (z : TimeGroup G) (s : κ → Strip G) :
        ∃ s' : κ → Strip G, s = fun k => (s' k).zoom z :=
      ⟨fun k => (s k).zoom z⁻¹, by simp [Strip.zoom_zoom, Strip.zoom_one]⟩
    obtain ⟨s, rfl⟩ := surj z s
    obtain ⟨t, rfl⟩ := surj w t
    rw [le_div_iff₀' r, ← eq]
    apply Ivl.size_mono
    apply sampler_le_tri
    simpa only [test_zoom_right, test_zoom_left] using ht

theorem size_tri_eq (h : A.Covariant) (e : P.wire ≠ Q.wire) (e' : P'.wire ≠ Q'.wire)
    (hp : P.width = P'.width) (hq : Q.width = Q'.width) (f : Profile G) :
    (A.box P Q).size (A.tri P Q f) = (A.box P' Q').size (A.tri P' Q' f) := by
  simpa [Profile.right_one, Profile.zoom_one] using
    h.size_tri e e' 1 1 (by simpa) (by simpa) f

theorem size (h : A.Covariant) (e : P.wire ≠ Q.wire) (f : Profile G) :
    (A.box P Q).size (A.tri P Q f) = A.number f P.width Q.width := by
  symm
  unfold number
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨P, Q, e, rfl, rfl, rfl⟩
  · rintro _ ⟨P', Q', e', hp, hq, rfl⟩
    exact (h.size_tri_eq e' e hp hq f).le

end Covariant

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
