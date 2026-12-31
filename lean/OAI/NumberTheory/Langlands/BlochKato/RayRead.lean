module

public import OAI.NumberTheory.Langlands.BlochKato.Energy
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneContinuous

/-! # Integrability of sensed ray readings -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.MeasureTheory Filter

lemma CanTilt.tones_good {A : Lab finiteKit} {M : Mesh}
    {r} {b : Beam → Tone A} {m : Tilt.Factors M} {f c}
    (h : CanTilt r b m f c) (j) : (f j).Good := by
  obtain ⟨p,-,⟨rfl,-⟩|⟨t,-,rfl,-⟩⟩ := h
  · exact Tone.good_ofParts ..
  · unfold Tilt.Relay.tone
    split <;> exact Tone.good_ofParts ..

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {A : Lab finiteKit} {P : Plan E.remote A}

namespace Engine.CoreLaw

variable {F : Fan} {t : Tilts G F P.both A} {s : Pickup G F P.both}

lemma sensed_ray (h : E.CoreLaw) (ht : E.Allows P t) (hs : s.Valid B t)
    (k q) (j : F.mesh.Index) (x) :
    Integrable (fun z => (s.curve k q z).curv j *
      (E.ray q j).J x ((t k q).target j z) z) (legMeasure G q) := by
  have e := h.ray (ht.good _ q.property) (F.mesh.pos _ j.property)
  have ht' := ht.valid k q
  obtain ⟨C,hC⟩ := ht'.bounded
  obtain ⟨D,hD⟩ := hs.bounded
  have hi : Integrable (fun z => |(s.curve k q z).curv j|) (legMeasure G q) :=
    ((integrable_const _).mono' (hs.meas k q j).aestronglyMeasurable
      (Eventually.of_forall fun z => hD k q z j)).abs
  refine (hi.mul_const (dist x 0 * (C * Real.sqrt (rate E.X A)))).mono'
    ((hs.meas k q j).aestronglyMeasurable.mul
      (e.meas x _ (ht'.meas j).aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [e.lip x 0] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  by_cases ha : z ∈ (t k q).active
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have l := hz _ ((ht'.can z ha).tones_good j)
    rw [e.zero_left, sub_zero] at l
    exact l.trans (mul_le_mul_of_nonneg_left (Tone.dist_state_zero_le _ (hC j z)) dist_nonneg)
  · rw [hs.supported _ _ _ ha]
    rw [show (0 : Curve F.mesh).curv j = 0 by rfl, abs_zero, zero_mul, zero_mul]

end Engine.CoreLaw
end OAI.NumberTheory.Langlands.BlochKato
