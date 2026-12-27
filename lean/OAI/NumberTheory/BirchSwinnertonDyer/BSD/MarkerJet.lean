module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RealizationBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Hermite

/-! # Marker jets in rectangles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Marker

open BSD.P2

@[instance_reducible] def slot (a : Marker) : PencilSlot :=
  ⟨Pencil.line, ⟨Or.inl rfl, rfl⟩, a.width, a.pos, a.tag⟩

theorem slot_injective : Function.Injective slot := by
  intro _ _ h
  apply Marker.ext
  · exact congrArg PencilSlot.a h
  · exact congrArg PencilSlot.tag h

def Ori.index (u : Ori) (t : Qbar) : JetIndex := ⟨u.marker.slot, u.point t⟩

theorem Ori.index_flip (u : Ori) {t} (ht : t ≠ 0) :
    u.flip.index t⁻¹ = u.index t :=
  congrArg (⟨u.marker.slot, ·⟩ : _ → JetIndex) (u.point_flip ht)

end BSD.P3.Marker

namespace BSD.P2.Realization

open BSD.P3

variable (R : Realization) (D : R.Rect) (i : ℝ)

/-- Index shorthand. -/
def jetAt (j : JetIndex) (s : ℝ) : R.B.Privacy :=
  R.jet D i j.1.P j.1.tag j.1.a j.2 s

theorem q_le_jetAt (j s) : R.q ≤ R.jetAt D i j s := R.q_le_jet ..
theorem jetAt_le_rect (j s) : R.jetAt D i j s ≤ R.rect D := R.jet_le_rect ..

variable (u : Marker.Ori)

/-- Jet cut on rectangle D in axis i expressed in a given orientation. -/
def markerJet (t : Qbar) (s : ℝ) : R.B.Privacy :=
  R.jetAt D i (u.index t) s

theorem q_le_markerJet (t s) : R.q ≤ R.markerJet D i u t s := R.q_le_jetAt ..
theorem markerJet_le_rect (t s) : R.markerJet D i u t s ≤ R.rect D := R.jetAt_le_rect ..

theorem markerJet_flip {t} (ht : t ≠ 0) (s) :
    R.markerJet D i u.flip t⁻¹ s = R.markerJet D i u t s := by
  rw [markerJet, u.index_flip ht]; rfl

/-- Frequency interval cut. If the interval extends past the aperture it is
implicitly clipped. -/
def freq (I : NonemptyInterval ℝ) : R.B.Privacy :=
  R.markerJet D i u 0 I.fst ⊓ R.markerJet D i u.flip 0 (u.aperture - I.snd)

theorem q_le_freq (I) : R.q ≤ R.freq D i u I :=
  le_inf (R.q_le_markerJet ..) (R.q_le_markerJet ..)
theorem freq_le_rect (I) : R.freq D i u I ≤ R.rect D :=
  le_trans inf_le_left (R.markerJet_le_rect ..)

theorem freq_flip (I) : R.freq D i u.flip (u.flipI I) = R.freq D i u I := by
  simp [freq, inf_comm]

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
