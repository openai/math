module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bunch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools

/-! # Polynomial depth thresholds -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

def tray (U : OpenNormalSubgroup K) (L : ℝ) (k : ℕ) (M : ℝ) : Set (Seam K) :=
  {p | p.InBox L ∧ p.Level U ∧ p.weight k ≤ M}

variable {E : Point}

/-- Polynomial thresholds in terms of a fixed jet order on fixed-support,
fixed-level seams. -/
def PolyRoom (F : Fabric E.R (Paint K)) (b : ℕ → ℝ) : Prop :=
  ∀ (U : OpenNormalSubgroup K) (L : ℝ), 1 ≤ L →
    ∃ (k : ℕ) (C : ℝ), 1 ≤ C ∧
      ∀ M : ℝ, 1 ≤ M → Room F b (tray U L k M) M (C * M^2)

variable {F : Fabric E.R (Paint K)} {b : ℕ → ℝ} {C C' : Set (Seam K)}
  {m m' T T' : ℝ}

lemma room_of_smaller (h : Room F b C m T) (ht : T ≤ T')
    (hs : ∀ B : Bunch K, B.Closed b → B.Small b C' m' → B.Small b C m) :
    Room F b C' m' T' where
  hot B g s d hd := h.hot B g (hs B g s) d (hd.trans (neg_le_neg ht))
  cold B g s e d hd := h.cold B g (hs B g s) e d (ht.trans hd)

lemma room_mono (h : Room F b C m T) (hc : C' ⊆ C) (hm : m' ≤ m) (ht : T ≤ T') :
    Room F b C' m' T' := by
  apply room_of_smaller h ht
  rintro B _ ⟨n, hb, f, g⟩
  exact ⟨n.trans hm, fun j hj => (hb j hj).trans hm, fun j hj => hc (f j hj),
    fun j hj => hc (g j hj)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
