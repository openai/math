module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Primed
public import OAI.NumberTheory.Langlands.Reel.Quality
public import OAI.NumberTheory.Langlands.Reel.Grid
public import OAI.NumberTheory.Langlands.Reel.Surface
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Power

/-!
# Calibration procurement interface

This is the calibration theorem target. Data:
* good Reel, budget and valid pattern;
* primed engines along Reel, pressure Power in all of them;
* rate normalization for large k.


-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab

class Procurement : Prop where
  acquire {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {C : Reel K} {D : Hub} {S : Roll K} {r : ℝ} {E : ∀ k, Engine (C.surface S k)}
      (quality : C.Quality D.ℓ) (budget : C.Budget S)
      (primed : ∀ k, Primed (E k)) (power : ∀ k, Pump.Power (E k))
      (pos : 0 < r) (rate : ∀ k, 0 < k → (E k).X.rate (ofFinite (D.W k)) = r)
      (P : Pattern C D) {d} (h : P.Valid d) :
      Acquired P r E


end OAI.NumberTheory.Langlands.BlochKato.Cal
