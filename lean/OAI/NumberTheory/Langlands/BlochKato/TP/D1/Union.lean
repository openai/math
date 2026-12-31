module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Whistle.Hush
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Spritz
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Braid

/-!
# Assembly of synchronization criteria
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {E : Point}

variable {T : Zoom E} {L : Fabric T.target.R (Paint K)}
    {D D' : Day K E} {M : Mallet T L D.scalar} {M' : Mallet T L D'.scalar}
    {q : Floor K} {S : Finset (Place ℚ)} {k : ℝ}

/-- Day-level sufficiency package, not including the deeper positive-cutoff
generation lemma (`Noon`). -/
structure Runway (M : Mallet T L D.scalar) (q : Floor K) (S : Finset (Place ℚ))
    (k : ℝ) : Prop extends Dawn D q k where
  pins : S.Nonempty
  ready : M.Ready q
  scorch : Scorch D S k
  loupe : ∃ r, k ≤ r ∧ Loupe D S k r
  dew : ∃ r, 0 < r ∧ Dew D S k r
  spin : Spin D L S k
  twirl : Twirl D S k

lemma Runway.forge (r : Runway M q S k) (n : Noon D q S k) :
    ∀ᶠ C in atTop, ∃ t, Forge M q S k t C := by
  obtain ⟨t,le,l⟩ := r.loupe
  filter_upwards [kiln q S r.pos.le le, eventually_ge_atTop k] with C g h
  exact ⟨t,r.toDawn,r.ready,n,r.scorch,l,h,r.pos.trans_le le,g⟩

variable [Fabric.ForestTheorem]

lemma Runway.tiny (r : Runway M q S k) (str : Strums K) :
    Tiny M q S k := by
  obtain ⟨_,p,d⟩ := r.dew
  exact d.tiny r.toDawn str r.ready.toValid r.pins p

theorem pair (r : Runway M q S k) (r' : Runway M' q S k)
    (n : Noon D q S k) (n' : Noon D' q S k) (era : Pixel.EraAPI K) (str : Strums K) :
    ∀ᶠ C in atTop, Pairing M M' q S k C := by
  filter_upwards [r.forge n,r'.forge n'] with C l t
  refine ⟨l,t,r.tiny str,r'.tiny str,?_⟩
  exact (hears_of_twirl era r.ready.deck r.ready.toAligned r'.ready.toAligned
    r.toDawn r'.toDawn r.twirl r'.twirl).resonance r.spin r'.spin
      r.ready.toAligned r'.ready.toAligned r.ready.deck.toWeft r.toDawn r'.toDawn

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
