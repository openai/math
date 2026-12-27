module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Canticle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Award
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Rings

/-! # Circle calibration via the arithmetic torsion theorem -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose

open Graph EchoChamber

variable [HighOn] (B : Basin)

open Filter

/-- Fullness of the fold after marking. Exact displacement and
calibration. -/
lemma calibration :
    ∀ᶠ s in atTop, ∀ (S : Finset Nat.Primes) (hs : Guarded S),
      ∃ h : (quorum B).Call s S, ∀ k : h.Load,
        k.verse.Sonorous ∧
        displacement B S = Lambda.both (fun p => (k.whistle p).shift) k.listen.shift ∧
        Calibrated B hs := by
  filter_upwards [carol B] with s c S hs
  obtain ⟨h,heard⟩ := c S hs
  refine ⟨h, fun k => ?_⟩
  have good := k.sonorous two (heard k two).1
  obtain ⟨ac,tor⟩ := k.torsion good det_per_pos.ne' (quorum_readout B) Relative.gauge
  exact ⟨good, of_shifts B hs ac ((k.volume good).trans (quorum_key B)) tor
    (fun p => (heard k p).2)⟩

lemma calibratedImpl {S : Finset Nat.Primes} (hs : Guarded S) : Calibrated B hs := by
  obtain ⟨_,c⟩ := (calibration B).exists
  obtain ⟨h,g⟩ := c S hs
  exact (g h.defaultLoad).2.2

lemma tetherImpl : Tether B.R.W B.R.W (B.R.W.evalA.obj (B.pool.D Y)) := by
  obtain ⟨_,c⟩ := (calibration B).exists
  obtain ⟨_,hs⟩ := eventually_guarded.exists
  obtain ⟨h,g⟩ := c _ hs
  exact (quorum_tether h (g _).1).rawIso (projection B).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
