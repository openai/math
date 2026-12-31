module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Boiling
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.CircuitProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Payout

/-!
# Payment through all levels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

variable [VerticalSystem] [HaveSun]

namespace Office

variable {o : Office d}

open Conservatory
variable {t : o.Side} {u : o.Orchestra}

variable [EvalRank] [BT.AptAPI.{0}] [∀ p, BFSingAPI (B.prime p).Tors]
variable [B.Regular] [PF.SourceTheorem]

namespace Orchestra

theorem Plays.finance (g : u.Plays) (rd : d.Ready) (b : u.Boiling) :
    d.c.Financed o.g (u.wires o.line) := by
  intro J hJ
  obtain ⟨C,ev⟩ := b J hJ
  refine ⟨C,?_⟩
  filter_upwards [ev] with s hb
  obtain ⟨M,law,play⟩ := PF.SourceTheorem.source (d.c.S s)
  exact ⟨M,law,{
    compat := (g.sound s).compatible (d.c.S s) (o.line s)
      play (scale_pos s) (rd.cal.prices s) (mul_pos (scale_pos _) hJ).le
    shorten := fun p _ => g.shorten rd hJ s p
    mgf_upper := fun p hp i f => by
      rw [Show.H, stretch_J _ hJ]
      exact (hb p hp i f).2
    mgf_lower := fun p hp i => by
      rw [Show.H, stretch_J _ hJ]
      exact (hb p hp i 0).1
  }⟩

end Orchestra

variable [TestAPI] [LocalSingAPI B.R] [Decks.StereoAPI]

lemma Boiler.returns (b : Boiler d) (rd : d.Ready) :
    Returns d := by
  intro o a
  obtain ⟨u,g⟩ := a.orchestra
  exact (g.casts rd a).dividends rd a (g.finance rd (b _ a _ g))

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
