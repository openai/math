module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BeadTag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Lectern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header.HeaderRead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Capture

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

open Bead

variable (W : WX C) (b : W.b.Bounded) (x : W.I) (s : Bead.Spec) (V : Primary)

abbrev aqBeadRep (l : W.b.Light) (w : Wrd Unit) (τ : ℕ := 1) :=
  W.beadBoxRep l x s w τ W.loose_rat

theorem read_bead (n : ℕ) (i : W.α) (p : Nat.Primes) :
    (W.beadWard x s n b).read .solo V (LegTwist.base W.ref)
      (W.aqBeadRep x s b.light 1 n) (W.aqBeadRep x s b.light (plus V s.hi) n) i p =
    (W.beadAt x s i).jetD V p n := by
  exact (Header.mk b x s).readD V i p n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
