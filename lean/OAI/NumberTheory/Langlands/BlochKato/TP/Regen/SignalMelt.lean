module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Signal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Melt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Quench
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance
import OAI.NumberTheory.Langlands.BlochKato.TP.Quasi
import OAI.NumberTheory.Langlands.BlochKato.TP.Weft

/-!
# The round melts
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Studio Scale _root_.Filter Local

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {A : Aura K} {R : Rates K} (h : A.Shines R)
variable {I : Batch} (Q : QBatch I)
include h Q

private lemma ink_quasi (ok : A.ink.OK) {c : Set (HD I K)}
    (fo : Forest (hRoad I K) c) (d : HD I K) :
    ((ok.migrate_goes I).map c d).Quasi := by
  have deck (n) : A.P.Deck A.b (A.ink.base n) := h.bright.ready.deck (dark n)
  have pool : A.quay.Use (A.ink.pool I) :=
    A.T.fleet_use (fun n _ => A.ink.base n) h.voyage A.panel_ok
      (Eventually.of_forall fun n _ => deck n)
  exact ok.migrate_quasi (h.ink_use Q).loom.alit
    (fun n => (deck n).loom.alit) fo.finite (pool.loom.reg fo) d

variable {G : ℕ → Globe} {g : A.D.Gnomon G} {m : A.L.Meridian g}
    {p : ℕ} [Fact p.Prime] {x : ℕ}

public lemma signal_melt (b : A.Bindery)
    {C : Carillon A.fixed.stage.spools (tack K) G} (ch : Chimes C) (agree : m.Chord C)
    (ret : (signal m p x).Returns)
    {π : I.Blocks} {q : RowSeq I Nat.Primes} {r : HB I} (s : Splinters π q r) :
    Melt A.quay x (HP.tagPrime q r) (ret.BridgeOp I)
      ((b.raft I).spin.single _ s.entries) := by
  refine melt (b.row I) (b.stir I) (h.ink_use Q).loom.pos (h.boarded Q)
    (fun _ u => u.loom) (fun _ u => u.boost)
    s.entries (b.diag I _ _) s.factor (ret.wand I) (ret.darkRaw_carries I) ?_
  intro T c d e seat mem de
  exact quench h.bright.ready.toPrimed ch agree ret.ink_ok s s.entries de seat mem
    (ink_quasi h Q ret.ink_ok seat.spindle.forest e 0)

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
