module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Reprint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Rank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Consulate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Reel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Shoot
import OAI.NumberTheory.Langlands.Staging
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat

/-!

# Market reveals

Price certificate through all rank and salary stations and their
records. Use in conjunction with rank success or inspection, at that
very station and thus the same trials.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open ArithmeticIntersections

section

open LatticeModifications Supply AssayRun Provenance
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {g : Config F}
  {W : Hanger g}

lemma market_rank
    {S : Finset Nat.Primes} {x : Parlor g}
    {d : Deck mainU} {m : ((W.G S (loose g)).script.theme MainIdx).Records}
    (h : rankRoll (W.G S (loose g)) x d m) :
    Marketable d m W.bg.gears (fun i => template (x.colors i)) :=
  marketable h.1.valid h.2 _ _ (fun _ => rfl)

end

open LatticeModifications Supply AssayRun Rush Provenance

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]

variable {W : Agora g} {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {x : Spark g}

lemma market_shoot
    {t : Tempo batch} {r : Deck batch} {m : ((W.Q d hd).script.theme Provenance.Run).Records}
    (h : shootRoll (W.Q d hd).film takes t x.face (terrain (W.Q d hd) x) r m) :
    Marketable r m W.bg.gears (fun i => (terrain (W.Q d hd) x i.1).sched) :=
  marketable h.1.valid h.2.2 _ _ (fun _ => rfl)


lemma market_still
    {a : Take}
    (h : Provenance.Still (W.Q d hd).film x.face (terrain (W.Q d hd) x a)) :
    let u := (W.Q d hd).film.pad x.face (terrain (W.Q d hd) x a)
    Marketable {u.card} u.data W.bg.gears (fun _ => (terrain (W.Q d hd) x a).sched) :=
  marketable (Deck.valid_singleton _ (tempo_valid standardLaw.main_valid)) h _ _ (fun _ => rfl)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
