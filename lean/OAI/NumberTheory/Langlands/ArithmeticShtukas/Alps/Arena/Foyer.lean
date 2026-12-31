module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Mall
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Hurricane
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SlimTwin
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Skinny

/-! Supply, replay, and pivot-turning. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT Cart Emporium

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

public lemma Ground.mall_supplied (h : a.Ground) : Supplied a.hedge :=
  have decks : a.r.decks a.deck f :=
    ⟨h.status.valid,h.status.nonempty,h.status.covers,.of_forall h.status.tray⟩
  ⟨⟨_, decks.leading⟩, 0, .of_forall fun _ => rfl⟩

public lemma Ground.whisper (h : a.Ground) (k : a.Trail) :
    Whisper a.hedge k.saleHedge Sigma.fst :=
  ⟨(U.bindFst (x.cabin.constV I)).tendsto,
   .of_forall (fun j => congrArg Supply.Tray.kit (h.status.tray_ep (h.ok k.seen) j)),
   rfl,rfl,.of_forall fun _ => rfl⟩

omit [VelocityKit] in
public lemma mall_turns [AddCommGroup D] (k : a.Trail)
    (h : Keystone k.edict k.office)
    {n} (s : k.bill.Stocked n) : Turns k.bill k.office.lamp :=
  Hurricane.turns ⟨h.guard, h.basis.motion _ _⟩ s

private lemma slim (h : a.Ground) (k : a.Trail)
    {p q r w : Batch a.engine.N}
    {b : MX a.engine p q} {e : MX k.engine (k.parrot q) (k.parrot w)}
    {c : MX k.engine (k.parrot p) (k.parrot r)} {d : MX a.engine r w}
    (u : k.passer.Cleared b e c d) :
    k.w_crossing.Cleared b e c d :=
  (k.crossing_cleared _).mpr <| ((k.crossing_cleared _).mp u).mono fun i v =>
    v.slim (k.twins i).slender (h.width i)

public lemma mall_narrow (h : a.Ground) (k : a.Trail)
    {x y : Sparse a.hedge} {f : (sparse a.hedge).graph.edge x y}
    {c : Invoice Sigma.fst k.saleHedge f}
    (v : c.Good k.passer) : c.Good k.w_crossing :=
  ⟨v.width_x,v.width_z,v.width_y,slim h k v.square,slim h k v.triangle⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
