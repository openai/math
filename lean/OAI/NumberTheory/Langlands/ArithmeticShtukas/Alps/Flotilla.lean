module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prairie
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.Repennant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Breeze
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fanfare

/-!
# Posting on replay with a breeze
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Wall Mitten Lander Teller Custodian

variable {Flt : Fleet B.rates p} {d : Deck U}
variable {μ : Mist l y t}
variable {c : t.DayRights s l y Flt} {w : m.Warranty s l Flt}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

open Rise Rise.Season
variable [JacketKit]
variable {J : Type} {V : UFrame J}
variable {π : V.Reindex U}

set_option backward.isDefEq.respectTransparency.types false in
omit [JacketKit] [VelocityKit] in
lemma replay_post {j' : (x.pre π).Season} {u : x.Reads} {w : (x.pre π).Reads}
    {a : j.Vase s r U f D ι} {b : j'.Vase s (fun i => r (π i)) V f D ι}
    (ha : a.Buoyant) (hb : b.Buoyant)
    {rd : x.RawD s r} {d d'} (left : a.Sound d) (right : b.Sound d')
    (h : Nonempty (Pennant.Ketch rd π j.pennant j'.pennant
      (x.pose v u) ((x.pre π).pose v w) d d'))
    (m n) :
    ∃ P : Cart.Post (x.replayBridge s r π) (a.desk rd v u m)
      (b.desk (rd.sample π) v w n), P.Level := by
  obtain ⟨k⟩ := h
  exact (Vase.ketchJetty k left right).post ha hb (by change V.f.NeBot; infer_instance)
    (fun _ => rfl) _ _

namespace Maze

abbrev Floor.sample (k : Floor z U) (π : V.Reindex U) (d : Deck V) :
    Floor z V :=
  ⟨d,k.cabin,k.H ∘ π⟩

variable (M : Maze t w z L Q) (k : Floor z U) (π : V.Reindex U)
variable (r : k.x.Forms t) (d : Deck V) (rd : k.x.RawD s r)

abbrev signal : k.paid.Sounding s r Q.Yaw :=
  Sounding.paid (M.plates k r)

omit [JacketKit] in
lemma echo :
    k.paid.pennant.Echo rd π
      (M.signal k r)
      (M.signal (k.sample π d) (fun i => r (π i))) :=
  fun y b j p c => Fanfare.copied (P := M.plates k r y b) π (j := j) (p := p) (c := c)

end Maze

namespace Prairie
variable (P : Prairie μ c)
variable (breeze : Breeze l y c.amber.valid)
include P breeze

lemma thin_replay {e : Deck V}
    (h : x.Stay t f d r)
    (h' : (x.pre π).Stay t f e (fun i => r (π i)))
    {u : x.Reads} {w : (x.pre π).Reads} (rep : Policy.Replay π u w) :
    (h.thin c).Posts (h'.thin c) (x.replayBridge s r π) u w :=
  replay_post (π := π) (P.thin h).buoyant (P.thin h').buoyant
    (P.flat h) (P.flat h') (breeze.ketch rep (fun _ _ _ _ _ => id))

variable {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid)
    {k : Maze.Floor z U} {r : k.x.Forms t} (h : k.Tower μ f r)

lemma paid_replay (d : Deck V)
    (h' : (k.sample π d).Tower μ f (fun i => r (π i)))
    {u : k.x.Reads} {w : (k.x.pre π).Reads} (rep : Policy.Replay π u w) :
    (pay.paid k h).Posts (pay.paid _ h') (k.x.replayBridge s r π) u w :=
  replay_post (π := π) (P.paid pay h).buoyant (P.paid pay h').buoyant
    (P.plates pay h) (P.plates pay h') (breeze.ketch rep (M.echo k π r d _))

end Prairie
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
