module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Chandler.Case.Landlord
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Launch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Pastel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Gateway

/-!
# Launching to the case station

Ask for a passive launch after Rush stage. This fits the Era case Years
exactly. The weave criterion persists to this extension.

The arc launch also supplies status, scale and literal recopy. Together
with cargo and the case's own Soundings this delivers both wings,
hence the payouts agree. Thus, with launch capacity, materials
and a yielding model admitted by the gateway, we have the Era license.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

namespace Chandler

open ArcRY Rush

variable {W S s} [W.Reception] [(W.T.levelLock S).CanFold]
variable (c : Chandler W) (h : c.d.p ∉ S) (z : Skipper W S s)
variable {y : s.Packet} (r : Passage c.d.p y U V)
variable (p : Spark g) (i : (W.G S s).Pad U)

abbrev Amber := c.t.Amber c.Q.scope c.shape

/-- Through the rush stage, a postcomposition of the original passage.
Leg matches `Service.tail`. -/
abbrev coast : Passage c.d.p y U (stage V) :=
  r.post (.left _ _)

namespace Case

variable {c z r p i} (b : c.Case z r p i)

/-- Launch certificate at these years. -/
abbrev Launched (n : b.atlas.Fleet) : Prop :=
  (c.coast r).Active c.Q.scope p i (W.arcHatch c.away h p (c.coast r)) n

variable {h b} {n : b.atlas.Fleet}

lemma Valid.launch (a : b.Valid h) (hS : g.S₀ ⊆ S) (launch : W.ArcLaunch)
    (amber : c.Amber) :
    ∃ n, b.Launched h n :=
  launch.active (r := c.coast r) hS c.away h amber a.short
    (a.path.weaves.post (.left _ _)) a.active

lemma Launched.plan (l : b.Launched h n) : b.Declared h n :=
  l.declared

variable {M : c.Model}

/-- Literal recopy on the cabins becomes pigment recopy in a pastel model. -/
lemma Launched.pairs (l : b.Launched h n)
    (pastel : Tyrol.Pastel M b.elbow.valid)
    (C D : Cabin) (e : D.Reindex C) :
    M.paint ((c.channel r p).hall C) e (n C) = n D := by
  refine Eq.trans ?_ (l.recopy b.elbow.valid e)
  funext j
  exact pastel (((c.channel r p).hall C).isle j) e ((n C) j)

lemma Valid.loaded [RankQuotients.{0}] [W.T.SecantLaws]
    (a : b.Valid h) (lamp : z.Lamp) (l : b.Launched h n)
    (pastel : Tyrol.Pastel M b.elbow.valid) :
    b.elbow.Loaded M b.voyages n where
  cargo := a.cargo lamp l.plan
  hoist e := (b.tip e).hoist
  status C := l.status C
  scale C j := l.scale C j
  pairs := l.pairs pastel

end Case

theorem winter_quota [RankQuotients.{0}] [W.T.SecantLaws] (hS : g.S₀ ⊆ S)
    (launch : W.ArcLaunch) (amber : c.Amber) (lamp : z.Lamp)
    (M : c.Model)
    (pastel : Tyrol.Pastel M (W.rxValid c.d c.away))
    (yielding : Icarus.Yields M g.dimensions)
    (gate : Tyrol.Gateway g M c.fare) : c.Quota h z := by
  apply settle
  intro I J U V y r p i b a
  obtain ⟨n,l⟩ := a.launch hS launch amber
  exact a.even lamp (gate p a.short a.path) yielding (a.loaded lamp l pastel)

end Chandler

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
