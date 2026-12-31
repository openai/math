module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Helix.Torsion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Quota
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Ferry.Wake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Suit

/-!
# Reducing comparison to tracking hits on cuts

Once both endpoints have raw (before-rush) RX trial data,
and we can present a ferry, it suffices for the helices
to realize one response lift for each old tag. This last
condition may use the full rushed stage.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section

/-! Regular ferry. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open LatticeModifications WireSys Diagonal

/-- Port-system and stock-system cuts agree for lifted specializations:
check on a chart cut. -/
private lemma port_lift {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {B : ChartBook Ω}
    {P Q L : WireSys K} {M : PackOn B K} (d : Couture.RankDress P M) [Reamp.{0}]
    (a : Q.Amplifier M L) (p : P.Spec Q) {X : K} (x : d.sys.pred X) :
    (d.direct_full.liftSpec a p).sp x = (d.full.liftSpec a p).sp x := by
  obtain ⟨i,z,rfl⟩ := d.full x
  exact (Amplifier.liftSpec_close d.direct_full a p i z).trans
    (Amplifier.liftSpec_close d.full a p i z).symm

variable {B : Backdrop} {G : WireSys B.N}
variable {S : Store.{0}} {J : ChartBook S} {M : PackOn J B.N}
variable {A : Stock B.N.op S} {L : WireSys B.N.op}

namespace Volley

open Filter Tempest

abbrev bell : UFrame Unit := ⟨pure ()⟩

lemma passes {I : Type} (U : UFrame I) : Tendsto (fun _ => ()) U.f bell.f :=
  fun _ h => Eventually.of_forall fun _ => h

variable [Reamp.{0}] (d : Couture.RankDress G.op M.op) (seed test : S.Region)

abbrev captain : Master G := ⟨d.tailor seed test, ()⟩

/-- Regular ferry: trivial picking index, the cuts available directly.
No month-angle dependence needed. -/
abbrev ferry :
    Ferry (captain d seed test).O (stockOf d).sys (stockOf d) Unit where
  sea := bell
  inc := .id _
  res := (Emb.id _).spec
  pick := .along bell fun _ => d.fromPort

abbrev carry {X} (x : (captain d seed test).O.pred X) : (stockOf d).sys.pred X :=
  x

lemma pick {X} (x : (captain d seed test).O.pred X) :
    (ferry d seed test).pick.rel x (fun _ => carry d seed test x) :=
  Junction.along_rel bell (fun _ => d.fromPort) x

/-- This also gives sticker and seed picks. -/
lemma fueled :
    (ferry d seed test).Fueled (radioConsole d) (captain d seed test).tin seed where
  valid := Junction.valid_along ..
  seed x hx := ⟨_, pick d seed test x, fun _ => hx⟩
  sticker _ := pick d seed test _

end Volley
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

namespace Helix

open LatticeModifications Filter

variable {K : Ac.{0}} [Tensor K]
variable {E : Costumer K}
variable {I J R Θ : Type} {U : UFrame I} {V : UFrame J} {W : UFrame R}
variable {S : Theme I} {T : Theme J} {H : Theme R}
variable {x : Deck E S U} {y : Deck E T V} {z : Deck E H W}
variable {b : U.Branch V} {d : V.Branch W}
variable {L : WireSys K}
variable (pick : ∀ i, (x.sys i).Junction (fun _ : Θ => L))

/-- For every source cut, a picked lift whose response this helix tracks. -/
def Delivers (k : Helix x b y) (age : J → Θ)
    (send : ∀ j {X}, L.pred X → (y.sys j).pred X) : Prop :=
  ∀ᶠ i in U.f, ∀ {X} (p : (x.sys i).pred X), ∃ v, (pick i).rel p v ∧
    (k.twist i).rel p (fun j => send j (v (age j)))

variable {pick} {k : Helix x b y} {age : J → Θ}
variable {send : ∀ j {X}, L.pred X → (y.sys j).pred X}

theorem Delivers.trans (h : Delivers pick k age send)
    (f : Helix y d z) (out : ∀ r {X}, L.pred X → (z.sys r).pred X)
    (ans : ∀ᶠ j in V.f, (f.twist j).Valid (d.over j) ∧
      ∀ {X} (q : L.pred X), (f.twist j).rel (send j q) (fun r => out r q)) :
    Delivers pick (k.trans f) (age ∘ d.base) out := by
  filter_upwards [h, b.eventually_iff.mp ans] with i hi hj
  intro X p
  obtain ⟨v, hv, r⟩ := hi p
  exact ⟨v, hv, trans_answer (fun j => send j) (fun l => out l)
    (v ∘ age) r (hj.mono fun _ a => ⟨a.1, a.2⟩)⟩

end Helix

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

namespace Chandler

open ArcRY Rush

variable {W S s} [W.Reception] [(W.T.levelLock S).CanFold]
variable (c : Chandler W) (h : c.d.p ∉ S) (z : Skipper W S s)
variable {y : s.Packet} (r : Passage c.d.p y U V)

section

open Tempest

variable (W S s) in
abbrev cargo := stockOf (W.gdress S s)

variable (W S s) in
abbrev radio := radioConsole (W.gdress S s)

/-- Response at the raw angle years, using a cut at the ferry system. -/
abbrev Signal (L : WireSys W.bg.N.op) :=
  ∀ j {X}, L.pred X → (c.bow (r.W j)).sys.pred X

variable [W.Installed]
variable {Θ : Type} {L : WireSys W.bg.N.op}
variable (P : Ferry z.O L (cargo W S s) Θ) (age : J → Θ)

abbrev rx := W.receiver c.d c.away

/-- Trial hypothesis on the signal given by one side. -/
def Clear (add : L.Emb (cargo W S s).sys) (res : (cargo W S s).sys.Spec L)
    (e : Bool) (f : c.Signal r L) : Prop :=
  ∀ᶠ i in U.f, RX.Trial c.rx (radio W S s) (r.leg.over i)
    (c.mark h r e) (c.hatch h r) age add res f

/-- Realization of that side's signal by a rushed route. -/
def Hits (k : c.Route z r) (f : c.Signal r L) : Prop :=
  k.Delivers (fun _ => P.pick) (age ∘ Sigma.fst) (fun j => f j.1)

/-- One side: a signal with trial and hits. -/
def Checks (e : Bool) (k : c.Route z r) : Prop :=
  ∃ f, c.Clear h r age P.inc P.res e f ∧ c.Hits z r P age k f

variable {c h z r P age}

lemma Checks.wake {e} {k : c.Route z r} (g : c.Checks h z r P age e k) :
    ∀ᶠ i in U.f, P.Wake c.rx (radio W S s) ((Service.tail r.leg).over i)
      (c.cups h r) (age ∘ Sigma.fst) e (k.twist i) := by
  obtain ⟨f, clear, hits⟩ := g
  filter_upwards [clear, hits] with i h₁ h₂
  exact ⟨fun j => f j.1, h₁.pull (tendsto_tail r.leg i), h₂⟩

variable [RankQuotients.{0}]

/-- Both sides, same ferry: enough for full milk supply.
Here both routes yield `Wake` through the same year horizon,
with picks from the common ferry. That gives supply for the full
stage, using raw frame trials. -/
lemma full {k : Bool → c.Route z r}
    (fuel : P.Fueled (radio W S s) z.tin W.seed)
    (ha : ∀ i, Tendsto age (r.leg.over i).f P.sea.f)
    (ok : ∀ e, c.Checks h z r P age e (k e)) : c.Full h z r k := by
  filter_upwards [eventually_all.mpr (fun e => (ok e).wake)] with i wakes
  intro hv
  exact ⟨_, Ferry.supply fuel ((ha i).comp (tendsto_tail r.leg i)) (W.knob_seed c.d c.away)
    (fun j => W.overcast c.d c.away S h y _ _) hv wakes⟩

/-- Apply the Era license once both route checks are in. -/
lemma Quota.pay (quota : c.Quota h z)
    {p : Spark g} {i} (hp : p.Short) (hi : (hull W S s).Active p i)
    (hr : r.Valid) {k k' : c.Route z r}
    (fuel : P.Fueled (radio W S s) z.tin W.seed)
    (ha : ∀ i, Tendsto age (r.leg.over i).f P.sea.f)
    (left : c.Checks h z r P age false k) (right : c.Checks h z r P age true k') :
    TwinPay c.haven.plate k k' c.fare p.face (c.fee r p false) (c.fee r p true) i :=
  quota (k := fun e => cond e k' k) hp hi hr (full fuel ha (by
    intro e; cases e; exact left; exact right))

end

/-! ## Tracking a horizontal endpoint -/

section
variable (S) {s' : Stage g.d.N}

/-- Raw response induced by a lag with years as in `r`. -/
abbrev whisk (k : J → s'.Packet → ℤ) : c.Signal r (cargo W S s').sys :=
  fun j _ x => (c.blade S s' (k j) (r.W j)).sp x

end

/-- Line underlying a lag on the full stage's packet. -/
abbrev track (k : J → s.Packet → ℤ) : Line s U V := ⟨r.leg, k, r.W⟩

variable [W.Installed]

variable (W S s) in
/-- The regular-shape ferry. -/
abbrev volley :=
  Volley.ferry (W.gdress S s) W.seed W.test

/-- Trial hypothesis at a regular endpoint. -/
abbrev Bright (e) (f : c.Signal r (cargo W S s).sys) :=
  c.Clear h r (fun _ => ()) (.id _) (WireSys.Emb.id _).spec e f

/-- Agreement of regular lag with announced EP,
together with its trial. -/
structure Sidles (e : Bool) (k : J → s.Packet → ℤ) : Prop where
  base (p : Spark g) : c.fee r p e = (c.track r k).T c.Q.scope p
  bright : c.Bright h r e (c.whisk S r k)

variable {c h r}

omit [W.Reception] [(W.T.levelLock S).CanFold] in
variable (c S r) in
/-- The lag response can also be presented as the RX horizontal answer,
at the raw width. -/
lemma whisk_rx {s' : Stage g.d.N} (k : J → s'.Packet → ℤ) :
    c.whisk S r k = fun j _ x =>
      W.answerH c.d c.away (radio W S s') (c.stern S s' (k j)) (Cloud.normalize (r.W j)) x := by
  funext j X x
  refine Eq.trans ?_ (W.answerH_stitch c.d c.away (radio W S s') (c.stern S s' (k j))
    (Cloud.normalize (r.W j)) x).symm
  let shine := (c.bow (r.W j)).shine
  exact port_lift (W.gdress S s') shine.amp (shine.step.comp (c.stern S s' (k j)).op) x

/-- A regular lag side needs no separate hit hypothesis. -/
theorem Sidles.checks {e k} (hk : c.Sidles h r e k) :
    c.Checks h (coach W S s) r (volley W S s) (fun _ => ()) e
      (c.schuss S s (c.track r k)) := by
  refine ⟨_, hk.bright, Eventually.of_forall fun i _ x => ?_⟩
  exact ⟨_, Volley.pick (W.gdress S s) W.seed W.test x, c.slides S s _ i x⟩

/-- Thus lag against any route in the regular shape. -/
theorem Quota.cross [RankQuotients.{0}] (quota : c.Quota h (coach W S s))
    {p : Spark g} {i} (hp : p.Short) (hi : (hull W S s).Active p i)
    (hr : r.Valid) {k} {k' : c.Route (coach W S s) r}
    (left : c.Sidles h r false k)
    (right : c.Checks h (coach W S s) r (volley W S s) (fun _ => ()) true k') :
    TwinPay c.haven.plate (c.schuss S s (c.track r k)) k' c.fare p.face
      ((c.track r k).T c.Q.scope p) (c.fee r p true) i := by
  rw [← left.base]
  exact quota.pay hp hi hr (Volley.fueled ..) (fun _ => Volley.passes _) left.checks right

end Chandler

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
