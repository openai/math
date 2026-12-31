module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Quota
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Elbow

/-!
# from Era case to wing payout

A case is a paired realization, at old legacy and active pad,
of payouts at both wings of a valid passage. We have to compare payouts.
Given a model and the winter hypothesis for this channel,
the old light provides Elbow credentials.
Load and the model yield assumption then suffice for this case:
the resulting Bronze delivery implies the payout comparison.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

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
variable (p : Spark g) (i : (W.G S s).Pad U)

abbrev channel := r.channel g c.Q.scope p.colors

/-- Pair of route choices with payouts witnessed on both sides. -/
structure Pairing (K : Type*) (Y : Type*) (Tip : Bool → K → Y → Type*) where
  k : Bool → K
  payout : Bool → Y
  tip (e : Bool) : Tip e (k e) (payout e)

/-- Given passage, legacy, and patch and old pad, a particular realization
of the two payouts in question. -/
abbrev Case := Pairing (c.Route z r) (((hull W S s).venue (z.deck U) .direct p i).C.Obj → ℂ)
  (fun e k => Sounding c.haven.plate k c.fare p.face (c.fee r p e) i)

namespace Case

variable {c z r p i} (b : c.Case z r p i)

/-- Claim of equality for this case. -/
abbrev Even : Prop :=
  b.payout false = b.payout true

/-- Case preconditions: scope, passage and supply. -/
structure Valid : Prop where
  short : p.Short
  active : (hull W S s).Active p i
  path : r.Valid
  full : c.Full h z r b.k

end Case

/-- Brief: show the claim for every valid case. -/
theorem settle
    (law : ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {y : s.Packet}
      {r : Passage c.d.p y U V} {p i} (b : c.Case z r p i), b.Valid h → b.Even) :
    c.Quota h z := by
  intro I J U V y r p i k hp hi hr full φ ψ hφ hψ
  obtain ⟨a⟩ := hφ
  obtain ⟨b⟩ := hψ
  let pair : c.Case z r p i :=
    { k := k
      payout := fun e => cond e ψ φ
      tip := Bool.rec a b }
  exact law pair ⟨hp, hi, hr, full⟩

abbrev shape := fun _ : ℕ => g.slot c.Q.scope

abbrev Model := Tyrol.Model c.t c.polished W.shop c.Q.scope c.shape

abbrev Frost (M : c.Model) :=
  Tyrol.Winter M p.face (c.channel r p) c.fare

namespace Case

open Icarus

variable {c h z r p i} (b : c.Case z r p i)

/-- The two Wings here come directly from Soundings. -/
abbrev wing (e : Bool) :
    Tyrol.Wing c.polished W.shop p.face (c.channel r p) (z.deck U).years i where
  n := (b.tip e).n
  go := (b.tip e).move

omit [(W.T.levelLock S).CanFold] [W.Reception] in
lemma wing_valid (e : Bool) : (b.wing e).Valid e :=
  ⟨(b.tip e).apt.works, (b.tip e).tight, (b.tip e).sound⟩

omit [(W.T.levelLock S).CanFold] [W.Reception] in
lemma wing_pay (e : Bool) : b.payout e = (b.wing e).pay c.fare e :=
  (b.tip e).paid

/-- Package the two wings for issuance. Its atlas agrees with
the case atlas by construction. -/
abbrev elbow : Elbow c.t c.polished W.shop (c.channel r p) p.face where
  valid := W.rxValid c.d c.away
  T := _
  old := z.deck U
  i := i
  wing := b.wing

/-- Station annulus request supplied at precisely these terminal years and width,
with actual incoming legacy and end station records used to realize the payouts. -/
abbrev atlas := b.elbow.atlas

/-- The two routes, fitted to the chosen records. -/
abbrev voyages : b.atlas.Voyages :=
  fun e => (b.k e).reload i.data (b.tip e).n

/-!
## Crossover scale

Only compare tokens found in the tray. The annular regulator
comes from the same passive horizontal color schedule: its offsets
are zero whether on the legacy or the annular side.

-/

omit [(W.T.levelLock S).CanFold] in
/-- Common scale before even passing to tokens. -/
lemma regulator (C : Cabin) (j₀ : I) (j : StageIdx J) :
    ((hull W S s).patch p (I := I) j₀).scale =
      (((b.atlas.rise C).patch c.t) j).scale :=
  rfl

variable {b} {M : c.Model}

/-- Record scale vs annular patch scale on the tokens in the old tray.
This is requested even on all later years. -/
lemma Valid.crossover (a : b.Valid h) :
    ∀ᶠ j₀ in U.f, ∀ C (j : StageIdx J), ∀ t ∈ (b.atlas.old.tray j₀).kit.tokens,
      (b.atlas.old.recs j₀).scale.factor t =
      ((((b.atlas.rise C).patch c.t) j).scale (b.atlas.old.tray j₀)).factor t := by
  have ok : ((hull W S s).patch p).OK {i.card} i.data := a.active.works
  filter_upwards [ok.tray, ok.scale] with j₀ ht hs
  intro C j
  have e : b.atlas.old.tray j₀ = _ := ht
  rw [e, ← b.regulator C j₀ j]
  exact hs

/-! ## Wing comparison -/

lemma Valid.equipped (a : b.Valid h) (lamp : z.Lamp) (frost : c.Frost r p M) :
    b.elbow.Equipped g.dimensions where
  alpine := frost.alpine
  area C := frost.area i C (pal_eq a.active) a.active.in_time
  pal := pal_eq a.active
  tempo := a.active.in_time
  wings := b.wing_valid
  ready _ := lamp.key.shiny.toReady
  age := lamp.age a.short a.active
  tray := a.active.works.tray
  crossover := a.crossover

theorem Valid.even (a : b.Valid h) (lamp : z.Lamp) (frost : c.Frost r p M)
    (yields : Yields M g.dimensions) {n : b.atlas.Fleet}
    (load : b.elbow.Loaded M b.voyages n) : b.Even := by
  have h := a.equipped lamp frost
  obtain ⟨B, hB⟩ := yields h load
  have eq := frost.compare b.wing B h.pal h.tempo h.age h.wings hB
  exact (b.wing_pay false).trans (eq.trans (b.wing_pay true).symm)

end Case

end Chandler

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
