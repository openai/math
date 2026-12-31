module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ephemeris
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Rate

/-!
# Quotes on pose pairs

Data interfaces; no issuance here. The quota is requested at
occupancies up to the booked depth. One pair of fleets should work
for every quota whose depth is reached.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}


open Supply Anchor UV Cuisine Tide PIT

namespace Preamble
variable (α : Preamble W)

omit [Reamp] [VelocityKit] in
abbrev rate (d) (j : ℚ) := Gig.rate g.clock (α.flag d) α.b.colors j

omit [Reamp] [VelocityKit] in
abbrev fee (d j) (x : Qty) (Ω : Plaque g.setup) :=
  Anchor.area Ω * α.rate d j x

end Preamble

namespace Payload
variable {α : Preamble W} {M : Machine I} {T : Theme I}
  {L : Lamps M} (p : Payload α U L)

section
omit [Reamp] [VelocityKit]

structure Priced (m : T.Records) (d j) : Prop where
  fee : p.k.Good (m.station U (α.pair d).face) (α.strait d j).Wide (α.fee d j)
  left {f} : (α.origin j).Valid f →
    ∃ cost, (p.x f).Good (m.station U (α.pair d).fx) (α.strait d j).left.Wide cost
  right {f} : (α.origin j).Valid f →
    ∃ cost, (p.y f).Good (m.station U (α.pair d).fy) (α.strait d j).right.Wide cost
  base : p.BaseAt (α.origin j) (α.strait d j) m p.k
  tiles : Tiled (α.origin j) m (α.strait d j).left p.x
  tiles' : Tiled (α.origin j) m (α.strait d j).right p.y

structure Quote (m : T.Records) (d j) (b : Blueprint α.l) (h : ℝ) : Prop extends p.Priced m d j where
  quota : b.Quota (α.origin j) (α.strait d j) m (α.fee d j) p.toStripPair h

lemma Quote.le {p : Payload α U L} {m : T.Records} {d j b h}
    (t : p.Quote m d j b h) {h'} (k : h' ≤ h) : p.Quote m d j b h' :=
  ⟨t.toPriced,fun _ _ _ _ _ _ _ _ _ _ _ _ _ sx sy x y z _ _ _ _ a dh =>
    t.quota sx sy x y z a (dh.trans k)⟩

abbrev Clear (m : T.Records) (d j) :=
  Translucent (α.origin j) m (α.strait d j) p.x p.y p.k

end

end Payload


namespace Ephemeris
variable {α : Preamble W}

structure Quoted (e : Ephemeris α) : Prop where
  reserves : e.Reserves
  r {I : Type} {U : UFrame I} {N} {x : α.Glow I} {p : α.RPack U} :
    α.Lit N x p → ∀ d j, 0 < j →
      (e.r d j x p).Quote p.m d j (e.plan d j) (α.depth N)
  hall :
    α.Sunny → ∀ d j, 0 < j →
      ∀ h, (e.hall d j).Quote α.hall.data d j (e.plan d j) h

/-- Translucent at all bright stations, including G when sunny. -/
structure Clear (e : Ephemeris α) : Prop where
  r {I : Type} {U : UFrame I} {x : α.Glow I} {p : α.RPack U} :
    α.Bright x p → ∀ d j, 0 < j →
      (e.r d j x p).Clear p.m d j
  hall :
    α.Sunny → ∀ d j, 0 < j → (e.hall d j).Clear α.hall.data d j

lemma Quoted.until {e : Ephemeris α} (q : e.Quoted) (h : ℝ) :
    ∃ n, ∀ {I : Type} {U : UFrame I} {x : α.Glow I} {p : α.RPack U}, α.Lit n x p →
      ∀ d j, 0 < j → (e.r d j x p).Quote p.m d j (e.plan d j) h := by
  obtain ⟨n,hn⟩ := (α.depth_limit.eventually (eventually_ge_atTop h)).exists
  exact ⟨n,fun b d j pos => (q.r b d j pos).le hn⟩

end Ephemeris

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

