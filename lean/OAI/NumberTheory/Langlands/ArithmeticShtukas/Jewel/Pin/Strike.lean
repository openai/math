module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Pin.RightPin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rhyme
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.BreezeLaw.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Raise
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.MarinerLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Toll.Tarnish
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Swell
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Mariner.Dip
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Brow

/-! # Lighting the wick through a licensed chamber -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac
open _root_.CategoryTheory Filter ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {S : Finset Nat.Primes}
  {h : Stage g.d.N} {hs : h.size < g.d.N}
  {c : Cumulus W S h hs}
  {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Pin

open PIT
variable {p : Pin c}

def Wick (p : Pin c) (L : Lock p.yard) (m : L.Officers) :=
  (p.cab L m).Wick

namespace Right

variable (s : p.Right)
include s

variable {L : Lock p.yard}
  {d e : Deck L.U} {m n : L.Officers}
  {u : (L.pier m).Rate} {v : (L.pier n).Rate}

private theorem polish [BreezeLaw] (here : Here p.stone.b (Gov c) d m)
    (hu : (L.pier m).Valid u) :
    (p.cab L m).Polish (p.vert L.U L.w).p u :=
  let t := (s.atVert ..).placed here
  let w := BreezeLaw.weather t.listed.valid.fy
  ⟨t, w.1, w.2, hu⟩

variable [BreezeLaw] [TowLaw] [RosetteLaw]

/-- A step up. -/
theorem climb [RhythmLaw] (hm : Here p.stone.b (Gov c) d m) (hn : Here p.stone.b (Gov c) e n)
    (rise : Rise p.stone.b (Gov c) d m e n)
    (hu : (L.pier m).Valid u)
    (hv : (L.pier n).Valid v)
    (pass : Caravel.Pass (L.pier m).price u (L.pier n).price v
      ((Emission.bareDepot _ .direct).incl L.U L.years p.stone.faces.fy m n).h) (q P) :
    p.Wick L m u q P ↔ p.Wick L n v q P := by
  have w := s.atVert L.U L.w
  have rank := s.fitsVert L.U L.w
  obtain ⟨a, b, start⟩ := RhythmLaw.exists_here w s.y hm
  have stop := RhythmLaw.raise w rise start
  have ger := w.board (s.floats.rising L.U .vert L.w) hm hn rise
  exact Shell.wick_raise (s.polish hm hu) (s.polish hn hv) ger pass
    (start.tandem w rank).strung (stop.tandem w rank).strung rfl q P

variable {i : Node (Gov c) U} {q : Sirocco} {P : W.bg.N.op}

omit s [BreezeLaw] [TowLaw] [RosetteLaw] in
theorem of_storm {t : Sight m} (a : (p.cab L m).Accept t) (b : t.Storm q P u) :
    p.Wick L m u q P := by
  cases a with
  | cameo t ok lo => exact ⟨t, ok, lo, b⟩

omit s [BreezeLaw] [TowLaw] [RosetteLaw] in
theorem mass_nonneg {t : Typhoon (p.quay i)} {fee}
    (ht : t.Adverse fee (p.test i) q P) : 0 ≤ p.stone.rX := by
  obtain ⟨a, b⟩ := ht 0
  obtain ⟨t, z, _⟩ := of_storm a b
  exact Shell.Cameo.nonneg z

/-- Entering from the sea of rows: chronology years → width month → years.
The last years install the swift records. -/
theorem sparks [MarinerLaw] [RhythmLaw]
    (t : Typhoon (p.quay i)) {fee} (ht : t.Adverse fee (p.test i) q P)
    {D : Deck U} {E : Deck t.outer.U} (port : Here p.stone.b (Gov c) D i.data)
    (here : Here p.stone.b (Gov c) E t.swift)
    (sync : ∀ j, E.Sync ((p.quay i).swell.piece j) D)
    (ci : (p.quay i).rows.CI) {wage : (t.outer.pier t.swift).Rate}
    (scan : Buoy.Floats (L := t.outer) (m := t.swift) (p.quay i).swell wage
      (fun j => fee (t.d j.2))) :
    p.Wick t.outer t.swift wage q P := by
  let x := p.quay i
  let L := t.outer
  have w := s.atVert L.U L.w
  have wj (j : x.Rows) := s.atVert (t.row j).U (t.row j).w
  obtain ⟨a, b, home⟩ := RhythmLaw.exists_here (s.atNorth U) s.y port
  have pull : Tendsto (fun k : x.Slow => k.2.2) x.slow.f U.f := by
    intro T hu
    change ∀ᶠ _ in U.f, ∀ᶠ _ in fetch.f, T ∈ U.f
    exact .of_forall fun _ => .of_forall fun _ => hu
  have z := (RhythmLaw.echo _ pull home).tandem w (s.fitsVert L.U L.w)
  have zj (j : x.Rows) := home.tandem (wj j) (s.fitsVert ..)
  have edge := w.brow (s.floats.splits x.swell L.w) wj here
    (fun j => ⟨D, sync j, port⟩) ci x.bijective
  exact Mariner.dip (MarinerLaw.passage edge) scan
    (w.placed here) (fun j => s.polish port (scan.valid j))
    z.strung (fun j => (zj j).onyx.grown) (fun j => (zj j).strung)
    (.of_forall fun j => of_storm (ht j.2).1 (ht j.2).2)

-- Spell out `(B := W.bg)` to avoid postponed coercion problems in the vessel.
/-- Dousing: carrying a wick into a licensed chamber with thin entry. -/
theorem singe [RhythmLaw] [TicketKit] [RankQuotients.{0}]
    (r : Regatta) (hr : r.Brisk)
    (z : Caravel.Chart (c.d.plan (B := W.bg) W.shop r))
    (gets : Receives (c.d.plan (B := W.bg) W.shop r))
    (det : Rod.Detects ((Toll.crest p.stone.game z).thin (c.d.helm (B := W.bg) W.shop r)))
    {d : Deck r.y}
    (here : Here p.stone.b (Gov c) d z.m)
    {a b} (vow : p.stone.Rhyme r.y z.m a b)
    {u : ((Toll.lock p.stone.game z).pier (mast (Toll.crest p.stone.game z))).Rate}
    (hu : ((Toll.lock p.stone.game z).pier (mast (Toll.crest p.stone.game z))).Valid u)
    (wick : p.Wick (Toll.lock p.stone.game z) (mast (Toll.crest p.stone.game z)) u q P)
    (live : (Toll.crest p.stone.game z).Live (Rod.mastFlag b)) :
    Tow (cox live) ∧ ¬ Shelter (c.d.helm (B := W.bg) W.shop r) live u q P := by
  let L := Toll.lock p.stone.game z
  let t := (c.d.plan (B := W.bg) W.shop r).tide.thin.playback
  have w := s.atNorth r.y
  have v := s.atVert L.U L.w
  have d := vow.tandem w (s.fitsNorth _)
  have e := (RhythmLaw.echo _ t.r.tendsto vow).tandem v (s.fitsVert ..)
  exact Toll.through (z := z) (w.placed here)
    (s.polish (Here.play here t) hu) gets s.small
    (w.fly v (s.launch r hr) here) det
    d.strung e.strung d.origin e.origin wick live

end Right
end Pin
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
