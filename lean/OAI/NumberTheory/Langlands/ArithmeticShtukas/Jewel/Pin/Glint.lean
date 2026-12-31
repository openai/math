module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Pin.Strike
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Gilt

/-! # Through a rise or a cohort -/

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


open Emission Caravel

variable (law : (bareDepot W.bg.N.op .direct).BasicLaw)
include law

theorem Right.keeps [BreezeLaw] [TowLaw] [RosetteLaw] [RhythmLaw]
    (s : p.Right) {L : Lock p.yard}
    {d e : Deck L.U} {m n : L.Officers}
    {u : (L.pier m).Rate} {v : (L.pier n).Rate}
    (r : Rise p.stone.b (Gov c) d m e n)
    (hu : (L.pier m).Valid u) (hv : (L.pier n).Valid v)
    (eq : ∀ X, v (((bareDepot _ .direct).incl L.U L.years p.stone.faces.fy m n).obj X) = u X)
    (q P) :
    p.Wick L m u q P ↔ p.Wick L n v q P := by
  have a := Rise.incl (s.atVert L.U L.w).awake r p.stone.fy
  exact s.climb r.src r.tgt r hu hv (.shows ((law.base.incl a).shows (law.base.bench a.src)
    (law.base.bench a.tgt) p.stone.zone (.self p.stone.zone)) eq) q P

theorem thin_detects (p : Pin c)
    {x : Plan c.d.s} (z : Caravel.Chart x) (h : x.Helm)
    (lic : (Toll.crest p.stone.game z).Cohort h) :
    Rod.Detects ((Toll.crest p.stone.game z).thin h) := by
  let a := Toll.crest p.stone.game z
  have t := lic.thin
  have k : Pass a.base.price (fun _ => 0) a.slow.price (fun _ => 0) (a.thin h).h :=
    .shows ((law.air.passport t).shows (law.base.bench t.src)
      (law.base.bench t.tgt) a.p.zone (.self a.p.zone)) (fun _ => rfl)
  let := (display k).reflectsIsomorphisms
  exact fun _ _ f _ => isIso_of_reflects_iso f (a.thin h).h

end Pin
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
