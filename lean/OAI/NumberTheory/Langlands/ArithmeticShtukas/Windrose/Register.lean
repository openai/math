module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Terrain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Lot sign for era campaigns

An x,y lot over a pilot, as a Queen's horizontal encounter. Left=x
(the moving p sensor), right=y (fixed q pairing partner).

The Era invoice is x to y; the numeric deal goes y to x, needed
for exchange. Clearance placements shift the campaign back to
absolute colors for the Era purchase. The lot pigments indicated
here are the limiting colors in **relative** gauge (`pigment`).
In particular both hubs have relative color equal to the center
of the unturned pilot input spark.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Supply Aero Regional Gig Filter

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {q p : Pole g K}

/-- Relative pigments on the era campaign (all names). -/
abbrev pigment (v : Vista g K) (w : Coord g) : Col → g.clock.Color :=
  fun i => g.clock.shift (-v.r) (w.color i)

def couple (b : Spark g) (w : Coord g) : Stereo.Twin :=
  ⟨b.slot,b.twin.slot,w.lhs,w.rhs⟩

namespace lot

variable {b : Spark g} {a : Pilot q p} {w : Coord g} (l : lot b a w)

include l in
lemma twin : (couple b w).Good :=
  ⟨Nat.ne_of_lt (Nat.lt_succ_self _),l.xslot,l.yslot⟩

def sign (l : lot b a w) : Sign :=
  ⟨couple b w,⟨b.hub,l.lefts⟩,⟨b.twin.hub,l.rights⟩⟩

abbrev stone := l.sign.tablet (pigment a.v w)

lemma center : l.stone.hub = b.center := by
  change g.clock.shift _ (w.color (a.box b).hub) = _
  rw [l.center_left]
  exact g.clock.shift_neg_shift ..

lemma tunes : l.stone.Tunes mainU (fun _ => a.v.r) (w.xy.ramp MainIdx) :=
  ⟨fun _ _ => tendsto_const_nhds, Eventually.of_forall (fun _ =>
    l.center_left.trans l.center_right.symm), w.left.1 l.lefts,w.right.1 l.rights⟩

end lot

lemma pigment_mono {w z : Coord g} (h : w ≤ z) (v : Vista g K) :
    ∀ i ∈ w.xy.shape, pigment v w i = pigment v z i :=
  fun i hi => congrArg _ ((Coord.xy_mono h).2 i hi)

abbrev region (v : Vista g K) (e : List (Visit g K)) : County g K MainIdx :=
  .absolute ⟨v,e⟩

abbrev On (v : Vista g K) (e : List (Visit g K)) (w : Coord g) :=
  (region v e).Eligible mainU (w.xy.ramp MainIdx)

variable {b : Spark g} {a : Pilot q p} {w : Coord g}

lemma lot.on (l : lot b a w) (h : a.Valid b) : On a.v [] w :=
  ⟨lot.joint l,h.vista.plain⟩

lemma on_host (h : a.Valid b) : On a.v a.host.extra (base b a) :=
  ⟨⟨(lot.on (lot_base b a h) h).nonempty,
    fun i _ => ⟨_,h.fits i,Eventually.of_forall (fun _ => rfl)⟩⟩,h.host⟩

abbrev flight (v : Vista g K) : LongVisit g K MainIdx := ⟨v.clear,0⟩

lemma lot.clear (l : lot b a w) {e} (s : On a.v e w) :
    Gig.Shot mainU (region a.v e) (w.xy.ramp MainIdx) l.stone (flight a.v) a.v.r where
  eligible := s
  tunes := lot.tunes l
  hosts := by
    have ok : (AbsPlan.mk a.v e).OK := s.ok
    refine ⟨0,rfl,le_rfl,?_,List.mem_cons_self⟩
    exact Aero.Pole.fixes ⟨a.v.clear,ok.vista.good,ok.vista.split⟩ 0
  drift := by
    have h : (flight a.v).lag = 0 := by
      funext i
      change g.d.highLag _ 0 = 0
      simp
    rw [h,sub_zero]
    exact tendsto_const_nhds
  rational := by
    change g.clock.RatLen (g.clock.shift _ (g.clock.shift _ (w.color _)))
    rw [g.clock.shift_shift,neg_add_cancel,g.clock.shift_zero]
    exact lot_rational l _ (w.left.1 l.lefts)

section

open Latitude Clearance

variable (g) in
structure Fare where
  D : Domain g.clock
  card : TariffCard

namespace Fare

variable (t : Fare g) (v : Vista g K)

def pass : Pass g K MainIdx :=
  ⟨flight v,v.r,t.D,t.card,t.card.g⟩

lemma fold : (t.pass v).fold (pigment v w) = w.color := by
  funext i
  change g.clock.shift v.r (g.clock.shift (-v.r) _) = _
  rw [g.clock.shift_shift,neg_add_cancel,g.clock.shift_zero]

lemma primary : (t.pass v).Primary := rfl

structure OK (pr : Regional.Price g K) (w : Coord g) : Prop where
  strict : t.D.Strict v.clear.p g.d.order
  mild : Mild t.D w.xy.shape w.color
  ordered : Ordered t.D t.card
  cost : pr v.clear t.D ≤ t.card.g

structure Fine (X : w.lhs → ℚ) (Y : w.rhs → ℚ) : Prop where
  front : Lush t.D w.lhs w.color X
  back : Lush t.D w.rhs w.color Y

variable {t v} {pr : Regional.Price g K}

lemma OK.mono {z} (h : t.OK v pr z) (l : w ≤ z) : t.OK v pr w where
  strict := h.strict
  mild := (h.mild.mono (Coord.xy_mono l).1).congr (Coord.xy_mono l).2
  ordered := h.ordered
  cost := h.cost

lemma OK.hot (h : t.OK a.v pr w) (l : lot b a w) {e} (s : On a.v e w) :
    (t.pass a.v).Hot pr mainU (region a.v e) (w.xy.ramp MainIdx) l.sign (pigment a.v w) where
  shot := lot.clear l s
  range := by
    rw [fold]
    exact fun i hi => (porch_fits (l.all i hi)).range
  pair := lot.twin l
  subset := le_rfl
  strict := h.strict
  mild := by rw [fold]; exact h.mild
  ordered := h.ordered
  cost := h.cost
  lo := le_rfl

lemma Fine.red {X Y} (h : t.Fine X Y) (l : lot b a w)
    (c : w.Collimation) (k : ∀ i, X i = Y (c.pair i)) :
    (t.pass a.v).Red mainU (w.xy.ramp MainIdx) l.sign (pigment a.v w) X Y where
  copies := ⟨c.pair,k,Eventually.of_forall (fun _ => c.colors)⟩
  left := by rw [fold]; exact h.front
  right := by rw [fold]; exact h.back

end Fare
end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
