module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Broker
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.TideActive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch

/-!
# Accreditation obligation of the broker

Semantics of issued rations from the point of view of
flight operations (assembly and movement across lots).
These properties concern only **Era** recipes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Aero Supply Cuisine Pair Illum Tide PIT
open Latitude Clearance Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {q p : Pole g K}

abbrev tier (b : Spark g) (w : Coord g) (c : TariffCard) :
    Strait (couple b w) := ⟨b.hub.2,b.twin.hub.2,c.g⟩

variable {b : Spark g} {a : Pilot q p}

namespace Air
variable [Serre.Available.{0}]
variable (A : Air g K)

abbrev era := A.f.years MainIdx
abbrev dial : A.era.Buttons := fun _ => A.buttons

namespace Broker

variable {A} {M : Type} [GeneralizedBooleanAlgebra M] (br : A.Broker b a M)

/-- Authorization to use this ration at a visible lot, in the Era camera. -/
structure Clear (w : Coord g) (c : TariffCard) (m : A.Logs) (r : A.Portion m M) : Prop where
  sound : (tier b w c).Sound
  ready : Tide.Ready mainU A.dial (fun _ => g.clock.totalDim) (couple b w) m
  good : Recipe.Good (m.station mainU w.xy.shape) r (tier b w c).Wide (br.pay w)
  active : Tide.Active (tier b w c) m r
  wavy : Async (m.station mainU w.xy.shape) (couple b w) r (tier b w c).Wide
  punch : Punch (couple b w) mainU m r (tier b w c).Wide

namespace Sextant
variable {br} (s : br.Sextant)

structure Accredits : Prop extends s.Offers where
  clear ⦃t w z d m r⦄ : s.Allows t w z d m r → br.Clear w t.card m r
  moves ⦃t w z d m r w' z' d' m' r'⦄ :
    s.Allows t w z d m r → s.Allows t w' z' d' m' r' →
    w ≤ w' → z ≤ z' → d ⊆ d' → Theme.Agree d m m' →
    RiseCross A.era w.xy.shape m m' (tier b w t.card).Wide r r'

end Sextant

/-- Rations available on any profile, issued rations usable at their
host lot at the bought price, and across lots at a high clearance price. -/
structure Accredits : Prop where
  stocked : br.Stocked
  clear ⦃w P r⦄ : br.Issued w P r → br.Clear w P.pass.card P.i.data r
  sextant : ∃ s : br.Sextant, s.Accredits

end Broker
end Air

lemma tier_sound {w} {c : TariffCard} (l : lot b a w) (h : 0 ≤ c.g) :
    (tier b w c).Sound :=
  ⟨l.twin,l.lefts,l.rights,Rat.cast_nonneg.mpr h⟩

lemma tier_wide {w} {c : TariffCard} (sound : (tier b w c).Sound) {x y : Qty}
    (lx : w.x.shape.White x) (ly : w.y.shape.White y)
    (hx : c.g + 1 ≤ x b.hub) (hy : c.g + 1 ≤ y b.twin.hub) :
    (tier b w c).Wide (x+y) := by
  refine sound.wide (fun j hj => ?_) (add_nonneg lx.nonneg ly.nonneg) ?_ ?_
  · rw [Pi.add_apply,lx.supports j (mt (@Finset.mem_union_left _ _ _ _ _) hj),
        ly.supports j (mt (@Finset.mem_union_right _ _ _ _ _) hj),add_zero]
  · exact Rat.cast_lt.mpr (((lt_add_one _).trans_le hx).trans_le (le_add_of_nonneg_right (ly.nonneg _)))
  · exact Rat.cast_lt.mpr (((lt_add_one _).trans_le hy).trans_le (le_add_of_nonneg_left (lx.nonneg _)))


/-!
## Clearance rooms

Every bought singleton station (on its given campaign)
and every clearance seat admit a common hot pass for
the sign, always at the visible lot.
-/
variable {w z : Coord g} {t : Fare g}

lemma Fare.OK.sight {pr : Regional.Price g K} (h : t.OK a.v pr z)
    (l : lot b a w) (top : lot b a z) (le : w ≤ z)
    {e} (m : On a.v e z) :
    (t.pass a.v).Hot pr mainU (region a.v e) (z.xy.ramp MainIdx) l.sign (pigment a.v z) :=
  let k := h.hot top m
  { k with
    pair := lot.twin l
    subset := (Coord.xy_mono le).1
    mild := k.mild.mono (Coord.xy_mono le).1 }

lemma sight_under {L : Ac.{0}} [Tensor L] {R : RGov g K L}
    {i : R.Pad mainU} {e}
    (m : On a.v e w)
    (h : R.RApt (region a.v e) (w.xy.ramp MainIdx) i) :
    Deck.Under {i.card} w.xy.shape ∧ Deck.Covers {i.card} w.xy.shape := by
  have p : i.card.shape = w.xy.shape := le_antisymm h.pal.2 h.pal.1
  refine ⟨⟨h.valid, Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩
  · intro _ hj
    rw [Finset.mem_singleton.mp hj,p]
    exact m.nonempty
  · intro _ hj
    rw [Finset.mem_singleton.mp hj,p]
  · intro _ hj
    rw [Finset.mem_singleton.mp hj,p]

namespace Air.Broker
variable [Serre.Available.{0}] {A : Air g K} {M : Type} {br : A.Broker b a M}

lemma Issued.toSeat {P : Profile A.gov} {r : A.Ration P.i M} {f}
    (h : br.Issued w P r) (up : RUp A.gov f) (p : t.OK a.v br.pr w) :
    br.Seat t w w {P.i.card} P.i.data :=
  let e := sight_under h.region h.apt
  ⟨h.land,h.land,le_rfl,p,e.1,e.2,
    by
      intro _ hj
      rw [Finset.mem_singleton.mp hj]
      exact h.tempo,
    (h.toReady.mast up).1.works⟩

lemma Seat.sight {d m} (s : br.Seat t w z d m) (v : a.Valid b) :
    (t.pass a.v).Hot br.pr mainU (region a.v []) (z.xy.ramp MainIdx)
      s.land.sign (pigment a.v z) :=
  s.price.sight _ s.top s.le (lot.on s.top v)

end Air.Broker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
