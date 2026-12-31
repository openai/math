module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Outfit
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Shunt
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Aligned

/-!
# Era movement layer

Raw operator movement: one stationary pair of ships at a time. Views
vary per season. A cruise has both a passive drop (the crossing) and
a sequence of active legs. This syntax fully determines operator
movement after fixing a shop.

The condition for actual deployment is row-based (`Fine`). Usually
we need it only almost everywhere, but in reindexing comparisons we
may need a pointwise guarantee. This distinction is useful when the
source era is being sampled.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications Costume Emission Filter

variable {B : Backdrop} {P Q R : WireSys B.N} {Ω : Store.{0}}
    {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S}

structure Cruise (x : Ship Ω P.op) (v : I → x.View) (y : Ship Ω Q.op)
    (w : J → y.View) (_b : U.Branch V) where
  leg (i : I) : Leg x (v i) y w
  cross (i : I) : P.Junction (fun _ : J => Q)

namespace Ship

variable (x : Ship Ω P.op) (s : g.Shop)

abbrev actors (I : Type) :
    Yearly g.costumer ((B.script S P).theme I) :=
  fun _ => x.actor s

abbrev years (v : I → x.View) :=
  (x.actors s I).years v

abbrev buttons (v : I → x.View) :=
  (x.actors s I).buttons v


abbrev pair (v v' : I → x.View) : PairYears B.N.op ((B.script S P).theme I) :=
  ⟨x.years s v,fun i => (x.years s v' i).lamp⟩

end Ship

namespace Cruise

variable {x : Ship Ω P.op} {y : Ship Ω Q.op}
    {v : I → x.View} {w : J → y.View} {b : U.Branch V}
    (d : Cruise x v y w b) (s : g.Shop)

abbrev tour (i : I) := (d.leg i).tour s (d.cross i)

structure Fine (i : I) : Prop where
  fresh : (d.leg i).Fresh (b.over i)
  avail : (d.tour s i).Open (b.over i)

def Fair : Prop := ∀ᶠ i in U.f, d.Fine s i

variable [Serre.Available.{0}]

@[instance_reducible]
def shift : Shift (x.years s v) b (y.years s w) :=
  Costume.shift b (d.tour s)

variable [TicketKit] {d s}

theorem Fine.printed {i} (h : d.Fine s i) :
    (d.tour s i).Printed (b.over i) :=
  h.avail.printed

theorem Fair.stable (h : d.Fair s) :
    (d.shift s).Stable :=
  (show ∀ᶠ i in U.f, d.Fine s i from h).mono fun _ hi => hi.printed.stable

variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'} {b' : U'.Branch V'}
    {σ : I' → I} {ρ : J' → J}

structure Square (d : Cruise x v y w b) (e : Cruise x (v ∘ σ) y (w ∘ ρ) b') (i : I') :
    Prop where
  cross {X a m} : (d.cross (σ i)).rel (X := X) a m →
    (e.cross i).rel a (fun j => m (ρ j))
  twin : Leg.Twin ρ (d.leg (σ i)) (e.leg i)

theorem feeds {e : Cruise x (v ∘ σ) y (w ∘ ρ) b'}
    (h : b.Bridges b' σ ρ)
    (hd : ∀ᶠ i in U'.f, d.Fine s (σ i)) (he : e.Fair s)
    (hh : ∀ᶠ i in U'.f, d.Square e i) :
    (d.shift s).Feeds σ ρ (e.shift s) where
  bridges := h
  feeds := by
    unfold Fair at he
    filter_upwards [hd,he,hh] with i hi hj hq
    refine Tour.Printed.feeds hi.printed hj.printed (fun _ _ _ => hq.cross) ?_
    intro X Y f m hm
    exact (Leg.tracks ..).mpr
      (hq.twin.along hi.fresh hj.fresh (h.traces i) ((Leg.tracks ..).mp hm))

variable {z : Ship Ω R.op} {t : K → z.View} {c : V.Branch W}

structure Angle (d : Cruise x v y w b) (e : Cruise y w z t c)
    (f : Cruise x v z t (b.trans c)) (i : I) : Prop where
  cross {X a m n} :
    (d.cross i).rel (X := X) a m →
    (∀ᶠ j in (b.over i).f, (e.cross j).rel (m j) n) →
    (f.cross i).rel a n
  triangle : Leg.Triangle (c.intoAfter (b.over i)) (d.leg i) e.leg (f.leg i)

theorem chains {e : Cruise y w z t c} {f : Cruise x v z t (b.trans c)}
    (hd : d.Fair s) (he : e.Fair s) (hf : f.Fair s)
    (hh : ∀ᶠ i in U.f, d.Angle e f i) :
    (d.shift s).Chains (e.shift s) (f.shift s) := by
  unfold Fair at hd he hf
  filter_upwards [hd,b.eventually_iff.mp he,hf,hh] with i hi hj hk hq
  refine Tour.Printed.chains hi.printed (hj.mono fun _ h => h.printed)
    hk.printed (fun _ _ _ _ => hq.cross) ?_
  intro X Y a m n hm hn
  apply (Leg.tracks ..).mpr
  exact hq.triangle.chain _ hi.fresh (hj.mono fun _ h => h.fresh) hk.fresh
    ((Leg.tracks ..).mp hm) (hn.mono fun _ h => (Leg.tracks ..).mp h)


abbrev image (x : Ship Ω P.op) (v : x.View) {X Y} (f : x.a.B.Arr (x.wire X) (x.wire Y)) :=
  x.read v (X := Y) ((x.a.eye v).map f).range

variable {v' : I → x.View} {w' : J → y.View}

/-- Width certificate, from wider d' to d. -/
structure Dims (d' : Cruise x v' y w' b) (d : Cruise x v y w b) (i : I) : Prop where
  cross {X a m} : (d'.cross i).rel (X := X) a m → (d.cross i).rel a m
  carries {X Y} {f : x.a.B.Arr (x.wire X) (x.wire Y)}
      {k : J → y.a.B.Arr (y.wire X) (y.wire Y)} :
    (d'.leg i).Line (image x (v' i) f) (fun j => image y (w' j) (k j)) →
    (d.leg i).Line (image x (v i) f) (fun j => image y (w j) (k j))

omit [TicketKit] [Serre.Available] in
theorem Dims.flows {d' : Cruise x v' y w' b} {i} (h : d'.Dims d i) (s : g.Shop) :
    (d'.tour s i).Flows id (d.tour s i) :=
  fun _ _ _ _ hm => (Leg.tracks ..).mpr (h.carries ((Leg.tracks ..).mp hm))


theorem aligned {d' : Cruise x v' y w' b}
    (hd : d.Fair s) (he : d'.Fair s) (h : ∀ᶠ i in U.f, d'.Dims d i) :
    (x.pair s v v').Aligned (y.pair s w w') (d.shift s) (d'.shift s) where
  links p := by
    refine ⟨p.tray,?_⟩
    filter_upwards [h,p.reel] with _ hi hr
    exact fun u hu => hi.cross (hr u hu)
  downs := by
    unfold Fair at hd he
    filter_upwards [h,hd,he] with i hi hj hk
    intro m n hm hn _ _ c e f r k _
    exact (hi.flows s).sail (hk.printed.ticket m n hn) (hj.printed.ticket m n hm)

end Cruise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
