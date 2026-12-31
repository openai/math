module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Fairway
import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Cursor
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Hull

/-!
# Fine criterion when the port uses a larger store
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications Costume Emission Filter

variable {B : Backdrop} {P Q R : WireSys B.N} {Ω : Store.{0}}
    {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S}

namespace Cruise

variable {x : Ship Ω P.op} {y : Ship Ω Q.op}
    {v : I → x.View} {w : J → y.View} {b : U.Branch V}
    {d : Cruise x v y w b} {u : Heading P Q J} {i : I} {s : g.Shop}

abbrev Banks (d : Cruise x v y w b) (i : I) (r : x.a.B.S.Region) (t : y.a.B.S.Region) :=
  (d.leg i).vane.gust.Guards (b.over i) r (fun _ => t)

theorem Sound.guards (h : d.Sound u i) {r t} (hr : d.Banks i r t) (s : g.Shop) :
    (d.tour s i).wind.Guards (b.over i) r (fun _ => t) :=
  ((x.mast s).valid_bridge _ (y.mast s) w _ (x.good _) (fun _ => y.good _)
    h.leg.fresh.valid).guards hr

theorem Sound.fine_of (h : d.Sound u i) (on : g.costumer.On)
    (seed : d.Banks i x.seed y.seed)
    {r t} (extra : d.Banks i r t) (away : Disjoint y.seed t)
    (hx : x.tailor.Key s) (hy : y.tailor.Key s) :
    d.Fine s i := by
  have valid := Leg.valid_wind s (d.cross i) h.leg
  have cursor : Tailor.Cursor s x.tailor (v i) (Y := fun _ => Q)
      (fun _ => y.tailor) w (d.tour s i) (d.cross i) :=
    ⟨rfl, fun {X _ _} hp => h.synchronized s (X := X.unop) hp⟩
  refine
    { fresh := h.leg.fresh
      avail :=
        { on := on
          shine := ⟨s.glaze,hx.shiny,.of_forall fun _ => hy.shiny⟩
          valid := valid
          fidelity := ?_
          seeds := h.guards seed s
          works := Tender.reel_works h.valid
          reads := fun ha => (cursor.reads_signs _ h.valid valid hx
            (.of_forall fun _ => hy) ha).1
          signs := fun ha => (cursor.reads_signs _ h.valid valid hx
            (.of_forall fun _ => hy) ha).2 } }
  refine valid.fidelity ?_ ?_ (.of_forall (fun _ => away))
  · exact fun X q hq => h.guards seed s X q (hq.mono bot_le)
  · exact fun X q hq => h.guards extra s X q (hq.mono bot_le)

theorem Fair.ignited [Serre.Available.{0}] [TicketKit] (h : d.Fair s) :
    (d.shift s).Ignited (x.buttons s v) (y.buttons s w) where
  stable := h.stable
  replicate := Eventually.mono h fun _ e => e.printed.replicates
  wide := Eventually.mono h fun i e X => by
    obtain ⟨_,r,-⟩ := e.avail.shine
    exact ⟨_, (r.rank _).trans (e.avail.on.aux ((x.years s v i).bench.rank_nonneg X))⟩

end Cruise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

/-!
# Port of entry

Separate credentials supplied by:

* Geometry: at each year's port of departure, the timed melody
  ensures tune, passive sound and voices match. Width ratio gives relay
  staffing. The geometry respects lanes.
* Passenger desk: approval for each patch-pair movement. Uses only the
  passive component (the exact intersection, regardless of active leg).

The latter leads to `Goes` but is not needed to produce exact fine
credentials or ferry connections.
-/


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    {g : Config F}


variable [VelocityKit.{0}] [Reamp.{0}]

namespace Cumulus

variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    (c : Cumulus W S h hs)


variable {I J K' : Type} {E : UFrame I} {R : UFrame J} {T : UFrame K'}


variable (e : Donor W.T.K) (he : e.p ∉ g.S₀) (ha : e.p ∉ S)


/-- Geometric side for a fixed end. -/
structure Consul : Prop where
  register : c.d.Register W.shop
  shore :
    (W.haven e he).seed = (W.road e he).place seedLane ∧
    (W.haven e he).test = (W.road e he).place testLane
  key : (W.haven e he).ship.tailor.Key W.shop
  voice {J : Type} {R : UFrame J} {B : Vice.Book (h.next hs) c.Ang e.p J} :
    Nub.Sound R (py h hs) B.k B.z →
    (c.dispatch e he ha B).Voice R
  row {I J : Type} {E : UFrame I} {R : UFrame J}
      {B : Vice.Book (h.next hs) c.Ang e.p J} {b : E.Branch R} {u w} :
    B.Time (px h hs) c.U b u w → ∀ i,
      (c.dispatch e he ha B).Row b B.ζ u (realView w) i ∧
      ∀ l : Set ℕ, l.Nonempty →
        (c.read e he ha B b u w).Banks i (c.d.vert.loc (W.routes.place l))
          ((W.road e he).place l)

/-- Passenger desk. -/
structure Desk : Prop where
  inland {I J : Type} {E : UFrame I} {R : UFrame J}
      {x y : Ship W.store (W.gsys S (h.next hs)).op} {v w} {b : E.Branch R}
      (f : Ferry x v y w b) (p : Roster g) :
    (f.shift W.shop).Goes (p.patch (W.G S (h.next hs))) (p.patch (W.G S (h.next hs)))
      p.face (fun _ => 1)
  abroad {I J : Type} {E : UFrame I} {R : UFrame J}
      {x : Ship W.store (W.gsys S (h.next hs)).op} {v : I → x.View} {w : J → Multiplier} {b : E.Branch R}
      (e : Donor W.T.K) (he ha) (B : Vice.Book (h.next hs) c.Ang e.p J)
      (leg : ∀ i : I, Leg x (v i) (W.haven e he).ship w)
      (p : Roster g) :
    Nub.SoundOver b (py h hs) B.k B.z →
    (Cruise.shift (b := b) ⟨leg,fun i => (c.dispatch e he ha B).cross (b.over i)⟩ W.shop).Goes
      (p.patch (W.G S (h.next hs)))
      ((W.Q e he).film.patch (p.sites (W.Q e he) (py h hs) B)) p.face (fun _ => 1)

variable {c e he ha}

variable {B : Vice.Book (h.next hs) c.Ang e.p J} {b : E.Branch R}
    {u : I → Multiplier} {w : J → Multiplier}
    {x : Ship W.store (W.gsys S (h.next hs)).op}

omit [VelocityKit] [Reamp] in
theorem sound (ht : B.Time (px h hs) c.U b u w) (i : I) :
    Nub.Sound (b.over i) (py h hs) B.k B.z :=
  (ht.pace i).pace.sound _

namespace Consul

omit [VelocityKit]

variable (m : c.Consul e he ha)
include m

theorem fine_of {v} {k : Cruise x v (W.haven e he).ship w b} {i}
    (hx : c.d.Crew x)
    (hi : k.Sound (c.dispatch e he ha B).head i)
    (guards : ∀ l : Set ℕ, l.Nonempty →
      k.Banks i (x.loc (W.routes.place l)) ((W.road e he).place l)) :
    c.SeaFine e he ha B k i where
  sound := hi
  guards _ hn := hi.guards (guards _ hn) W.shop
  fine := by
    have h : (W.haven e he).ship.seed = _ := m.shore.1
    refine hi.fine_of m.register.on ?_ (guards _ testLane_infinite.nonempty) ?_
      (m.register.key _ hx) m.key
    · rw [(Harbor.other hx).seed,h]
      exact guards _ seedLane_infinite.nonempty
    · rw [h]
      exact (W.road e he).seed_test

variable (ht : B.Time (px h hs) c.U b u w)
include ht

theorem read_fine (i : I) :
    c.SeaFine e he ha B (c.read e he ha B b u w) i :=
  m.fine_of .vert ((m.row ht i).1.sound m.register.ready) (m.row ht i).2

variable [RankQuotients.{0}]
    {a : T.Branch E} {v : K' → x.View} {f : Ferry x v c.d.vert u a}

theorem meet (hx : c.d.Crew x) {i} (hf : (f.leg i).SelfSafe (a.over i)) :
    c.SeaFine e he ha B (c.board e he ha B f b w) i ∧
      f.cruise.Angle (c.read e he ha B b u w) (c.board e he ha B f b w) i := by
  let k := c.read e he ha B b u w
  have cord : ∀ᶠ j in (a.over i).f, k.Sound (c.dispatch e he ha B).head j :=
    .of_forall fun _ => (m.read_fine ht _).sound
  have outlet : Nub.Sound ((a.trans b).over i) (py h hs) B.k B.z :=
    .of_branch (b.intoAfter (a.over i)) (.of_forall (sound (b := b) ht))
  have ok := m.voice (B := B) outlet
  have clear : (c.board e he ha B f b w).Sound (c.dispatch e he ha B).head i :=
    Ferry.transfer_sound hf cord ok.valid (fun _ => ok.calls)
  refine ⟨m.fine_of hx clear ?_,Ferry.transfer_angle hf cord clear⟩
  intro l hn
  exact Vane.guards_stitch (cord.mono fun _ h => h.leg.fresh.valid)
    (hf.fresh.guards _ (W.routes.bank hn))
    (.of_forall fun j => (m.row ht j).2 l hn)

end Consul

variable [TicketKit] (book : c.Desk)
include book

theorem Desk.sail [RankQuotients.{0}]
    (hr : c.d.Register W.shop)
    {y} {v w} {f : Ferry x v y w b}
    (hx : c.d.Crew x) (hy : c.d.Crew y)
    (hf : f.OK) :
    c.FerryFare f :=
  let fair := hr.fair hx hy hf
  ⟨hf.sound,fair,fair.ignited,book.inland f⟩

variable (m : c.Consul e he ha)
include m

theorem Desk.fare {v} {k : Cruise x v (W.haven e he).ship w b}
    (hr : Nub.SoundOver b (py h hs) B.k B.z)
    (licensed : ∀ᶠ i in E.f, c.SeaFine e he ha B k i)
    (track : k.cross = fun i => (c.dispatch e he ha B).cross (b.over i)) :
    c.SeaFare e he ha B k := by
  have fair : k.Fair W.shop := licensed.mono fun _ h => h.fine
  refine ⟨Eventually.mono hr fun _ h => m.voice h,fair,licensed,fair.ignited,?_⟩
  cases k with
  | mk leg cross =>
    cases show cross = _ from track
    exact fun p => book.abroad e he ha B leg p hr

theorem Desk.receipt [RankQuotients.{0}] (ht : B.Time (px h hs) c.U b u w) :
    c.Receipt e he ha B b u w where
  soundOver := .of_forall (sound ht)
  row i := (m.row ht i).1
  live := .of_forall fun i => (m.row ht i).1
  fine := m.read_fine ht
  fare := book.fare m (.of_forall (sound ht)) (.of_forall (m.read_fine ht)) rfl
  meet hx hf := m.meet ht hx hf
  board hx ok := book.fare m (Nub.SoundOver.pre (.of_forall (sound ht)) _)
    (Eventually.mono ok fun _ hf => (m.meet ht hx hf).1) rfl

end Cumulus

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
