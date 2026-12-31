module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Light
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Overture
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Bend.Splice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Record
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star
import OAI.NumberTheory.Langlands.Bound
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Harbor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book.Time.Flow

/-!
# Promoting a capsule to light

`guide` reads an Earth excursion (direct or composite) after staging. Thus
`guided` can embark every crew-member and `illuminate` supplies all Lights,
the knot through stage promotion and the Earth lifts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections
open LatticeModifications Supply Costume Filter
open scoped Ac

open Emission Rush

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

section
variable [(W.T.levelLock S).CanFold]
  {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {off : d.p ∉ S}

section Admission
variable {s : Stage g.d.N} {x : Ship W.store (W.gsys S s).op} {v : I → x.View}
  {b : U.Branch V} {y : s.Packet} {L : Lift y hd x v b}

lemma Lift.Guided.lands (h : L.Guided off) (light : Lights x U v) {fuel : Fuel}
    (f : (W.Q d hd).Funded fuel) :
    L.Landed off where
  toGuided := h
  finale hp ha := by
    have nt := light.dawn hp ha
    have c := (Service.deep_harbor (Q := W.Q d hd)) hp ha h.sound.deep
    have ci : V.CI := ⟨⟨_, tendsto_nat_ceil_atTop.comp h.far.lim⟩⟩
    exact {
      sunrise := nt.sunrise ⊤
      active := f.active nt.nonempty ci (fork_final f.tempo) c.season
        (fun _ => c.inside) (h.far.lim.eventually (eventually_ge_atTop _))
      ignited := h.lit
      lets := (h.goes hp ha).lets _ _
      rolls := fork_rolls
      le ht := staged_le f.tempo ht
    }

end Admission

open Vice

variable {c : Cumulus W S h hs}

section Coast
variable {x : Ship W.store (W.gsys S (h.next hs)).op}
    {v : I → x.View} {b : U.Branch V} {w : J → Multiplier}
    {r : Cruise x v (W.haven d hd).ship (Cumulus.realView w ∘ Sigma.fst) (staged b)}
    {B : Book (h.next hs) c.Ang d.p J}

private theorem guide [TicketKit]
    (fare : c.SeaFare d hd off (B.pull Sigma.fst) r)
    (sound : Nub.SoundOver b (py h hs) B.k B.z)
    (far : b.Far (wide w))
    (cross : r.cross = (W.mic d hd S off).r.tides (staged b) (py h hs)
      (B.k ∘ Sigma.fst) (B.z ∘ Sigma.fst)) :
    (show Lift (py h hs) hd x v b from ⟨B.k, B.z, wide w, r.shift W.shop⟩).Guided off where
  sound := sound
  far := far
  lit := fare.ignited
  goes {p A} hp le :=
    fare.goes ⟨A, p.colors, (p.star.face_nonempty _).mono le, hp.short⟩
  aligns := by
    have := W.haven_complete d hd
    filter_upwards [fare.licensed] with i hi
    simp only [Lift.crossing]
    rw [← cross]
    exact ⟨hi.sound.valid, _, hi.sound.cursor W.shop, hi.fine.avail, hi.fine.permit, rfl⟩
  adjusts route := by
    filter_upwards [fare.licensed] with i hi
    intro l hl m n ok
    rw [route.place_eq]
    exact (hi.fine.printed.ticket _ _ ok).issues₂ (hi.guards _ hl.nonempty)
      (Eventually.of_forall fun _ => (W.road d hd).bank hl.nonempty)

variable [TicketKit]
    {u : I → Multiplier} (cap : c.Capsule)
include cap

private theorem hoist_guided (time : B.Time (px h hs) c.U b u w) :
    (c.hoist d hd off B b u w).Guided off :=
  guide (cap.receipt d hd off (time.post (stageStep V))).fare
    (time.sound _) time.far rfl

private theorem via {K : Type} {R : UFrame K} {v : K → x.View} {a : R.Branch U}
    {f : Ferry x v c.d.vert u a}
    (crew : c.d.Crew x) (ok : f.OK)
    (time : B.Time (px h hs) c.U b u w) {s} (rec' : Recorded b B.k B.z (allYears s)) :
    ∃ L : Lift (py h hs) hd x v (a.trans b),
      L.Guided off ∧ Recorded (a.trans b) L.k L.z (allYears s) :=
  ⟨_, guide ((cap.receipt d hd off (time.post (stageStep V))).board crew ok)
    ((time.sound _).pre a) (time.far.pre a) rfl, rec'.pre a⟩

variable [RankQuotients.{0}]

theorem guided (crew : c.d.Crew x) (off : d.p ∉ S) (ν : Multiplier) :
    ∃ (J : Type) (V : UFrame J) (b : U.Branch V) (L : Lift (py h hs) hd x v b),
      L.Guided off ∧ Recorded b L.k L.z (allYears (standard d.p (px h hs) c.U ν)) := by
  by_cases hx : x = c.d.vert
  · subst x
    exact ⟨_, _, _, _, hoist_guided cap (timing d.p (px h hs) U c.U v fun _ => ν),
      recorded_standard _ _ _ _ _⟩
  obtain ⟨_, V, _, w, _, ok⟩ := Harbor.onward cap.register.ready crew U v
  exact ⟨_, _, _, via cap crew ok (timing d.p (px h hs) V c.U w fun _ => ν)
    (recorded_standard _ _ _ _ _)⟩

end Coast
end

variable [TicketKit] [RankQuotients.{0}] [CableKit] [AwlLaw]
    [W.Equipped] [HasDonors g W.T.K]

theorem illuminate
    (heat : Beach W)
    (up : ∀ {S}, g.S₀ ⊆ S → ∀ s, GUp (W.G S s) (W.bg.fuel g.setup) s)
    (fund : ∀ d hd, (W.Q d hd).Funded (W.bg.fuel g.setup))
    (inlet : W.Inlet) (test : W.LaneTest W.grove) (give : W.GiveTest W.grove) :
    Illumination W := by
  intro S h hs c cap
  let := c.can
  have lights {I : Type} (U : UFrame I) {x} (crew : c.d.Crew x) (v) : Lights x U v := by
    obtain ⟨d, off, -⟩ := HasDonors.exists g W.T.K 1 S 0
    have hd : d.p ∉ g.S₀ := fun t => off (cap.covers t)
    obtain ⟨_, _, _, _, g, -⟩ := guided (U := U) (v := v) (hd := hd) cap crew off ⟨1, zero_lt_one⟩
    exact g.lights heat (up cap.covers _)
  have north := cap.register.key _ .north
  exact {
    toCapsule := cap
    lights := lights
    knot := Bend.splice cap.covers cap.axes inlet test give north (up cap.covers _) fun hp _ U =>
      (lights U .north _).dawn hp (by rfl)
    direct _ _ _ := fun time => (hoist_guided cap time).lands (lights _ .vert _) (fund _ _)
    away U _ crew := by
      intro v d hd off
      obtain ⟨_, _, _, _, g, -⟩ := guided (U := U) (v := v) (hd := hd) cap crew off ⟨1, zero_lt_one⟩
      exact ⟨_, _, _, _, g.lands (lights U crew v) (fund d hd)⟩
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
