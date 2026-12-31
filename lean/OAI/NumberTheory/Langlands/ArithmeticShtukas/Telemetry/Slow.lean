module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Retreat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RUp.Relax

/-!
# Re boarding

A traveller licensed in one-donor land arrives in two-donor land
as well. The deck checks follow from the stronger passage and the
composed Links. Scale calibration can be shared via a third landing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology
open Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {R : RGov g K L} {G : GGov g L} {s : Stage g.d.N}

variable {q p : Donor K} {I J : Type} {U : UFrame I} {V : UFrame J}
variable {G₀ : GGov g L}


variable [CableKit]

section

variable {S : Theme I} {T : Theme J} {x : Years L S} {y : Years L T}
    {f : U.Branch V} {k : Shift x f y} {r : x.Buttons} {s : y.Buttons} {d : ℕ → ℕ}
    {A : S.Patch} {B B' : T.Patch} {H : Face} {i : S.Pad U} {j : T.Pad V}

lemma Green.reboard (h : Green k r s d A B H)
    (dep : A.Apt H H i) (roll : j = i.roll f j.data)
    (relax : ∀ z : T.Pad V, B.Apt H H z → B'.Apt H H z)
    (arr : B'.Apt H H j) (links : k.Links i.data j.data) :
    Leg k r s d A B H i j := by
  have weak : B'.OK {(i.roll f j.data).card} j.data :=
    (congrArg (·.card) roll) ▸ arr.works
  refine ⟨h,dep,roll,⟨⟨⟨weak.on,?_⟩,weak.tray,?_⟩,links⟩⟩
  · have z := h.crossing h.left.nonempty le_rfl
    have valid : i.tempo.Valid := dep.in_time
    have sy := Deck.sync_singleton
      (show i.card.Sync f.base (i.roll f j.data).card from
        ⟨valid.sync_roll f, rfl,rfl⟩)

    exact (CableKit.law _ _ _ _ _ _ _ h.ignited.stable.works sy
      (z.lets.passage (z.left.over dep)) dep.works).checks _
      ((Shift.links_iff sy dep.works.tray weak.tray).mp links)
  · have strong := (h.leg dep).arrival
    filter_upwards [weak.scale, strong.works.scale, (relax _ strong).works.scale] with o a b c t ht
    exact (a t ht).trans ((c t ht).symm.trans (b t ht))

end

variable {u : Traffic R G s} {T : Finset Nat.Primes}
    {q₀ : Fuel} {b : Spark g}
    {u₀ : Traffic R G₀ s} {e : Upgrade G₀ G} {w : Wave g s q p I}

omit [Serre.Available] [CableKit] in
lemma Wave.retreat_one (w : Wave g s q p I) :
    w.glow.land.Retreat (.long w.one) :=
  .lng rfl (List.singleton_sublist.mpr w.y_mem) (by nofun)


omit [Serre.Available] [CableKit] in
lemma Wave.OK.lab_fly (hw : w.OK U) (hp : p.p ∉ T) :
    g.Flyable T s (labBranch U) w.lab.sked.wind :=
  ⟨hw.lab.ok.sked.stabilizes, _,hw.lab.soars hp⟩

variable [StandardLaw]

lemma Wave.OK.labSlow_journey (hw : w.OK U)
    (he : e.OK T u₀ u) (inc : g.S₀ ⊆ T) (hu₀ : u₀.Open g.S₀) (hu : u.Open T)
    (hr : RUp R q₀) (hg₀ : GUp G₀ q₀ s) (hg : GUp G q₀ s)
    (hb : b.Short) (hq : q.p ∉ g.S₀) (hp : p.p ∉ T) :
    Journey b u₀ w.lab.glow
      (labBranch U) w.lab.sked.wind (w.labSlow U e u b) := by
  have z := hw.lab.illumination hb hq (mt (@inc _) hp)
  have a := he.leg hg₀ hg hb
  have b' := hw.labSlow_leg he hu hr hg₀ hg hb hp
  refine ⟨z,(z.green hu₀ hr hg₀ hb hq).reboard a.departs rfl ?_ b'.arrival ?_⟩
  · exact fun _ hi => hr.retreat z.good.eligible hi w.lab.retreat_one
  · have l := (he.chains _ _ (hw.lab_fly hp)).links a.boarded.links b'.boarded.links
    rwa [UFrame.Branch.id_trans] at l


/-- An afterglow meeting the calendar, seated at the station. -/
structure Seated (b : Spark g) (N : ℕ) (x : Afterglow g s q I)
    (i : R.Pad U) : Prop where
  good : x.Good U b
  late : x.Late U N
  apt : R.RApt x.land (x.pal b) i

/-- The meeting of the sampling station and the traveller. -/
structure Reunion (b : Spark g) (u : Traffic R G s)
    (x : Afterglow g s q I)
    (f : mainU.Branch U) (h : I → s.Packet → TimeGroup K)
    (slow fast : R.Pad U) : Prop extends Journey b u x f h slow where
  acct : R.RApt x.land (x.pal b) fast
  le : slow.tempo ≤ fast.tempo

namespace Reunion
variable {x : Afterglow g s q I} {f : mainU.Branch U} {h : I → s.Packet → TimeGroup K}
    {slow fast : R.Pad U} (r : Reunion b u x f h slow fast) (N : ℕ)
include r

omit [CableKit] [StandardLaw] in
lemma first : Seated b N x slow :=
  ⟨r.illumination.good,r.illumination.late N,r.leg.arrival⟩

omit [CableKit] [StandardLaw] in
lemma second : Seated b N x fast :=
  ⟨r.illumination.good,r.illumination.late N,r.acct⟩

end Reunion


omit [Serre.Available] [CableKit] in
lemma Wave.OK.seated_stop (hw : w.OK U) (hf : w.Fits b) (hr : RUp R q₀) (N) :
    ∀ᶠ i in U.f, Seated b N (w.flash i MainIdx) (w.stopPad R b i) :=
  (hw.flash hf mainU N).mono fun i hi => ⟨hi.1, hi.2, hw.stopPad hf hr i⟩

omit [Serre.Available] [CableKit] in
lemma Wave.OK.seated_cup (hw : w.OK U) (hf : w.Fits b) (hr : RUp R q₀) (hb : b.Short) (N) :
    Seated b N w.cup.glow (w.cupPad R U b) :=
  let hx := hw.cup.glow hb
  ⟨hx,hx.late rfl N,hw.cupPad hf hr⟩

lemma table_reunion
    {field : J → Donor K} {ws : ∀ j, Wave g s q (field j) I}
    (hw : ∀ j, (ws j).OK U) (hf : ∀ j, (ws j).Fits b)
    (hu : u.Open g.S₀) (hr : RUp R q₀) (hg : GUp G q₀ s)
    (hb : b.Short) (hq : q.p ∉ g.S₀)
    (V : UFrame J) {Δ : Type} (D : UFrame Δ) :
    Reunion b u (timing ws Δ).glow
      (tableBranch U V D) (timing ws Δ).wind
      (tableSlow U V D u b ws) (tableFast R U V D b ws) :=
  ⟨tableSlow_journey hw hu hr hg hb hq V D,tableFast_apt hw hf hr V D,roll_le_table U V D⟩


lemma Wave.OK.lab_reunion (hw : w.OK U) (hf : w.Fits b)
    (he : e.OK T u₀ u) (inc : g.S₀ ⊆ T) (hu₀ : u₀.Open g.S₀) (hu : u.Open T)
    (hr : RUp R q₀) (hg₀ : GUp G₀ q₀ s) (hg : GUp G q₀ s)
    (hb : b.Short) (hq : q.p ∉ g.S₀) (hp : p.p ∉ T) :
    Reunion b u₀ w.lab.glow
      (labBranch U) w.lab.sked.wind (w.labSlow U e u b) (w.labFast R U b) :=
  ⟨hw.labSlow_journey he inc hu₀ hu hr hg₀ hg hb hq hp,
   hw.labFast hf hr,roll_le_lab U⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
