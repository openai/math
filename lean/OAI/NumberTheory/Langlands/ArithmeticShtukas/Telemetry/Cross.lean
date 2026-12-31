module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Fast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Straight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Open.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Clear to cross

Station eligibility at both ends and admission at rate one, for the
whole palette (thus also for readings of any nonempty subface).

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


/-- Eligibility over the whole palette. -/
structure Green {S : Theme I} {T : Theme J} {x : Years L S} {y : Years L T}
    {f : U.Branch V} (k : Shift x f y) (r : x.Buttons) (s : y.Buttons) (d : ℕ → ℕ)
    (A : S.Patch) (B : T.Patch) (H : Face) : Prop where
  left : x.Dawn U r d A H
  right : y.Dawn V s d B H
  ignited : k.Ignited r s
  goes : k.Goes A B H (fun _ => 1)

namespace Green

variable {S : Theme I} {T : Theme J} {x : Years L S} {y : Years L T}
    {f : U.Branch V} {k : Shift x f y} {r : x.Buttons} {s : y.Buttons} {d : ℕ → ℕ}
    {A : S.Patch} {B : T.Patch} {H E : Face} (h : Green k r s d A B H)
    {i : S.Pad U}


omit [Serre.Available] in
private lemma on_ramp (f : U.Branch V) (hi : A.Apt E H i) : OnRamp f ⊤ ⊤ A E H i :=
  let t : i.tempo.Valid := hi.in_time
  ⟨hi, t.play _⟩

include h

lemma crossing (hne : E.Nonempty) (he : E ⊆ H) :
    k.Crossing ⊤ ⊤ r s d A B E H (fun _ => 1) :=
  ⟨⟨h.left.sunrise _,hne,he⟩,⟨h.right.sunrise _,hne,he⟩,
    h.ignited,h.goes.lets _ _⟩

lemma boards [CableKit] (hi : A.Apt H H i) : k.Boarded B i (k.board B i) :=
  (h.crossing h.left.nonempty le_rfl).board hi

omit h in
lemma arrives (hi : A.Apt H H i) {n} (hn : k.Boarded B i n) :
    B.Apt H H (i.roll f n) :=
  hn.fits (on_ramp _ hi)

lemma air (hne : E.Nonempty) (he : E ⊆ H) (hi : A.Apt H H i)
    {n} (hn : k.Boarded B i n) : k.Air r s d E i.data n 1 :=
  (h.crossing hne he).air (on_ramp _ (Theme.Patch.fits (β := ⊤)
    ⟨he.trans hi.pal.1,hi.pal.2⟩ hi.in_time hi.works)) hn

end Green

variable {u : Traffic R G s} {T : Finset Nat.Primes}
    {q₀ : Fuel} {b : Spark g}

abbrev GreenRide (b : Spark g) (u : Traffic R G s)
    (f : V.Branch U) (h : I → s.Packet → TimeGroup K)
    (c : County g K I) (x : Ramp g.clock I) :=
  Green (u.fly f h) (G.coupon J) (R.coupon I) g.dimensions
    (G.gPatch (b.both J)) (R.rPatch c x) b.union

private lemma green
    (hu : u.Open T) (hr : RUp R q₀) (hg : GUp G q₀ s) (hb : b.Short)
    {f : V.Branch U} {h : I → s.Packet → TimeGroup K} {x} {c}
    (hs : x.shape = b.union) (hf : g.Flyable T s f h) (hfl : g.Flight T s f h c)
    (ht : g.Twine s f h (b.both J) x) (hd : g.DriftTo s U h c.r 0)
    (he : (County.long c).Eligible U x) :
    GreenRide b u f h (.long c) x where
  left := hg.dawn (Sked.variegated hb)
  right := hs ▸ hr.dawn he
  ignited := hu.flying hf
  goes := by
    have H := hu.fly hfl ht hd (Sked.variegated hb) he
    have e : slotScale (g.clock.vol 0) = fun _ => 1 := by
      funext a; simp [slotScale_one]
    rwa [e] at H


lemma Afterglow.Illumination.green
    {x : Afterglow g s q I} {f : V.Branch U} {h : I → s.Packet → TimeGroup K}
    (z : x.Illumination b f h)
    (hu : u.Open g.S₀) (hr : RUp R q₀) (hg : GUp G q₀ s)
    (hb : b.Short) (hq : q.p ∉ g.S₀) :
    GreenRide b u f h x.land (x.pal b) := by
  obtain ⟨_,e,hfl⟩ := z.carries
  rw [e]
  exact Telemetry.green hu hr hg hb rfl (z.fly hq) hfl z.twine
    (by have d := z.drift; rw [e] at d; exact d) (e ▸ z.good.eligible)

lemma Wave.Ready.green_one {w : Wave g s q p I} {f : V.Branch U}
    (z : w.Ready f) (hu : u.Open T) (hr : RUp R q₀) (hg : GUp G q₀ s)
    (hb : b.Short) (hp : p.p ∉ T) :
    GreenRide b u f w.sked.wind (.long w.one) (w.glow.pal b) :=
  Telemetry.green hu hr hg hb rfl ⟨z.ok.sked.stabilizes, _, z.soars hp⟩
    (z.one_flight hp) (z.sked.twine b) z.ok.sked.drift (z.ok.one_eligible hb)


/-- A green crossing with lifted pad. -/
structure Leg {S : Theme I} {T : Theme J} {x : Years L S} {y : Years L T}
    {f : U.Branch V} (k : Shift x f y) (r : x.Buttons) (s : y.Buttons) (d : ℕ → ℕ)
    (A : S.Patch) (B : T.Patch) (H : Face) (i : S.Pad U) (j : T.Pad V) : Prop
    extends Green k r s d A B H where
  departs : A.Apt H H i
  roll : j = i.roll f j.data
  boarded : k.Boarded B i j.data

section
variable {S : Theme I} {T' : Theme J} {x : Years L S} {y : Years L T'}
    {f : U.Branch V} {k : Shift x f y} {r : x.Buttons} {s : y.Buttons} {d : ℕ → ℕ}
    {A : S.Patch} {B : T'.Patch} {H E : Face} {i : S.Pad U} {j : T'.Pad V}

lemma Leg.arrival (h : Leg k r s d A B H i j) :
    B.Apt H H j := by
  rw [h.roll]
  exact Green.arrives h.departs h.boarded

lemma Leg.air (h : Leg k r s d A B H i j) (hne : E.Nonempty) (he : E ⊆ H) :
    k.Air r s d E i.data j.data 1 :=
  h.toGreen.air hne he h.departs h.boarded

lemma Green.leg [CableKit] (h : Green k r s d A B H) (hi : A.Apt H H i) :
    Leg k r s d A B H i (i.roll f (k.board B i)) :=
  ⟨h,hi,rfl,h.boards hi⟩

end


/-- A pressed leg from the foyer to an afterglow. -/
structure Journey (b : Spark g) (u : Traffic R G s)
    (x : Afterglow g s q I)
    (f : mainU.Branch U) (h : I → s.Packet → TimeGroup K)
    (i : R.Pad U) : Prop where
  illumination : x.Illumination b f h
  leg :
    Leg (u.fly f h) (G.coupon _) (R.coupon _) g.dimensions
      (G.gPatch (b.both _)) (R.rPatch x.land (x.pal b)) b.union
      (foyer G b) i

variable [StandardLaw] [CableKit]

lemma tableSlow_journey
    {field : J → Donor K} {ws : ∀ j, Wave g s q (field j) I}
    (hw : ∀ j, (ws j).OK U)
    (hu : u.Open g.S₀) (hr : RUp R q₀) (hg : GUp G q₀ s)
    (hb : b.Short) (hq : q.p ∉ g.S₀)
    (V : UFrame J) {Δ : Type} (D : UFrame Δ) :
    Journey b u (timing ws Δ).glow
      (tableBranch U V D) (timing ws Δ).wind (tableSlow U V D u b ws) :=
  let z := (timing_ready ws V D hw).illumination hb hq
  ⟨z,(z.green hu hr hg hb hq).leg (foyer_apt hg hb)⟩

variable {u₀ : Traffic R G₀ s} {e : Upgrade G₀ G}


lemma Upgrade.OK.leg (he : e.OK T u₀ u) (hg₀ : GUp G₀ q₀ s) (hg : GUp G q₀ s)
    (hb : b.Short) :
    Leg e.shift (G₀.coupon _) (G.coupon _) g.dimensions
      (G₀.gPatch (b.both _)) (G.gPatch (b.both _)) b.union
      (foyer G₀ b) (e.dais b) := by
  apply Green.leg _ (foyer_apt hg₀ hb)
  exact ⟨hg₀.dawn (Sked.variegated hb),hg.dawn (Sked.variegated hb),
    he.ignited _,he.goes _ (Sked.variegated hb)⟩

lemma Wave.OK.labSlow_leg
    {w : Wave g s q p I} (hw : w.OK U)
    (he : e.OK T u₀ u) (hu : u.Open T)
    (hr : RUp R q₀) (hg₀ : GUp G₀ q₀ s) (hg : GUp G q₀ s)
    (hb : b.Short) (hp : p.p ∉ T) :
    Leg (w.labShift U u) (G.coupon _) (R.coupon _) g.dimensions
      (G.gPatch (b.both _)) (R.rPatch (.long w.lab.one) (w.lab.glow.pal b)) b.union
      (e.dais b) (w.labSlow U e u b) :=
  (hw.lab.green_one hu hr hg hb hp).leg (he.leg hg₀ hg hb).arrival

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

