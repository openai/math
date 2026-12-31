module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cases
public import OAI.NumberTheory.Langlands.UFrame.Cascade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Wind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Open limit conditions pass to inner frames

The color conditions descend even when lags need not remain unbounded.
For flight the lag-escape conditions are after branching, and so descend
too (at the corresponding branched inner frames).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {L : Type} {R : UFrame L} {W : L → UFrame I}
variable {s : Stage g.d.N} {t : I → g.clock.Color}

lemma Config.Packet.cascade (h : g.Packet s U.f t) (c : R.Cascade U W) :
    ∀ᶠ i in R.f, g.Packet s (W i).f t := by
  obtain ⟨_, ht, hp⟩ := h
  exact c.open_limit ht hp.eventually

lemma AbsPlan.Color.cascade {p : AbsPlan g K} (h : p.Color U t) (c : R.Cascade U W) :
    ∀ᶠ i in R.f, p.Color (W i) t := by
  obtain ⟨x, ht, he⟩ := h
  exact (c he).mono fun _ e => ⟨x, ht, e⟩

lemma LongVisit.Color.cascade {v : LongVisit g K I} (h : v.Color U t) (c : R.Cascade U W) :
    ∀ᶠ i in R.f, v.Color (W i) t := by
  obtain ⟨_, hp, ht⟩ := h
  filter_upwards [c.open_limit ht hp.eventually]
  rintro _ ⟨x, hx, hx'⟩
  exact ⟨x, hx', hx⟩

lemma LongPlan.Color.cascade {p : LongPlan g K I} (h : p.Color U t) (c : R.Cascade U W) :
    ∀ᶠ i in R.f, p.Color (W i) t := by
  exact (eventually_all_finite p.visits.finite_toSet).mpr fun _ hv => (h _ hv).cascade c

lemma County.Color.cascade {p : County g K I} (h : p.Color U t) (c : R.Cascade U W) :
    ∀ᶠ i in R.f, p.Color (W i) t := by
  cases p with
  | absolute p => exact AbsPlan.Color.cascade h c
  | long p => exact LongPlan.Color.cascade h c

lemma Variegated.cascade {Leg : Type} {d : ClockData Leg}
    {P : (I → d.Color) → Prop} {Q : L → (I → d.Color) → Prop}
    {x : Ramp d I} (h : Variegated P x)
    (hQ : ∀ t, P t → ∀ᶠ i in R.f, Q i t) :
    ∀ᶠ i in R.f, Variegated (Q i) x := by
  have h' : ∀ᶠ i in R.f, x.All (Q i) :=
    (eventually_all_finite x.shape.finite_toSet).mpr fun _ ha => hQ _ (h.all _ ha)
  exact h'.mono fun _ hi => ⟨h.nonempty, hi⟩

variable {x : Ramp g.clock I}

lemma Variegated.cascade_packet (h : g.Variegated s U x) (c : R.Cascade U W) :
    ∀ᶠ i in R.f, g.Variegated s (W i) x :=
  h.cascade fun _ ht => ht.cascade c

lemma Variegated.cascade_county {p : County g K I} (h : Variegated (p.Color U) x)
    (c : R.Cascade U W) :
    ∀ᶠ i in R.f, Variegated (p.Color (W i)) x :=
  h.cascade fun _ ht => ht.cascade c

namespace Config

omit [Evaluators K] in
lemma Weave.cascade {h} (hh : g.Weave s U (K := K) h) (c : R.Cascade U W) :
    ∀ᶠ i in R.f, g.Weave s (W i) h := by
  filter_upwards [c hh.stabilizes, c.limit hh.lim] with i hs hl
  exact ⟨hs, hl⟩

variable {S : Finset Nat.Primes} {b : U.Branch V} {h : J → s.Packet → TimeGroup K}

omit [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K] in
lemma Weft.cascade {t'} (hw : g.Weft s b h t t') (c : R.Cascade U W) :
    ∀ᶠ i in R.f, g.Weft s (b.restage (W i)) h t t' := c hw

lemma Buffets.cascade {x} (hh : g.Buffets S s b h x) (c : R.Cascade U W) :
    ∀ᶠ i in R.f, g.Buffets S s (b.restage (W i)) h x := by
  obtain ⟨e, he⟩ := hh.offset
  filter_upwards [c hh.ok, c he] with i ho he
  exact ⟨hh.prime, ho, e, he⟩

variable {p : LongPlan g K J}

lemma Flight.cascade (hh : g.Flight S s b h p) (c : R.Cascade U W) :
    ∀ᶠ i in R.f, g.Flight S s (b.restage (W i)) h p := by
  have hv : ∀ᶠ i in R.f, ∀ v ∈ p.visits, ∃ x, x.visit = v ∧
      g.Buffets S s (b.restage (W i)) h x := by
    refine (eventually_all_finite p.visits.finite_toSet).mpr ?_
    intro _ hv
    obtain ⟨x, rfl, hx⟩ := hh.visits _ hv
    exact (hx.cascade c).mono fun _ hi => ⟨x, rfl, hi⟩
  filter_upwards [hv, c.after b hh.stabilizes] with i vi si
  exact ⟨si, vi⟩

lemma Buffets.visit {x} (hh : g.Buffets S s b h x) : x.visit.OK V where
  good := hh.ok.exists.choose_spec.visit.good
  tendsto a := b.limits (hh.ok.mono fun _ hi => hi.visit.tendsto a)
  mono := b.eventually_iff.mpr (hh.ok.mono fun _ hi => hi.visit.mono)
  restores := b.eventually_iff.mpr (hh.ok.mono fun _ hi => hi.visit.restores)

lemma Flight.cascade_ok (hh : g.Flight S s b h p) (c : R.Cascade U W) (hp : p.OK V) :
    ∀ᶠ i in R.f, p.OK (b.after (W i)) := by
  have hr : ∀ᶠ i in R.f, ∀ v ∈ p.visits, ∃ z,
      Tendsto (p.r - v.lag) (b.after (W i)).f (𝓝 z) :=
    (eventually_all_finite p.visits.finite_toSet).mpr fun _ hv =>
      (c.after b).limit (hp.ref _ hv)
  filter_upwards [hh.cascade c, hr] with i hi hr
  refine ⟨?_, hp.ne, hp.few, hp.distinct, hp.split, hr⟩
  intro _ hv
  obtain ⟨_, rfl, hx⟩ := hi.visits _ hv
  exact hx.visit

lemma Flight.cascade_eligible (hh : g.Flight S s b h p) (c : R.Cascade U W)
    {y} (hy : (County.long p).Eligible V y) :
    ∀ᶠ i in R.f, (County.long p).Eligible (b.after (W i)) y := by
  filter_upwards [hh.cascade_ok c hy.ok, hy.toVariegated.cascade_county (c.after b)]
    with i hp hy
  exact ⟨hy, hp⟩

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
