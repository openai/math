module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Twin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.PathSpark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags.FreshLag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Flyable
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Scheduling a flight

Telemetry uses one exact visit at a fixed split donor `q` (left lander)
and a **motion from another donor** (right lander) very close to
its motion. `Sked` schedules a flight with the left itinerary and
the right motion. It only records the donor `q`; one can aggregate
schedules even with the right donor varying, dropping that visit.

`Sked` provides the full twin palette (both slot shapes sharing colors).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

structure Sked (g : Config F) (s : Stage g.d.N) (q : Donor K) (I : Type) where
  k : I → s.Packet → ℤ
  wind : I → s.Packet → TimeGroup K

namespace Sked
variable (x : Sked g s q I)

def l : Lander g K s I := ⟨q, x.k⟩
abbrev visit := x.l.visit
def solo := LongPlan.solo x.l.lag x.visit

/-- Palette of both twin slots. -/
def pal (b : Spark g) : Ramp g.clock I := b.bothSpin x.l.lag

@[simp] lemma pal_shape (b) : (x.pal b).shape = b.union := rfl

lemma color (b a i) : (x.pal b).colors i a =
    g.clock.shift (x.l.lag i) (b.colors a) := b.atTurn_colors ..

structure OK (U : UFrame I) : Prop where
  land : x.l.OK U
  stabilizes : ∀ᶠ i in U.f, g.Stabilizes s (x.wind i)
  near : Tendsto (fun i => x.wind i * (x.l.motion i)⁻¹) U.f (𝓝 1)

/-- Schedule ready after a year branch (at the node and after every year). -/
structure Ready {J : Type} {V : UFrame J} (f : V.Branch U) : Prop where
  ok : x.OK U
  each (j) : x.OK (f.over j)

def map (f : J → I) : Sked g s q J := ⟨x.k ∘ f, x.wind ∘ f⟩

variable {x} {b : Spark g} {f : V.Branch U}

lemma OK.map (h : x.OK U) (r : V.Reindex U) : (x.map r).OK V :=
  ⟨h.land.map r, r.tendsto.eventually h.stabilizes, h.near.comp r.tendsto⟩

lemma OK.ready {Z : Type} {W : UFrame Z} {k : W.Branch V} (h : x.OK U)
    (r : V.Reindex U) (hr : ∀ z, Tendsto r (k.over z).f U.f) :
    (x.map r).Ready k :=
  ⟨h.map r, fun z => h.map ⟨r, hr z⟩⟩

lemma Ready.fresh (h : x.Ready f) : Lags.Fresh f x.k :=
  fun j => (h.each j).land.escapes

lemma Ready.near (h : x.Ready f) : g.WindNear s f x.wind x.l.motion :=
  .of_forall fun j => (h.each j).near

lemma Ready.buffets (h : x.Ready f) (hq : q.p ∉ S) :
    g.Buffets S s f x.wind x.l :=
  ⟨hq, .of_forall fun j => (h.each j).land, 1, h.near⟩

lemma Ready.fly (h : x.Ready f) (hq : q.p ∉ S) :
    g.Flyable S s f x.wind :=
  ⟨h.ok.stabilizes, _, h.buffets hq⟩

lemma OK.solo (h : x.OK U) : x.solo.OK U :=
  LongPlan.solo_ok h.land.visit ⟨0, tendsto_const_nhds.congr fun i => by
    change 0 = x.l.lag i - x.l.lag i
    simp⟩

lemma Ready.flight (h : x.Ready f) (hq : q.p ∉ S) :
    g.Flight S s f x.wind x.solo where
  stabilizes := h.ok.stabilizes
  visits _ hv := ⟨x.l, (List.mem_singleton.mp hv).symm, h.buffets hq⟩

lemma Ready.twine (h : x.Ready f) (b : Spark g) : g.Twine s f x.wind (b.both J) (x.pal b) where
  shape := rfl
  weft a _ := h.near.symm.weft <| .of_forall fun _ =>
    tendsto_const_nhds.congr fun i => by
      change 0 = (x.pal b).colors i a - g.clock.shift (g.lag s (x.l.motion i)) (b.colors a)
      rw [x.color, x.l.lag_motion, sub_self]

lemma Ready.twine_one (h : x.Ready f) (b : Spark g) :
    g.Twine s f x.wind (b.ramp J) (b.spin U x.l.lag).toRamp where
  shape := rfl
  weft a _ := h.near.symm.weft <| .of_forall fun _ =>
    tendsto_const_nhds.congr fun i => by
      change 0 = (b.spin U x.l.lag).colors i a -
        g.clock.shift (g.lag s (x.l.motion i)) (b.colors a)
      rw [b.spin_colors, b.atTurn_colors, x.l.lag_motion, sub_self]

lemma OK.solo_eligible (h : x.OK U) (hb : b.Short) :
    (County.long x.solo).Eligible U (x.pal b) where
  ok := h.solo
  nonempty := b.union_nonempty
  all a _ := LongPlan.solo_color.mpr <|
    (x.l.primary_color U (hb.short a)).congr (.of_forall fun i => (x.color b a i).symm)

lemma foldRamp (x : Sked g s q I) (b) :
    x.visit.foldRamp (x.pal b) = b.both I := by
  refine Ramp.ext rfl ?_
  funext i a
  change g.clock.shift (-x.l.lag i) ((x.pal b).colors i a) = b.colors a
  rw [x.color]
  exact g.clock.shift_neg_shift ..

lemma variegated (hb : b.Short) : g.Variegated s U (b.both I) :=
  ⟨b.union_nonempty, fun a _ => hb.packet U s a⟩

lemma straight_eligible (hb : b.Short) (hq : q.p ∉ S) :
    (Excursion.straight g s I q).Eligible S U (b.both I) where
  ok := Excursion.straight_ok hq
  nonempty := b.union_nonempty
  all a _ := Excursion.straight_color.mpr
    ⟨b.colors a, tendsto_const_nhds,
      (hb.short a).range.mono (Lists.half_le_log q.p.property.one_lt)⟩

lemma exposure {k : I → s.Packet → ℤ} (hk : Lags.Fresh f k)
    (hb : b.Short) (hq : q.p ∉ S) :
    (Excursion.straight g s J q).Exposure S f k (b.both J) (b.both I) where
  eligible := straight_eligible hb hq
  escapes := .of_forall hk
  redo := by
    simp only [Excursion.hues, Excursion.straight, Config.relagRamp_one]
    exact ⟨rfl, fun a _ => .of_forall fun _ =>
      tendsto_const_nhds (x := b.colors a)⟩

lemma drives (x : Sked g s q I) (f : V.Branch U) :
    (Excursion.straight g s J q).drives f x.k = x.l.motion :=
  funext fun _ => one_mul _

private lemma assemble (x : Sked g s q I) (V : UFrame J) (v : J → UFrame I)
    (hv : ∀ P : I → Prop, (∀ᶠ j in V.f, ∀ᶠ i in (v j).f, P i) → ∀ᶠ i in U.f, P i)
    (h : ∀ j, x.OK (v j)) : x.OK U where
  land := {
    visit := {
      good := (h (Classical.choice V.nonempty)).land.visit.good
      tendsto a _ hz := hv _ (.of_forall fun j => (h j).land.visit.tendsto a hz)
      mono := hv _ (.of_forall fun j => (h j).land.visit.mono)
      restores := hv _ (.of_forall fun j => (h j).land.visit.restores)
    }
    escapes := {
      high a _ hz := hv _ (.of_forall fun j => (h j).land.escapes.high a hz)
      sep _ _ e _ hz := hv _ (.of_forall fun j => (h j).land.escapes.sep e hz)
    }
  }
  stabilizes := hv _ (.of_forall fun j => (h j).stabilizes)
  near _ hz := hv _ (.of_forall fun j => (h j).near hz)

lemma Ready.of_each (h : ∀ j, x.OK (f.over j)) : x.Ready f :=
  ⟨x.assemble V f.over (fun _ => f.eventually_iff.mpr) h, h⟩

lemma Ready.before {Z : Type} {W : UFrame Z} (h : x.Ready f) (k : W.Branch V) :
    x.Ready (k.trans f) where
  ok := h.ok
  each z := x.assemble (k.over z) f.over (fun _ => (k.eventually_trans_iff f).mpr) h.each

variable {M : J → Type}

def pack (xs : ∀ j, Sked g s q (M j)) : Sked g s q (Σ j, M j) :=
  ⟨fun i => (xs i.1).k i.2, fun i => (xs i.1).wind i.2⟩

lemma pack_ready {w : ∀ j, UFrame (M j)} (V : UFrame J) {xs : ∀ j, Sked g s q (M j)}
    (h : ∀ j, (xs j).OK (w j)) : (pack xs).Ready (.left V w) := by
  apply Ready.of_each
  intro j
  refine ⟨⟨⟨(h j).land.visit.good, fun a _ hz => (h j).land.visit.tendsto a hz,
    (h j).land.visit.mono, (h j).land.visit.restores⟩, ?_⟩,
    (h j).stabilizes, fun _ hz => (h j).near hz⟩
  exact ⟨fun a _ hz => (h j).land.escapes.high a hz, fun _ _ e _ hz =>
    (h j).land.escapes.sep e hz⟩

end Sked
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
