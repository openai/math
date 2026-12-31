module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pole
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tablet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Glade
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Spark

/-!
# The main appointment parameters
The colours are exact twins. There is one low tariff at
the primary donor; the strictness conditions and weather
on the pair are available even at the secondary donors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {p : Donor K} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}


open Clearance Supply Latitude

variable (g K) in
structure Backdrop where
  pole : Aero.Pole g K
  b : Spark g
  D : Domain g.clock
  card : TariffCard
  short : b.Short
  ordered : Ordered D card
  strict (p : Nat.Primes) : D.Strict p g.d.order
  mild : Mild D b.union b.colors
  left : Lush D b.face b.colors 1
  right : Lush D b.twin.face b.colors 1

namespace Backdrop
variable (α : Backdrop g K)

abbrev q : Donor K := α.pole.d
abbrev thermo := α.b.thermo α.card

abbrev Adequate (price : Donor K → Domain g.clock → ℝ) :=
  price α.q α.D ≤ α.card.g

theorem issue (price : Donor K → Domain g.clock → ℝ)
    (pole : Aero.Pole g K) (b : Spark g) (hb : b.Short) :
    ∃ α : Backdrop g K, α.pole = pole ∧ α.b = b ∧ α.Adequate price := by
  obtain ⟨D,hD,st,mi,x,y⟩ :=
    Latitude.spark (hx := 1) (hy := 1) hb (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  obtain ⟨t,ord,le⟩ := Ordered.after hD (price pole.d D)
  exact ⟨⟨pole,b,D,t,hb,ord,st,mi,x,y⟩,rfl,rfl,le⟩


lemma narrow : α.D.σ ≤ 1 := by
  simpa using α.left.now.base ⟨α.b.hub,α.b.hub_mem⟩

lemma g_lt_C : α.card.g < α.card.C := by
  simpa using α.ordered.wide_rat (x := 1) (by simpa using α.narrow)

lemma ready : α.thermo.Ready (fun _ => g.clock.totalDim) :=
  α.b.thermo_ready α.ordered.g_pos α.g_lt_C



open Gig Regional

abbrev sign : Regional.Sign := ⟨α.b.duo,α.b.pin,α.b.twin.pin⟩

variable {price : Regional.Price g K}

/-- The appointment centered on the primary pole. -/
abbrev glade : Glade g K := ⟨α.q,α.D,α.card,α.card.g⟩

lemma glade_primary : α.glade.Primary := rfl

lemma glade_hot (pay : α.Adequate price) :
    α.glade.Hot price g.S₀ s U (α.b.both I) α.sign α.b.colors where
  eligible := Sked.straight_eligible α.short α.pole.good
  paints a _ := tendsto_const_nhds (x := α.b.colors a)
  hubs := .of_forall fun _ =>
    α.b.colors_hub.trans α.b.twin.colors_hub.symm
  rational := α.short.rat α.b.hub
  pair := α.b.duo_good
  subset := Finset.Subset.refl _
  strict := α.strict _
  mild := α.mild
  ordered := α.ordered
  cost := pay
  lo := le_rfl

lemma glade_red :
    α.glade.Red U (α.b.both I) α.sign α.b.colors 1 1 where
  copies := ⟨α.b.again, fun _ => rfl, .of_forall fun _ a => (α.b.again_colors a).symm⟩
  left := α.left
  right := α.right

abbrev pass (v : LongVisit g K I) (hi : ℝ) : Pass g K I :=
  ⟨v,0,α.D,α.card,hi⟩

variable {v : LongVisit g K I} {hi : ℝ}

lemma fold : (α.pass v hi).fold α.b.colors = α.b.colors := by
  funext a
  exact g.clock.shift_zero _

lemma range (p : Donor K) (a) : g.d.Range g.clock p.P (α.b.colors a) :=
  (α.short.short a).range.mono (Lists.half_le_log p.p.property.one_lt)


variable {x : Afterglow g s α.q I}

lemma pass_hot
    (sh : Shot U x.land (x.pal α.b) α.b.tablet v 0)
    (price_le : price v.d α.D ≤ hi) (hi_le : (α.card.g : ℝ) ≤ hi) :
    (α.pass v hi).Hot price U x.land (x.pal α.b) α.sign α.b.colors where
  shot := sh
  range a _ := by rw [α.fold]; exact α.range _ _
  pair := α.b.duo_good
  subset := Finset.Subset.refl _
  strict := α.strict _
  mild := by rw [α.fold]; exact α.mild
  ordered := α.ordered
  cost := price_le
  lo := hi_le

lemma pass_red :
    (α.pass v hi).Red U (x.pal α.b) α.sign α.b.colors 1 1 where
  copies :=
    ⟨α.b.again, fun _ => rfl, .of_forall fun i a =>
      ((α.b.atTurn (x.l.lag i)).again_colors a).symm⟩
  left := by rw [α.fold]; exact α.left
  right := by rw [α.fold]; exact α.right

/-- The pass on a regular appointment. -/
abbrev primary (x : Afterglow g s α.q I) := α.pass x.visit α.card.g

lemma primary_primary : (α.primary x).Primary := rfl

lemma primary_hot (pay : α.Adequate price) (good : x.Good U α.b) :
    (α.primary x).Hot price U x.land (x.pal α.b) α.sign α.b.colors :=
  α.pass_hot (good.shot α.short) pay le_rfl

lemma primary_red :
    (α.primary x).Red U (x.pal α.b) α.sign α.b.colors 1 1 := α.pass_red


variable {w : Wave g s α.q p I} (price)

/-- At the joint appointment, the additional sponsor may have a different high tariff. -/
abbrev secondary (w : Wave g s α.q p I) :=
  α.pass w.y.visit (max (price p α.D) (α.card.g : ℝ))

lemma secondary_hot (ok : w.OK U) :
    (α.secondary price w).Hot price U w.glow.land (w.glow.pal α.b) α.sign α.b.colors :=
  α.pass_hot (ok.shot_right α.short) (le_max_left _ _) (le_max_right _ _)

lemma secondary_red :
    (α.secondary price w).Red U (w.glow.pal α.b) α.sign α.b.colors 1 1 :=
  α.pass_red

-- reorientation

variable {price}


variable (d : Bool)

def side : Spark g :=
  { α.b with slot := cond d α.b.twin.slot α.b.slot }

abbrev pair : Stereo.Twin :=
  ⟨(α.side d).slot,(α.side (!d)).slot,(α.side d).face,(α.side (!d)).face⟩

abbrev flag : Regional.Sign :=
  ⟨α.pair d,(α.side d).pin,(α.side (!d)).pin⟩

def dial : Mountain.Thermo (α.pair d) :=
  ⟨(α.side d).beam, (α.side (!d)).beam,g.clock.totalDim,α.card⟩

lemma pair_face : (α.pair d).face = α.b.union := by
  cases d
  · rfl
  · exact Finset.union_comm α.b.twin.face α.b.face

lemma pair_good : (α.pair d).Good := by
  have xy := α.b.duo_good
  cases d
  · exact xy
  · exact ⟨xy.ne.symm, xy.right, xy.left⟩

lemma dial_ready : (α.dial d).Ready (fun _ => g.clock.totalDim) where
  twin := α.pair_good d
  x := (α.side d).beam_pos
  y := (α.side (!d)).beam_pos
  dx := (α.side d).light_eq
  dy := (α.side (!d)).light_eq
  g := α.ready.g
  C := α.ready.C
  cash := α.ready.cash

lemma side_sub : (α.side d).face ⊆ α.b.union := by
  cases d
  · exact α.b.sub_union
  · exact α.b.twin_sub_union


lemma side_lush : Lush α.D (α.side d).face α.b.colors 1 := by
  cases d
  · exact α.left
  · exact α.right

lemma glade_flag (pay : α.Adequate price) :
    α.glade.Hot price g.S₀ s U (α.b.both I) (α.flag d) α.b.colors := by
  have xy := α.glade_hot (s := s) (U := U) pay
  exact {
    eligible := xy.eligible
    paints := xy.paints
    hubs := .of_forall fun _ => rfl
    rational := xy.rational
    pair := α.pair_good d
    subset := show (α.pair d).face ⊆ α.b.union by rw [α.pair_face]
    strict := xy.strict
    mild := show Mild _ (α.pair d).face _ by rw [α.pair_face]; exact α.mild
    ordered := α.ordered
    cost := pay
    lo := le_rfl }

lemma glade_red_flag :
    α.glade.Red U (α.b.both I) (α.flag d) α.b.colors 1 1 := by
  cases d
  · exact α.glade_red
  · exact ⟨⟨α.b.again.symm,fun _ => rfl,.of_forall fun _ _ => rfl⟩,α.right,α.left⟩

lemma red_flag :
    (α.pass v hi).Red U (x.pal α.b) (α.flag d) α.b.colors 1 1 := by
  cases d
  · exact α.pass_red
  · exact
      ⟨⟨α.b.again.symm, fun _ => rfl,.of_forall fun _ _ => rfl⟩,
       by rw [α.fold]; exact α.right,
       by rw [α.fold]; exact α.left⟩


lemma hot_flag
    (h : (α.pass v hi).Hot price U x.land (x.pal α.b) α.sign α.b.colors) :
    (α.pass v hi).Hot price U x.land (x.pal α.b) (α.flag d) α.b.colors where
  shot :=
    { eligible := h.shot.eligible
      tunes :=
        { paints := h.shot.tunes.paints
          hubs := .of_forall fun _ => rfl
          xm := α.side_sub d (α.side d).pin.property
          ym := α.side_sub (!d) (α.side (!d)).pin.property }
      hosts := h.shot.hosts
      drift := h.shot.drift
      rational := h.shot.rational }
  range := h.range
  pair := α.pair_good d
  subset := show (α.pair d).face ⊆ α.b.union by rw [α.pair_face]
  strict := h.strict
  mild := show Mild _ (α.pair d).face _ by rw [α.pair_face]; exact h.mild
  ordered := h.ordered
  cost := h.cost
  lo := h.lo

end Backdrop
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

