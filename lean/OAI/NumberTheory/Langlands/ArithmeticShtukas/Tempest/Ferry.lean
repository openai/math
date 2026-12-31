module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Vertical

/-!
# Chamber ferries

Static pair of ships from a harbor; views vary. A ferry is a family of
legs at a branch; it specifies the corresponding active movement
entirely. The criterion `OK` is almost everywhere (the appropriate
criterion for composing shifts), but the more fine-grained pointwise
criteria from `Vertical` are available as well for uses where the
branch itself is being sampled.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter Diagonal
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
    {B : ChartBook S} {M : PackOn B K} {P Q : WireSys K} {σ : SpoolData K}

variable {I J L : Type} {U : UFrame I} {V : UFrame J} {W : UFrame L}

structure Ferry (x : Ship S P) (v : I → x.View) (y : Ship S P) (w : J → y.View) (_b : U.Branch V) where
  leg : ∀ i, Leg x (v i) y w

namespace Ferry

variable {x y z : Ship S P} {v : I → x.View} {w : J → y.View} {t : L → z.View}
    {b : U.Branch V} {c : V.Branch W}

def OK (f : Ferry x v y w b) : Prop :=
  ∀ᶠ i in U.f, (f.leg i).SelfSafe (b.over i)

def Triangle (f : Ferry x v y w b) (g : Ferry y w z t c) (k : Ferry x v z t (b.trans c)) : Prop :=
  ∀ᶠ i in U.f, Leg.Triangle (c.intoAfter (b.over i)) (f.leg i) g.leg (k.leg i)

end Ferry

namespace Harbor

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear K] (d : Harbor M P Q σ)

/-- Test-domain for chamber-wide authorizations. -/
inductive Crew : Ship S P → Prop
  | south : Crew d.south
  | north : Crew d.north
  | polar {L : Type} (A : UFrame L) : Crew (d.polar A)
  | vert : Crew d.vert

variable {N : Type} (A : UFrame N)
    (b : U.Branch V)
    (v : I → SpanWidth) (w : J → SpanWidth) (m : J → N)
    (ζ : J → d.s.I) (η : J → interval d.s (M := N))

@[instance_reducible]
def ferryRise : Ferry d.south (fun _ => ()) d.vert w b :=
  ⟨fun i => d.high (b.over i) w⟩

@[instance_reducible]
def ferryEddy : Ferry d.north (fun _ => ()) d.vert w b :=
  ⟨fun i => d.low (b.over i) w⟩

@[instance_reducible]
def ferryDrop : Ferry d.north (fun _ => ()) (d.polar A) (fun _ => ()) b :=
  ⟨fun i => d.enter A (b.over i)⟩

@[instance_reducible]
def ferryDive : Ferry (d.polar A) (fun _ => ()) d.vert w b :=
  ⟨fun i => d.sleet A (b.over i) w m⟩

@[instance_reducible]
def ferryPick : Ferry (d.polar A) (fun _ => ()) d.north (fun _ => ()) b :=
  ⟨fun i => d.land A (b.over i) η⟩

@[instance_reducible]
def ferrySpin : Ferry d.vert v d.vert w b :=
  ⟨fun i => d.again (b.over i) w (v i) ζ⟩

open scoped Topology

abbrev Up := ∀ᶠ i in U.f, Tendsto (rates w) (b.over i).f atTop
abbrev Thin := ∀ᶠ i in U.f, Tendsto (rates w) (b.over i).f (𝓝[>] 0)
abbrev Cold := ∀ᶠ i in U.f, Tendsto (rates w) (b.over i).f (𝓝[>] 0) ∧ Tendsto m (b.over i).f A.f
abbrev Caught := ∀ᶠ i in U.f, Tendsto η (b.over i).f (extent d.s A).f
abbrev Wrap :=
  ∀ᶠ i in U.f, Tendsto ζ (b.over i).f d.s.U.f ∧ ∀ᶠ j in (b.over i).f, (w j).val = (v i).val

variable {d A b v w m ζ η} (h : d.Ready)
include h

theorem okRise [RankQuotients.{0}] (hw : Up b w) :
    (d.ferryRise b w).OK :=
  hw.mono fun _ hi => high_safe h hi

theorem okEddy (hw : Thin b w) :
    (d.ferryEddy b w).OK :=
  hw.mono fun _ hi => low_safe h hi

theorem okDrop :
    (d.ferryDrop A b).OK :=
  .of_forall fun _ => enter_safe _ _ _ h

theorem okDive (hw : Cold A b w m) :
    (d.ferryDive A b w m).OK :=
  hw.mono fun _ hi => sleet_safe h hi.1 hi.2

theorem okPick (hw : d.Caught A b η) :
    (d.ferryPick A b η).OK :=
  hw.mono fun _ hi => land_safe h hi

theorem okSpin (hw : d.Wrap b v w ζ) :
    (d.ferrySpin b v w ζ).OK :=
  hw.mono fun _ hi => again_safe h hi.1 hi.2

variable {c : V.Branch W} {r : L → SpanWidth}

theorem drop_dive {n : L → N} :
    (d.ferryDrop A b).Triangle (d.ferryDive A c r n) (d.ferryEddy (b.trans c) r) :=
  .of_forall fun _ => enter_sleet h _ _ _

variable {a : L → d.s.I} (ha : d.Wrap c w r a)
include ha

theorem rise_spin :
    (d.ferryRise b w).Triangle (d.ferrySpin c w r a) (d.ferryRise (b.trans c) r) :=
  (b.eventually_iff.mp ha).mono fun _ hi => high_again h _ hi

theorem eddy_spin :
    (d.ferryEddy b w).Triangle (d.ferrySpin c w r a) (d.ferryEddy (b.trans c) r) :=
  (b.eventually_iff.mp ha).mono fun _ hi => low_again h _ hi

end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
