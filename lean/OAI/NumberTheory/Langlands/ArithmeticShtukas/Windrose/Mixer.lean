module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Broker
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Clears

/-!
# Mixer geometry

One Era lot on a Pilot, with paired (collimated) palettes x,y
and clearance agency priced high and broad at this lot.
Goal at this geometry: verify the pairing score (scaled
by a spark-independent constant) on all requested translates
of the orbit generator. This uses an auxiliary short spark,
also inside the lot, at lag zero and suitable
for row activation.

* Mixer minimals: geometric license for the Era placement.
* At mixer appointments: Era pad at this fair, may
  hold unary exercises for both slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Aero Supply Pair Gig

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable (g K) in
structure Mixer where
  q : Pole g K
  p : Pole g K
  b : Spark g
  a : Pilot q p
  w : Coord g
  t : Fare g

namespace Mixer
variable (m : Mixer g K)

abbrev v := m.a.v

structure Fit (pr : Regional.Price g K) : Prop where
  valid : m.a.Valid m.b
  land : lot m.b m.a m.w
  copies : Nonempty m.w.Collimation
  ok : m.t.OK m.v pr m.w
  fine : m.t.Fine (fun _ : m.w.lhs => 1) (fun _ => 1)

abbrev pass := m.t.pass m.v
abbrev hue := pigment m.v m.w
abbrev ramp := m.w.xy.ramp MainIdx
abbrev county := region m.v []

theorem possible {q p : Pole g K} {a : Pilot q p} {b : Spark g} {w : Coord g}
    (v : a.Valid b) (l : lot b a w) (c : w.Collimation)
    (pr : Regional.Price g K) :
    ∃ t, (Mixer.mk q p b a w t).Fit pr :=
  let ⟨_,ok,_,fine⟩ := Fare.cofinalFine l pr 0 (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  ⟨_,v,l,⟨c⟩,ok,fine⟩

namespace Fit
variable {m} {pr : Regional.Price g K} (f : m.Fit pr)

abbrev sign := f.land.sign

theorem hot : m.pass.Hot pr mainU m.county m.ramp f.sign m.hue :=
  f.ok.hot f.land (lot.on f.land f.valid)

theorem red : m.pass.Red mainU m.ramp f.sign m.hue 1 1 :=
  let ⟨c⟩ := f.copies
  f.fine.red f.land c fun _ => rfl

end Fit

variable (A : Air g K)

abbrev scope (i : A.Pad) := Profile.clear m.v m.t [] i

abbrev trial (i jx jy : A.Pad) :=
  License A.gov m.b m.a m.w i jx jy

structure Stationed (pr : Regional.Price g K) (i : A.Pad) : Prop extends m.Fit pr where
  mast : Mast A.gov m.v m.w i

variable {m A} {pr : Regional.Price g K} {i : A.Pad}

lemma Stationed.ready (s : m.Stationed A pr i) :
    (m.scope A i).Ready pr m.b m.a m.w :=
  Profile.clears_plain s.valid s.ok s.land s.mast

end Mixer

/-!
## XR wages

At the two slots, front=x (trial wage of p from shelf),
back=y (generator wage of q). Paychecks carried to bare stations
at mixer pad.
-/
namespace Mixer
variable [Serre.Available.{0}] {A : Air g K}
    {X Y : Galaxy g K} (m : Mixer g K)

abbrev claim (f : A.Feed X) (i j : A.Pad) (z : (m.p.orbit X).V) :=
  f.wide m.p m.v m.w.x m.w.xy i j z

abbrev make (f : A.Feed Y) (i j : A.Pad) :=
  f.wide m.q m.v m.w.y m.w.xy i j (m.q.orbit Y).z

end Mixer
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
