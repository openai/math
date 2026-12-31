module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Spring
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Sky.Flying
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big

/-!
# Itinerary

Geometry input, from a valid pilot with a `Stop`. Small and big
appointments of XP; alias the faces and donors we need to reuse.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open LatticeModifications Windrose Aero Supply Emission
open ArithmeticIntersections Arith Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] {W : Hanger g}

/-- From the short palette (`a`), within the joint one (`c`), to
the Y-slot (`b`). Keep the colors `X`, even off-view. -/
structure Trip (W : Hanger g) where
  p : Aero.Pole g W.T.K
  v : Vista g W.T.K
  n : ℕ
  X : Col → g.clock.Color
  a : Face
  b : Face
  c : Face
  ab : a ⊆ b
  bc : b ⊆ c
  spring : Spring p v n ⟨a,X⟩
  colors : ∀ i ∈ c, porch v (X i)

def Stop.trip {q p : Aero.Pole g W.T.K} {a : Pilot q p} {b x : Spark g} {w : Coord g}
    (h : Stop a b x w) (hv : a.Ok) : Trip W :=
  ⟨p, a.v, b.slot, w.color, x.face, w.x.shape, w.xy.shape,
   h.sprout_le.1, w.left.1, h.spring hv, h.wider.all⟩

namespace Trip
variable (r : Trip W)

abbrev small : Swatch g := ⟨r.a,r.X⟩
abbrev big : Swatch g := ⟨r.b,r.X⟩
abbrev lot : Swatch g := ⟨r.c,r.X⟩

lemma small_ne : r.a.Nonempty := r.spring.nonempty
lemma big_ne : r.b.Nonempty := r.small_ne.mono r.ab
lemma lot_ne : r.c.Nonempty := r.big_ne.mono r.bc

lemma small_le : r.small.palette mainU ≤ r.big.palette mainU :=
  Swatch.mono (show r.small ≤ r.big from ⟨r.ab,fun _ _ => rfl⟩) _

lemma ok : r.v.OK := r.spring.zero.fresh.vista
lemma distinct : r.v.clear.p ≠ r.p.d.p := r.spring.zero.fresh.distinct

abbrev cut := r.p.cut 0 r.v

lemma sky_start : ∀ i ∈ r.a, Sky g r.p.d.p (r.X i) :=
  fun i hi => .of_short r.p.good (r.spring.short i hi) (r.spring.rat i hi)

lemma sky_finish : ∀ i ∈ r.c, Sky g r.v.clear.p (r.X i) :=
  fun i hi => .of_porch (r.colors i hi)

variable [g.ValidBig] [VelocityKit.{0}] [Reamp.{0}]

abbrev start := W.levelVisit r.p.d r.p.good (g.strong _ r.p.good) r.cut r.a r.X
abbrev finish := W.levelVisit r.v.clear r.ok.good (g.strong _ r.ok.good) r.v.plain r.c r.X

lemma start_vol : r.start.vol = g.clock.vol r.v.r := W.levelVisit_vol ..
lemma finish_vol : r.finish.vol = g.clock.vol r.v.r := W.levelVisit_vol ..

end Trip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
