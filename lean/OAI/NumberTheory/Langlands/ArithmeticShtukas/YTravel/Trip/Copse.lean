module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Trip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch

/-!
# Joint sale

Install weather at both locations of the trip at once. Tint uses
the **same** request colors throughout; no aperture matching is asked
between the two donors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open LatticeModifications Aero Supply Emission
open ArithmeticIntersections Arith Couture

namespace Trip
open Moray Clearance Orchard Filigree

private lemma shutter {F : Type} [Field F] [NumberField F] {g : Config F}
    {p} {x} (h : Sky g p x) : Iris (g := g) p x :=
  ⟨h.top.regular, h.rat, fun j =>
    (h.top.lt j).le.trans (le_of_eq (by rw [sub_eq_add_neg, add_comm]; rfl))⟩

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend]
  [VelocityKit.{0}] [Reamp.{0}]
  [g.ValidBig]
  {W : Hanger g} (r : Trip W) {D : Daylight g.setup} {R : Wall.Reservoir}

abbrev early := belt r.X r.a

lemma early_cove : Cove (g.arcRise r.start.l) r.early r.start.t r.a r.n :=
  cove _ r.sky_start le_rfl r.spring.slots

variable {r} {s : Shelf g r.start.l} {t : Shelf g r.finish.l}
    {K : Set g.clock.Color}

lemma sales (h : Weather W.tree D R) (e : s.Prepared R) (l : t.Prepared R)
    (c : Cove (g.arcRise r.finish.l) K r.finish.t r.b r.n) :
    r.start.Buys D R s.pantry r.early r.a r.n ∧
      ∀ v, ∃ o, r.start.Punch D R s.pantry r.early r.a r.n v o ∧
        r.finish.Punch D R t.pantry K r.a r.n v o ∧
        r.finish.Punch D R t.pantry K r.b r.n v o := by
  have gate : s.pantry.Gate R r.early r.start.t r.a r.n := ⟨r.early_cove, e.stock.valid⟩
  apply and_iff_right_of_imp (fun sale => ⟨gate,fun v => let ⟨_,p,_⟩ := sale v; ⟨_,p⟩⟩) |>.mpr
  intro v
  obtain ⟨o,-,b,a⟩ := h.pair
    (i := ⟨r.v.clear,r.ok.good⟩) (j := ⟨r.p.d,r.p.good⟩)
    (s := t) (s' := s) r.distinct l e v r.X
  exact ⟨o,
    a (.plainLag _ (fun i hi => shutter (r.sky_start i hi))) gate,
    b (.plainLag _ (fun i hi => shutter (r.sky_finish i (r.bc (r.ab hi)))))
      ⟨c.mono r.ab r.small_ne,l.stock.valid⟩,
    b (.plainLag _ (fun i hi => shutter (r.sky_finish i (r.bc hi)))) ⟨c,l.stock.valid⟩⟩

end Trip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
