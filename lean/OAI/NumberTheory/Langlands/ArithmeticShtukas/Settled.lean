module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bureau
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Plot.Layout.UnderPlot
import OAI.NumberTheory.Langlands.LatticeModifications.PaletteMore

/-!
# Arithmetic settlement

Verdicts required at the arithmetic level (solving agendas on decks).
These give all the Plot and unary Realm extension and path properties.
They do not discuss arrow validity. That needs in addition maturity
of stations and entry licenses.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Travel
variable {W : Type} {s : Script}

lemma District.Pal.eligible {d : District g W I} {i}
    {p : Palette g.clock U} (hp : d.Pal i p) : d.Eligible U p.toRamp :=
  ⟨hp.nonempty, hp.all⟩

namespace Bureau

/-- Settlement on any eligible ramp. -/
structure Settled (B : Bureau g W s) (U : UFrame I) (d : District g W I) : Prop where
  can {x} {D : Deck U} : d.Eligible U x → D.Under x.shape →
    Agenda.Can (B.patch d x).agenda D
  ext {x y} {D : Deck U} {m} : d.Eligible U x → d.Eligible U y → Ramp.LE U.f x y →
    D.Under x.shape →
    ((B.patch d x).OK D m ↔ (B.patch d y).OK D m)

variable {B : Bureau g W s} {d : District g W I} {i : ℕ}
    {D : Deck U} {p : Palette g.clock U}

lemma Settled.plot [Theme.GrowLaw] (h : B.Settled U d) {x} (hx : d.Eligible U x) :
    (B.plot U d x).Valid :=
  Theme.Patch.Can.valid fun _ hd => h.can hx (hd.under hx.nonempty)

lemma eligible (hp : (B.realm U d i).pal p) : d.Eligible U p.toRamp :=
  District.Pal.eligible (i := i) hp

lemma under (h : (B.realm U d i).Layout D p) : D.Under p.shape where
  valid := h.valid
  nonempty := h.top.imp fun _ => And.left
  shape a ha := by
    obtain ⟨_, hq, _, he⟩ := h.small _ ha
    rw [← he]
    exact (eligible hq).nonempty
  sub a ha := by
    obtain ⟨_, _, hq, he⟩ := h.small _ ha
    rw [← he]
    exact Palette.shape_mono hq

lemma Settled.ready (h : B.Settled U d) (i) : (B.farm U d i).Ready where
  joined := Palette.joined (slot := i) (P := d.color U) Iff.rfl
  shape_mono _ _ hle := Palette.shape_mono hle
  can hl := h.can (eligible hl.pal) (under hl)
  prior hs hp le :=
    ((h.ext (eligible hs.pal) (eligible (B := B) hp) le (under hs.toLayout)).mp hs.works).toOK

lemma Settled.realm [Theme.GrowLaw] (h : B.Settled U d) (i) :
    (B.realm U d i).Valid :=
  (h.ready i).valid

end Bureau
end OAI.NumberTheory.Langlands.ArithmeticShtukas
