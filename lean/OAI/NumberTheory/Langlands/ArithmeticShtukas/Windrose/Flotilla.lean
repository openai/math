module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Voyage

/-!
# Flotilla between appointments
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Aero Supply Emission Gov

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {R : RGov g K L}

open Travel
open scoped Classical

variable {i k : R.Pad mainU} {v : Vista g K} {w z : Coord g}
variable [Serre.Available.{0}] {D : Depot L}

abbrev sound (R : RGov g K L) (v : Vista g K) (z w : Coord g) :=
  ((R.plainPatch v (z.xy.palette mainU)).sector mainU w.xy.shape z.xy.shape).zone ⊤

abbrev double (i k : R.Pad mainU) (m : (R.script.theme MainIdx).Records) : Rig R :=
  ⟨{i.card,k.card},m⟩

structure Splash (v : Vista g K) (z w : Coord g) (i : R.Pad mainU) (m) (k : R.Pad mainU) :
    Prop where
  tile : (sound R v z w).Tile i k m
  left : Cruise v z w (lone i)
  mid : Cruise v z w (double i k m)
  right : Cruise v z w (lone k)

omit [Serre.Available] in
lemma Splash.l {m} (h : Splash v z w i m k) :
    Raise (lone i) (double i k m) :=
  ⟨h.tile.inc₁.deck,h.tile.agree₁⟩

omit [Serre.Available] in
lemma Splash.r {m} (h : Splash v z w i m k) :
    Raise (lone k) (double i k m) :=
  ⟨h.tile.inc₂.deck,h.tile.agree₂⟩

variable {q p : Pole g K} {b : Spark g} {a : Pilot q p} {f : Fuel}

variable (h : R.Crosswind D f a.v) (hw : lot b a w) (hz : lot b a z) (e : w ≤ z)
include h hw hz e

private lemma basin :
    R.lineGround a.v (w.xy.palette mainU) (z.xy.palette mainU) :=
  (h.breeze.wind hw.joint hz.joint (Swatch.mono (Coord.xy_mono e) _) hw.joint.nonempty le_rfl).right

lemma station_cruise {d m u} (hs : (sound R a.v z w).Station d u m)
    (t : ∀ c ∈ d, c.tempo = mainTempo) :
    Cruise a.v z w (⟨d,m⟩ : Rig R) where
  under := ((basin h hw hz e).era.under hs.toLayout).toUnder.mono hs.pal.2
  visible := by
    intro c hc
    obtain ⟨_,⟨e,_⟩,_,he⟩ := hs.small c hc
    rw [← he]; exact e
  tempo := t
  ok := hs.works

variable [Theme.GrowLaw]

lemma splash
    (hi : (sound R a.v z w).Apt i) (ti : i.tempo = mainTempo)
    (hk : (sound R a.v z w).Apt k) (tk : k.tempo = mainTempo)
    (l : i.pal ≤ k.pal) (ne : i.name ≠ k.name) :
    ∃ m, Splash a.v z w i m k := by
  have st : i.tempo.Step k.tempo := by
    rw [ti,tk]; exact ⟨le_rfl,h.time.separated⟩
  obtain ⟨m,t⟩ := (basin h hw hz e).era.valid.has_tile ⟨hi,hk,st,l,ne⟩
  refine ⟨_, t, station_cruise h hw hz e hi ?_,
    station_cruise h hw hz e t.station ?_, station_cruise h hw hz e hk ?_⟩
  · simpa [Stop.card] using ti
  · simpa [Stop.card] using And.intro ti tk
  · simpa [Stop.card] using tk

omit h hw hz e [Theme.GrowLaw] in
lemma Mast.cruise (hm : Mast R a.v z k) (h : R.Crosswind D f a.v)
    (hz : lot b a z) :
    Cruise a.v z z (lone k) :=
  station_cruise h hz hz le_rfl hm.1 (by simpa [Stop.card] using hm.2)

/-- Two splashes: widen on the second deck. -/
lemma flotilla (hi : Mast R a.v w i) (hk : Mast R a.v z k) :
    ∃ m j n, Splash a.v z w i m j ∧ Splash a.v z w j n k := by
  have ai : (sound R a.v z w).Apt i :=
    (h.breeze.wind hw.joint hz.joint (Swatch.mono (Coord.xy_mono e) _)
      hw.joint.nonempty le_rfl).fits hi.1
  have ak : (sound R a.v z w).Apt k :=
    fits_narrow (Coord.xy_mono e).1 hk.1
  obtain ⟨m,aj⟩ := (basin h hw hz e).era.valid.has_stop ai.pal h.time (i.name+k.name+1)
  obtain ⟨_,s⟩ := splash h hw hz e ai hi.2 aj rfl le_rfl
    (show i.name ≠ i.name+k.name+1 by omega)
  obtain ⟨_,t⟩ := splash h hw hz e aj rfl ak hk.2 (ai.pal.2.trans hk.1.pal.1)
    (show i.name+k.name+1 ≠ k.name by omega)
  exact ⟨_,_,_,s,t⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
