module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation.Warranty
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.CoreRotor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation.Assembly
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphProof

/-! Proof of the Warranty. -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation

open Gait Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K p J}
variable {D : Cadre K} {R : Rates K} [R.Valid]
variable {S : Finset (Place ℚ)} {q : LieQuotient K} {d : Desk K}

open Echo
open scoped High

theorem warranty (he : D.Equipped R)
    (hs : rot.Sound) (hl : rot.Lesser q) (tax : Pixel.Taxed q S)
    (hd : d.Valid) (db : d.b = D.b) (ds : d.S = S) :
    Warranty D (rot.radar R S) d := by
  let : (rot.radar R S).R.Valid := ‹R.Valid›
  refine assembly he hd db ds ?_
  have rated : Rated (rot.radar R S) q :=
    ⟨‹R.Valid›, tax, Pixel.glyphAPI.letter hs hl⟩
  exact fun l valid => radar_final rated valid.sash

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation
