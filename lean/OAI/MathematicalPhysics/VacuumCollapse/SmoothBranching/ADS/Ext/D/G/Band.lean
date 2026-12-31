module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DFScale
public import Mathlib.Data.Prod.Lex

/-!
# Transition waves: chord bands

For the annular gliding transition in ADS `dann` (leading to the axial
reduction). Compare F.C1–4.

`Band m` indexes chord lengths, from long to short. We use the valuation
language; the numbers in this file are in F-exponent units. Thus a
positive length exponent means a reciprocal power of the frequency F;
a positive frequency (or cost) exponent, a growing power. Here F is of
the stage in whose final annulus these waves are used; `m` is the menu
of that stage.

* Band zero: chords of length exponent `start`, i.e., length D0
  (deep end of the gliding transition).
* Auxiliary bands: first chord length D0/L with L payable at
  intermediate costs. Then a mesh of powers down to the scale δ
  of the axial reduction (exclusive).
* In particular our bands are sparse: instead of a dyadic division,
  successive auxiliary lengths differ by the factor F raised to
  a small positive power. This keeps the list of bands standard finite.
* Each band comes with its own scope length, namely the next chord length
  or (at the end) δ itself. This will control angular derivatives on the
  deeper side of a certain scalloped roof at depth comparable to the
  square of that length.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false

@[expose] public section

noncomputable section

/-- Number of colors in one band. -/
abbrev seats : ℕ := 65536

abbrev Seat := Fin seats

variable [Request] [Design] [Forecast]

namespace Spice

variable (m : Menu)

/-- Exponent of X. -/
abbrev sig : ℝ := (m.ratio : ℝ)⁻¹

/-- Length exponent of D0. -/
abbrev start : ℝ := sig m * c 63

/-- Cost of L. -/
abbrev long : ℝ := sig m * m.v 236

/-- Length exponent of D0/L. -/
abbrev first : ℝ := start m + long m

/-- Upper bound for gaps of auxiliary bands. -/
abbrev mesh : ℝ := (m.v 241.4 : ℝ)⁻¹

/-- Number of auxiliary bands. -/
def auxCount : ℕ := ⌈(db m - first m) / mesh m⌉₊

/-- Gap on auxiliary bands. -/
def short : ℝ := (db m - first m) / auxCount m

end Spice

abbrev Band (m : Menu) := Fin (Spice.auxCount m + 1)

/-- Colors in all bands, ordered from long to short. -/
abbrev Hue (m : Menu) := Band m ×ₗ Seat

variable {m : Menu}

namespace Band

/-- Length exponent of associated scope. -/
def scope (a : Band m) : ℝ :=
  Spice.first m + (a.val : ℝ) * Spice.short m

/-- Gap in exponents between this chord and the scope. -/
def gap (a : Band m) : ℝ :=
  if a = 0 then Spice.long m else Spice.short m

/-- Chord length exponent. -/
def scale (a : Band m) : ℝ :=
  scope a - gap a

/-- Last band. -/
def last (m : Menu) : Band m := Fin.last _

lemma scope_zero : scope (0 : Band m) = Spice.first m := by
  rw [scope, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]

lemma gap_zero : gap (0 : Band m) = Spice.long m := ite_eq_left rfl

lemma scale_zero : scale (0 : Band m) = Spice.start m := by
  rw [scale, scope_zero, gap_zero, Spice.first, add_sub_cancel_right]

end Band

namespace Hue

abbrev band (h : Hue m) : Band m := (ofLex h).1

abbrev seat (h : Hue m) : Seat := (ofLex h).2

end Hue

/-! ## Further scales for the transition waves -/

namespace Band

/-- Chirp frequency exponent. -/
abbrev chirp (a : Band m) : ℝ := 32 * a.gap

/-- Scale exponent for spacing of slots of the mask clock. -/
abbrev grid (a : Band m) : ℝ := 256 * a.gap

/-- Width exponent for slot pulses. -/
abbrev pulse (a : Band m) : ℝ := a.grid + a.gap

/-- Higher cutoff for clock harmonics. -/
abbrev cap (a : Band m) : ℝ := 512 * a.gap

end Band

/-- Mask clock frequency exponent. Speeds tiered by color,
with larger gaps in the long band. -/
def Hue.mask (h : Hue m) : ℝ :=
  db m * c 8 +
    1000000 * ((seats : ℝ) * (db m - h.band.scale) - (h.seat.val : ℝ) * h.band.gap)

namespace Spice

variable (m)

/-- Slack in box widths for the activation of the waves. -/
abbrev slack : ℝ := (m.v 241.8 : ℝ)⁻¹

/-- Hard oscillation frequency, in Penrose coordinates. -/
abbrev hard : ℝ := db m * c 11.3

/-- Penrose scaling exponent. -/
abbrev dilation : ℝ := db m * c 11.6

/-- A ceiling on fixed costs incurred by the waves. -/
abbrev ceiling : ℝ := db m * c 12

/-- Common price exponent for wave leaves. -/
abbrev leaf : ℝ := m.v 233.8

/-- Degree for the optical jet prescription. -/
abbrev optic : ℕ := m.v 240.9

end Spice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
