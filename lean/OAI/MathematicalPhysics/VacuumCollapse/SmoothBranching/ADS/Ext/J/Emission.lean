module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeBasis

/-!
# Emission frequencies

Hard slots at an emission station. Compare ADS `demit` (glider slots)
and F, E2, F2 and F5. `Emission.Ground` is for calibration and for
a particularly close or retained ground mode. The narrower band
`Window 0 R` used in `Glow` lets us calibrate without assuming
the whole arithmetic setup during the variation.

`unit` here, in the price conventions, corresponds to an inverse
power with exponent one (of the emission scale, not the full stage).
We use separation hypotheses at higher levels in the broader band,
but only need the finest impedance comparison at ground level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Emission

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-- Narrow hypotheses at a ground note. -/
structure Ground (unit : ℝ) (p : Plane) (n : Note) : Prop where
  valid : n.Valid
  level : n.level = 0
  charge : ExactPrice 0 n.q
  transverse : Price 0 n.b
  near : Price (0.01 * unit) (p.Λ n)
  other ⦃i : Voice⦄ : i.Valid n.lab → i ≠ n.2 → Price 0 i.level →
    Low (0.002 * unit) (p.Λ (n.lab.note i))

/-- Separation for an ordinary spectral entry in a broad band. -/
structure Clear (unit : ℝ) (p : Plane) (n : Note) : Prop where
  gap : Low (0.276 * unit) (p.Λ n)
  high : ¬ Price (-(0.11 * unit)) n.level → Low (0.17 * unit) (p.Λ n)

/-- Analytic variation of the envelope after removing the toric characters
and angular twist. Tested pointwise on the normal-circuit section. -/
def StripArc (twist : K → K) (f : K → MF) : Prop :=
  ∀ x s, Arc fun z => KC.phase (-(twist z * s)) • f z (section4 x s)

/-- Ground column. -/
def column (p : Plane) (G : Rest) (n : Note) : MF :=
  (G.answer (p.dual n) 0 1).1

/-- Ground laws independent of band. -/
structure GroundLaws (unit : ℝ) (p : Plane) (G : Rest) (n : Note) : Prop where
  pin_ne : p.dual n ≠ 0
  pin_price : Price 0 (p.dual n)
  price : Price 0 (column p G n)
  column_close : Price (0.47 * unit) (column p G n - p.wave n)
  impedance_sec : (G.answer (p.dual n) 0 1).2 = (G.impedance (p.dual n) : KC)
  /-- At small transverse momentum the linear correction
  cancels to higher precision by parity. -/
  impedance_close {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.4 * unit)
    (hb : Price v n.b) :
    Price (0.48 * unit + v) (G.impedance (p.dual n) - 2 * n.q * p.Λ n)
  meter (s : K) :
    Price (0.47 * unit)
      ((∫ᶻ x, EE.pair (bar (p.dual n) (section4 x s))
        (column p G n (section4 x s))) - (p.clockRate s : KC))
  opp : column p G n.opp = bar (column p G n)
  rev (h : G.Reversible) : revF (column p G n) = bar (column p G n)

/-- Analytic variation in a narrow band. -/
structure Glow (unit R : ℝ) (p : Plane) (G : Rest) : Prop where
  pass {l : Label} {i : Voice} (hi : i.Valid l) (g : Ground unit p (l.note i)) :
    G.Pass l (p.dual (l.note i)) (Window 0 R l) (20 * unit)
  arc_pin {n : K → Note}
    (g : ∀ z ∈ delta, Ground unit p (n z))
    (spin : ∀ z ∈ delta, (n z).spin = (n 0).spin)
    (hn : Arc n) :
    StripArc (fun z => (n z).key) (fun z => p.dual (n z))
  arc {n : K → Note} {f : K → MF} {a : K → KC}
    (g : ∀ z ∈ delta, Ground unit p (n z))
    (spin : ∀ z ∈ delta, (n z).spin = (n 0).spin)
    (hn : Arc n)
    (source : ∀ z ∈ delta, Window 0 R (n z).lab (f z) ∧ SymF (f z))
    (hf : StripArc (fun z => (n z).key) f) (ha : Arc a)
    (bounded : ∃ r : ℝ, ∀ z ∈ delta, Price r (f z) ∧ Price r (a z)) :
    let ans z := G.answer (p.dual (n z)) (f z) (a z)
    StripArc (fun z => (n z).key) (fun z => (ans z).1) ∧
    Arc (fun z => (ans z).2)

/-- Laws in a broad band. -/
structure Broad (unit R : ℝ) (p : Plane) (G : Rest) : Prop where
  vacant {l : Label} (hq : ExactPrice 0 l.q) (hb : Price 0 l.b)
    (gap : ∀ j : Voice, j.Valid l → Price (-R) j.level → Clear unit p (l.note j)) :
    G.Pass l 0 (Wide R l) (20 * unit)
  retained {l : Label} {i : Voice} (hi : i.Valid l) (g : Ground unit p (l.note i))
    (gap : ∀ j : Voice, j.Valid l → j ≠ i →
      Price (-R) j.level → Clear unit p (l.note j)) :
    G.Pass l (p.dual (l.note i)) (Wide R l) (20 * unit)
  freed {l : Label} {i : Voice} (hi : i.Valid l) (g : Ground unit p (l.note i))
    (gap : ∀ j : Voice, j.Valid l → j ≠ i →
      Price (-R) j.level → Clear unit p (l.note j))
    (gb : Price (0.37 * unit) l.b)
    (sep : Low (0.77 * unit) (p.Λ (l.note i))) :
    G.Pass l 0 (Wide R l) (20 * unit)

/-- Mode solver for emission. -/
structure Laws (unit : ℝ) (p : Plane) (G : Rest) : Prop where
  ground {n : Note} (g : Ground unit p n) : GroundLaws unit p G n
  glow {R : ℝ} (low : 0.0000001 * unit ≤ R) (high : R ≤ 0.201 * unit) :
    Glow unit R p G
  broad {R : ℝ} (low : 0.2 * unit ≤ R) (high : R ≤ 0.201 * unit) :
    Broad unit R p G

/-- Geometry cost allowed in the mode solver for emission.
`Laws` will apply at `G.pen α` for positive `unit`, with:

* the plane valid with cost `geometry unit`,
* `Pilot p (geometry unit) (0.5 * unit) G`,
* `ExactPrice (0.5 * unit) α`.
-/
abbrev geometry (unit : ℝ) := 0.00000001 * unit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Emission
