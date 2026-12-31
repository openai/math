module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cup

/-!
# Reconstructing amplitudes on broad neighborhoods

Reflecting proof. Amplitudes in cell chart coordinates can be
estimated on neighborhoods that are substantially larger than those
on which we would estimate packets.

* `Mold`: one transverse slice in the carrier construction.
* `MoldTheory`: normalization facts, widths, analyticity.
* `Seat.Payload`: the size of displacement for the amplitude calculation.
* `PayloadTheory`: amplitude geometry, before using wind or positivity
  of packet labels on moved canopies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block]

open Pack

/-- Local variables used at one longitudinal section of a carrier.
Impact, mass; base frequency; base transverse state;
frequency correction; transverse chart coordinate. -/
abbrev Mold := K × K × K × (Y → KC) × K × (Y → KC)

namespace Mold

variable (m : Mold)

abbrev β := m.1
abbrev mass := m.2.1
abbrev f := m.2.2.1
abbrev u := m.2.2.2.1
abbrev df := m.2.2.2.2.1
abbrev du := m.2.2.2.2.2

abbrev freq : K := m.f + m.df
def side : Y → KC := across m.u m.du

def hat : Y → KC :=
  m.side + K.sqrt (1 - (kip2 m.side m.side).re) • m.u

def raw : Y → KC :=
  qPhys m.β m.freq m.hat

def hue : KC :=
  kip2 m.raw (qPhys m.β m.f m.u)

def tone : KC :=
  m.hue.abs⁻¹ • m.hue

def amp : Y → KC :=
  K.sqrt m.mass • m.tone • m.raw

def out :=
  (m.hat, m.raw, m.tone, m.amp)

/-- Band condition as a linear space. -/
def Band (j : ℝ) := PhaseBand j j m.u ∧ PhaseBand j j m.du

/-- Geometry. Here j = p−e, d = e−r. No other width dependence. -/
structure Good (j d : ℝ) : Prop where
  j_nn : 0 ≤ j
  d_nn : 0 ≤ d
  beta : ExactPrice 0 m.β
  mass : 0 < m.mass ∧ ExactPrice 0 m.mass
  f : 0 < m.f ∧ ExactPrice (-2*d) m.f
  u : Price 0 m.u
  band : m.Band j
  unit : High 0 (kip2 m.u m.u - 1)
  small : High (100*(j+d)) (m.df, m.du)

/-- Output properties. -/
structure Shaped (j d : ℝ) : Prop where
  freq : 0 < m.freq ∧ ExactPrice (-2*d) m.freq
  price : Price 0 m.out
  hat : PhaseBand j j m.hat
  raw : PhaseBand (j-d) (j+d) m.raw
  unit : kip2 m.u m.u = 1 →
    kip2 m.hat m.hat = 1 ∧ kip2 m.u m.hat ≠ 0
  hue : High 0 ((m.f : KC) * m.hue - 1)
  tone : m.tone.abs = 1

end Mold

class MoldTheory : Prop where
  shape {m : Mold} {j d} : m.Good j d → m.Shaped j d
  perturb {m z : Mold} {j d} :
    m.Good j d → z.Band j → High (100*(j+d)) z → (m+z).Good j d
  arc {m : K → Mold} {j d} :
    (∀ t ∈ delta, (m t).Good j d) →
    Arc m →
    (∀ t ∈ delta, High (2*j) ((m t).β - (m 0).β) ∧
      High (-2*d + 2*j) ((m t).f - (m 0).f)) →
    Arc (fun t => (m t).out)

variable [Loom]

namespace Seat
variable (s : Seat)

/-- Variables for a single slice. -/
def mold (z : Vars) (i : Clr) (h : Fin 2) (ψ : K) : Mold :=
  (s.β i, s.base.m i h ψ + z.m i h ψ, s.base.f i h ψ, s.base.u i h ψ, z.f i h ψ, z.u i h ψ)

def dye (i : Clr) (h : Fin 2) : KC :=
  (if h = 0 then 1 else s.sign i) • s.phase (Stem.car i)

theorem mold_hat (z i h ψ) : (s.mold z i h ψ).hat = (s.atZ z).u i h ψ :=
  rfl

theorem mold_raw (z i h ψ) : (s.mold z i h ψ).raw = s.naked (s.atZ z) i h ψ :=
  rfl

theorem tint_eq (z i h ψ) :
    s.tint (s.atZ z) i h ψ = s.dye i h * (s.mold z i h ψ).tone := by
  rw [dye, Mold.tone, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← div_eq_mul_inv]
  rfl

theorem amp_eq (z i h ψ) :
    s.amp (s.atZ z) i h ψ = s.dye i h • (s.mold z i h ψ).amp := by
  rw [amp, tint_eq, mul_smul, smul_comm]
  rfl

/-- Broad chart displacement. -/
structure Payload (primary : Bool) (r sat p : ℝ) (z : Vars) : Prop
    extends Sound s primary r sat where
  aperture : r ≤ p
  top : p ≤ auxTop
  fit : (s.venue r sat p).Fit z
  small : High (10^8 * (auxTop-r)) z

variable (r sat p : ℝ) (z : Vars)
local notation "x" => s.atZ z
local notation "v" => s.venue r sat p

/-- Amplitudes at this width. -/
structure Skin : Prop where
  good {i} : s.Active i → ∀ h ψ,
    (s.mold z i h ψ).Good ((v).pc i - (v).ec i) ((v).ec i - r)
  bowl {i} : s.Active i → ∀ h, (s.bowl x i h).Fit ((v).pc i) r ((v).ec i)
  bowlH {w} : s.board.Positive w → s.board.Pure w →
    (s.bowlH x w).Fit ((v).pw w) r ((v).ew w)

  shape : (v).Shape x
  u_price : Price 0 (x).u
  tint {i} : s.Active i → ∀ h, Ribbon ((v).pc i) (s.tint x i h)
  amp (i h) : CutWeb ((v).pc i) r ((v).ec i) (s.amp x i h)
  price_amp (i) : Price 0 (s.amp x i)
  ampH (w h) : CutWeb ((v).pw w) r ((v).ew w) (s.ampH x w h)
  price_ampH (w) {q} : Price q ((x).harm w) → Price q (s.ampH x w)

end Seat

class PayloadTheory : Prop where
  skin {s : Seat} {primary r sat p z} : s.Payload primary r sat p z → s.Skin r sat p z

  arc {s : K → Seat} {primary r sat p z} :
    (∀ t ∈ delta, (s t).Payload primary r sat p (z t)) →
    Arc (fun t => let a := s t; (a.base, a.ell, a.flag, a.β, a.sign, a.χ)) → Arc z →
    (∀ t ∈ delta, High (100*(auxTop-r)) ((s t).base.f - (s 0).base.f,
      (s t).β - (s 0).β, (s t).χ - (s 0).χ)) →
    Arc (fun t =>
      let a := (s t).atZ (z t)
      (a, (s t).tint a, (s t).amp a, (s t).ampH a))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
