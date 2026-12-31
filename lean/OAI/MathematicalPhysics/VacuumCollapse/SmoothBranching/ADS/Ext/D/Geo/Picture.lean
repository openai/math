module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spindle

/-!
# Inputs for the annular G palettes

In the annular transition of ADS `dann`, multiple length bands of G
waves, each with its own grids of launch points, center spacing and
scope length, handle a wide range of depths.
Here we collect inputs for one length band: geometry and a roster
of pitch coefficients, with representatives, and retrieve the palette
geometry of `Camera`. These are for the zoom formulation, not claims
about the raw palettes at each real zoom level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL

section
variable {R : Type} [Field R]

/-- Central label in the spindle, corresponding to the origin of T,Z,x.
The section labelling is sectorwise affine in T,Z with coefficients
available here. -/
def pivot (y : R) : Launch R := ![0, 0, y]

/-- Label displacement under a slide by (t,z) in pocket coordinates,
for a sector at center y. -/
def Spindle.delta (s : Spindle R) (y t z : R) : Launch R :=
  let l := pivot y
  ![t + s.azim l * z, s.tilt l 0 0 * z, 0]

/-- Q chirp calibration matrix at length ℓ (metric in pocket units). -/
def calibrateQ (ℓ : R) : Matrix (Fin 2) (Fin 2) R :=
  (1000 * ℓ)⁻¹ • 1

/-- P chirp calibration matrix. -/
def calibrateP (χ ℓ : R) : Matrix (Fin 2) (Fin 2) R :=
  (χ / (1000 * ℓ)^2) • !![-1, 0; 0, 1]

end

variable [Zoom]

/-- Geometry inputs at one chord length.
`cost` is the naked geometry width. The price exponents `buffer` (χ),
`room` (aperture unit), `pitch` and `fee` (length) are in increasing order. -/
structure Pattern where
  b : Ann K
  d : Dial K
  ℓ : K
  cost : ℝ
  buffer : ℝ
  room : ℝ
  pitch : ℝ
  fee : ℝ

namespace Pattern

/-- Corresponding depth unit. -/
def diam (p : Pattern) : K := p.ℓ ^ 2

structure Valid (p : Pattern) : Prop where
  regular : p.b.Regular p.cost
  cost_pos : 0 < p.cost
  buffer_ge : 1e12 * p.cost ≤ p.buffer
  room_ge : 1e6 * p.buffer ≤ p.room
  pitch_ge : 1e6 * p.room ≤ p.pitch
  fee_ge : 10 * p.pitch ≤ p.fee
  χ_pos : 0 < p.d.χ
  Δ_pos : 0 < p.d.Δ
  pi_pos : 0 < p.d.pi
  ℓ_pos : 0 < p.ℓ
  χ : ExactPrice p.buffer p.d.χ
  Δ : ExactPrice p.room p.d.Δ
  pi : ExactPrice p.pitch p.d.pi
  length : ExactPrice p.fee p.ℓ

namespace Valid

variable {p : Pattern}

theorem diam_pos (h : p.Valid) : 0 < p.diam := sq_pos_of_pos h.ℓ_pos

theorem diam (h : p.Valid) : ExactPrice (2 * p.fee) p.diam := by
  rw [Pattern.diam, sq, two_mul]
  exact h.length.mul h.length

theorem buffer_pos (h : p.Valid) : 0 < p.buffer :=
  lt_of_lt_of_le (mul_pos (by norm_num) h.cost_pos) h.buffer_ge

theorem room_pos (h : p.Valid) : 0 < p.room :=
  lt_of_lt_of_le (mul_pos (by norm_num) h.buffer_pos) h.room_ge

theorem pitch_pos (h : p.Valid) : 0 < p.pitch :=
  lt_of_lt_of_le (mul_pos (by norm_num) h.room_pos) h.pitch_ge

theorem fee_pos (h : p.Valid) : 0 < p.fee :=
  lt_of_lt_of_le (mul_pos (by norm_num) h.pitch_pos) h.fee_ge

end Valid
end Pattern

/-- Inputs and representatives for the 65536 seats together. -/
structure Picture extends Pattern where
  k : Fin 65536 → K
  bRaw : Hy (Ann ℝ)
  dRaw : Hy (Dial ℝ)
  ℓRaw : Hy ℝ
  kRaw : Fin 65536 → Hy ℝ

namespace Picture
variable (p : Picture)

structure Ready : Prop extends Pattern.Valid p.toPattern where
  angles (i) : 4 ≤ p.k i ∧ p.k i ≤ 5
  link : p.b.Link p.bRaw
  dial : Reads p.d p.dRaw
  read_length : Reads p.ℓ p.ℓRaw
  read_angles (i) : Reads (p.k i) (p.kRaw i)

variable [Camera]

def spool (i : Fin 65536) : Hy (Spindle ℝ) :=
  Camera.spool p.bRaw p.dRaw p.ℓRaw i (p.kRaw i)

/-- Geometry retrieved for a given seat. -/
def spindle (i : Fin 65536) : Spindle K := Spindle.shadow (p.spool i)

theorem spindle_eq {i : Fin 65536} {s : Spindle K}
    (h : s.Renders (p.spool i)) : p.spindle i = s :=
  Spindle.shadow_eq h

theorem spindle_congr {p q : Picture}
    (hb : Ev (p.bRaw = q.bRaw)) (hd : Ev (p.dRaw = q.dRaw))
    (hℓ : Ev (p.ℓRaw = q.ℓRaw)) {i : Fin 65536}
    (hk : Ev (p.kRaw i = q.kRaw i)) : p.spindle i = q.spindle i := by
  apply Spindle.shadow_congr
  filter_upwards [hb,hd,hℓ,hk] with _ h j k l
  rw [spool,spool,h,j,k,l]

end Picture

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
