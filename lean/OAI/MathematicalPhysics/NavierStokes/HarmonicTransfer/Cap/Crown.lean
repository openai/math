module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Transit
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
public import OAI.Analysis.AsymptoticField.DirectionalJets


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cap
open Analysis.AsymptoticField Set Bore
open scoped FastCol
export Bore (strip bore)

variable [Scale]

/-! ## The drift

Velocity in slow time `s=t/T`. We use the area coordinate `a=(x²+y²)/2`
and the axial coordinate `z`; meridian stream function `a*F`. -/

/-- Central speed coefficient `b_*`. -/
abbrev base : 𝓡 := cpowN (0.1 * Ex.g)

/-- Speed scale outside cap. -/
abbrev outer : 𝓡 := cpowN (1.01 * Ex.g)

/-- Coordinates. -/
def rz (x : AsymptoticVector3) := (area x, x 2)

abbrev Profile := 𝓡 × 𝓡 → 𝓡

abbrev da (f : Profile) := dirDerivWithin univ (1, 0) f
abbrev dz (f : Profile) := dirDerivWithin univ (0, 1) f

def axial (F : Profile) (x : 𝓡 × 𝓡) : 𝓡 := F x + x.1 * da F x

def vel (F spin : Profile) (x : AsymptoticVector3) :=
  polarVec x (axial F (rz x)) (spin (rz x)) (-dz F (rz x) / 2)

def size (x : 𝓡 × 𝓡) : 𝓡 := max (csqrt x.1) |x.2|

def face : Set (𝓡 × 𝓡) := {x | x.1 ∈ strip ∧ 0 ≤ x.1}

/-- Shape derivative rate for unit and smaller sizes. For example at weight
`2i+j ≤ n` the bound is `base * size ^ (n-(2i+j))`. -/
def CoreOrder (n : ℕ) (f : Profile) : Prop :=
  ∀ x ∈ face, size x ≤ 1 → ∀ i j : ℕ,
    (da^[i] (dz^[j] f)) x ≼ₐ base * size x ^ (n - (2 * i + j))

def euler (M : ℕ) (f : Profile) (x : 𝓡 × 𝓡) : 𝓡 :=
  (2 * x.1) * da f x + x.2 * dz f x - M * f x

/-- Positive quantity of prescribed valuation size and lower comparison. -/
structure Positive (M : ℕ) (speed : 𝓡 → ℝ) (F : Profile) : Prop where
  nonneg : ∀ x ∈ face, 0 ≤ F x
  norm : ∀ x ∈ face, ‖F x‖ = speed (size x)
  lower : ∀ x ∈ face, base * (min (size x) 1) ^ M ≼ₐ F x

/-- Shape of the averaged drift: meridian stream per unit area and angular rate. -/
structure Shape (M : ℕ) where
  F : Profile
  spin : Profile
  reg_F : RegularOn F (strip ×ˢ univ)
  reg_spin : RegularOn spin (strip ×ˢ univ)
  /-- The speed profile D, as a function of center distance X
  (only its valuation size needed). -/
  speed : 𝓡 → ℝ
  speed_mono : MonotoneOn speed (Ici 0)
  speed_small : ∀ r, 0 ≤ r → ‖r‖ ≤ 1 → speed r = ‖base‖ * ‖r‖ ^ M
  speed_bound : ∀ r, 0 ≤ r → speed r ≤ ‖outer‖
  positive : Positive M speed F
  axial : Positive M speed (Cap.axial F)
  core : CoreOrder M F
  /-- Homogeneity defect gains one order. -/
  core_euler : CoreOrder (M + 1) (euler M F)
  core_spin : CoreOrder (M - 2) spin
  far : ∀ x ∈ face, 1 ≤ size x → ∀ i j : ℕ,
    ‖(da^[i] (dz^[j] F)) x‖ ≤ speed (size x)
  far_spin : ∀ x ∈ face, 1 ≤ size x → ∀ i j : ℕ,
    ‖(da^[i] (dz^[j] spin)) x‖ ≤ speed (size x)

/-! ## Fields before averaging -/

/-- Positive modulation in time `s=t/T`. -/
class Modulation where
  f : 𝓡 → 𝓡
  reg : Regular f
  jet (s) : JetBound {v | ‖v‖ ≤ Real.exp (-0.01 * Ex.g)} f s 1
  pos (s) : 0 < f s
  lower (s) : Real.exp (-0.005 * Ex.g) ≤ ‖f s‖

/-- Rotary temporal frequency. -/
abbrev ν : 𝓡 := cpowN (1.7 * Ex.g)

/-- Frequency-one bracket drift for the real oscillation
`2*Re(exp(-i*time)*v)`. -/
def drift (v : AsymptoticVector3 → CV) (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => 2 * cre (-cI * der v x (star (v x)) i)

/-- Cap profile before modulation. Shape degree `2*n`. -/
structure Crown (n : ℕ) where
  steady : AsymptoticVector3 → AsymptoticVector3
  rotary : AsymptoticVector3 → CV
  reg_steady : RegularOn steady bore
  reg_rotary : RegularOn rotary bore
  jet_steady : ∀ x ∈ bore, JetBound {v | ‖v‖ ≤ 1} steady x ‖outer‖
  jet_rotary : ∀ x ∈ bore, JetBound {v | ‖v‖ ≤ 1} rotary x (Real.exp (0.9 * Ex.g))
  zero_steady : ∀ vs : List AsymptoticVector3, vs.length < 2 * n → cds univ vs steady 0 = 0
  zero_rotary : ∀ vs : List AsymptoticVector3, vs.length < n → cds univ vs rotary 0 = 0
  exterior : ∀ x ∈ bore, ‖W‖ < ‖x 2‖ →
    steady x = (2 * outer) • asymptoticUnitVec 2 ∧ rotary x = 0
  shape : Shape (2 * n)
  average : ∀ x ∈ bore,
    steady x + ν⁻¹ • drift rotary x = vel shape.F shape.spin x

/-- Cap field with modulation, before averaging. -/
def Crown.velocity [Modulation] {n} (c : Crown n) (s : 𝓡)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  (Modulation.f s) • c.steady x +
    csqrt (Modulation.f s) • (fun i => 2 * cre (wave (-ν * s) * c.rotary x i))

/-- Area values in the bore. -/
def areas : Set 𝓡 := strip ∩ Ici 0

/-- The slip profile of the plate carrier in the first averaging
(Paper II A11.4). It too admits a stream divided by area. -/
structure PlateSlip where
  S : 𝓡 → 𝓡
  F : 𝓡 → 𝓡
  reg : RegularOn S strip
  reg_F : RegularOn F strip
  stream : ∀ a ∈ areas, S a = F a + a * dirDerivWithin univ 1 F a
  nonneg : ∀ a ∈ areas, 0 ≤ S a
  nonneg_F : ∀ a ∈ areas, 0 ≤ F a
  size : ∀ a ∈ areas, ‖S a‖ ≤ ‖Bd‖ * ‖kd‖
  size_F : ∀ a ∈ areas, ‖F a‖ * ‖kd‖ = ‖S a‖
  center : ∀ a ∈ areas, a ≤ 1 / 4 → S a = 0
  jet : ∀ a ∈ areas, JetBound {v | ‖v‖ ≤ ‖kd‖⁻¹} S a ‖S a‖
  jet_F : ∀ a ∈ areas, JetBound {v | ‖v‖ ≤ ‖kd‖⁻¹} F a ‖F a‖
  stable : ∀ a ∈ areas, ∀ b ∈ areas, ‖a - b‖ < ‖kd‖⁻¹ → ‖S a‖ = ‖S b‖
  wall : ‖S (1 / 2)‖ = ‖Bd‖ * ‖kd‖

/-- Unit-modulation bracket giving the slip. -/
def PlateSlip.Match (s : PlateSlip) (v : AsymptoticVector3 → CV) : Prop :=
  ∀ x ∈ bore, (emissionTimescale / (2 * kd)) • drift v x = s.S (area x) • asymptoticUnitVec 2

class Ornament [Params] where
  crown : Crown Ex.cap

class PlateMode where
  slip : PlateSlip
  v : AsymptoticVector3 → CV

/-! ## Chart lemmas -/

/-- Arbitrary exterior radius, to use cylinder lemmas on the inner side. -/
abbrev anyRadius : ExRad := ⟨cpowN _, cpowN_pos _, (norm_cpowN _).ge⟩

section
variable {a : 𝓡} {x : AsymptoticVector3} {i : Fin 3}

section
attribute [local instance] anyRadius

theorem zero_in_bore : (0 : AsymptoticVector3) ∈ bore := PhysicalExtension.cart_zero_mem

theorem op_strip : IsOpen strip := (PhysicalExtension.areaTile .inner).isOpen

theorem op_bore : IsOpen bore := (PhysicalExtension.cartTile .inner).isOpen

theorem norm_strip (ha : a ∈ strip) : ‖a‖ ≤ 1 := PhysicalExtension.norm_mem_inner ha

theorem ord_strip : strip.OrdConnected := PhysicalExtension.ordConnected_strip .inner

theorem wall_areas : 1 / 2 ∈ areas :=
  ⟨PhysicalExtension.half_mem_strip .inner, show 0 ≤ (1 / 2 : 𝓡) by norm_num⟩

end

theorem ord_areas : areas.OrdConnected := ord_strip.inter ordConnected_Ici

theorem lt_one_strip (ha : a ∈ strip) : a < 1 := by
  have h := ha.2.sub_lt (d := 1 / 2)
    (by norm_num) (PhysicalExtension.norm_half.symm ▸ PhysicalExtension.depth_lt)
  simpa only [add_halves] using (sub_lt_iff_lt_add.mp h)

theorem area_bore (hx : x ∈ bore) : area x ∈ areas := ⟨hx, area_nonneg x⟩

theorem norm_coord (hx : x ∈ bore) (hi : i ≠ 2) : ‖x i‖ ≤ 1 :=
  (PhysicalExtension.coord_le_area x hi).trans (max_le le_rfl (norm_strip hx))

variable {r : ℝ}

theorem jet_coord (hx : x ∈ bore) (hi : i ≠ 2) :
    JetBound {v | ‖v‖ ≤ 1} (fun y => y i) x 1 :=
  (cart_coord_jet _ _ zero_le_one).cjet (norm_coord hx hi)

theorem jetMap_area (hx : x ∈ bore) (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    PositiveOrderJetBound {v | ‖v‖ ≤ r} area x {v | ‖v‖ ≤ r} := by
  simpa only [mul_one] using
    (area_offset x hr0 hr (norm_coord hx (by decide)) (norm_coord hx (by decide))).toMap

theorem jet_area (hx : x ∈ bore) :
    JetBound {v | ‖v‖ ≤ 1} area x 1 :=
  (jetMap_area hx zero_le_one le_rfl).cjet (norm_strip hx)

end

abbrev Chart := 𝓡 × 𝓡
def page : Set Chart := strip ×ˢ univ
theorem op_page : IsOpen page := op_strip.prod isOpen_univ

/-! ## Modulated field -/

variable [Modulation] {n : ℕ} (c : Crown n) (s : 𝓡)

open ContinuousLinearMap Modulation in
private def osc (s : 𝓡) : CV →L[𝓡] AsymptoticVector3 :=
  csqrt (f s) • ContinuousLinearMap.pi fun i =>
    (2 : 𝓡) • cre.comp (wave (-ν * s) • proj i)

theorem Crown.reg_velocity : RegularOn (c.velocity s) bore :=
  ((RegularOn.const (Modulation.f s)).smul c.reg_steady).add (c.reg_rotary.clm (osc s))

theorem Crown.zero_velocity (vs : List AsymptoticVector3) (hv : vs.length < n) :
    cds univ vs (c.velocity s) 0 = 0 := by
  have nb := op_bore.mem_nhds zero_in_bore
  have a := c.reg_steady.regAt nb
  have b := c.reg_rotary.regAt nb
  refine (((RegularAt.const (Modulation.f s)).smul a).cdr.cds_add (b.clm (osc s)).cdr vs).trans ?_
  rw [a.cdr.cds_const_smul, b.cdr.cds_clm, c.zero_rotary vs hv,
    c.zero_steady vs (by omega), map_zero, smul_zero, add_zero]

end HarmonicTransfer.Cap

end

end OAI.MathematicalPhysics.NavierStokes
