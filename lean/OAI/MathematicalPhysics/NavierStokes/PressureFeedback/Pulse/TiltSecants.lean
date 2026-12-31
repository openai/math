module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Turns

/-!
# Tilt secants through a sleeve
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

section Terminal

/-!
## Tilt secants

§RO.w1. At the cleared stem the terminal slip is the vacuum
projection of the covector onto the plane normal to K. Here
the terminal stress is estimated through second tilt differences:
two algebraic subtractions into the one K-squared denominator,
then expansion of the stress.

This is the Taylor step before any passage through the sleeve.
-/

variable [Scale]

open Route
open scoped Rates

section secants

variable {E : Type} [AddCommGroup E] [Module 𝓡 E]

/-- Linear secant (forward) at 0 with tilt step `ρ` (argument of `f` is in step units). -/
def first (ρ : 𝓡) (f : 𝓡 → E) :=
  ρ⁻¹ • (f 1 - f 0)

/-- Quadratic secant (central) using the same three tilts that give the linear secant. -/
def second (ρ : 𝓡) (f : 𝓡 → E) :=
  (2 * ρ ^ 2)⁻¹ • ((f 1 - f 0) - (f 0 - f (-1)))

theorem first_eq {ρ : 𝓡} (hn : ρ ≠ 0) {f : 𝓡 → E} {x}
    (he : f 1 = f 0 + ρ • x) :
    first ρ f = x := by rw [first, he, add_sub_cancel_left, inv_smul_smul₀ hn]

theorem second_eq {ρ : 𝓡} (hn : ρ ≠ 0) {f : 𝓡 → E} {x}
    (he : (f 1 - f 0) - (f 0 - f (-1)) = ρ ^ 2 • x) :
    second ρ f = (2 : 𝓡)⁻¹ • x := by
  rw [second, he, smul_smul, mul_inv, _root_.mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hn), mul_one]

end secants

variable {r : Route} {l : Lattice}

namespace Port

section
variable (z : Port r l)

/-- Physical tilt parameter in the (ky,kd) splitting after normalizing by ν. -/
def ρ := l.angle z.j

def tiltK (t) := l.ν z.j • (z.box t).kd

def denom (c t) := z.K c t ⬝ᵥ z.K c t

/-- Pressure-drop coefficient (component lost in slip projection). -/
def drop (c t) := (z.K c t ⬝ᵥ (z.box t).kx) / z.denom c t

def slope (c t) := z.tiltK t ⬝ᵥ (z.K c t + z.K 0 t)

/-! Regularized secants around c = 0, without small denominators,
obtained by algebraic differencing. E.g.
`drop(c) = drop(0) + cρ * firstDrop(c)`,
`firstDrop(c) = firstDrop(0) + cρ * secondDrop(c)`. -/

def firstDrop (c t) :=
  ((z.tiltK t ⬝ᵥ (z.box t).kx) - z.drop 0 t * z.slope c t) / z.denom c t

def secondDrop (c t) :=
  (-z.drop 0 t * (z.tiltK t ⬝ᵥ z.tiltK t) - z.firstDrop 0 t * z.slope c t) / z.denom c t

def firstSlip (c t) :=
  -(z.drop c t • z.tiltK t + z.firstDrop c t • z.K 0 t)

def secondSlip (c t) :=
  -(z.firstDrop c t • z.tiltK t + z.secondDrop c t • z.K 0 t)

def firstAtom (c t) :=
  vecMulVec (z.firstSlip c t) (z.slip c t) +
    vecMulVec (z.slip 0 t) (z.firstSlip c t)

def secondAtom (c t) :=
  vecMulVec (z.firstSlip c t) (z.firstSlip c t) +
    (vecMulVec (z.secondSlip c t) (z.slip 0 t) +
      vecMulVec (z.slip 0 t) (z.secondSlip c t))

end

private theorem quotient {d d₀ n n₀ a b h : 𝓡} (e : d ≠ 0) (f : d₀ ≠ 0)
    (hd : d = d₀ + h * a) (hn : n = n₀ + h * b) :
    n / d = n₀ / d₀ + h * ((b - n₀ / d₀ * a) / d) := by
  field_simp
  rw [hd, hn]
  ring

namespace Good

variable [p : Params] [Separated p] {A : ℝ} {z : Port r l} (h : z.Good A)
include h

theorem angle_ne : z.ρ ≠ 0 := (h.lattice.angle_pos h.key).ne'

theorem tilt (c) : c * l.α = c * z.ρ * l.ν z.j := by
  rw [ρ, Lattice.angle, _root_.mul_assoc, div_mul_cancel₀ _ h.ν]

section
variable {t : 𝓡} (ht : t ∈ r.U) (c : 𝓡)
include ht

theorem tilt_K :
    z.K c t = z.K 0 t + (c * z.ρ) • z.tiltK t := by
  rw [h.K_parts ht, h.K_parts ht, zero_mul, zero_smul, add_zero,
    h.tilt, tiltK, smul_smul]

theorem tilt_denom :
    z.denom c t = z.denom 0 t + (c * z.ρ) * z.slope c t := by
  simp only [denom, slope]
  rw [h.tilt_K ht c]
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (z.K 0 t) (z.tiltK t)]
  ring

theorem tilt_drop :
    z.drop c t = z.drop 0 t + (c * z.ρ) * z.firstDrop c t := by
  refine quotient (d := z.denom c t) (d₀ := z.denom 0 t)
    (h.Ksq_ne ht c) (h.Ksq_ne ht 0) (h.tilt_denom ht c) ?_
  rw [h.tilt_K ht c, add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem tilt_firstDrop :
    z.firstDrop c t = z.firstDrop 0 t + (c * z.ρ) * z.secondDrop c t := by
  refine quotient (d := z.denom c t) (d₀ := z.denom 0 t)
    (h.Ksq_ne ht c) (h.Ksq_ne ht 0) (h.tilt_denom ht c) ?_
  simp only [slope, h.tilt_K ht c, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

omit [Separated p] in
theorem slip_drop :
    z.slip c t = (z.box t).kx - z.drop c t • z.K c t := by
  rw [h.slip ht, Stroke.projector, sub_mulVec, one_mulVec, smul_mulVec, GramTriple.outer_mulVec,
    smul_smul, mul_comm, ← div_eq_mul_inv]
  rfl

theorem tilt_slip :
    z.slip c t = z.slip 0 t + (c * z.ρ) • z.firstSlip c t := by
  rw [h.slip_drop ht c, h.slip_drop ht 0, firstSlip, h.tilt_K ht c,
    smul_add, h.tilt_drop ht c]
  module

theorem tilt_firstSlip :
    z.firstSlip c t = z.firstSlip 0 t + (c * z.ρ) • z.secondSlip c t := by
  rw [firstSlip, firstSlip, secondSlip, h.tilt_drop ht c, h.tilt_firstDrop ht c]
  module

theorem tilt_atom :
    z.atom c t = z.atom 0 t + (c * z.ρ) • z.firstAtom c t := by
  rw [atom, atom, firstAtom, h.tilt_slip ht c, add_vecMulVec, vecMulVec_add,
    smul_vecMulVec, vecMulVec_smul, add_assoc, add_comm (_ • _), smul_add]

theorem tilt_firstAtom :
    z.firstAtom c t = z.firstAtom 0 t + (c * z.ρ) • z.secondAtom c t := by
  rw [firstAtom, firstAtom, secondAtom, h.tilt_slip ht c,
    eq_sub_iff_add_eq.mpr (h.tilt_firstSlip ht c).symm]
  simp only [vecMulVec_add, sub_vecMulVec, vecMulVec_sub, vecMulVec_smul, smul_vecMulVec, smul_add]
  abel

theorem first_atom :
    first z.ρ (fun c => z.atom c t) = z.firstAtom 1 t :=
  first_eq h.angle_ne (by simpa only [one_mul] using h.tilt_atom ht 1)

theorem second_atom :
    second z.ρ (fun c => z.atom c t) =
      (2 : 𝓡)⁻¹ • (z.secondAtom 1 t + z.secondAtom (-1) t) := by
  apply second_eq h.angle_ne
  rw [h.tilt_atom ht 1, h.tilt_atom ht (-1), h.tilt_firstAtom ht 1, h.tilt_firstAtom ht (-1)]
  simp only [one_mul, neg_mul, add_sub_cancel_left, neg_smul, smul_add, smul_neg, smul_smul, sq]
  abel

end

variable {R : ℝ} {t u c : 𝓡}
  (ht : r.At R t) (hu : r.At R u) (hc : ‖c‖ ≤ 1)
include ht hu

theorem fee_tiltK : fee t u z.tiltK ≤ A ^ 5 * R := by
  simp only [fee, tiltK]
  have a := h.poise ht hu
  trop [a.kd, h.unit, a.ok]

private theorem fee_K0 : fee t u (z.K 0) ≤ A ^ 5 * R :=
  h.fee_K ht hu (by simp)

include hc

private theorem fee_denom : fee t u (fun t => (z.denom c t)⁻¹) ≤ A ^ 14 / R ^ 2 :=
  h.fee_KsqInv ht hu hc

theorem fee_drop : fee t u (z.drop c) ≤ A ^ 24 / R ^ 3 := by
  simp only [fee, drop]
  have a := h.poise ht hu
  trop [h.fee_K ht hu hc, a.kx, a.ok, h.fee_denom ht hu hc]

theorem fee_slope : fee t u (z.slope c) ≤ A ^ 10 * R ^ 2 := by
  simp only [fee, slope]
  trop [h.fee_K ht hu hc, h.fee_K0 ht hu, h.fee_tiltK ht hu, (h.poise ht hu).ok]

theorem fee_firstDrop : fee t u (z.firstDrop c) ≤ A ^ 48 / R ^ 3 := by
  simp only [fee, firstDrop]
  have a := h.poise ht hu
  trop [h.fee_drop ht hu (c := 0) (by simp), h.fee_tiltK ht hu, a.kx, a.ok,
    h.fee_denom ht hu hc, h.fee_slope ht hu hc]

theorem fee_secondDrop : fee t u (z.secondDrop c) ≤ A ^ 72 / R ^ 3 := by
  simp only [fee, secondDrop]
  trop [h.fee_drop ht hu (c := 0) (by simp), h.fee_tiltK ht hu,
    h.fee_firstDrop ht hu (c := 0) (by simp), (h.poise ht hu).ok,
    h.fee_denom ht hu hc, h.fee_slope ht hu hc]

theorem fee_firstSlip : fee t u (z.firstSlip c) ≤ A ^ 53 / R ^ 2 := by
  simp only [fee, firstSlip]
  trop [h.fee_drop ht hu hc, h.fee_tiltK ht hu, h.fee_K0 ht hu,
    h.fee_firstDrop ht hu hc, (h.poise ht hu).ok]

theorem fee_secondSlip : fee t u (z.secondSlip c) ≤ A ^ 77 / R ^ 2 := by
  simp only [fee, secondSlip]
  trop [h.fee_firstDrop ht hu hc, h.fee_tiltK ht hu, h.fee_K0 ht hu,
    h.fee_secondDrop ht hu hc, (h.poise ht hu).ok]

theorem fee_firstAtom : fee t u (z.firstAtom c) ≤ A ^ 82 / R ^ 4 := by
  simp only [fee, firstAtom]
  trop [h.fee_firstSlip ht hu hc, h.fee_slip ht hu hc, h.fee_slip ht hu (c := 0) (by simp),
    (h.poise ht hu).ok]

theorem fee_secondAtom : fee t u (z.secondAtom c) ≤ A ^ 106 / R ^ 4 := by
  simp only [fee, secondAtom]
  trop [h.fee_firstSlip ht hu hc, h.fee_secondSlip ht hu hc, h.fee_slip ht hu (c := 0) (by simp),
    (h.poise ht hu).ok]

end Good

section
variable (z : Port r l)

/-- Test slip against the y-column. At zero tilt this will be
precisely the η shape variable of the terminal frame. -/
def test (c t) := z.slip c t ⬝ᵥ (z.box t).y

/-- Ideal pitch. -/
def note (t) := z.test 0 t • z.slip 0 t

end

namespace Good
variable [p : Params] [Separated p] {A : ℝ} {z : Port r l} (h : z.Good A)
include h

section
variable {t : 𝓡} (ht : t ∈ r.U)
include ht

/-- Key *exact* tilt identity: slip is kx minus a multiple of K, and thus
perpendicular to d − cρ y. This will give both pitch and axial readings directly;
the second-order estimates above then serve to control plane pollution. -/
theorem slip_d (c) :
    z.slip c t ⬝ᵥ (z.stem.frame t).d = (c * z.ρ) * z.test c t := by
  rw [test, h.slip_drop ht, ← z.d, sub_dotProduct, sub_dotProduct,
    GramTriple.kx_d, GramTriple.kx_y, smul_dotProduct,
      smul_dotProduct, h.K_y ht, h.K_d ht, h.tilt, zero_sub,
    zero_sub, mul_neg, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem test_zero :
    z.test 0 t = (z.box t).shape.η := by
  rw [test, h.slip_zero ht, smul_dotProduct,
    ← (z.box t).dot_proj (h := (h.box_valid ht).X_d)]
  rfl

theorem note_eq :
    z.note t = ((z.box t).shape.η * (z.box t).shape.Q) • (z.box t).X := by
  rw [note, h.test_zero ht, h.slip_zero ht, smul_smul]

private theorem pitch_atom (c) :
    z.atom c t *ᵥ (z.stem.frame t).d = ((c * z.ρ) * z.test c t) • z.slip c t := by
  rw [atom, GramTriple.outer_mulVec, h.slip_d ht]

theorem first_pitch :
    first z.ρ (fun c => z.atom c t) *ᵥ (z.stem.frame t).d = z.test 1 t • z.slip 1 t := by
  rw [first, smul_mulVec, sub_mulVec, h.pitch_atom ht, h.pitch_atom ht, zero_mul,
    zero_mul, zero_smul, sub_zero, one_mul, mul_smul, inv_smul_smul₀ h.angle_ne]

theorem second_top :
    (z.stem.frame t).d ⬝ᵥ (second z.ρ (fun c => z.atom c t) *ᵥ (z.stem.frame t).d) =
      (z.test 1 t ^ 2 + z.test (-1) t ^ 2) / 2 := by
  simp only [second, smul_mulVec, sub_mulVec, h.pitch_atom ht,
    dotProduct_comm (z.stem.frame t).d, sub_dotProduct, smul_dotProduct, h.slip_d ht, smul_eq_mul]
  have := h.angle_ne
  field_simp
  ring

end

omit [Separated p] in
theorem note_ni : NearlyInternalOn z.note r.U :=
  let k := (h.probe 0).N_reg.ni
  (k.dot h.box_reg.fst.snd.ni).smul k

section
variable {R : ℝ} {t c : 𝓡} (ht : r.At R t)
include ht

theorem slip_err (hc : ‖c‖ ≤ 1) :
    ‖z.slip c t - z.slip 0 t‖ ≤ ‖z.ρ‖ * A ^ 53 / R ^ 2 := by
  rw [h.tilt_slip ht.mem c, add_sub_cancel_left]
  trop [fee_left (h.fee_firstSlip ht ht hc), hc, (h.poise ht ht).ok]

theorem test_bound (hc : ‖c‖ ≤ 1) :
    ‖z.test c t‖ ≤ A ^ 30 / R ^ 3 := by
  rw [test]
  have a := h.poise ht ht
  trop [fee_left (h.fee_slip ht ht hc), a.left.y, a.ok]

theorem test_err (hc : ‖c‖ ≤ 1) :
    ‖z.test c t - z.test 0 t‖ ≤ ‖z.ρ‖ * A ^ 54 / R ^ 3 := by
  rw [test, test, ← sub_dotProduct]
  have a := h.poise ht ht
  trop [h.slip_err ht hc, a.left.y, a.ok]

private theorem test_sq_err (hc : ‖c‖ ≤ 1) :
    ‖z.test c t ^ 2 - z.test 0 t ^ 2‖ ≤ ‖z.ρ‖ * A ^ 84 / R ^ 6 := by
  rw [sq_sub_sq]
  trop [h.test_bound ht hc, h.test_bound ht (c := 0) (by simp), h.test_err ht hc,
    (h.poise ht ht).ok]

theorem top_error :
    ‖(z.stem.frame t).d ⬝ᵥ (second z.ρ (fun c => z.atom c t) *ᵥ (z.stem.frame t).d)
      - (z.box t).shape.η ^ 2‖ ≤ ‖z.ρ‖ * A ^ 84 / R ^ 6 := by
  rw [h.second_top ht.mem, ← h.test_zero ht.mem,
    show ∀ x y z : 𝓡, (x + y) / 2 - z = ((x - z) + (y - z)) / 2 from by intros; ring]
  trop [h.test_sq_err ht (c := 1) (by simp), h.test_sq_err ht (c := -1) (by simp)]

end

theorem first_echo :
    Echo z.stem (fun t => first z.ρ (fun c => z.atom c t)) z.note (‖z.ρ‖ * A ^ 83) where
  price := by trop [h.price]
  ni := h.note_ni
  err {R t} ht := by
    rw [Stem.pitch, h.first_pitch ht.mem, note,
      ← sub_add_sub_cancel _ (z.test 1 t • z.slip 0 t), ← smul_sub, ← sub_smul]
    have hc : ‖(1 : 𝓡)‖ ≤ 1 := by simp
    trop [h.slip_err ht hc, h.test_err ht hc, h.test_bound ht hc,
      fee_left (h.fee_slip ht ht (c := 0) (by simp)), (h.poise ht ht).ok]

end Good
end Port

/-- Passing the ideal pitch through the last, same-tangent
clearing stroke costs no correction. -/
theorem Turn.Good.listen_note [p : Params] [Separated p] {A : ℝ}
    {z : Turn r l} (h : z.Good A) :
    EqOn (z.listen z.port.note) z.port.note r.U := by
  apply h.listen_fix
  intro t ht
  rw [h.port_valid.note_eq ht, h.child_X, dotProduct_smul, GramTriple.ky_X, smul_zero]

end Terminal

section Sleeve

/-!
## Passed sleeve bounds

For one template (through fixed strokes to a terminal probe)
consider its stress response panel, querying each of the three tilts.
After the single-particle calculation we give the space-time filing.

* Both secants are guarded (stress-size through pairs).
* The second secant's axial component reads the **square**
  of the shape skew at the terminal stem, up to tilt-small error.
* First secant reads the **mixed** column predicted by the profile
  input and its through-sleeve corrections (the ideal pitch
  passed by 'listen'), up to tilt-small error.

-/

variable [Scale]

open Route
open scoped Rates

/-- Family of responses to tilt with a given tilt step. -/
structure Panel where
  ρ : 𝓡
  raw : 𝓡 → Path

namespace Panel

def lin (v : Panel) : Path := fun t => first v.ρ (fun c => v.raw c t)
def quad (v : Panel) : Path := fun t => second v.ρ (fun c => v.raw c t)

/-- Regularity and pair-cost guard through the secants. -/
structure Safe (r : Route) (v : Panel) (A : ℝ) : Prop where
  ni c : NearlyInternalOn (v.raw c) r.U
  lin : Guard r v.lin A
  quad : Guard r v.quad A

end Panel

section particle

variable {r : Route} {l : Lattice} {A B C : ℝ} {v : Panel}

def Port.panel (z : Port r l) : Panel := ⟨z.ρ, z.atom⟩

def Turn.haul (z : Turn r l) (v : Panel) : Panel := ⟨v.ρ, fun c => z.pass (v.raw c)⟩

theorem Panel.Safe.mono (h : v.Safe r A) (ha : A ≤ B) : v.Safe r B :=
  ⟨h.ni, h.lin.mono ha, h.quad.mono ha⟩

/-- Both measurements are recorded on **un-normalized** d. -/
structure Reads (z : Stem r l) (v : Panel) (A : ℝ)
    (η : 𝓡 → 𝓡) (f : 𝓡 → AsymptoticVector3) : Prop where
  safe : v.Safe r A
  ax {R t} : r.At R t → ‖z.top v.quad t - η t ^ 2‖ ≤ ‖v.ρ‖ * A / R ^ 6
  mix : Echo z v.lin f (‖v.ρ‖ * A)

variable [p : Params]
variable {η : 𝓡 → 𝓡} {f : 𝓡 → AsymptoticVector3}

theorem Echo.mono {z : Stem r l} {S} (h : Echo z S f A) (hr : r.Good)
    (ha : A ≤ B) : Echo z S f B where
  price := h.price.trans ha
  ni := h.ni
  err ht := by trop [hr.one_le ht, h.err ht, h.price, ha]

theorem Reads.mono {z : Stem r l} (h : Reads z v A η f) (hr : r.Good) (ha : A ≤ B) :
    Reads z v B η f where
  safe := h.safe.mono ha
  ax ht := by trop [hr.one_le ht, h.ax ht, h.safe.lin.price, ha]
  mix := h.mix.mono hr (by trop [ha, h.safe.lin.price])

namespace Port.Good
variable {z : Port r l} (h : z.Good A)
include h

theorem atom_ni (c) : NearlyInternalOn (z.atom c) r.U :=
  let n := (h.probe c).N_reg.ni
  n.vecMulVec n

variable [Separated p]

theorem safe : z.panel.Safe r (A ^ 106) where
  ni := h.atom_ni
  lin := by
    refine ⟨by trop [h.price], (NearlyInternalOn.const _).smul ((h.atom_ni _).sub (h.atom_ni _)), ?_, ?_⟩
    · intro t _
      simp only [Matrix.IsSymm, panel, Panel.lin, first, atom, transpose_smul,
        transpose_sub, transpose_vecMulVec]
    · intro R t u ht hu
      simp only [fee, panel, Panel.lin, h.first_atom ht.mem, h.first_atom hu.mem]
      trop [h.fee_firstAtom ht hu (c := 1) (by simp), (h.poise ht hu).ok]
  quad := by
    have n := h.atom_ni
    refine ⟨by trop [h.price],
      (NearlyInternalOn.const _).smul (((n 1).sub (n 0)).sub ((n 0).sub (n (-1)))), ?_, ?_⟩
    · intro t _
      simp only [Matrix.IsSymm, panel, Panel.quad, second, atom, transpose_smul,
        transpose_sub, transpose_vecMulVec]
    · intro R t u ht hu
      simp only [fee, panel, Panel.quad, h.second_atom ht.mem, h.second_atom hu.mem]
      trop [h.fee_secondAtom ht hu (c := 1) (by simp),
        h.fee_secondAtom ht hu (c := -1) (by simp), (h.poise ht hu).ok]

theorem reads :
    Reads z.stem z.panel (A ^ 106) (fun t => (z.box t).shape.η) z.note where
  safe := h.safe
  ax {R t} ht := (h.top_error ht).trans (by simp only [panel]; trop [(h.poise ht ht).ok])
  mix := h.first_echo.mono h.run (by simp only [panel]; trop [h.price])

end Port.Good

namespace Turn.Good
variable {z : Turn r l} (h : z.Good A)
include h

/-- The first secant of the passed panel is the pass of the first secant. -/
theorem lin_eq (hv : v.Safe r B) :
    EqOn (z.haul v).lin (z.pass v.lin) r.U := by
  intro t ht
  unfold Panel.lin haul first
  rw [h.pass_smul ht ((hv.ni _).sub (hv.ni _)), h.pass_sub ht (hv.ni _) (hv.ni _)]

theorem quad_eq (hv : v.Safe r B) :
    EqOn (z.haul v).quad (z.pass v.quad) r.U := by
  intro t ht
  have x := (hv.ni 1).sub (hv.ni 0)
  have y := (hv.ni 0).sub (hv.ni (-1))
  unfold Panel.quad haul second
  rw [h.pass_smul ht (x.sub y), h.pass_sub ht x y,
    h.pass_sub ht (hv.ni _) (hv.ni _), h.pass_sub ht (hv.ni _) (hv.ni _)]

variable [Separated p]

theorem safe (hv : v.Safe r B) : (z.haul v).Safe r (B * A ^ 83) where
  ni c := h.stroke.pass_ni h.run.launch (hv.ni c)
  lin := (h.pass hv.lin).congr (h.lin_eq hv)
  quad := (h.pass hv.quad).congr (h.quad_eq hv)

/-- Single step of the readings estimate (pass child panel along a turn toward root;
no error mechanism besides the passed tilt error; still measured at its original rates
(depth to −6 for axial, depth to −5 for mixed), only with larger constant). -/
theorem haul_reads (hv : Reads z.child v B η f) :
    Reads z.stem (z.haul v) (B * A ^ 83) η (z.listen f) where
  safe := h.safe hv.safe
  ax {R t} ht := by
    rw [Stem.top, Stem.pitch, h.quad_eq hv.safe ht.mem, ← Stem.pitch, ← Stem.top, h.top ht.mem]
    simp only [haul]
    trop [hv.ax ht, h.run.one_le ht, h.price, hv.safe.lin.price]
  mix := ((h.echo hv.safe.lin hv.mix).transfer (h.lin_eq hv.safe)).mono h.run
    (by simp only [haul]; trop [h.price, hv.safe.lin.price])

theorem tail_reads :
    Reads z.stem (z.haul z.port.panel) (A ^ 6000)
      (fun t => (z.port.box t).shape.η) z.port.note := by
  have v := h.haul_reads h.port_valid.reads
  exact Reads.mono ⟨v.safe, v.ax, v.mix.congr h.listen_note⟩ h.run (by trop [h.price])

end Turn.Good

end particle

/-! ### Filing through a family of turns -/

variable [p : Params] {r : Route} {l : Lattice}

/-- Raw panel responses filed for any tilt up to norm 1. -/
def PanelFiles (r : Route) (δ : ℝ) (n : ℕ) (v : AsymptoticVector3 → Panel) : Prop :=
  ∀ c, ‖c‖ ≤ 1 → MovingDomain.HasLineExtensionBound (r.tier δ n) (fun p => (v p.2).raw c p.1)

/-- Poised family of stems with space-time filing at tier n. -/
structure StemFiles (δ : ℝ) (n : ℕ) (z : AsymptoticVector3 → Stem r l) (A : ℝ) : Prop where
  run : r.Good
  stack : (r.stack δ).OK r
  stem {x} : x ∈ r.Ω → (z x).Good A
  basis : MovingDomain.HasLineExtensionBound (r.tier δ n) (fun p => (z p.2).basis)
  F : MovingDomain.HasLineExtensionBound (r.tier δ n) (fun p => (z p.2).F p.1)

structure PortFiles (δ : ℝ) (n : ℕ) (z : AsymptoticVector3 → Port r l) (A : ℝ) : Prop
    extends StemFiles δ n (fun x => (z x).stem) A where
  key {x} : x ∈ r.Ω → (z x).j ∈ l.keys
  wave c : MovingDomain.HasLineExtensionBound (r.tier δ n) (fun p => (z p.2).wave c)

structure TurnFiles (δ : ℝ) (n : ℕ) (z : AsymptoticVector3 → Turn r l) (A : ℝ) : Prop
    extends PortFiles δ n (fun x => (z x).toPort) A where
  rate {x} : x ∈ r.Ω → ‖(z x).w‖ ≤ A
  g : MovingDomain.HasLineExtensionBound (r.tier δ n) (fun p => (z p.2).g)

variable {δ A : ℝ} {n : ℕ}

theorem static_file [Separated p]
    {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : AsymptoticVector3 → Y} (hf : MovingDomain.HasLineExtensionBound (r.land (ball 404.5)) f) :
    MovingDomain.HasLineExtensionBound (r.tier δ n) (fun p => f p.2) :=
  (hf.restrict (S := r.land (tierWays n)) ⟨Subset.rfl, fun _ => ways_top n⟩).comp
    (((r.stack δ).rung n).here r)

theorem Scene.Wide.root_files [Separated p] {s : Scene} (h : s.Wide δ) (hl : l.Good)
    (ha : cost 307 ^ 2 ≤ A) :
    StemFiles δ 0 (s.root l) A where
  run := h.good.run
  stack := h.stack
  stem hx := (h.good.root hl hx).mono ha
  basis := static_file h.good.basis.filed
  F := h.file

namespace StemFiles
variable {z : AsymptoticVector3 → Stem r l} (h : StemFiles δ n z A)
include h

theorem invF : MovingDomain.HasLineExtensionBound (r.tier δ n) (fun p => ((z p.2).F p.1)⁻¹) :=
  file_inv h.F (fun _ hp => (h.stem hp.2).det hp.1)

theorem kx : MovingDomain.HasLineExtensionBound (r.tier δ n) (fun p => (z p.2).basis.kx) :=
  file_kx h.basis

private theorem wave (j c) :
    MovingDomain.HasLineExtensionBound (r.tier δ n) (fun p => l.wave (z p.2).basis j c) := by
  have y := (file_ky h.basis).loan
  have d := (file_kd h.basis).loan
  exact ((y.sub ((LineExtensionBound.const _ _).smul
    (h.kx.loan.add ((LineExtensionBound.const _ _).smul y)))).add
    ((LineExtensionBound.const _ _).smul d)).filed

theorem turn [Separated p] {j} {w : AsymptoticVector3 → 𝓡} (hj : j ∈ l.keys)
    (hw : MovingDomain.LineExtensionBound (r.land (ball 404.5)) w A) :
    TurnFiles δ n (fun x => (z x).turn j (w x)) A := by
  refine ⟨⟨h, fun _ => hj, h.wave j⟩, fun hx => hw.bound hx, ?_⟩
  have d := divide_file (h := fun _ => l.ν j) (static_file hw.filed)
    (LineExtensionBound.const (r.tier δ n) _).filed
  exact (d.loan.smul h.kx.loan).filed

end StemFiles

namespace PortFiles
variable {z : AsymptoticVector3 → Port r l} (h : PortFiles δ n z A)
include h

theorem port {x} (hx : x ∈ r.Ω) : (z x).Good A := ⟨h.stem hx, h.key hx⟩

theorem K (c) : MovingDomain.HasLineExtensionBound (r.tier δ n) (fun p => (z p.2).K c p.1) :=
  (h.invF.loan.transpose.mulVec (h.wave c).loan).filed

variable [Separated p] (ha : A ≤ cost 330) {m : ℕ} (hm : n < m)
include ha hm

/-- The projector costs one narrowing. All operations on descendants use the narrower tier. -/
theorem proj {c} (hc : ‖c‖ ≤ 1) :
    MovingDomain.HasLineExtensionBound (r.tier δ m)
      (fun p => Stroke.projector ((z p.2).K c p.1)) := by
  have k := h.K c
  have d : MovingDomain.HasLineExtensionBound (r.tier δ (n + 1))
    (fun p => ((z p.2).K c p.1 ⬝ᵥ (z p.2).K c p.1)⁻¹) := by
    apply (h.stack.narrow n).inv (k.loan.dot k.loan).filed
    intro x hx
    change ‖(z x.2).K c x.1 ⬝ᵥ (z x.2).K c x.1‖ ∈ Icc (cost 404)⁻¹ (cost 404)
    have u := h.port hx.2
    have t := at_depth (r := r) hx.1
    constructor <;> trop [u.low_Ksq t c, fee_left (u.fee_K t t hc), (u.poise t t).ok, h.run.cap t, ha]
  have v := (k.restrict (h.stack.sub hm.le)).loan
  exact ((LineExtensionBound.const _ 1).sub
    ((d.restrict (h.stack.sub hm)).loan.smul (v.vecMulVec v))).filed

/-- Mobility, independent of the load. -/
theorem L {c} (hc : ‖c‖ ≤ 1) (g : AsymptoticVector3 → AsymptoticVector3) :
    MovingDomain.HasLineExtensionBound (r.tier δ m) (fun p =>
      (Stroke.flash (z p.2).stem.F ((z p.2).wave c) (g p.2)).L p.1) := by
  have v := (h.invF.restrict (h.stack.sub hm.le)).loan
  exact ((v.matMul (h.proj ha hm hc).loan).matMul v.transpose).filed

theorem panel : PanelFiles r δ m (fun x => (z x).panel) := by
  intro c hc
  have sub := h.stack.sub hm.le
  have mobility := h.L ha hm hc (fun x => (z x).stem.basis.kx)
  have a := mobility.loan.mulVec (h.kx.restrict sub).loan
  have b := (h.F.restrict sub).loan.mulVec a
  exact (b.vecMulVec b).filed

end PortFiles

namespace TurnFiles
variable [Separated p] {z : AsymptoticVector3 → Turn r l}
  (h : TurnFiles δ n z A) (ha : A ≤ cost 330) {m : ℕ} (hm : n < m)
include h ha hm

theorem stroke_L : MovingDomain.HasLineExtensionBound (r.tier δ m) (fun p => (z p.2).stroke.L p.1) :=
  h.L ha hm (c := 0) (by simp) (fun x => (z x).g)

theorem stroke_n : MovingDomain.HasLineExtensionBound (r.tier δ m) (fun p => (z p.2).stroke.n p.1) :=
  ((h.stroke_L ha hm).loan.mulVec (h.g.restrict (h.stack.sub hm.le)).loan).filed

theorem child : StemFiles δ m (fun x => (z x).child) (A ^ 54) where
  run := h.run
  stack := h.stack
  stem {x} hx := (show (z x).Good A from ⟨h.port hx, h.rate hx⟩).child
  basis := h.basis.restrict (h.stack.sub hm.le)
  F := by
    have v := (h.stack.ready m).primitive h.run.launch (h.stroke_n ha hm)
    have sub := h.stack.sub hm.le
    have k := ((h.wave 0).restrict sub).loan
    exact ((h.F.restrict sub).loan.matMul
      ((LineExtensionBound.const _ 1).add (v.loan.vecMulVec k))).filed

theorem tail : PortFiles δ m (fun x => (z x).port) (A ^ 54) :=
  ⟨h.child ha hm, h.key,
    fun c => (h.wave c).restrict (h.stack.sub hm.le)⟩

/-- No need to narrow the child-panel filing to pass it (parent stroke starts wider). -/
theorem haul {v} (hv : PanelFiles r δ m v) :
    PanelFiles r δ m (fun x => (z x).haul (v x)) := by
  intro c hc
  have sub := h.stack.sub hm.le
  have f := (h.F.restrict sub).loan
  have k := ((h.K 0).restrict sub).loan
  have s := (hv c hc).loan
  have e := (h.stack.ready m).primitive h.run.launch (f.transpose.mulVec (s.mulVec k)).filed
  have a := f.mulVec (h.stroke_n ha hm).loan
  have b := f.mulVec ((h.stroke_L ha hm).loan.mulVec e.loan)
  exact (s.add ((a.vecMulVec b).add (b.vecMulVec a))).filed

end TurnFiles

end Sleeve

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
