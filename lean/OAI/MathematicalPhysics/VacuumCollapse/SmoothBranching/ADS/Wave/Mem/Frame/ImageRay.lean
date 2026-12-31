module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KOrder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude

/-!
# Disintegrate a packet

Reflecting proof (ADS hmem, hcell). In the sky longitude and
normalized vertical band of a membrane, measure radiation moments.
Here one carrier or harmonic at a time.

* Resolve the two contravariant current components by angular momentum
  (jointly resolving total angular momentum, including the spin correction).
* In each observable, use the exact shear screen. Find a leading term
  and exhibit a packet-width factor in all remaining terms.
* In particular, for angular momentum only the axial component has
  leading order, eliminated upon subtracting signed radius times energy.

After the formulas we turn to Lipschitz control; in particular we
develop tools to suppress the longitude shear.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Frame

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Pack Matrix
open scoped ComplexConjugate KOrder

variable [Zoom]

/-- Type of local measurement. The last type also accepts a multiple
of an energy subtraction term. -/
inductive Flavor
  | q | u | l
  | a (w : Fin 3 → K) (γ : K)

def dirMomentum (frm : KS3) (x : Rad) (w : Fin 3 → K) (n : KS2) : K :=
  (angVal (fun z => kip (x z) (rang (frm.rotate *ᵥ w) x z)) (KS2.rotate frm n)).re

def dirEnergy (frm : KS3) (x : Rad) (n : KS2) : K :=
  (mρ x x (KS2.rotate frm n)).re

def dirImpact (frm : KS3) (x : Rad) (n : KS2) : Fin 3 → K :=
  frm.rotateᵀ *ᵥ (fun i => (mImpact x x (KS2.rotate frm n) i).re)

def east (φ : K) := arr3 (-K.sin φ) (K.cos φ) 0

abbrev radius (z : K) := K.sqrt (1-z^2)

def sense (c : Flavor) (ℓ η : K) (frm : KS3) (x : Rad) (y φ : K) : K :=
  let n := KS2.longitude φ (ℓ*y)
  match c with
  | .q => ℓ/2 * dirEnergy frm x n
  | .u => ℓ/2 * (east φ ⬝ᵥ dirImpact frm x n) / radius (ℓ*y)
  | .l => dirImpact frm x n 2 / 2
  | .a w γ => ℓ/2 * (dirMomentum frm x w n - γ*η*dirEnergy frm x n)

/-! ## Resolve the current -/

theorem rotate_cross3 (frm : KS3) (n v : Fin 3 → K) :
    frm.rotate *ᵥ cross3 n v = cross3 (frm.rotate *ᵥ n) (frm.rotate *ᵥ v) :=
  ((Reads.rep frm).rotate_mulVec ((Reads.rep n).cross3 (.rep v))).eq
    (((Reads.rep frm).rotate_mulVec (.rep n)).cross3 ((Reads.rep frm).rotate_mulVec (.rep v)))
    (.of_forall (S3.rotate_cross3 ..))

theorem current (x : Rad) (z v : Sp) :
    (momCurr x x z v).re = (kip (x z) (difZ x z v)).im := by
  have a (z : KC) : (z - conj z)/(2*KC.I) = z.im := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) KC.I_ne_zero)]
    apply KC.ext <;> simp; ring
  rw [momCurr, ← kip_conj_symm _ (x z), a]
  simp

theorem contract [ArcTheory] {x : Rad} (hx : ∀ z, HolAt x z) (n : KS2) (v : Fin 3 → K) :
    v ⬝ᵥ (fun i => (mImpact x x n i).re) =
    (angVal (fun z => kip (x z) (rang (cross3 n.1 v) x z)) n).re := by
  simp only [dotProduct, mImpact, angVal, re_integralZ, ← integralZ_const_mul, ← integralZ_sum]
  apply integralZ_congr'
  intro E _
  let z := (2*K.sqrt E) • momUnit n
  let m := 16 * K.pi^2 * max E 0
  rcases le_or_gt E 0 with h|h
  · simp [max_eq_right h]
  have d : Pack.dir z = n :=
    (Pack.dir_smul (mul_ne_zero two_ne_zero (K.sqrt_pos.mpr h).ne') _).trans (momUnit_spec _).1
  change (∑ i, v i * (m • momCurr x x z (bdir i z)).re) =
    (m • kip (x z) (rang (cross3 n.1 v) x z)).re
  rw [rang, ← d, spinGen_bdir, (hx z).difZ_dir_sum, kip_smul_right]
  simp [Fin.sum_univ_succ, (hx z).difZ_dir_smul, kip_add_right, kip_real_right, current]
  ring

theorem dirImpact_contract [ArcTheory] {x : Rad} (hx : ∀ z, HolAt x z)
    (frm : KS3) (n : KS2) (v : Fin 3 → K) :
    v ⬝ᵥ dirImpact frm x n = dirMomentum frm x (cross3 n.1 v) n := by
  rw [dirImpact, dotProduct_mulVec, vecMul_transpose, contract hx, dirMomentum, rotate_cross3]
  rfl

theorem dirEnergy_eq (frm : KS3) (x : Rad) (n : KS2) :
    dirEnergy frm x n =
      (angVal (fun z => kip (x z) (mADens 1 x z)) (KS2.rotate frm n)).re := by
  simp only [dirEnergy, mρ, mADens, Pi.one_apply, one_smul, kip_real_right]

/-! ## Shear and disintegration -/

def offset (ℓ β x : K) := β / |β| * ℓ*x

theorem screen_eq (L : Line) (ℓ x y φ : K) :
    L.screen ℓ (φ + offset ℓ L.β x) (arr2 x y) =
      (-(|L.β| *ℓ)*x + L.τ, φ, ℓ*y) := by
  simp only [Line.screen, offset, Line.σ]
  simp [sub_eq_add_neg, add_comm]

theorem unpack_re (L : Line) (ℓ : K) (a b : Rad) j g ψ Y :
    (conj (L.unpackOne ℓ j g a ψ Y) * L.unpackOne ℓ j g b ψ Y).re =
      2*K.pi*|L.β| *
        (conj (radiation L.frm a (L.screen ℓ ψ Y) j) *
          radiation L.frm b (L.screen ℓ ψ Y) j).re := by
  have h : 0 ≤ 2*K.pi*|L.β| := mul_nonneg
    (mul_nonneg (by norm_num) K.pi_pos.le) (abs_nonneg _)
  rw [← K.sq_sqrt h, sq, ← KC.smul_re]
  simp only [Line.unpackOne, Line.unpack, Line.developFilm, Line.factor, inv_inv,
    Pi.smul_apply, KC.smul_def, smul_eq_mul, map_mul, KC.conj_ofK,
    starRingEnd_self_apply, KC.ofK_mul]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (stamp ..), mul_comm (stamp ..),
    conj_stamp_mul_self, one_mul]

variable {s : RayRow} {p r e : ℝ} {ℓ : K} {L : Line} {g : Chirps}

section
variable [TubeTheory] [IntegrationTheory]

theorem radiation_int (ht : TunedPair s p r e ℓ L g)
    {a b} (ha : Tube p s a) (hb : Tube p s b) (φ z c : K) :
    IntegrableZ (fun t : K => (kip (radiation L.frm a (t+c,φ,z))
      (radiation L.frm b (t+c,φ,z))).re) volumeZ := by
  rw [(ht 0).frame]
  have f := ha.radiation (ht 0).row
  have k := hb.radiation (ht 0).row
  have l : Lifts (fun t : K => (t+c,φ,z)) := .pair (.add .id (.const _)) (.const _)
  obtain ⟨q,hq⟩ := exists_price (s.τ-c)
  refine integrableZ_volumeZ.mpr
    ⟨.re (.kip (l.post f.lifts) (l.post k.lifts)), min (-(-2*e)+ -p) q, fun t hn => ?_⟩
  have hi := ((ht 0).freq.inv.price.mul (f.support (t+c) φ z (fun h =>
    hn (by dsimp only; rw [h, kip_zero_left]; simp))).1)
  rw [inv_mul_cancel_left₀ (ht 0).freq.ne_zero] at hi
  have h := (hi.mono (min_le_left _ q)).add (hq.mono (min_le_right ..))
  rwa [← add_sub_assoc, sub_add_cancel, add_sub_cancel_right] at h

theorem disintegrate [PolarTheory] (ht : TunedPair s p r e ℓ L g) (hl : 0 < ℓ)
    {a b} (ha : Tube p s a) (hb : Tube p s b) (y φ : K) :
    ℓ/2 * (angVal (fun z => kip (a z) (b z)) (lon L.frm φ (ℓ*y))).re =
      ∑ j, ∫ᶻ x,
        let ψ := φ + offset ℓ L.β x
        ℓ^2 * (conj (L.unpackOne ℓ j (g j) a ψ (arr2 x y)) *
          L.unpackOne ℓ j (g j) b ψ (arr2 x y)).re := by
  have hq := (ht 0).row
  rw [angVal_radiation (ha.rad hq).nice (hb.rad hq).nice, KC.smul_re, re_integralZ]
  have hi := radiation_int ht ha hb φ (ℓ*y) 0
  simp only [add_zero] at hi
  have hp : 0 < |L.β| * ℓ := mul_pos (abs_pos.mpr (ht 0).valid.radius.ne_zero) hl
  rw [← volumeZ_translate L.τ hi,
    ← volumeZ_scale (radiation_int ht ha hb φ (ℓ*y) L.τ) (neg_ne_zero.mpr hp.ne'),
    smul_eq_mul, abs_neg, abs_of_pos hp, ← integralZ_sum]
  simp only [← integralZ_const_mul]
  apply integralZ_congr'
  intro x _
  rw [kip_pi, KC.re_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kip_kc, unpack_re, screen_eq, smul_eq_mul]
  rw [show Nat.card (Cart.Index K) = 1 by change Nat.card Unit = 1; simp, pow_one]
  ring

end

/-! ## Exact formula -/

/-- Quadratic data at a point in the packet profile. -/
structure Chip where
  sq : K
  energy : K
  x : K
  y : K
  twist : K

def chip (ℓ β : K) (g : K → K) (u : Pattern KC) (ψ : K) (v : Y) : Chip where
  sq := (u ψ v).normSq
  energy := β⁻¹ * g ψ * (u ψ v).normSq
  x := (conj (u ψ v) * difZ (u ψ) v (arr2 1 0)).im
  y := (conj (u ψ v) * difZ (u ψ) v (arr2 0 1)).im
  twist := ℓ * (conj (u ψ v) * difZ (fun p => u p v) ψ 1).im

def radial (w : Fin 3 → K) (φ : K) := w 0*K.cos φ + w 1*K.sin φ
def lateral (w : Fin 3 → K) (φ : K) := w 1*K.cos φ - w 0*K.sin φ

namespace Chip
variable (C : Chip) (ℓ β : K) (j : Fin 2) (y : K)

def qt := |β|⁻¹ * C.x + β⁻¹ * C.twist

def turn (k b d : K) : K :=
  let h := radius (ℓ*y)
  k * C.twist - y * b * h⁻¹ * (β*C.energy + ℓ*C.twist)
    - h * d * C.y - (ℓ * winding j * b * 2⁻¹ * h⁻¹) * C.sq

def swing (φ : K) (w : Fin 3 → K) :=
  w 2 * β * C.energy + ℓ * C.turn ℓ β j y (w 2) (radial w φ) (lateral w φ)

def tail (η φ : K) : Flavor → K
  | .q => C.qt β
  | .u => (radius (ℓ*y))⁻¹ * C.turn ℓ β j y (radius (ℓ*y)) (-(ℓ*y)) 0
  | .l => -(ℓ*y*y) * C.y
  | .a w γ => C.turn ℓ β j y (w 2) (radial w φ) (lateral w φ) - γ*η*C.qt β

end Chip

/-- Leading contribution of a helicity component, as a function of its
energy and transverse current. -/
def lead (β η E D : K) : Flavor → K
  | .q => E
  | .u => β * E
  | .l => D
  | .a w γ => (w 2 * β - γ * η) * E

def Chip.read (C : Chip) (ℓ β : K) (j : Fin 2) (y η φ : K) (c : Flavor) :=
  lead β η C.energy C.y c + ℓ * C.tail ℓ β j y η φ c

def slice (c : Flavor) (ℓ β η : K) (j : Fin 2) (g : K → K) (u : Pattern KC)
    (x y φ : K) : K :=
  (chip ℓ β g u (φ + offset ℓ β x) (arr2 x y)).read ℓ β j y η φ c

def raw (c : Flavor) (ℓ β η : K) (g : Chirps) (u : Sheets) (y φ : K) : K :=
  ∑ j, ∫ᶻ x, slice c ℓ β η j (g j) (u j) x y φ

instance : Zero Chip := ⟨⟨0,0,0,0,0⟩⟩

theorem chip_zero {u : Pattern KC} {ψ v} (h : u ψ v = 0) (ℓ β g) :
    chip ℓ β g u ψ v = 0 := by
  simp [chip, h]
  rfl

theorem Chip.turn_zero (ℓ β j y k b d) : (0 : Chip).turn ℓ β j y k b d = 0 := by
  unfold turn
  change _ * 0 - _ * (_ * 0 + _ * 0) - _ * 0 - _ * 0 = 0
  simp

theorem Chip.read_zero (ℓ β j y η φ c) : (0 : Chip).read ℓ β j y η φ c = 0 := by
  have hx : (0 : Chip).energy = 0 := rfl
  have hy : (0 : Chip).y = 0 := rfl
  have h : (0 : Chip).qt β = 0 := by change _ * 0 + _ * 0 = 0; simp
  cases c <;> simp [read, lead, tail, hx, hy, h, turn_zero]

theorem slice_zero {ℓ β x y φ} {u : Pattern KC}
    (h : u (φ + offset ℓ β x) (arr2 x y) = 0) (c η j g) :
    slice c ℓ β η j g u x y φ = 0 := by rw [slice, chip_zero h, Chip.read_zero]

section
private theorem lin (a b : KC) (c : K) :
    (a * (c • b)).re = c * (a*b).re := by
  rw [mul_smul_comm, KC.smul_re]

private theorem quad (a : KC) : (conj a * a).re = a.normSq := by
  rw [mul_comm, KC.mul_conj]; simp

private theorem imag (a b : KC) : (a * (-KC.I*b)).re = (a*b).im := by
  rw [mul_left_comm]; simp

variable (hβ : L.β ≠ 0) (hl : ℓ ≠ 0)
include hβ hl

theorem chip_energy (g u ψ v) :
    ℓ^2 * (conj (u ψ v) * L.energy ℓ g u ψ v).re =
      (chip ℓ L.β g u ψ v).energy + ℓ * (chip ℓ L.β g u ψ v).qt L.β := by
  simp only [Line.energy, axle, mul_add, KC.add_re, lin, quad, imag, Chip.qt, chip,
    mul_inv]
  field_simp
  ring

theorem chip_swing (g u j w x y φ) :
    let ψ := φ + offset ℓ L.β x
    let v := arr2 x y
    ℓ^2 * (conj (u ψ v) * L.ang ℓ j g w u ψ v).re =
      (chip ℓ L.β g u ψ v).swing ℓ L.β j y φ w := by
  simp only [Line.ang, screen_eq, axle, mul_add, KC.add_re, lin, quad, imag, Chip.swing,
    Chip.turn, radius, chip, lateral, radial]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp
  ring

end

namespace Chip
variable {C : Chip} {y : K}

theorem swing_zero (ℓ β j y φ w) : (0 : Chip).swing ℓ β j y φ w = 0 := by
  have : (0 : Chip).energy = 0 := rfl
  simp [swing,turn_zero,this]

theorem swing_u (h : C ≠ 0 → |ℓ*y| < 1) (β j η φ) :
    (radius (ℓ*y))⁻¹ *
        C.swing ℓ β j y φ (cross3 (KS2.longitude φ (ℓ*y)).1 (east φ)) =
      C.read ℓ β j y η φ .u := by
  by_cases hz : C = 0
  · rw [hz, swing_zero, read_zero, mul_zero]
  have hp := h hz
  have hs : radius (ℓ*y) ≠ 0 := (K.sqrt_pos.mpr (sub_pos.mpr (by
    simpa using sq_lt_sq.mpr (show |ℓ*y| < |(1:K)| by simpa using hp)))).ne'
  let w := cross3 (KS2.longitude φ (ℓ*y)).1 (east φ)
  have a : w 2 = radius (ℓ*y) ∧ radial w φ = -(ℓ*y) ∧ lateral w φ = 0 := by
    simp [w, KS2.longitude_val _ _ hp.le, radial, lateral, east, cross3]
    exact ⟨by linear_combination radius (ℓ*y) * K.sin_sq_add_cos_sq φ,
      by linear_combination -(ℓ*y) * K.sin_sq_add_cos_sq φ, by ring⟩
  dsimp only [w] at a
  rw [swing, a.1, a.2.1, a.2.2, read, lead, tail]
  field_simp

theorem swing_l (h : C ≠ 0 → |ℓ*y| < 1) (hl : ℓ ≠ 0) (β j η φ) :
    ℓ⁻¹ * C.swing ℓ β j y φ (cross3 (KS2.longitude φ (ℓ*y)).1 (Pi.single 2 1)) =
      C.read ℓ β j y η φ .l := by
  by_cases hz : C = 0
  · rw [hz, swing_zero, read_zero, mul_zero]
  have hp := h hz
  have e : (radius (ℓ*y))^2 = 1-(ℓ*y)^2 :=
    K.sq_sqrt (sub_nonneg.mpr (by
      simpa using sq_le_sq.mpr
        (show |ℓ*y| ≤ |(1:K)| by simpa using hp.le)))
  let w := cross3 (KS2.longitude φ (ℓ*y)).1 (Pi.single 2 1)
  have a : w 2 = 0 ∧ radial w φ = 0 ∧ lateral w φ = -radius (ℓ*y) := by
    simp [w, KS2.longitude_val _ _ hp.le, radial, lateral, cross3]
    exact ⟨by ring, by linear_combination -radius (ℓ*y) * K.sin_sq_add_cos_sq φ⟩
  dsimp only [w] at a
  rw [swing, a.1, a.2.1, a.2.2, read, lead, tail, zero_mul, zero_mul, zero_add,
    inv_mul_cancel_left₀ hl, turn]
  linear_combination C.y * e

theorem swing_a (β j η φ w γ) :
    C.swing ℓ β j y φ w - γ*η * (C.energy + ℓ*C.qt β) =
      C.read ℓ β j y η φ (.a w γ) := by
  rw [read, lead, tail, swing]; ring

end Chip

variable [Kinematics] [TubeTheory] [PolarTheory] [MomentTheory] [ArcTheory]
  [IntegrationTheory]

/-- Exact sensed data in packet coordinates, including the longitude shear. -/
theorem sense_render (ht : TunedPair s p r e ℓ L g) (hl : 0 < ℓ)
    {u : Sheets} (hu : ∀ j, CutWeb p r e (u j))
    (c : Flavor) (η y φ : K) :
    sense c ℓ η L.frm (L.render ℓ g u) y φ = raw c ℓ L.β η g u y φ := by
  let a := L.render ℓ g u
  let n := KS2.longitude φ (ℓ*y)
  let C j x := chip ℓ L.β (g j) (u j) (φ + offset ℓ L.β x) (arr2 x y)
  have hr := (ht 0).row
  have ha : Tube p s a := ht.render_tube hu
  have hβ := (ht 0).valid.radius.ne_zero
  have hup j : L.unpackOne ℓ j (g j) a = u j :=
    congrFun (ht.recover_render hu) j
  have hq : ℓ/2 * dirEnergy L.frm a n =
      ∑ j, ∫ᶻ x, (C j x).energy + ℓ*(C j x).qt L.β := by
    rw [dirEnergy_eq]
    exact (disintegrate ht hl ha
      (dens_laws.act_tube hr (.const 1) ha) y φ).trans (Finset.sum_congr rfl fun j _ =>
        integralZ_congr' fun x _ => by
          rw [(ht j).dens _ _ ha, hup]
          simp only [one_mul]
          exact chip_energy hβ hl.ne' ..)
  have hm w : ℓ/2 * dirMomentum L.frm a w n =
      ∑ j, ∫ᶻ x, (C j x).swing ℓ L.β j y φ w :=
    (disintegrate ht hl ha (ang_laws.tube hr ha _) y φ).trans
      (Finset.sum_congr rfl fun j _ => integralZ_congr' fun x _ => by
        rw [(ht j).ang _ _ ha, hup]
        exact chip_swing hβ hl.ne' ..)
  have hi := dirImpact_contract (ha.rad hr).band.holAt L.frm n
  have hs j x (hc : C j x ≠ 0) : |ℓ*y| < 1 := by
    have h : Price (-(p+r-2*e)) y := by
      simpa using (hu j).support (φ + offset ℓ L.β x) (arr2 x y)
        (fun he => hc (chip_zero he ..)) 1
    obtain ⟨q,hq,hf⟩ := hr.lower
    have he := (ht 0).freq.inv.price_iff.mp hf
    rw [← mon_zero]
    exact (((ht 0).scale.1.mul h).high (by linarith only [hq,he])).abs_lt_mon
  cases c with
  | q => exact hq
  | u =>
    change ℓ/2 * (east φ ⬝ᵥ dirImpact L.frm a n) / radius (ℓ*y) = _
    rw [hi, hm, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integralZ_const_mul]
    exact integralZ_congr' fun x _ => Chip.swing_u (hs j x) ..
  | l =>
    have eq : ℓ⁻¹ * (ℓ/2 * (Pi.single 2 1 ⬝ᵥ dirImpact L.frm a n)) =
        dirImpact L.frm a n 2 / 2 := by
      simp
      field_simp
    change dirImpact L.frm a n 2 / 2 = _
    rw [← eq, hi, hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integralZ_const_mul]
    exact integralZ_congr' fun x _ => Chip.swing_l (hs j x) hl.ne' ..
  | a w γ =>
    change ℓ/2 * (dirMomentum L.frm a w n - γ*η*dirEnergy L.frm a n) = _
    rw [mul_sub, hm, mul_left_comm, hq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integralZ_const_mul, ← integralZ_sub]
    exact integralZ_congr' fun _ _ => Chip.swing_a ..

end

/-! ## Liftability for angular observables -/

section
open ZoomCalc Pack Matrix
open scoped ComplexConjugate KOrder

variable [Zoom] {p : ℝ}

theorem angVal_eq {f : Sp → KC} (hf : AngBand p f) (n : KS2) (z : KS3)
    (hz : Pack.dir z.1 = n) :
    angVal f n = ∫ᶻ E, spJac E • f ((2*K.sqrt E) • z.1) := by
  apply integralZ_congr'
  intro E _
  unfold spJac
  congr 1
  by_cases h : 2*K.sqrt E = 0
  · simp [h]
  obtain ⟨θ,e⟩ := exists_sp_phase (z := (2*K.sqrt E) • z.1)
    (w := (2*K.sqrt E) • momUnit n)
    (by simp [erg, smul_dotProduct, dotProduct_smul, z.property, (momUnit_spec _).2])
    (by rw [Pack.dir_smul h, Pack.dir_smul h, hz, (momUnit_spec _).1])
  rw [← e, hf.phase]

variable [IntegrationTheory] [GenericAPI.FubiniTheory] {X R : Type} [Reps X R] {U : Set X}

theorem lifts_angVal {f : X → Sp → KC} {n : X → KS2}
    (hf : ∀ x ∈ U, AngBand p (f x))
    (hl : LiftPacket f U) (hn : LiftsOn n U) :
    LiftsOn (fun x => angVal (f x) (n x)) U := by
  apply liftsOn_descend_dir hn
  refine .congr (LiftsOn.integralZ (μ := volumeZ)
    (f := fun x E => spJac E • f x.1 ((2*K.sqrt E) • x.2.1)) ?_ ?_)
    (fun x hx => (angVal_eq (hf _ hx.1) _ _ hx.2).symm)
  · exact .smul (.mul (.const _) (.max (.snd .id) (.const _))) (hl.comp
      (.pair (.fst (.fst .id)) (.smul (.mul (.const _) LiftsOn.id.snd.sqrt)
        LiftsOn.id.fst.snd.ksph_val)) (fun _ hx => hx.1.1))
  · obtain ⟨t,ht,hs⟩ := exists_compactZ_of_price (A := K) (2*(-p))
    refine ⟨t,ht,Set.subset_univ _, fun x hx E _ he => hs E ?_⟩
    have h : 0 ≤ E := le_of_not_gt fun hn => he (by simp [spJac, max_eq_right hn.le])
    have e : erg ((2*K.sqrt E) • x.2.1) = E := by
      simp [erg, smul_dotProduct, dotProduct_smul, x.2.property]
      linear_combination K.sq_sqrt h
    rw [← e]
    exact price_erg.mpr ((hf _ hx.1).band.support _ (fun hz => he (by simp [hz])))

omit [IntegrationTheory] [GenericAPI.FubiniTheory] in
theorem rotate_lifts (frm : KS3) : Lifts (KS2.rotate frm) :=
  ⟨fun x => S2.rotate (rep frm) x, fun _ _ _ h => (Reads.rep frm).ks2_rotate h⟩

variable [MomentTheory]
variable {a : X → Rad} (ha : ∀ x ∈ U, RadBand p (a x))
  (hl : LiftPacket a U) (frm : KS3)

section
include ha hl

omit [IntegrationTheory] [GenericAPI.FubiniTheory] in
theorem energy_lifts {n : X → KS2} (hn : LiftsOn n U) :
    LiftsOn (fun x => dirEnergy frm (a x) (n x)) U :=
  ((dens_laws.lifts ha ha hl hl).comp (.pair .id (hn.post (rotate_lifts frm)))
    (fun _ h => h)).re

theorem momentum_lifts (w) {n : X → KS2} (hn : LiftsOn n U) :
    LiftsOn (fun x => dirMomentum frm (a x) w (n x)) U := by
  let v := frm.rotate *ᵥ w
  have hf := ang_laws.lifts (fun x h => (ha x h).band) (.const v) hl
  exact (lifts_angVal (fun x h => kip_angBand (ang_laws.rad (ha x h) v) (ha x h))
    (hl.kip hf) (hn.post (rotate_lifts frm))).re

theorem sense_lifts [ArcTheory] (c ℓ) {η} (he : LiftsOn η U) (y φ) :
    LiftsOn (fun x => sense c ℓ (η x) frm (a x) y φ) U := by
  let n := KS2.longitude φ (ℓ*y)
  have en := energy_lifts ha hl frm (.const n)
  have mom w := momentum_lifts ha hl frm w (.const n)
  have imp v : LiftsOn (fun x => v ⬝ᵥ dirImpact frm (a x) n) U :=
    (mom _).congr (fun x hx => (dirImpact_contract (ha x hx).band.holAt frm n v).symm)
  have i : LiftsOn (fun x => dirImpact frm (a x) n 2) U := by
    simpa using imp (Pi.single 2 1)
  cases c <;> simp only [sense, div_eq_mul_inv]
  · exact .mul (.const _) en
  · exact .mul (.mul (.const _) (imp _)) (.const _)
  · exact .mul i (.const _)
  · exact .mul (.const _) ((mom _).sub ((.mul (.const _) he : LiftsOn _ U).mul en))

end

section

variable [KAreaRender] [KAreaSym]
omit [IntegrationTheory] [GenericAPI.FubiniTheory] [MomentTheory] in
theorem prob_rotate {f : KS2 → K} (hf : Lifts f) :
    (∫ᶻ n, f (KS2.rotate frm n) ∂kProb2) = integralZ kProb2 f := by
  rw [kProb_integral ((rotate_lifts frm).post hf), kProb_integral hf, kArea2_rotate _ hf]

omit [IntegrationTheory] [GenericAPI.FubiniTheory]

theorem ang_globe (hp : 0 ≤ p) {f : Sp → KC} (hf : AngBand p f) :
    (∫ᶻ n, (angVal f (KS2.rotate frm n)).re ∂kProb2) = (∫ᶻ z, f z).re := by
  have e := angVal_int hf (.const 1)
  simp only [one_mul] at e
  rw [e, re_integralZ]
  exact prob_rotate frm (f := fun n => (angVal f n).re)
    ((angVal_regular hp hf).lifts.re.mono subset_kThick)

theorem momentum_globe (hp : 0 ≤ p) {x} (hx : RadBand p x) (w) :
    (∫ᶻ n, dirMomentum frm x w n ∂kProb2) = (kip2 x (rang (frm.rotate *ᵥ w) x)).re :=
  ang_globe frm hp (kip_angBand (ang_laws.rad hx _) hx)

theorem energy_globe (hp : 0 ≤ p) {x} (hx : RadBand p x) :
    (∫ᶻ n, dirEnergy frm x n ∂kProb2) = (kip2 x (mADens 1 x)).re := by
  simp only [kip2, mADens, Pi.one_apply, one_smul, kip_real_right]
  exact ang_globe frm hp (energyWt_angBand (kip_angBand hx hx))

end

end

section
open ZoomCalc Pack

variable [Zoom]

theorem dirEnergy_zero (frm n) : dirEnergy frm 0 n = 0 := by
  simp [dirEnergy_eq, angVal, kip_zero_left]

theorem dirMomentum_zero (frm w n) : dirMomentum frm 0 w n = 0 := by
  simp [dirMomentum, angVal, kip_zero_left]

theorem sense_zero (c ℓ η frm y φ) : sense c ℓ η frm 0 y φ = 0 := by
  have im n : dirImpact frm 0 n = 0 := by
    have z : mImpact 0 0 (KS2.rotate frm n) = 0 := by
      funext
      simp [mImpact, angVal, momCurr, kip_zero_left, kip_zero_right]
    rw [dirImpact, z]
    simp only [Pi.zero_apply, KC.zero_re]; exact Matrix.mulVec_zero _
  cases c <;> simp [sense, dirEnergy_zero, dirMomentum_zero, im]

theorem kip_ang [MomentTheory] {x : Rad} (hx : SoftZ x) (v) :
    (kip2 x (rang v x)).re = ∑ i, v i * (kip2 x (rang (Pi.single i 1) x)).re := by
  let T : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun v => (kip2 x (rang v x)).re
      map_add' := by
        intro v w
        have e := ang_laws.param hx v w 1 1
        simp only [one_smul] at e
        rw [e, kip2_add_right, KC.add_re]
      map_smul' := by
        intro c v
        have e := ang_laws.param hx v v c 0
        simp only [zero_smul, add_zero] at e
        rw [e, kip2_real_right, KC.smul_re]
        rfl }
  have e : (∑ i, v i • Pi.single i (1:K)) = v := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have h := congrArg T e.symm
  simp only [map_sum, map_smul] at h
  exact h

end

/-!
## Lipschitz price accounting for body portraits

Reflecting proof; cf. ADS `hcell` radiation moments.

The profiles on the sphere near a ruling ring are estimated by explicit
formulas per packet carrier or harmonic, with Lipschitz control in body
longitude. Here we develop bookkeeping tools for those estimates.

* `Hem`: a price-bound, optionally also paying for Lipschitz control
  (with a separate bandwidth parameter).
* Analyticity in the longitude can pay for the Lipschitz norm, and for
  suppressing the longitude shear.
* `Stencil`: bounded maps on good data with a cost for perturbation.
  Given two longitude curves of good data, differing little in Lipschitz
  norm, control their outputs in Lipschitz norm via extrapolation. This
  will be useful for normalizing oscillator profiles.
* `Wash`: price and regularity of a packet envelope. After paying
  transverse costs controlled by `d`, we still have a packet width
  improvement in the angular error estimate (`Wash.print_canceled`).
* `Close.print_compare`: accuracy of an unsheared leading-order prediction
  of radiation fields in the band.
-/

section
open ZoomCalc

variable [Zoom] {A B : Type} {v : Bool} {w p q r : ℝ}

/-- Price with optional Lipschitz control. The cost of a longitude
derivative is `w`. -/
structure Hem [AddCommGroup A] [Prices A] (v : Bool) (w p : ℝ) (f : K → A) : Prop where
  val : Price p f
  lip (hv : v = true) {r : ℝ} {φ ψ : K} (hd : Price r (φ-ψ)) :
    Price (p-w+r) (f φ - f ψ)

namespace Hem

section
variable [AddCommGroup A] [Prices A] {f g : K → A}

theorem point (h : Hem v w p f) (φ) : Price p (f φ) := h.val φ

theorem weaken (h : Hem v w p f) {w'} (hq : q ≤ p) (hq' : q-w' ≤ p-w) :
    Hem v w' q f :=
  ⟨h.val.mono hq, fun hv _ _ _ hd => (h.lip hv hd).mono (by gcongr)⟩

theorem mono (h : Hem v w p f) (hq : q ≤ p) : Hem v w q f :=
  h.weaken hq (by gcongr)

theorem widen (h : Hem v w p f) {w'} (hw : w ≤ w') : Hem v w' p f :=
  h.weaken le_rfl (by gcongr)

theorem both (h : Hem true w p f) : Hem v w p f :=
  ⟨h.val, fun _ => h.lip rfl⟩

theorem off (h : Price p f) : Hem false w p f :=
  ⟨h, fun hv => by cases hv⟩

theorem shift (h : Hem v w p f) (c : K) :
    Hem v w p (fun φ => f (φ + c)) where
  val _ := h.point _
  lip hv _ _ _ hd := h.lip hv (by rwa [add_sub_add_right_eq_sub])

theorem change {f' : K → A} (h : Hem v w p f) (he : ∀ φ, f φ = f' φ) :
    Hem v w p f' := funext he ▸ h

variable [PriceGroup A]

theorem const {a : A} (h : Price p a) : Hem v w p (fun _ => a) :=
  ⟨fun _ => h, fun _ _ _ _ _ => by rw [sub_self]; exact .zero⟩

theorem zero : Hem v w p (fun _ => (0 : A)) := const .zero

theorem neg (h : Hem v w p f) : Hem v w p (fun φ => - f φ) where
  val φ := (h.point φ).neg
  lip hv _ _ _ hd := by rw [neg_sub_neg]; exact h.lip hv hd.sub_symm

theorem add (h : Hem v w p f) (k : Hem v w p g) : Hem v w p (fun φ => f φ + g φ) where
  val φ := (h.point φ).add (k.point φ)
  lip hv _ _ _ hd := by rw [add_sub_add_comm]; exact (h.lip hv hd).add (k.lip hv hd)

theorem sub (h : Hem v w p f) (k : Hem v w p g) : Hem v w p (fun φ => f φ - g φ) :=
  (h.add k.neg).change fun _ => (sub_eq_add_neg _ _).symm

theorem sub_trans {i : K → A} (h : Hem v w p (fun φ => f φ - g φ))
    (k : Hem v w p (fun φ => g φ - i φ)) : Hem v w p (fun φ => f φ - i φ) :=
  (h.add k).change fun _ => sub_add_sub_cancel _ _ _

theorem sum {ι : Type*} {s : Finset ι} {g : ι → K → A} (h : ∀ i ∈ s, Hem v w p (g i)) :
    Hem v w p (fun φ => ∑ i ∈ s, g i φ) where
  val φ := .sum fun i hi => (h i hi).point φ
  lip hv _ _ _ hd := by rw [← Finset.sum_sub_distrib]; exact .sum fun i hi => (h i hi).lip hv hd

end

section
variable [AddCommGroup A] [Prices A] [AddCommGroup B] [Prices B]

theorem pair {f : K → A} {g : K → B} (h : Hem v w p f) (k : Hem v w p g) :
    Hem v w p (fun φ => (f φ, g φ)) where
  val φ := ⟨h.point φ, k.point φ⟩
  lip hv _ _ _ hd := ⟨h.lip hv hd, k.lip hv hd⟩

theorem fst {f : K → A × B} (h : Hem v w p f) : Hem v w p (fun φ => (f φ).1) where
  val φ := (h.point φ).fst
  lip hv _ _ _ hd := (h.lip hv hd).fst

theorem snd {f : K → A × B} (h : Hem v w p f) : Hem v w p (fun φ => (f φ).2) where
  val φ := (h.point φ).snd
  lip hv _ _ _ hd := (h.lip hv hd).snd

variable {ι : Type}

theorem pi {f : K → ι → A} (h : ∀ i, Hem v w p (fun φ => f φ i)) : Hem v w p f where
  val φ i := (h i).point φ
  lip hv _ _ _ hd i := (h i).lip hv hd

theorem apply {f : K → ι → A} (h : Hem v w p f) (i : ι) :
    Hem v w p (fun φ => f φ i) where
  val φ := h.point φ i
  lip hv _ _ _ hd := h.lip hv hd i

end

theorem smul [Ring A] [Prices A] [AddCommGroup B] [Prices B] [Module A B]
    [PriceGroup B] [PriceSMul A B] {f : K → A} {g : K → B}
    (h : Hem v w p f) (k : Hem v w q g) :
    Hem v w (p+q) (fun φ => f φ • g φ) where
  val φ := (h.point φ).smul (k.point φ)
  lip hv r φ ψ hd := by
    apply Price.sub_trans (b := f φ • g ψ)
    · rw [← smul_sub]
      exact ((h.point φ).smul (k.lip hv hd)).mono (le_of_eq (by ring))
    · rw [← sub_smul]
      exact ((h.lip hv hd).smul (k.point ψ)).mono (le_of_eq (by ring))

theorem mul [Ring A] [Prices A] [PriceGroup A] [PriceMul A]
    {f g : K → A} (h : Hem v w p f) (k : Hem v w q g) :
    Hem v w (p+q) (fun φ => f φ * g φ) :=
  h.smul k

section
variable [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f : K → A}

theorem analytic (ha : ∀ φ, Hol f (disc w φ)) (hp : Price p f) : Hem v w p f where
  val := hp
  lip _ t φ ψ hd := by
    rcases le_or_gt t w with h | h
    · exact ((hp φ).sub (hp ψ)).mono (by linarith only [h])
    · exact ((ha ψ).price_sub_disc (fun _ _ => hp _) (show φ ∈ disc w ψ from hd.high h)
        mem_disc_self hd).mono (le_of_eq (by ring))

/-- Differentiate in a transverse or longitudinal variable. -/
theorem deriv [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {F : K → B → A} {b d : B}
    (ha : ∀ φ, Hol (F φ) (disc r b)) (h : ∀ x ∈ disc r b, Hem v w p (fun φ => F φ x))
    (hd : Price q d) : Hem v w (p+q-r) (fun φ => difZ (F φ) b d) where
  val φ := (ha φ).price_difZ_disc (fun _ hx => (h _ hx).point _) mem_disc_self hd
  lip hv t φ ψ hl := by
    have hder (φ) := ((ha φ).at_disc mem_disc_self).hasDifZ d
    rw [← ((hder φ).sub (hder ψ)).difZ]
    exact (((ha φ).sub (ha ψ)).price_difZ_disc
      (fun _ hx => (h _ hx).lip hv hl) mem_disc_self hd).mono (le_of_eq (by ring))

theorem arc_deriv {F : K → K → A}
    (ha : ∀ φ, Arc (F φ)) (h : ∀ t ∈ delta, Hem v w p (fun φ => F φ t)) :
    Hem v w p (fun φ => difZ (F φ) 0 1) := by
  rw [delta_eq_disc] at h
  have hx := deriv (b := (0 : K)) (r := 0) (fun φ => delta_eq_disc ▸ (ha φ).hol) h Price.one
  simpa only [add_zero, sub_zero] using hx

theorem arc_sub {F : K → K → A}
    (ha : ∀ φ, Arc (F φ)) (h : ∀ t ∈ delta, Hem v w p (fun φ => F φ t))
    {t} (ht : t ∈ delta) (hp : Price q t) :
    Hem v w (p+q) (fun φ => F φ t - F φ 0) where
  val φ := (ha φ).price_sub (fun _ hu => (h _ hu).point _) ht zero_mem_delta
    (by rwa [sub_zero])
  lip hv s φ ψ hd := by
    rw [sub_sub_sub_comm]
    exact (((ha φ).sub (ha ψ)).price_sub (fun _ hu => (h _ hu).lip hv hd)
      ht zero_mem_delta (show Price q (t-0) by rwa [sub_zero])).mono (le_of_eq (by ring))

omit [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A] in
private theorem offset (ha : ∀ φ, Hol f (disc r φ)) (φ x : K) :
    Hol (fun t => f (φ + t)) (disc r x) := by
  refine (ha (φ+x)).comp ((Hol.const _).add .id) fun t ht => ?_
  rwa [mem_disc, add_sub_add_left_eq_sub]

theorem lon (h : Hem v w p f) (ha : ∀ φ, Hol f (disc r φ)) :
    Hem v w (p-r) (fun φ => difZ f φ 1) := by
  have hd := deriv (b := 0) (fun φ => offset ha φ 0) (fun x _ => h.shift x) Price.one
  rw [add_zero] at hd
  apply hd.change
  intro φ
  simpa only [smul_eq_mul, mul_one] using difZ_line (f := f) (x := φ) (v := 1)

/-- Pay for suppressing a small longitude shift, in Lipschitz norm. -/
theorem lag (h : Hem true w p f) (ha : ∀ φ, Hol f (disc r φ)) {c} (hc : Price q c) :
    Hem true r (p-w+q) (fun φ => f (φ+c) - f φ) where
  val _ := h.lip rfl (by rwa [add_sub_cancel_left])
  lip _ t φ ψ hd := by
    rw [sub_sub_sub_comm]
    let G x := f (φ + x) - f (ψ + x)
    have hg : Hem true r (p-w+t) G :=
      analytic (fun _ => (offset ha φ _).sub (offset ha ψ _))
        (fun x => (h.shift x).lip rfl hd)
    have hb := hg.lip rfl (show Price q (c-0) by rwa [sub_zero])
    simp only [G, add_zero] at hb
    exact hb.mono (le_of_eq (by ring))

end
end Hem

/-- Analytic perturbation of good inputs at cost `r`; `p` is the
output price. -/
structure Stencil [AddCommGroup A] [Module K A] [Prices A] [Prices B] [Arcs B]
    (r p : ℝ) (H : A → Prop) (F : A → B) : Prop where
  val {x} (hx : H x) : Price p (F x)
  chord {x y} (hx : H x) (hy : H y) {s : K} (hd : Price r (s • (y-x))) :
    (∀ t ∈ delta, H (x + t • s • (y-x))) ∧ Arc (fun t => F (x + t • s • (y-x)))

namespace Stencil

variable [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [PriceSMul K A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {H : A → Prop} {F : A → B}
  (hf : Stencil r p H F)
include hf

theorem diff {x y} (hx : H x) (hy : H y) (hd : Price q (y-x)) :
    Price (p+q-r) (F y - F x) := by
  rcases le_or_gt q r with h | h
  · exact ((hf.val hy).sub (hf.val hx)).mono (by linarith only [h])
  let s := mon (r-q)
  have he : ExactPrice (r-q) s := .mon _
  obtain ⟨has, ha⟩ := hf.chord hx hy ((he.price.smul hd).mono (le_of_eq (by ring)))
  have hb := ha.price_sub (fun _ ht => hf.val (has _ ht))
    (he.inv.price.high (by linarith only [h])) zero_mem_delta
    (show Price (-(r-q)) (s⁻¹-0) by rw [sub_zero]; exact he.inv.price)

  rw [zero_smul, add_zero, inv_smul_smul₀ he.ne_zero, add_sub_cancel] at hb
  exact hb.mono (le_of_eq (by ring))

variable {u : ℝ} {x y : K → A}

theorem curve (hu : u ≤ r)
    (hx : ∀ φ, H (x φ)) (hx' : Hem v w u x) :
    Hem v w (p+u-r) (fun φ => F (x φ)) where
  val φ := (hf.val (hx φ)).mono (by linarith only [hu])
  lip hv _ _ _ hd :=
    (hf.diff (hx _) (hx _) (hx'.lip hv hd)).mono (le_of_eq (by ring))

variable [PriceGroup A]

/-- Compare two longitude curves of good data, with a gain
in their difference. -/
theorem change (hu : u ≤ r)
    (hx : ∀ φ, H (x φ)) (hy : ∀ φ, H (y φ))
    (hx' : Hem v w u x) (hy' : Hem v w u y)
    (hxy : Hem v w q (fun φ => y φ - x φ)) :
    Hem v w (p+u+q-2*r) (fun φ => F (y φ) - F (x φ)) := by
  rcases le_or_gt q r with h | h
  · exact ((hf.curve hu hy hy').sub (hf.curve hu hx hx')).mono (by linarith only [h])
  let s := mon (r-q)
  have he : ExactPrice (r-q) s := .mon _
  have hi : s⁻¹ ∈ delta := he.inv.price.high (by linarith only [h])
  have hd : Hem v w r (fun φ => s • (y φ - x φ)) :=
    ((Hem.const he.price).smul hxy).mono (le_of_eq (by ring))
  have ha (φ) := hf.chord (hx φ) (hy φ) (hd.point φ)
  have hc (t) (ht : t ∈ delta) :=
    hf.curve hu (fun φ => (ha φ).1 t ht)
      (hx'.add (((Hem.const (mem_delta.mp ht).price).smul hd).mono (by simpa using hu)))
  have hb := Hem.arc_sub (fun φ => (ha φ).2) hc hi he.inv.price
  apply (hb.mono (q := p+u+q-2*r) (le_of_eq (by ring))).change
  intro φ
  rw [zero_smul, add_zero, inv_smul_smul₀ he.ne_zero, add_sub_cancel]

end Stencil

/-! ## Propagating liftability -/

/-- Liftability in the summation variable propagates along a disc
of parameter values. Thus true moment representatives only needed
at parameters close to zero. -/
theorem continueLift [ArcTheory] {X R : Type} [Reps X R] {U : Set X} {f : K → X → K}
    (ha : ∀ x ∈ U, Arc (fun t => f t x)) (hp : ∀ t ∈ delta, ∀ x ∈ U, Price p (f t x))
    (hr : 0 < r) (hl : ∀ t, Price r t → LiftsOn (f t) U)
    {t} (ht : t ∈ delta) : LiftsOn (f t) U := by
  let a (m : ℕ) x := coeffZ (fun t => f t x) m
  have hc m : LiftsOn (a m) U := by
    apply LiftsOn.limit
    intro q
    obtain ⟨n,u,c,hu,-,e⟩ := arc_interp_coeffZ (fun x : U => ha x.1 x.2)
      (fun _ ht => ⟨_, fun x => hp _ ht _ x.2⟩) hr q m
    exact ⟨_, .sum fun j _ => .smul (.const (c j)) (hl _ (hu j)), fun x hx => (e ⟨x,hx⟩).sub_symm⟩
  apply LiftsOn.limit
  intro q
  obtain ⟨s, hs, ht⟩ := ht
  obtain ⟨n, hn⟩ := exists_nat_gt ((q-p)/s)
  rw [div_lt_iff₀ hs] at hn
  exact ⟨_, .sum fun i (_ : i ∈ Finset.range n) => .smul (.const (t^i)) (hc i), fun x hx =>
    ((ha x hx).price_sub_sum_range (fun _ hs => hp _ hs x hx) hs ht n).sub_symm.mono
      (by linarith only [hn])⟩

end

/-! ## Estimates per carrier or harmonic -/

open ZoomCalc
open scoped KOrder ComplexConjugate

variable [Zoom] {v : Bool} {p q b d r w : ℝ}

namespace Hem

theorem mul0 {A : Type} [Ring A] [Prices A] [PriceGroup A] [PriceMul A]
    {f g : K → A} (h : Hem v w 0 f) (k : Hem v w p g) :
    Hem v w p (fun φ => f φ * g φ) := by simpa only [zero_add] using h.mul k

theorem cross {A : Type} [Ring A] [Prices A] [PriceGroup A] [PriceMul A]
    {f g t u : K → A} (h : Hem v w p f) (k : Hem v w q u) (a : ℝ)
    (hd : Hem v w (p+a) (fun φ => f φ - g φ))
    (kd : Hem v w (q+a) (fun φ => t φ - u φ)) :
    Hem v w (p+q+a) (fun φ => f φ * t φ - g φ * u φ) :=
  .sub_trans
    (((h.mul kd).mono (by rw [add_assoc])).change fun _ => mul_sub ..)
    (((hd.mul k).mono (by rw [add_right_comm])).change fun _ => sub_mul ..)

theorem im {f : K → KC} (h : Hem v w p f) : Hem v w p (fun φ => (f φ).im) where
  val φ := (h.point φ).im
  lip hv _ _ _ hd := by rw [← KC.sub_im]; exact (h.lip hv hd).im

theorem re {f : K → KC} (h : Hem v w p f) : Hem v w p (fun φ => (f φ).re) where
  val φ := (h.point φ).re
  lip hv _ _ _ hd := by rw [← KC.sub_re]; exact (h.lip hv hd).re

theorem «conj» {f : K → KC} (h : Hem v w p f) : Hem v w p (fun φ => conj (f φ)) where
  val φ := (h.point φ).conj
  lip hv _ _ _ hd := by rw [← map_sub]; exact (h.lip hv hd).conj

theorem sin : Hem v 0 0 K.sin := ⟨Price.sin, fun _ _ _ _ hd => by simpa using hd.sin_sub⟩

theorem cos : Hem v 0 0 K.cos := ⟨Price.cos, fun _ _ _ _ hd => by simpa using hd.cos_sub⟩

end Hem

private theorem sq_re (z : KC) : (z * conj z).re = z.normSq := by rw [KC.mul_conj]; simp

/-- Safe flavors. -/
def Flavor.Mild : Flavor → Prop
  | .a W γ => Price 0 W ∧ Price 0 γ
  | _ => True

/-- Special angular subtraction reading. -/
def Flavor.Canceled (c : Flavor) : Prop := ∃ W, c = .a W (W 2)

open Pack

/-- A packet envelope. The step size d controls all transverse costs.
Use w = 0 for carriers; allow w ≈ r on harmonics. -/
structure Wash (v : Bool) (w r d p : ℝ) (ℓ β η : K)
    (g : Chirps) (u : Sheets) : Prop where
  width : 0 ≤ w
  step : 0 ≤ d
  lt : d < r
  scale : Price r ℓ
  beta : ExactPrice 0 β
  weight : Price 0 η
  web (j) : Web (r+d) d d (u j)
  ribbon (j) : Ribbon (r+d) (g j)
  shear (j) : Hem v w (-d) (g j)
  amplitude (j) : Hem v w p (u j)

/-- Unshifted leading contribution. -/
def Chip.van (C : Chip) (β η : K) (c : Flavor) := lead β η C.energy C.y c

def spot (ink : Bool) (c : Flavor) (ℓ β η : K) (g : Chirps) (u : Sheets)
    (j : Fin 2) (x y φ : K) : K :=
  if ink then (chip ℓ β (g j) (u j) φ (arr2 x y)).van β η c
  else slice c ℓ β η j (g j) (u j) x y φ

/-- Full raw or leading-order. -/
def printSpot (ink : Bool) (c : Flavor) (ℓ β η : K) (g : Chirps) (u : Sheets) (y φ : K) :=
  ∑ j, ∫ᶻ x, spot ink c ℓ β η g u j x y φ

variable {c : Flavor} {ℓ β η x y : K} {g : Chirps} {u : Sheets}

theorem lead_hem (hc : c.Mild) (hb : Price 0 β) (he : Price 0 η)
    {E L : K → K} (hE : Hem v w p E) (hL : Hem v w p L) :
    Hem v w p (fun φ => lead β η (E φ) (L φ) c) := by
  cases c with
  | q => exact hE
  | u => exact (Hem.const hb).mul0 hE
  | l => exact hL
  | a W γ =>
    have h : Price 0 (W 2*β-γ*η) := by simpa using ((hc.1 2).mul hb).sub (hc.2.mul he)
    exact (Hem.const h).mul0 hE

theorem van_canceled (hc : c.Canceled) (β : K) (C : Chip) : C.van β β c = 0 := by
  obtain ⟨W,rfl⟩ := hc
  simp [Chip.van, lead]

structure Pigmented (v : Bool) (w p : ℝ) (C : K → Chip) : Prop where
  sq : Hem v w p (fun φ => (C φ).sq)
  energy : Hem v w p (fun φ => (C φ).energy)
  x : Hem v w p (fun φ => (C φ).x)
  y : Hem v w p (fun φ => (C φ).y)
  twist : Hem v w p (fun φ => (C φ).twist)

namespace Wash

variable (h : Wash v w r d p ℓ β η g u)
include h

theorem radius_exact (hy : Price (-d) y) : ExactPrice 0 (radius (ℓ*y)) := by
  have hz := h.scale.mul hy
  have hs : High 0 ((ℓ*y)^2) := by rw [sq]; exact (hz.mul hz).high (by linarith only [h.lt])
  have a := hs.abs_lt_mon
  rw [mon_zero, abs_of_nonneg (sq_nonneg _)] at a
  simpa [radius] using (ExactPrice.one.sub hs).sqrt (sub_nonneg.mpr a.le)

theorem tail {C : K → Chip} (hc : c.Mild) (hy : Price (-d) y)
    (hC : Pigmented v w b C) (j) :
    Hem v w (b-d) (fun φ => (C φ).tail ℓ β j y η φ c) := by
  have hle : b-d ≤ b := sub_le_self _ h.step
  have hi := h.radius_exact hy
  have ir : Price 0 (radius (ℓ*y))⁻¹ := by simpa using hi.inv.1
  have hz : Price 0 (ℓ*y) := (h.scale.mul hy).mono (by linarith only [h.lt])
  have hℓ : Price 0 ℓ := h.scale.mono (h.step.trans h.lt.le)
  have qt : Hem v w b (fun φ => (C φ).qt β) :=
    ((Hem.const (by simpa using h.beta.abs.inv.1)).mul0 hC.x).add
      ((Hem.const (by simpa using h.beta.inv.1)).mul0 hC.twist)
  have turn (k : K) (hk : Price 0 k) {a e} (ha : Hem v w 0 a) (he : Hem v w 0 e) :
      Hem v w (b-d) (fun φ => (C φ).turn ℓ β j y k (a φ) (e φ)) := by
    have four : Price 0 (4 : K) := by simpa only [map_inv₀, map_ofNat] using Price.real 4
    have hj : Price 0 (winding j) := by fin_cases j; exact four.neg; exact four
    have hk₂ : Price 0 (2 : K)⁻¹ := by simpa only [map_inv₀, map_ofNat] using Price.real (2⁻¹)
    apply Hem.sub _ ((((Hem.const (by simpa using hℓ.mul hj)).mul0 ha).mul0
      (.const hk₂) |>.mul0 (.const ir)).mul0 hC.sq |>.mono hle)
    apply Hem.sub _ ((((Hem.const hi.1).mul0 he).mul0 hC.y).mono hle)
    apply Hem.sub (((Hem.const hk).mul0 hC.twist).mono hle)

    exact ((((Hem.const hy).mul ha).mul (.const ir)).mul
      (((Hem.const h.beta.1).mul0 hC.energy).add ((Hem.const hℓ).mul0 hC.twist))).mono
        (by linarith only)
  cases c with
  | q => exact qt.mono hle
  | u => exact (Hem.const ir).mul0 (turn _ hi.1 (.const hz.neg) .zero)
  | l => exact ((Hem.const (hz.mul hy).neg).mul hC.y).mono (by linarith only)
  | a W γ =>
    have cs := (Hem.cos (v := v)).widen h.width
    have sn := (Hem.sin (v := v)).widen h.width
    have ct : Price 0 (γ*η) := by simpa using hc.2.mul h.weight
    exact (turn _ (hc.1 2)
      (((Hem.const (hc.1 0)).mul0 cs).add ((Hem.const (hc.1 1)).mul0 sn))
      (((Hem.const (hc.1 1)).mul0 cs).sub ((Hem.const (hc.1 0)).mul0 sn))).sub
      (((Hem.const ct).mul0 qt).mono hle)

theorem spot_support (ink c j φ) (hn : spot ink c ℓ β η g u j x y φ ≠ 0) :
    Price (-d) x ∧ Price (-d) y := by
  suffices hy : Price (-d) (arr2 x y) from ⟨hy 0, hy 1⟩
  by_contra hy
  apply hn
  cases ink
  · exact slice_zero ((h.web j).eq_zero _ hy) ..
  · rw [spot, ite_eq_left rfl, chip_zero ((h.web j).eq_zero _ hy), Chip.van]
    cases c <;> simp [lead, show (0 : Chip).energy = 0 from rfl, show (0 : Chip).y = 0 from rfl]

variable [ArcTheory]

theorem diffY (j) (z : Y) {a : Y} (ha : Price 0 a) :
    Hem v w (p-d) (fun φ => difZ (u j φ) z a) :=
  (Hem.deriv (fun φ => ((h.web j).band φ).hol z)
    (fun z _ => (h.amplitude j).apply z) ha).mono (by rw [add_zero])

omit [ArcTheory] in
theorem sq (j) (z : Y) : Hem v w (p+p) (fun φ => (u j φ z).normSq) :=
  (((h.amplitude j).apply z).mul ((h.amplitude j).apply z).conj).re.change fun _ => sq_re _

omit h [ArcTheory] in
private theorem e₂ : Price 0 (arr2 (0:K) 1) := by
  intro i
  fin_cases i
  · exact .zero
  · exact .one

theorem chip_guard (j) (z : Y) (k) :
    Pigmented v w (2*p-d) (fun φ => chip ℓ β (g j) (u j) (φ+k) z) := by

  have hb : Price 0 β⁻¹ := by simpa using h.beta.inv.1
  have hz := (h.amplitude j).apply z
  constructor
  · exact ((h.sq j z).shift k).mono (by linarith only [h.step])
  · exact ((((Hem.const hb).mul0 (h.shear j)).mul (h.sq j z)).shift k).mono (by linarith only)
  · have pa : Price 0 (arr2 (1:K) 0) := by intro i; fin_cases i; exact .one; exact .zero
    exact ((hz.conj.mul (h.diffY j z pa)).im.shift k).mono (by linarith only)
  · exact ((hz.conj.mul (h.diffY j z e₂)).im.shift k).mono (by linarith only)
  · exact (((Hem.const h.scale).mul
      (hz.conj.mul (hz.lon ((h.web j).ribbon z).hol)).im).shift k).mono (by linarith only)

theorem spot_guard (hc : c.Mild) (ink j) (hy : Price (-d) y) :
    Hem v w (2*p-d) (spot ink c ℓ β η g u j x y) := by
  cases ink
  · have C := h.chip_guard j (arr2 x y) (offset ℓ β x)
    exact (lead_hem hc h.beta.1 h.weight C.energy C.y).add
      (((Hem.const h.scale).mul (h.tail hc hy C j)).mono (by linarith only [h.lt]))
  · have C := h.chip_guard j (arr2 x y) 0
    simp only [add_zero] at C
    exact lead_hem hc h.beta.1 h.weight C.energy C.y

theorem canceled (hc : c.Mild) (hz : c.Canceled) (he : η = β) (j) (hy : Price (-d) y) :
    Hem v w (r+(2*p-d-d)) (spot false c ℓ β η g u j x y) := by

  subst η
  have C := h.chip_guard j (arr2 x y) (offset ℓ β x)
  apply ((Hem.const h.scale).mul (h.tail hc hy C j)).change
  intro φ
  rw [spot, ite_eq_right (by decide), slice, Chip.read, ← Chip.van, van_canceled hz, zero_add]

end Wash

/-- Shifted comparison between packets and the unsheared predictor. -/
structure Close (v : Bool) (w r d p b : ℝ) (ℓ β η : K)
    (g : Chirps) (u : Sheets) (g' : Chirps) (u' : Sheets) : Prop where
  full : Wash v w r d p ℓ β η g u
  ref : Wash v w r d p ℓ β η g' u'
  ceiling : b ≤ r
  shear (j) {k} : Price (r-d) k →
    Hem v w (-d+b) (fun φ => g j (φ+k) - g' j φ)
  amplitude (j) {k} : Price (r-d) k →
    Hem v w (p+b) (fun φ => u j (φ+k) - u' j φ)

variable {g' : Chirps} {u' : Sheets}

namespace Close
variable (h : Close v w r d p b ℓ β η g u g' u')
include h

variable (j : Fin 2) {k : K} (hk : Price (r-d) k)
include hk

theorem energy (z : Y) :
    Hem v w (2*p-d+b)
      (fun φ => (chip ℓ β (g j) (u j) (φ+k) z).energy -
        (chip ℓ β (g' j) (u' j) φ z).energy) := by
  have hb : Price 0 β⁻¹ := by simpa using h.full.beta.inv.1
  have hs : Hem v w (p+p+b)
      (fun φ => (u j (φ+k) z).normSq - (u' j φ z).normSq) := by
    have d := (h.amplitude j hk).apply z
    apply ((((h.full.amplitude j).apply z).shift k).cross ((h.ref.amplitude j).apply z).conj b
      d (d.conj.change (fun _ => map_sub ..))).re.change
    intro φ; rw [KC.sub_re, sq_re, sq_re]
  have hl := Hem.const (v := v) (w := w) hb
  exact ((hl.mul0 ((h.full.shear j).shift k)).cross (h.ref.sq j z) b
    ((hl.mul0 (h.shear j hk)).change fun _ => mul_sub ..) hs).mono (by linarith only)

variable [ArcTheory]

theorem rise (z : Y) :
    Hem v w (2*p-d+b)
      (fun φ => (chip ℓ β (g j) (u j) (φ+k) z).y -
        (chip ℓ β (g' j) (u' j) φ z).y) := by

  have dd := h.amplitude j hk
  have hd : Hem v w (p-d+b)
      (fun φ => difZ (u j (φ+k)) z (arr2 0 1) - difZ (u' j φ) z (arr2 0 1)) := by
    have f φ := ((h.full.web j).band (φ+k)).hol z
    have g φ := ((h.ref.web j).band φ).hol z
    apply ((Hem.deriv (fun φ => (f φ).sub (g φ)) (fun z _ => dd.apply z) Wash.e₂).mono
      (q := p-d+b) (by linarith only)).change
    exact fun φ => ((((f φ).at_disc mem_disc_self).hasDifZ _).sub
      (((g φ).at_disc mem_disc_self).hasDifZ _)).difZ
  have H := (((h.full.amplitude j).apply z).shift k).conj.cross
    (h.ref.diffY j z Wash.e₂) b ((dd.apply z).conj.change fun _ => map_sub ..) hd
  exact (H.im.change fun _ => KC.sub_im ..).mono (by linarith only)

omit hk

theorem spot_sub (hc : c.Mild) (hx : Price (-d) x) (hy : Price (-d) y) :
    Hem v w (2*p-2*d+b)
      (fun φ => spot false c ℓ β η g u j x y φ - spot true c ℓ β η g' u' j x y φ) := by
  have hk : Price (r-d) (offset ℓ β x) :=
    (((h.full.beta.1.div h.full.beta.abs.2).mul h.full.scale).mul hx).mono (by linarith only)
  have l := lead_hem hc h.full.beta.1 h.full.weight
    (h.energy j hk (arr2 x y)) (h.rise j hk (arr2 x y))
  have t := h.full.tail hc hy (h.full.chip_guard j (arr2 x y) (offset ℓ β x)) j

  apply ((l.mono (q := 2*p-2*d+b) (by linarith only [h.full.step])).add
    (((Hem.const h.full.scale).mul t).mono (by linarith only [h.ceiling]))).change
  intro φ
  rw [spot, ite_eq_right (by decide), slice, Chip.read, spot, ite_eq_left rfl,
    add_sub_right_comm, Chip.van]
  cases c <;> simp only [lead, mul_sub]

end Close

/-! ### Integrate and continue along arcs -/

/-- Sheared or leading reading. -/
def Chip.atInk (C : Chip) (ink : Bool) (ℓ β : K) (j : Fin 2) (y η φ : K) (c : Flavor) :=
  if ink then C.van β η c else C.read ℓ β j y η φ c

private theorem spot_eq (ink : Bool) (c ℓ β η g u j x y φ) :
    spot ink c ℓ β η g u j x y φ =
      (chip ℓ β (g j) (u j) (if ink then φ else φ + offset ℓ β x) (arr2 x y)).atInk
        ink ℓ β j y η φ c := by cases ink <;> rfl

private theorem chip_op (P : (K → K) → Prop)
    (add : ∀ {f g}, P f → P g → P (fun x => f x + g x))
    (sub : ∀ {f g}, P f → P g → P (fun x => f x - g x))
    (mul : ∀ (a : K) {f}, P f → P (fun x => a * f x))
    {C : K → Chip} (ink ℓ β j y η φ c)
    (s : P (fun x => (C x).sq)) (e : P (fun x => (C x).energy))
    (u : P (fun x => (C x).x)) (l : P (fun x => (C x).y)) (t : P (fun x => (C x).twist)) :
    P (fun x => (C x).atInk ink ℓ β j y η φ c) := by
  have van : P (fun x => (C x).van β η c) := by
    cases c
    · exact e
    · exact mul _ e
    · exact l
    · exact mul _ e

  cases ink with
  | true => exact van
  | false =>
    have qt : P (fun x => (C x).qt β) := add (mul _ u) (mul _ t)
    have turn k b d : P (fun x => (C x).turn ℓ β j y k b d) :=
      sub (sub (sub (mul _ t) (mul _ (add (mul _ e) (mul _ t)))) (mul _ l)) (mul _ s)
    suffices h : P (fun x => (C x).tail ℓ β j y η φ c) from add van (mul _ h)
    cases c
    · exact qt
    · exact mul _ (turn ..)
    · exact mul _ l
    · exact sub (turn ..) (mul _ qt)

variable [RibbonTheory]

theorem Wash.lifts (h : Wash v w r d p ℓ β η g u) (ink c j y φ) :
    Lifts (fun x => spot ink c ℓ β η g u j x y φ) := by
  let ψ x := if ink then φ else φ + offset ℓ β x
  have hp : Lifts ψ := by
    unfold ψ
    cases ink
    · exact .add (.const _) (.mul (.const _) .id)
    · exact .const _
  have hz : Lifts (fun x => (ψ x, arr2 x y)) := hp.pair (.pi (by
    intro i; fin_cases i; exact .id; exact .const _))
  have hw := h.web j
  have hu := hz.post hw.lifts
  simp only [spot_eq]
  apply chip_op _ (fun a b => a.add b) (fun a b => a.sub b) (fun _ _ a => .mul (.const _) a)
  · exact hu.normSq
  · exact .mul (.mul (.const _) (hp.post (h.ribbon j).lifts)) hu.normSq
  · exact (hu.conj.mul (hz.post (hw.deriv_y _).lifts)).im
  · exact (hu.conj.mul (hz.post (hw.deriv_y _).lifts)).im

  · exact .mul (.const _) (hu.conj.mul (hz.post hw.deriv_ψ.lifts)).im

variable [IntegrationTheory]

theorem print_arc {g : K → Chirps} {u : K → Sheets}
    (h : ∀ t ∈ delta, Wash v w r d p ℓ β η (g t) (u t))
    (hg : Arc g) (hu : Arc u) (ink c y φ) :
    Arc (fun t => printSpot ink c ℓ β η (g t) (u t) y φ) := by
  refine .sum fun j _ => arc_integralZ (fun x _ => ?_) fun t ht => integrableZ_volumeZ.mpr
    ⟨(h t ht).lifts .., -d, fun _ hn => ((h t ht).spot_support _ _ _ _ hn).1⟩
  simp only [spot_eq]
  let ψ := if ink then φ else φ + offset ℓ β x
  let z := arr2 x y
  have hw t (ht : t ∈ delta) := (h t ht).web j
  have av : Arc (fun t => u t j ψ z) := hu j ψ z
  have hv : Arc (fun t => conj (u t j ψ z)) := by
    simpa only [arc_kc_iff, KC.conj_re, KC.conj_im] using And.intro av.re av.im.neg
  have hs : Arc (fun t => (u t j ψ z).normSq) :=
    (av.mul hv).re.congr fun _ _ => sq_re _
  apply chip_op Arc (fun a b => a.add b) (fun a b => a.sub b) (fun _ _ a => .mul (.const _) a)
  · exact hs
  · exact .mul (.mul (.const _) (hg j ψ)) hs
  · exact (hv.mul (arc_web_deriv_y hw (hu j) _ ψ z)).im
  · exact (hv.mul (arc_web_deriv_y hw (hu j) _ ψ z)).im
  · exact .mul (.const _) (hv.mul (arc_web_deriv_ψ hw (hu j) ψ z)).im

omit [IntegrationTheory] [RibbonTheory] in
theorem print_zero
    (h : ∀ j ψ x, u j ψ (arr2 x y) = 0) (ink c ℓ β η g φ) :
    printSpot ink c ℓ β η g u y φ = 0 := by
  have z : (0 : Chip).van β η c = 0 := by
    cases c <;> simp [Chip.van,lead,show (0:Chip).energy = 0 from rfl,
      show (0:Chip).y = 0 from rfl]
  simp [printSpot, spot_eq, chip_zero (h ..), Chip.atInk, z, Chip.read_zero]

omit [IntegrationTheory] [RibbonTheory] in
theorem Wash.print_support (h : Wash v w r d p ℓ β η g u)
    (hy : ¬Price (-d) y) (ink c φ) : printSpot ink c ℓ β η g u y φ = 0 :=
  print_zero (fun j _ _ => (h.web j).eq_zero _ (fun hn => hy (hn 1))) ..

omit [RibbonTheory] in
theorem Hem.integrate {f : K → K → K}
    (hl : ∀ φ, Lifts (fun x => f x φ))
    (hs : ∀ x, ¬Price (-d) x → ∀ φ, f x φ = 0)
    (h : ∀ x, Price (-d) x → Hem v w p (f x)) :
    Hem v w (p-d) (fun φ => ∫ᶻ x, f x φ) := by
  classical
  have card : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  have hf x : Hem v w p (f x) :=
    if hx : Price (-d) x then h x hx else Hem.zero.change (fun φ => (hs x hx φ).symm)

  constructor
  · intro φ
    exact (price_volumeZ (hl φ) (fun x => (hf x).point φ)
      (fun x hn => by_contradiction fun hx => hn (hs x hx φ))).mono (by simp [card, sub_eq_add_neg])
  · intro hv q φ ψ hp
    rw [← integralZ_sub]
    refine (price_volumeZ ((hl φ).sub (hl ψ)) (fun x => (hf x).lip hv hp) (p := -d) ?_).mono ?_
    · intro x hn
      exact by_contradiction fun hx => hn (by rw [hs x hx, hs x hx, sub_self])
    · simp only [card, Nat.cast_one, one_mul]; linarith only

namespace Wash
variable (h : Wash v w r d p ℓ β η g u)
include h

omit [RibbonTheory] [IntegrationTheory] in
theorem outside (ink c j y) (hx : ¬Price (-d) x) (φ) : spot ink c ℓ β η g u j x y φ = 0 :=
  not_ne_iff.mp fun hn => hx (h.spot_support _ _ _ _ hn).1

theorem print_guard_of {ink}
    (hp : ∀ j x, Price (-d) y → Hem v w b (spot ink c ℓ β η g u j x y)) :
    Hem v w (b-d) (printSpot ink c ℓ β η g u y) := by
  by_cases hy : Price (-d) y
  · exact .sum fun j _ => Hem.integrate (h.lifts ink c j y)
      (fun x => h.outside ink c j y) (fun x _ => hp j x hy)
  · exact Hem.zero.change fun φ => (h.print_support hy ink c φ).symm

variable [ArcTheory]

theorem print_guard (hc : c.Mild) (ink y) :
    Hem v w (2*p-d-d) (printSpot ink c ℓ β η g u y) :=
  h.print_guard_of fun _ _ => h.spot_guard hc _ _

theorem print_canceled (hc : c.Mild) (hz : c.Canceled) (he : η = β) (y) :
    Hem v w (r+(2*p-d-d)-d) (printSpot false c ℓ β η g u y) :=
  h.print_guard_of fun _ _ => h.canceled hc hz he _

end Wash

theorem Close.print_compare [ArcTheory]
    (h : Close v w r d p b ℓ β η g u g' u') (hc : c.Mild) (y) :
    Hem v w (2*p-3*d+b)
      (fun φ => printSpot false c ℓ β η g u y φ - printSpot true c ℓ β η g' u' y φ) := by
  by_cases hy : Price (-d) y
  · simp only [printSpot, ← Finset.sum_sub_distrib, ← integralZ_sub]
    refine .sum fun j _ =>
      (Hem.integrate (fun _ => (h.full.lifts false c j y _).sub (h.ref.lifts true c j y _)) ?_
        (fun _ hx => h.spot_sub j hc hx hy)).mono (by linarith only)
    intro x hx φ
    rw [h.full.outside _ _ _ _ hx, h.ref.outside _ _ _ _ hx, sub_self]
  · apply Hem.zero.change
    intro φ
    rw [h.full.print_support hy, h.ref.print_support hy, sub_self]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Frame
