module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Canvas
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase

/-!
# Meridian stream profile through second averaging

Explicit calculation (`second_new`, `second_new_pd`): the second
averaging really gives a stream, superimposing cap and plate streams.
The plate drift is not modulated, so after factoring out the modulation,
its stream enters with reciprocal modulation `fInv`.

`fuel` is the norm of the coefficient `F` in streamfunction `ψ = area * F`.
Outside the microscopic radius `bar`, bound `fuel` below whether the plate
drift is active or not. Show how near-conservation of `ψ` preserves the
speed profile up to small losses (`radial_transfer`, `fuel_growth`).
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set
open Filter
open scoped Topology

variable [Scale]

variable [Cap.Modulation]

namespace Design

open Cap (Profile da dz rz)
open Cap.Modulation (f)

variable (d : Design)

abbrev shape := d.crown.shape

/-- Time multiplier for slip in the stream profile. -/
def fInv (s : 𝓡) := (f s)⁻¹
abbrev fInv' := dirDerivWithin univ 1 fInv

abbrev slipA := dirDerivWithin univ 1 d.slip.F
abbrev slipAA := dirDerivWithin univ 1 d.slipA

def F (q : BX) := d.shape.F (rz q.2) + fInv q.1 * d.slip.F (area q.2)
def Fa (q : BX) := da d.shape.F (rz q.2) + fInv q.1 * d.slipA (area q.2)
def Faa (q : BX) := da (da d.shape.F) (rz q.2) + fInv q.1 * d.slipAA (area q.2)
def Ft (q : BX) := fInv' q.1 * d.slip.F (area q.2)
def Fat (q : BX) := fInv' q.1 * d.slipA (area q.2)

/-- Axial derivative. -/
def B (q : BX) := dz d.shape.F (rz q.2)
def Ba (q : BX) := da (dz d.shape.F) (rz q.2)
def Bz (q : BX) := dz (dz d.shape.F) (rz q.2)

def spin (q : BX) := d.shape.spin (rz q.2)
def spinA (q : BX) := da d.shape.spin (rz q.2)
def spinZ (q : BX) := dz d.shape.spin (rz q.2)

/-- Meridian field is f times (P,V). -/
def P (q : BX) := -(area q.2 * d.B q)
def Pa (q : BX) := -(d.B q + area q.2 * d.Ba q)
def Pz (q : BX) := -(area q.2 * d.Bz q)

def V (q : BX) := d.F q + area q.2 * d.Fa q
def Va (q : BX) := 2 * d.Fa q + area q.2 * d.Faa q
def Vt (q : BX) := d.Ft q + area q.2 * d.Fat q

variable {q : BX}

/-! ## Stream differentiation -/

theorem fInv_regular : Regular fInv :=
  Cap.Modulation.reg.inv (fun s _ => (Cap.Modulation.pos s).ne')

omit [Cap.Modulation] in
private theorem rz_on_mem (hq : q ∈ region) : rz q.2 ∈ Cap.page := ⟨hq.2, trivial⟩

omit [Cap.Modulation] in
private theorem rz_on_reg : RegularOn (fun q => rz q.2) region :=
  (Asymptotic.RegOn.area RegularOn.id.snd).prod (RegularOn.id.snd.apply 2)

theorem F_reg : RegularOn d.F region :=
  (d.shape.reg_F.comp rz_on_reg (fun _ => rz_on_mem)).add
    ((fInv_regular.comp RegularOn.id.fst (mapsTo_univ ..)).mul
      (d.slip.reg_F.comp (Asymptotic.RegOn.area RegularOn.id.snd) (fun _ hq => hq.2)))

omit [Cap.Modulation] in
theorem P_reg : RegularOn d.P region :=
  ((Asymptotic.RegOn.area RegularOn.id.snd).mul
    ((Asymptotic.RegOn.b_dirDerivWithin d.shape.reg_F Cap.op_page (0, 1)).comp
    rz_on_reg (fun _ => rz_on_mem))).neg

theorem V_reg : RegularOn d.V region :=
  d.F_reg.add ((Asymptotic.RegOn.area RegularOn.id.snd).mul
    (((Asymptotic.RegOn.b_dirDerivWithin d.shape.reg_F Cap.op_page (1, 0)).comp rz_on_reg
      (fun _ => rz_on_mem)).add
      ((fInv_regular.comp RegularOn.id.fst (mapsTo_univ ..)).mul
        ((Asymptotic.RegOn.b_dirDerivWithin d.slip.reg_F Cap.op_strip _).comp
          (Asymptotic.RegOn.area RegularOn.id.snd) (fun _ hq => hq.2)))))

section
omit [Cap.Modulation]

private theorem rz_on_cd {g : Profile} (h : RegularAt g (rz q.2)) (v : BX) :
    HasRegularDerivAlongAt q v (fun q => g (rz q.2))
      (da g (rz q.2) * dArea q.2 v.2 + dz g (rz q.2) * v.2 2) := by
  refine (((Asymptotic.CDAt.area HasRegularDerivAlongAt.id.snd).prod
    (HasRegularDerivAlongAt.id.snd.apply 2)).after g h).of_eq ?_
  change dirDerivWithin univ (dArea q.2 v.2, v.2 2) g (rz q.2) = _
  rw [dirDerivWithin_plane, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (v.2 2)]

private theorem area_dirDerivWithin {g : 𝓡 → 𝓡} (h : RegularAt g (area q.2)) (v : BX) :
    HasRegularDerivAlongAt q v (fun q => g (area q.2))
      (dirDerivWithin univ 1 g (area q.2) * dArea q.2 v.2) :=
  ((Asymptotic.CDAt.area HasRegularDerivAlongAt.id.snd).after g h).of_eq
    (by rw [dirDerivWithin_as_smul_deriv, deriv_as_dirDerivWithin, smul_eq_mul, mul_comm])

private theorem shape_here (hq : q ∈ region) : RegularAt d.shape.F (rz q.2) :=
  d.shape.reg_F.regAt (Cap.op_page.mem_nhds (rz_on_mem hq))

private theorem slip_here (hq : q ∈ region) : RegularAt d.slip.F (area q.2) :=
  d.slip.reg_F.regAt (Cap.op_strip.mem_nhds hq.2)

theorem B_cd (hq : q ∈ region) (v : BX) :
    HasRegularDerivAlongAt q v d.B (d.Ba q * dArea q.2 v.2 + d.Bz q * v.2 2) :=
  rz_on_cd ((d.shape_here hq).cd _) v

theorem spin_cd (hq : q ∈ region) (v : BX) :
    HasRegularDerivAlongAt q v d.spin (d.spinA q * dArea q.2 v.2 + d.spinZ q * v.2 2) :=
  rz_on_cd (d.shape.reg_spin.regAt (Cap.op_page.mem_nhds (rz_on_mem hq))) v

theorem P_cd (hq : q ∈ region) (v : BX) :
    HasRegularDerivAlongAt q v d.P (d.Pa q * dArea q.2 v.2 + d.Pz q * v.2 2) := by
  refine (((Asymptotic.CDAt.area HasRegularDerivAlongAt.id.snd).mul (d.B_cd hq v)).neg).of_eq ?_
  dsimp only [Pa, Pz]
  ring

end

private theorem fInv_cd (q : BX) (v : BX) :
    HasRegularDerivAlongAt q v (fun q => fInv q.1) (fInv' q.1 * v.1) :=
  (HasRegularDerivAlongAt.id.fst.after fInv (fInv_regular.regAt univ_mem)).of_eq (by
    rw [dirDerivWithin_as_smul_deriv, deriv_as_dirDerivWithin, smul_eq_mul, mul_comm])

theorem F_cd (hq : q ∈ region) (v : BX) :
    HasRegularDerivAlongAt q v d.F (d.Ft q * v.1 + d.Fa q * dArea q.2 v.2 + d.B q * v.2 2) := by
  refine ((rz_on_cd (d.shape_here hq) v).add
    ((fInv_cd q v).mul (area_dirDerivWithin (d.slip_here hq) v))).of_eq ?_
  dsimp only [Ft, Fa, B, slipA]
  ring

private theorem Fa_cd (hq : q ∈ region) (v : BX) :
    HasRegularDerivAlongAt q v d.Fa (d.Fat q * v.1 + d.Faa q * dArea q.2 v.2 + d.Ba q * v.2 2) := by
  refine ((rz_on_cd ((d.shape_here hq).cd (1, 0)) v).add
    ((fInv_cd q v).mul (area_dirDerivWithin ((d.slip_here hq).cd 1) v))).of_eq ?_
  dsimp only [Fat, Faa, Ba, slipAA, slipA, da, dz]
  rw [(d.shape_here hq).dirDerivWithin_comm (0, 1) (1, 0)]
  ring

theorem V_cd (hq : q ∈ region) (v : BX) :
    HasRegularDerivAlongAt q v d.V (d.Vt q * v.1 + d.Va q * dArea q.2 v.2 - d.Pa q * v.2 2) := by
  refine ((d.F_cd hq v).add
    ((Asymptotic.CDAt.area HasRegularDerivAlongAt.id.snd).mul (d.Fa_cd hq v))).of_eq ?_
  dsimp only [Vt, Va, Pa]
  ring

theorem V_split (hq : q ∈ region) :
    d.V q = Cap.axial d.shape.F (rz q.2) + fInv q.1 * d.plate q.2 := by
  rw [plate, d.slip.stream _ (Cap.area_bore hq.2)]
  simp only [V, F, Fa, Cap.axial, rz, slipA]
  ring

def field (q : BX) :=
  f q.1 • polarVec q.2 (d.V q) (d.spin q) (-d.B q / 2)

theorem second_new (hq : q ∈ region) :
    d.second.new q = d.field q := by
  rw [second, Spinner.new d.crown d.express_reg hq, field, d.V_split hq,
    averaged, Cap.vel, express]
  funext i
  fin_cases i
  · simp [asymptoticUnitVec, polarVec_zero, spin, B, shape]
  · simp [asymptoticUnitVec, polarVec_one, spin, B, shape]
  · simp [asymptoticUnitVec, mul_add, fInv, shape, mul_inv_cancel_left₀ (Cap.Modulation.pos q.1).ne']

/-- The inhomogeneous part of the spatial linearization
(before the factor f). -/
def tilt (q : BX) (da dz : 𝓡) :=
  polarVec q.2
    (d.Va q * da - d.Pa q * dz)
    (d.spinA q * da + d.spinZ q * dz)
    (-(d.Ba q * da + d.Bz q * dz) / 2)

theorem second_new_pd (hq : q ∈ region) (y : AsymptoticVector3) :
    pd d.second.new q y = f q.1 •
      (d.tilt q (dArea q.2 y) (y 2) +
        polarVec y 0 (d.spin q) (-d.B q / 2)) := by
  have he : d.second.new =ᶠ[𝓝 q] d.field :=
    by filter_upwards [op_region.mem_nhds hq] with q hq; exact d.second_new hq
  have hcd : pd d.second.new q y = dirDerivWithin univ
    (0, y) d.field q := dirDerivWithin_congr_near he _
  have hf : HasRegularDerivAlongAt q (0, y) (fun q => f q.1) 0 :=
    (HasRegularDerivAlongAt.id.fst.after f (Cap.Modulation.reg.regAt univ_mem)).of_eq
      (dirDerivWithin_zero_dir ..)
  rw [hcd]
  refine HasRegularDerivAlongAt.eqn ?_
  unfold field
  jets [hf, d.V_cd hq (0, y), d.spin_cd hq (0, y), d.B_cd hq (0, y)]
  simp [tilt]

/-! ## Speed estimates -/

section
omit [Cap.Modulation]

def strength (r : ℝ) := ‖Cap.base‖ * r ^ d.m
abbrev bar := ‖rb d.m‖

theorem strength_mono {r s} (hr : 0 ≤ r) (h : r ≤ s) :
    d.strength r ≤ d.strength s :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h _) (norm_nonneg _)

private theorem m_late : (200000 : ℝ) ≤ d.m := by
  have : 200000 ≤ d.m := Nat.mul_le_mul_left 2 d.late
  exact_mod_cast this

theorem strength_bar : d.strength d.bar = je 0.06 := by
  have hm : (d.m : ℝ) ≠ 0 := (lt_of_lt_of_le (by norm_num) d.m_late).ne'
  unfold strength Cap.base bar rb jp je
  rw [norm_cpowN, norm_cpowN, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  field_simp
  ring

@[scoped trop_rule]
theorem bar_bounds :
    Trop.Trigger (d.bar) (je (-0.000001) ≤ d.bar ∧ d.bar < 1) := by
  unfold Trop.Trigger bar rb jp je
  rw [norm_cpowN, Real.exp_le_exp, Real.exp_lt_one_iff]
  have hm : (0 : ℝ) < d.m := lt_of_lt_of_le (by norm_num) d.m_late
  have hg : 0 < Ex.g := by norm_num [Ex.g]
  exact ⟨mul_le_mul_of_nonneg_right ((le_div_iff₀ hm).mpr (by linarith only [d.m_late])) hg.le,
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hm) hg⟩

abbrev extent (q : BX) := Cap.size (rz q.2)
def airspeed (q : BX) := d.shape.speed (extent q)

private theorem rz_on_face (hq : q ∈ region) : rz q.2 ∈ Cap.face := Cap.area_bore hq.2

theorem extent_axial (q : BX) : |q.2 2| ≤ extent q := le_max_right ..

theorem extent_nn (q : BX) : 0 ≤ extent q := (abs_nonneg _).trans (extent_axial q)

private theorem sqrt_area_norm (x) : ‖csqrt (area x)‖ = tradius x := by
  trop [congrArg norm (sq_csqrt (area_nonneg x))]

theorem extent_norm (q : BX) : ‖extent q‖ = ‖q.2‖ := by
  have m : MonotoneOn (fun x : 𝓡 => ‖x‖) (Ici 0) := fun _ ha _ _ h => norm_mono ha h
  rw [extent, Cap.size, rz, m.map_max (csqrt_nonneg _) (abs_nonneg _),
    sqrt_area_norm, norm_abs_eq_norm, ← norm3]

theorem airspeed_small (hx : ‖q.2‖ ≤ 1) :
    d.airspeed q = d.strength ‖q.2‖ := by
  rw [airspeed, d.shape.speed_small _ (extent_nn _) (by rwa [extent_norm]), extent_norm]
  rfl

theorem airspeed_lower {r} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : r ≤ ‖q.2‖) :
    d.strength r ≤ d.airspeed q := by
  rcases le_or_gt ‖q.2‖ 1 with h | h
  · exact (d.strength_mono hr hx).trans_eq (d.airspeed_small h).symm
  refine (d.strength_mono hr hr').trans ?_
  have he : d.shape.speed 1 = d.strength 1 := by
    rw [d.shape.speed_small _ zero_le_one (by simp), norm_one]; rfl
  rw [← he]
  exact d.shape.speed_mono zero_le_one (extent_nn _)
    (col_lt (extent_nn _) (by rwa [extent_norm, norm_one])).le

theorem airspeed_min (hx : d.bar ≤ ‖q.2‖) : je 0.06 ≤ d.airspeed q :=
  d.strength_bar ▸ d.airspeed_lower (by trop) (by trop) hx

theorem airspeed_max (q) : d.airspeed q ≤ ‖Cap.outer‖ :=
  d.shape.speed_bound _ (extent_nn q)

@[scoped trop_rule]
theorem airspeed_nonneg (q) : Trop.Trigger (d.airspeed q) (0 ≤ d.airspeed q) := by
  have h : 0 ≤ d.strength 0 := mul_nonneg (norm_nonneg _) (pow_nonneg le_rfl _)
  exact h.trans (d.airspeed_lower le_rfl zero_le_one (norm_nonneg _))

end

abbrev fuel (q) := ‖d.F q‖

theorem fInv_pos (s) : 0 < fInv s := inv_pos.mpr (Cap.Modulation.pos s)

@[scoped trop_rule]
theorem fInv_norm (s) : ‖fInv s‖ = ‖f s‖⁻¹ := norm_inv _

theorem fuel_eq (hq : q ∈ region) :
    d.fuel q = max (d.airspeed q) (‖fInv q.1‖ * ‖d.slip.F (area q.2)‖) := by
  have ha := Cap.area_bore hq.2
  have hf := d.shape.positive
  unfold fuel F
  rw [um_add_nonneg (hf.nonneg _ (rz_on_face hq))
    (mul_nonneg (fInv_pos _).le (d.slip.nonneg_F _ ha)), norm_mul, hf.norm _ (rz_on_face hq)]
  rfl

omit [Cap.Modulation] in
theorem slip_size (hq : q ∈ region) :
    ‖d.slip.F (area q.2)‖ * ‖kd‖ = d.heat q.2 :=
  d.slip.size_F _ (Cap.area_bore hq.2)

theorem V_nn (hq : q ∈ region) : 0 ≤ d.V q := by
  rw [d.V_split hq]
  exact add_nonneg (d.shape.axial.nonneg _ (rz_on_face hq))
    (mul_nonneg (fInv_pos _).le (d.plate_nonneg hq.2))

theorem V_bounds (hq : q ∈ region) :
    d.fuel q ≤ ‖d.V q‖ ∧ ‖d.V q‖ ≤ ‖kd‖ * d.fuel q := by
  have e : ‖d.V q‖ = max (d.airspeed q) (‖fInv q.1‖ * d.heat q.2) := by
    have a := d.shape.axial
    rw [d.V_split hq, um_add_nonneg (a.nonneg _ (rz_on_face hq))
      (mul_nonneg (fInv_pos _).le (d.plate_nonneg hq.2)), norm_mul, a.norm _ (rz_on_face hq)]
    rfl
  constructor <;> trop [e, d.fuel_eq hq, d.slip_size hq]

theorem fuel_min (hq : q ∈ region) (hx : d.bar ≤ ‖q.2‖) : je 0.06 ≤ d.fuel q :=
  (d.airspeed_min hx).trans ((le_max_left ..).trans_eq (d.fuel_eq hq).symm)

theorem fuel_max (hq : q ∈ region) (hc : d.cold q.2) : d.fuel q ≤ je 2 := by
  trop [d.airspeed_max q, d.fuel_eq hq, d.slip_size hq,
    show d.heat q.2 < boiling from hc]

theorem fuel_axis (hq : q ∈ region) (hr : tradius q.2 < 1) :
    d.fuel q = d.airspeed q := by
  have h := d.heat_center (x := q.2)
    (col_lt (by norm_num) (by trop [hr])).le
  trop [d.fuel_eq hq, d.slip_size hq, h]

def ψ (q : BX) := area q.2 * d.F q

@[scoped trop_rule]
theorem ψ_norm (q : BX) : ‖d.ψ q‖ = tradius q.2 ^ 2 * d.fuel q := by
  rw [ψ, norm_mul, area_norm]

abbrev bead := je 0.0001

/-- If we pass within radius r, the transverse radius is at most r
throughout a region of near-conservation. -/
theorem radial_transfer (hq : q ∈ region) {p : BX} (hp : p ∈ region)
    (he : ‖d.ψ q - d.ψ p‖ ≤ je 0.03)
    {r} (hb : d.bar ≤ r) (hr : r < 1) (hx : ‖p.2‖ ≤ r) :
    tradius q.2 ≤ r := by
  have sr : d.fuel p ≤ d.strength r := by
    rw [d.fuel_axis hp (by trop [hx, hr, norm3 p.2]), d.airspeed_small (hx.trans hr.le)]
    exact d.strength_mono (norm_nonneg _) hx
  by_contra! h
  have sq : d.strength r ≤ d.fuel q := by
    rw [d.fuel_eq hq]
    exact le_max_of_le_left (d.airspeed_lower (by trop [hb]) hr.le (by trop [h, norm3 q.2]))
  have s := d.strength_bar.symm.trans_le (d.strength_mono (norm_nonneg _) hb)
  trop [he, hb, hx, sr, h, sq, s, norm3 p.2]

/-- Along a nearly constant stream, speed essentially increases
with absolute axial coordinate. -/
theorem fuel_growth (hq : q ∈ region) (hx : d.bar ≤ ‖q.2‖) {p : BX} (hp : p ∈ region)
    (he : ‖d.ψ q - d.ψ p‖ ≤ je 0.03) (hz : |q.2 2| ≤ |p.2 2|) :
    d.fuel q ≤ bead * d.fuel p := by
  rcases lt_or_ge (tradius q.2) d.bar with h | h
  · rw [d.fuel_axis hq (by trop [h])]
    have e : extent q = |q.2 2| := by
      apply max_eq_right
      apply le_of_lt
      apply col_lt (abs_nonneg _)
      change ‖csqrt (area q.2)‖ < ‖|q.2 2|‖
      rw [sqrt_area_norm, norm_abs_eq_norm]
      trop [h, hx, norm3 q.2]
    have s : d.airspeed q ≤ d.airspeed p :=
      d.shape.speed_mono (extent_nn q) (extent_nn p)
        (e.trans_le (hz.trans (extent_axial _)))
    trop [s, d.fuel_eq hp]
  · trop [he, h, bore_tradius hp.2, d.fuel_min hq hx]

/-! ## Derivative bounds -/

private theorem shape_cost (hq : q ∈ region) (hx : d.bar ≤ ‖q.2‖)
    {g : Profile} {n : ℕ} (hn : d.m - 2 ≤ n)
    (core : Cap.CoreOrder n g) (i j) (hij : 2 * i + j ≤ 4)
    (far : 1 ≤ extent q → ‖(da^[i] (dz^[j] g)) (rz q.2)‖ ≤ d.airspeed q) :
    ‖(da^[i] (dz^[j] g)) (rz q.2)‖ ≤ bead * d.fuel q := by
  rcases le_total 1 (extent q) with h | h
  · trop [far h, d.fuel_eq hq]
  have small : ‖q.2‖ ≤ 1 := by simpa [extent_norm] using norm_mono (extent_nn q) h
  have he : ‖(da^[i] (dz^[j] g)) (rz q.2)‖ ≤
      ‖Cap.base * (extent q) ^ (n - (2 * i + j))‖ :=
    Arch.norm_le (core _ (rz_on_face hq) h i j)
  rw [norm_mul, norm_pow, extent_norm] at he
  have he' : ‖(da^[i] (dz^[j] g)) (rz q.2)‖ * ‖q.2‖ ^ 6 ≤ d.airspeed q := by
    refine (mul_le_mul_of_nonneg_right he (pow_nonneg (norm_nonneg _) _)).trans ?_
    rw [mul_assoc, ← pow_add, d.airspeed_small small]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) small (by omega)) (norm_nonneg _)
  trop [he', hx, d.fuel_eq hq]

private theorem F_cost (hq : q ∈ region) (hx : d.bar ≤ ‖q.2‖)
    (i j) (hij : 2 * i + j ≤ 4) :
    ‖(da^[i] (dz^[j] d.shape.F)) (rz q.2)‖ ≤ bead * d.fuel q :=
  d.shape_cost hq hx (Nat.sub_le ..) d.shape.core i j hij
    (fun h => d.shape.far _ (rz_on_face hq) h i j)

private theorem spin_cost (hq : q ∈ region) (hx : d.bar ≤ ‖q.2‖)
    (i j) (hij : 2 * i + j ≤ 4) :
    ‖(da^[i] (dz^[j] d.shape.spin)) (rz q.2)‖ ≤ bead * d.fuel q :=
  d.shape_cost hq hx le_rfl d.shape.core_spin i j hij
    (fun h => d.shape.far_spin _ (rz_on_face hq) h i j)

theorem fInv_rate (s) : ‖fInv' s‖ ≤ je 0.015 * ‖fInv s‖ := by
  have j := (modulate_jet s).inv (Cap.Modulation.pos s).ne' le_rfl
  exact (j.map.dirDerivWithin_ball (by trop) 1).norm.trans (by trop)

omit [Cap.Modulation] in
private theorem slip_cost (hq : q ∈ region) :
    ‖d.slipA (area q.2)‖ ≤ ‖d.slip.F (area q.2)‖ * ‖kd‖ ∧
    ‖d.slipAA (area q.2)‖ ≤ ‖d.slip.F (area q.2)‖ * ‖kd‖ * ‖kd‖ := by
  have j := (d.slip.jet_F _ (Cap.area_bore hq.2)).map.dirDerivWithin_ball (by trop) 1
  exact ⟨j.norm.trans (by trop), (j.map.dirDerivWithin_ball (by trop) 1).norm.trans (by trop)⟩

structure Rates (q : BX) : Prop where
  stream : ‖d.Fa q‖ ≤ bead * d.fuel q ∧ ‖d.B q‖ ≤ bead * d.fuel q
  flow : ‖d.P q‖ ≤ bead * d.fuel q
  field : ‖d.Pa q‖ ≤ bead * d.fuel q ∧ ‖d.Pz q‖ ≤ bead * d.fuel q ∧
    ‖d.Va q‖ ≤ bead * d.fuel q
  moment : ‖d.Ba q‖ ≤ bead * d.fuel q ∧ ‖d.Bz q‖ ≤ bead * d.fuel q ∧
    ‖d.spinA q‖ ≤ bead * d.fuel q ∧ ‖d.spinZ q‖ ≤ bead * d.fuel q
  time : ‖d.Ft q‖ ≤ je 0.016 * d.fuel q ∧ ‖d.Vt q‖ ≤ je 0.016 * d.fuel q

theorem rates (hq : q ∈ region) (hx : d.bar ≤ ‖q.2‖) : Rates d q := by
  have f₁ : ‖da d.shape.F (rz q.2)‖ ≤ _ := d.F_cost hq hx 1 0 (by decide)
  have f₂ : ‖da (da d.shape.F) (rz q.2)‖ ≤ _ := d.F_cost hq hx 2 0 (by decide)
  have s := d.slip_cost hq
  have e := d.fuel_eq hq
  have a : ‖area q.2‖ ≤ 1 := Cap.norm_strip hq.2
  have f : ‖d.Fa q‖ ≤ bead * d.fuel q := by unfold Fa; trop [f₁, s, e]
  have ff : ‖d.Faa q‖ ≤ bead * d.fuel q := by unfold Faa; trop [f₂, s, e]
  have b : ‖d.B q‖ ≤ _ := d.F_cost hq hx 0 1 (by decide)
  have ba : ‖d.Ba q‖ ≤ _ := d.F_cost hq hx 1 1 (by decide)
  have bz : ‖d.Bz q‖ ≤ _ := d.F_cost hq hx 0 2 (by decide)
  refine ⟨⟨f, b⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨ba, bz, d.spin_cost hq hx 1 0 (by decide),
    d.spin_cost hq hx 0 1 (by decide)⟩, ?_⟩
  · unfold P; trop [b, a]
  · unfold Pa; trop [ba, b, a]
  · unfold Pz; trop [bz, a]
  · unfold Va; trop [ff, f, a]
  · unfold Vt Fat Ft
    constructor <;> trop [fInv_rate q.1, s, a, e]

end HarmonicTransfer.Bore.Design

end

end OAI.MathematicalPhysics.NavierStokes
