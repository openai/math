module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MotionInProfileCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.QuietSolutionOnTimeSlabs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# More on the quiet solution

* Column commutations (via `Vert` API).
* Kinematic identities.
* On E, estimates and link to `Lane`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

def AxisymmetricTransport.lane [AxisymmetricTransport] (b : Block) (i : Strip) : Lane :=
  ((AxisymmetricTransport.u b i, 0), 0, AxisymmetricTransport.m b i)

namespace AxisymmetricTransport

variable [AxisymmetricTransport]

@[simp] theorem lane_u (b i) : (lane b i).u = u b i := rfl
@[simp] theorem lane_v (b i) : (lane b i).v = 0 := rfl
@[simp] theorem lane_w (b i) : (lane b i).w = 0 := rfl
@[simp] theorem lane_m (b i) : (lane b i).m = m b i := rfl

end AxisymmetricTransport

class BedLaneLaw [AxisymmetricTransport] : Prop where
  eqs (b i) : (AxisymmetricTransport.lane b i).Equations
    (AxisymmetricTransport.Y b i) (AxisymmetricTransport.p b i)
  norm_D_Y (b i) : ‖(AxisymmetricTransport.lane b i).D
    (AxisymmetricTransport.Y b i)‖ ≤ Real.exp (-1.8 * Ex.P)

/-- The inactive strips are much thinner even than the error scales in
the microsurgery. -/
class BedDustLaw [AxisymmetricTransport] : Prop where
  thin (b i) : awake b i = false → ‖AxisymmetricTransport.m b i‖ ≤ Real.exp (-3e33)

namespace AxisymmetricTransport

section Column

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  {a : Tile X} [CellCap a]

theorem vert_cells (b : Block) : VertVol (a := a) (fun f => cells f b) := by
  simp only [cells_apply]
  exact vert_totalQ.onBlock b

variable [Challenge]

theorem vert_total : VertVol (a := a) total := by
  cases h : Challenge.goal
  · rw [total_narrow h]
    exact vert_totalV
  · change VertVol (a := a) (fun f => total f)
    simp only [total_wide h]
    exact vert_totalY.after vert_cells

end Column

namespace Sheet

variable {τ : Tile 𝓡} [CellCap (τ.prod zTile)]
  {d : Sheet τ}

namespace Good

variable (h : Good d)

include h

theorem unit_Y (b i) : IsUnit (2 * d.Y b i) := near_unit (h.norm_Y b i)

theorem single_D {f} (hf : Single f) (b i) : Single (d.D b i f) :=
  hf.dt.add ((h.single_u b i).mul hf.dz)

theorem single_W (b i) : Single (d.W b i) :=
  (h.single_D (h.single_Y b i) _ _).mul
    (((Single.ofNat 2).mul (h.single_Y b i)).inverse)

theorem single_rr (b i) : Single (d.rr b i) :=
  ((h.single_D (h.single_D (h.single_Y b i) _ _) _ _).mul
    (((Single.ofNat 2).mul (h.single_Y b i)).inverse)).sub ((h.single_W b i).pow _)

variable [Challenge]

theorem single_N : Single d.N :=
  vert_total.preservesSingle fun i => h.single_m i.1 i.2

theorem single_J : Single d.J :=
  vert_total.preservesSingle fun i => (h.single_m i.1 i.2).mul (h.single_u i.1 i.2)

end Good

variable [Challenge]

theorem continuity_total (h : ∀ b i, dt (d.m b i) + dz (d.m b i * d.u b i) = 0) :
    dt d.N + dz d.J = 0 := by
  rw [N, J, ← vert_total.dt, ← vert_total.dz, ← map_add]
  exact (congrArg total (by funext b i; exact h b i)).trans (map_zero total)

variable [Vacuum]

theorem Geometry.prove_kin_o (hg : Geometry d) (hd : Good d)
    (hc : dt d.N + dz d.J = 0)
    (hi : red d.iF = dt d.iY + (U : 𝓒) • dz d.iY) :
    red d.oF = dt d.oY + (U : 𝓒) • dz d.oY := by
  rw [hg.oF_eq, hg.oY_eq, map_sub, map_sub, hi, map_smul, hd.single_N.sole.red_eq,
    hd.single_J.sole.red_eq, map_add, map_add, smul_add, eq_neg_of_add_eq_zero_left hc]
  abel

theorem Geometry.prove_compat (hg : Geometry d)
    (hj : dt d.jump + (U : 𝓒) • dz d.jump =
      ExteriorPotential.bern .outer d.oY d.oF - ExteriorPotential.bern .inner d.iY d.iF - d.G) :
    d.ip + red d.G = d.op := by
  have hh := congrArg red hj
  rw [map_add, map_smul, ← pd_red, ← pd_red, hg.red_jump, map_sub, map_sub, smul_sub,
    map_sub, map_sub] at hh
  rw [hg.ip_eq, hg.op_eq, ExteriorPotential.pressure_eq, ExteriorPotential.pressure_eq]
  linear_combination (norm := abel) hh

end Sheet

/-! ## Specialization to emission -/

section Emission

variable [AxisymmetricTransport]

theorem lane_D (b i) (f) : (lane b i).D f = emission.D b i f := by
  simp only [Lane.D, lane_u, lane_v, lane_w, zero_mul, add_zero]
  rfl

theorem lane_rr (b i) : (lane b i).rr (Y b i) = emission.rr b i := by
  simp only [Lane.rr, lane_D, lane_v, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero]
  rfl

theorem lane_g (b i) : (lane b i).g (Y b i) = emission.g b i := by
  rw [Lane.g, lane_m, lane_rr]
  rfl

section Est

open BedEst

variable [BedEst]

theorem base_D (b i) {f} (hf : BaseQ f) : BaseQ (emission.D b i f) :=
  hf.dt.add ((base_u b i).mul hf.dz)

theorem norm_D_Y (b i) : ‖emission.D b i (Y b i)‖ ≤ Real.exp (-1.8 * Ex.P) := by
  change ‖dt (Y b i) + u b i * dz (Y b i)‖ ≤ _
  exact um_add (norm_dt_Y b i)
    ((norm_mul_le_of_le (norm_u b i) (norm_dz_Y b i)).trans (by tfast))

theorem small_Y (b i) : ‖2 * Y b i - 1‖ < 1 :=
  (norm_two_Y_sub_one b i).trans_lt (by tfast)

theorem base_invY (b i) : BaseQ (Ring.inverse (2 * Y b i)) :=
  (BaseQ.two.mul (base_Y b i)).inverse (small_Y b i)

theorem norm_invY (b i) : ‖Ring.inverse (2 * Y b i)‖ ≤ 1 :=
  norm_inverse_le (small_Y b i)

theorem base_W (b i) : BaseQ (emission.W b i) :=
  (base_D _ _ (base_Y b i)).mul (base_invY b i)

theorem base_rr (b i) : BaseQ (emission.rr b i) :=
  ((base_D _ _ (base_D _ _ (base_Y b i))).mul (base_invY b i)).sub ((base_W b i).pow 2)

theorem base_g (b i) : BaseQ (emission.g b i) :=
  ((base_m b i).mul (base_rr b i)).neg

theorem norm_W (b i) : ‖emission.W b i‖ ≤ Real.exp (-1.8 * Ex.P) :=
  um_mul_right (norm_D_Y b i) (norm_invY b i)

theorem norm_D (b i) {f} (hf : BaseQ f) : ‖emission.D b i f‖ ≤ ‖f‖ := by
  refine um_add ?_ ?_
  · exact hf.dt_bound.trans (mul_le_of_le_one_left (norm_nonneg _) (by tfast))
  · refine (norm_mul_le_of_le (norm_u b i) hf.dz_bound).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) (by tfast)

theorem norm_rr (b i) : ‖emission.rr b i‖ ≤ Real.exp (-1.8 * Ex.P) := by
  have h := (norm_D b i (base_D b i (base_Y b i))).trans (norm_D_Y b i)
  change ‖emission.D b i (emission.D b i (Y b i)) * Ring.inverse (2 * Y b i) -
    (emission.W b i) ^ 2‖ ≤ _
  have hw := norm_W b i
  rw [sq]
  exact um_sub (um_mul_right h (norm_invY b i))
    (um_mul_right hw (hw.trans (by tfast)))

theorem norm_g (b i) : ‖emission.g b i‖ ≤ Real.exp (-1.8 * Ex.P) := by
  change ‖-(m b i * emission.rr b i)‖ ≤ _
  rw [norm_neg]
  exact um_mul_left (norm_m b i) (norm_rr b i)

end Est

theorem lane_eqs [Challenge] [Vacuum] [BedLaw] (b i) :
    (lane b i).Equations (Y b i) (p b i) where
  continuity := by
    simp only [lane_v, lane_w, mul_zero, map_zero, add_zero]
    exact BedLaw.law.continuity b i
  axial := by
    have hp : Sole (p b i) := (BedLaw.law.single_p b i).sole
    rw [lane_D, lane_rr, hp.gz_eq]
    exact BedLaw.law.axial b i
  angular := by
    have hp : Sole (p b i) := (BedLaw.law.single_p b i).sole
    have hY : Sole (Y b i) := (BedLaw.law.single_Y b i).sole
    rw [lane_v, mul_zero, hp.da_eq, hY.da_eq, mul_zero, add_zero, add_zero, lane_D]
    rw [Sheet.D, map_zero, map_zero, mul_zero, add_zero]
  collar := fun _ _ _ _ => rfl

end Emission

section

variable [Challenge] [Layout] [KPop] [DPop] [PadPop] [AxisymmetricTransport] [BedEst] [BedProfile]

private theorem dustLaw [FilmPopBounds] : BedDustLaw where
  thin b i hi := by
    rw [(BedEst.base_m b i).sole.norm]
    refine TrigonometricField.norm_le fun x hx => ?_
    have hh : filmPop b i x.1.2 x.2 = 0 := by
      by_contra h
      rw [awake, decide_eq_false_iff_not] at hi
      exact hi (FilmPopBounds.sites h)
    rw [BedProfile.m_apply _ _ hx, amplitude, hh, zero_add, norm_mul, norm_algebraMap']
    have hm : ‖masked b i 0 x‖ ≤ 1 :=
      le_trans (norm_at_le ..) (BedEst.norm_masked b i)
    exact (mul_le_of_le_one_right (norm_nonneg _) hm).trans
      (norm_dust.trans (by tfast))

end
end AxisymmetricTransport
end HarmonicTransfer

namespace HarmonicTransfer.AxisymmetricTransport
open Analysis.AsymptoticField Filter

theorem lane_step : WStep (BedLaw BedEst) (: BedLaneLaw) := by
  filter_upwards
  intros
  exact
    { eqs := lane_eqs
      norm_D_Y := fun b i => by rw [lane_D]; exact norm_D_Y .. }

theorem wireDust : WStep (BedEst BedProfile FilmPopBounds) (: BedDustLaw) := by
  filter_upwards with p
  intros
  exact dustLaw

end HarmonicTransfer.AxisymmetricTransport

end

end OAI.MathematicalPhysics.NavierStokes
