module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle.Gather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.RayWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# A window around the vortex

The well across scales, slopes on both sides, and the two
irrationality conditions. For landmarks and the comparison to ADS
`ttorus`'s profile inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped KArith
open ZoomCalc

attribute [local instance] Radii.seedSpec

variable [Request] [Design] [Block] [Ridge] [Radii.Seed]
variable [TransferTheory] [RenderIntegrationTheory]
  [ArcTheory] [GenericTheory] [IntegrationTheory] [FilterTheory] [ElemTheory]

-- We use these theories as a package throughout the solver.

set_option linter.unusedSectionVars false

variable {σ : Strip} {p : ℝ}

attribute [local instance] book
open Ultra

variable {x : K}

variable [FourierTheory] [Soft.LogTheory]

def panorama (b : Bool) (i : Hand) :=
  well b i + C (β b) * cent b i - C (level b i)

theorem wider {u} (hx : Shadows x u) : x ∈ windowSet :=
  hx.price.mono (by karith [tau_pos])

theorem wZone (hx : x ∈ windowSet) : Zone x := by
  simp only [windowSet, Set.mem_ofPred_eq] at hx
  apply zone_of_small
  unfold lam
  zprice [hx, center_price, show ExactPrice (2*τVal) t from tprice, tau_pos]

theorem panorama_Z (i) (hx : Zone x) (Y : KV 2) (hy : Y ⬝ᵥ Y = (R x)^2) :
    V base i Y - floorLevel i + α i / (2 * (Y ⬝ᵥ Y)) = t * panorama true i x := by
  have k : Z x (arg Y) = Y := by
    have : Luma.radius Y = R x := by rw [Luma.radius, hy, K.sqrt_sq hx.pos.le]
    rw [Z, arg, ← this, mul_div_cancel₀ _ cn, Luma.polar_angle]
  have r := radius_rate hx
  rw [hy, ← k, potential_Z _ hx, floorLevel, panorama]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, C_apply, cent_id]
  field_simp [hx.pos.ne', tn]
  grobner

theorem wind_high (hx : x ∈ windowSet) : High 0 (t*(-2)*x) := by
  simp only [windowSet, Set.mem_ofPred_eq] at hx
  zprice [hx, show ExactPrice (2*τVal) t from tprice, tau_pos]

theorem wind_disc (hx : x ∈ windowSet) {y} (hy : y ∈ disc 0 x) : y ∈ windowSet := by
  simp only [windowSet, Set.mem_ofPred_eq] at hx ⊢
  change High 0 (y-x) at hy
  zprice [hx, hy, tau_pos]

theorem panorama_lifts (i) : LiftsOn (panorama true i) windowSet := by
  have h : LiftsOn (P true) windowSet := by
    rw [P, funext (fan_true _)]
    exact ((LiftsOn.const _).mul .id).exp (fun _ hx => (wind_high hx).expOK)
  rw [panorama, funext (cent_id _)]
  exact ((((density_fleet true i.rev).wall_lifts.restrict _).add
    ((LiftsOn.const _).mul ((LiftsOn.const _).mul (h.sub (.const _))))).sub (.const _))

theorem panorama_hol (i) (hx : x ∈ windowSet) : Hol (panorama true i) (disc 0 x) := by
  have h : Hol (P true) (disc 0 x) := by
    rw [P, funext (fan_true _)]
    exact (hol_exp .zero).comp ((Hol.const _).mul .id) (fun _ hy => by
      simpa [disc] using wind_high (wind_disc hx hy))
  rw [panorama, funext (cent_id _)]
  exact (((density_fleet true i.rev).wall_hol x).add
    ((Hol.const _).mul ((Hol.const _).mul (h.sub (.const _))))).sub (.const _)

def offset (b : Bool) (i : Hand) := C (α i) * M b
def panD (b : Bool) (i : Hand) := past (density b i.rev) - offset b i
def panDD (b : Bool) (i : Hand) := density b i.rev + C (ht b) * (C 2 * offset b i)

theorem panorama_d (i) (hx : Zone x) : difZ (panorama true i) x 1 = panD true i x := by
  have k := (((well_slope true i x).add
    ((cent_slope i hx.okP).scale (β true))).sub (.const (level true i)))
  apply HasDifZ.difZ (k.value ?_)
  simp [panD, offset, M]; ring

theorem panorama_dd (i) (hx : Zone x) :
    difZ (fun y => difZ (panorama true i) y 1) x 1 = panDD true i x := by
  have d : Slope x (panD true i) (panDD true i x) := by
    have p : Slope x (P true) _ := fan_slope hx.okP
    refine (Slope.sub ((density_fleet true i.rev).past_has x)
      ((p.scale (β true)).scale (α i))).value ?_
    simp [panDD, offset, M, P]; ring
  exact HasDifZ.difZ (d.zone hx (fun _ hy => (panorama_d i hy).symm))

/-! ## Leading jets -/

def FirstTint (u : Bool → Profile) := Tint tip.fixed w 0 (fun b _ => u b)

theorem panorama_tint (i) : FirstTint (fun b => panorama b i) :=
  ((density_duet i.rev).wallTint.add
    (β_duet.wrap.mul (cent_tint i))).sub (level_duet i).wrap

theorem offset_tint (i) : Tint σ.fixed w 0 (fun b _ => offset b i) :=
  (Duet.static (α_price i).price).wrap.mul M_tint

theorem panD_tint (i) : FirstTint (fun b => panD b i) :=
  (density_duet i.rev).before.sub (offset_tint i)

theorem panDD_tint (i) : FirstTint (fun b => panDD b i) :=
  (density_duet i.rev).peel.add
    (ht_duet.wrap.mul ((Duet.static two_price.price).wrap.mul (offset_tint i)))

theorem FirstTint.view {u : Bool → Profile} (h : FirstTint u)
    {f : ℝ → ℝ} (g : Sees (u false) f) {a} (ha : ContinuousAt f a)
    (hx : Shadows x a) : Shadows (u true x) (f a) := by
  obtain ⟨_, r⟩ := exists_reads x
  have q := (g trivial r).shadows (ha.tendsto.comp (hx.tendsto r))
  simpa using ((Tint.delta h tip_zero hx.price).high (by simpa using wpos)).shadows.add q

open Radii.Seed renaming level → datum, state → seedState
open Radii.Spec (a)
abbrev realWall := Radii.wall datum

theorem realWall_dd (i) :
    deriv (deriv (realWall i)) = fun x => datum.f i.rev x ^ 2 :=
  funext (fun x => (seedState.wall_dd i x).deriv)

theorem cont_dd (i) : Continuous (deriv (deriv (realWall i))) := by
  rw [realWall_dd]
  exact (seedState.rapid _).smooth.continuous.pow _

theorem realWall_smooth (i) : ContDiff ℝ 2 (realWall i) :=
  contDiff_succ_iff_deriv.mpr
    ⟨fun x => (seedState.wall_d i x).differentiableAt, by simp,
     contDiff_one_iff_deriv.mpr
      ⟨fun x => (seedState.wall_dd i x).differentiableAt, cont_dd i⟩⟩

theorem panorama_sees (i) : Sees (panorama false i) (realWall i) := by
  intro x _ y r
  have k : panorama false i x = well false i x - α i * x - level false i := by
    simp [panorama, cent, drop1]; ring
  rw [k]
  exact ((φ_well i.rev r).sub ((Reads.real _).mul r)).sub (.real _)

theorem panD_sees (i) : Sees (panD false i) (deriv (realWall i)) := by
  intro x _ y r
  simp only [panD, offset, M_f, mul_one, Pi.sub_apply, C_apply]
  exact ((((φ_mail i.rev).mul (φ_mail i.rev)).before r).sub (.real _)).congr
    (.of_forall fun [_] => by simpa only [sq] using (seedState.wall_d i y).deriv.symm)

theorem panDD_sees (i) : Sees (panDD false i) (deriv (deriv (realWall i))) := by
  intro x _ y r
  simp [panDD, ht, realWall_dd, sq]
  exact (φ_sees i.rev trivial r).mul (φ_sees i.rev trivial r)

theorem panD_sh (i) {u} (hx : Shadows x u) :
    Shadows (panD true i x) (deriv (realWall i) u) :=
  (panD_tint i).view (panD_sees i) (seedState.wall_dd i u).continuousAt hx

/-! ## Through the tails -/

open Radii.Spec (a_pos)

theorem a_lt (i) : a i < 1 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl|rfl <;> karith [a_pos 0, a_pos 1, Radii.Spec.sum]

theorem cash_mono (i) : Monotone (past (density true i)) := by
  intro x y h
  have : (boxZ x y).Pos := pos_of_mass_nonneg (by rw [boxZ_mass_k]; exact sub_nonneg.mpr h)
  rw [← sub_nonneg, ← (density_fleet true i).run]
  exact integralZ_nonneg ((density_fleet true i).lifts.integrableZ _) (fun _ _ => mul_self_nonneg _)

theorem cash_range (i x) : past (density true i) x ∈ Set.Icc 0 1 := by
  set y := max |x| rim
  have e : Beyond y := fun z p => (rim_beyond z p).trans_le (le_max_right ..)
  have l := (density_fleet true i).past_left (a := -y) (by rwa [neg_neg])
  have r := ((density_fleet true i).past_right e).trans (mass _ _)
  obtain ⟨p, q⟩ := abs_le.mp (show |x| ≤ y from le_max_left ..)
  exact ⟨l ▸ cash_mono i p, r ▸ cash_mono i q⟩

theorem offset_sh (i) (hx : x ∈ windowSet) : Shadows (offset true i x) (a i) := by
  have e : Shadows (P true x) 1 := by simpa [P, fan_true] using (wind_high hx).shadows.exp
  simpa [offset, α, M] using (Shadows.real (a i)).mul (β_sh.mul e)

theorem panD_bound (i) (hx : x ∈ windowSet) : |panD true i x| ≤ 1 := by
  obtain ⟨lo, hi⟩ := cash_range i.rev x
  have l := (offset_sh i hx).pos (a_pos i)
  have r := (offset_sh i hx).lt .one (a_lt i)
  rw [panD, Pi.sub_apply, abs_le]
  constructor <;> karith [lo, hi, l, r]

theorem panD_mono (i) : MonotoneOn (panD true i) windowSet := by
  intro x hx y _ h
  have pos : 0 < α i := (Shadows.real _).pos (a_pos i)
  apply sub_le_sub (cash_mono i.rev h)
  simp only [offset, M, P, Pi.mul_apply, C_apply, fan_true]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (K.exp_le_exp (wind_high hx).expOK
      (mul_le_mul_of_nonpos_left h (by karith [tpos]))) β_pos.le) pos.le

open MeasureTheory Filter Topology

theorem realWall_slopes (i) :
    Tendsto (deriv (realWall i)) atTop (𝓝 (1 - a i)) ∧
    Tendsto (fun x => deriv (realWall i) (-x)) atTop (𝓝 (-a i)) := by
  simp only [funext (fun x => (seedState.wall_d i x).deriv), realWall]
  have g := seedState.mass i.rev
  have j : Integrable (fun x => datum.f i.rev x ^ 2) := by
    by_contra h
    rw [integral_undef h] at g
    exact zero_ne_one g
  constructor
  · have h := tendsto_setIntegral_of_monotone (fun x : ℝ => measurableSet_Iic (a := x))
      (fun _ _ h => Set.Iic_subset_Iic.mpr h) j.integrableOn
    simpa [g] using h.sub_const (a i)
  · have s : (⋂ x : ℝ, Set.Iic (-x)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy => by
        have : y ≤ - (1-y) := Set.mem_iInter.mp hy (1-y)
        karith [this]
    have h := tendsto_setIntegral_of_antitone (fun x : ℝ => measurableSet_Iic (a := -x))
      (fun _ _ h => Set.Iic_subset_Iic.mpr (neg_le_neg h)) ⟨0, j.integrableOn⟩
    simp only [s, setIntegral_empty] at h
    simpa using h.sub_const (a i)

theorem threshold (i) :
    ∃ B : ℝ, 1 < B ∧ B⁻¹ < deriv (realWall i) B ∧ deriv (realWall i) (-B) < -B⁻¹ :=
  ((eventually_gt_atTop 1).and
    ((tendsto_inv_atTop_zero.eventually_lt (realWall_slopes i).1 (sub_pos.mpr (a_lt i))).and
      ((realWall_slopes i).2.eventually_lt tendsto_inv_atTop_zero.neg
        (neg_lt_neg (a_pos i))))).exists

theorem window (i) : Window i center (panorama true i) (realWall i) where
  shift := center_price
  potential _ hx := panorama_Z i (wZone hx)
  lifts := panorama_lifts i
  hol _ hx := panorama_hol i hx
  tails := by
    obtain ⟨B, hi, r, l⟩ := threshold i
    have hb := lt_trans zero_lt_one hi
    have s := Shadows.real B
    have u := s.inv hb.ne'
    refine ⟨B, hb, fun x hx => ?_⟩
    rw [panorama_d i (wZone hx)]
    exact ⟨(panD_bound i hx).trans (Shadows.one.lt s hi).le,
      fun h => (u.lt (panD_sh i s) r).le.trans (panD_mono i (wider s) hx h),
      fun h => (panD_mono i hx (wider s.neg) h).trans ((panD_sh i s.neg).lt u.neg l).le⟩
  smooth := realWall_smooth i
  convex x := by rw [realWall_dd]; exact pow_pos (seedState.positive i.rev x) _
  limit hx := by
    have z := wZone (wider hx)
    rw [panorama_dd i z, panorama_d i z]
    exact ⟨(panorama_tint i).view (panorama_sees i) (seedState.wall_d _ _).continuousAt hx,
      panD_sh i hx, (panDD_tint i).view (panDD_sees i) (cont_dd i).continuousAt hx⟩
  gap := seedState.action i

theorem windowLaw : WindowLaw where
  window i := ⟨_, _, _, window i⟩
  doppler i j := by
    have h := Radii.Seed.ratio j
    fin_cases i
    · rw [← inv_div]
      exact h.inv
    · exact h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Vortex.Spindle.windowLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Spindle
