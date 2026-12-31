module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacModeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacAngel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra

/-!
# Free and approximate waves

For the long reversal's soft estimates. We use two kinds of columns, both
indexed by the low (through medium cutoff) linear modes:

* columns built by approximate Jacobi theory (`angel`);
* empty waves (`note`).

They are close uniformly on slices; for example, this gives a close comparison
of the columns tested against a source using just the integral in time
of the source amplitude (`norm_prize_sub_net`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

public section

section
open scoped RM.Wprice

open Ultra Micro RM Years Wave.WStable Action MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

theorem pair_calories {I : Type} [Countable I] [Period] [TimeAPI]
    {x y : CField I} (hx : Fits 1 x) (hy : Fits (temp 1) y)
    {r e : ℝ} (h : ∀ t, ‖pair (atTime x t) (atTime y t)‖ ≤
      r * wnorm 1 (atTime y t) + e / Period.len) :
    ‖pair x y‖ ≤ r * calories y + e := by
  rw [pair_eq_atTime_one hx (hy.wmono (temp.one_le zero_le_one))]
  have g : Integrable (fun _ : ℝ => e / Period.len) timeVol := integrable_const _
  refine (norm_integral_le_of_norm_le (((calories_integrable hy).const_mul _).add g)
    (Filter.Eventually.of_forall h)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ((calories_integrable hy).const_mul _) g, integral_const_mul,
      ← time_integral (fun _ => rfl) g 0, zero_add, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_div_cancel₀ _ Period.len_pos.ne', calories]

variable [Request] [Design]

/-! ### Odd projection on tunes -/

section
variable [Moment]

theorem oddTune_ap (x : Tune) :
    oddTune x = (2 : ℝ)⁻¹ • (x - Tune.inv x) := by
  rw [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rfl

theorem inv_oddTune (x : Tune) : Tune.inv (oddTune x) = -oddTune x := by
  rw [oddTune_ap, Tune.inv.map_smul_of_tower, map_sub, Tune.inv_inv, ← smul_neg, neg_sub]

theorem rev_oddTune (x : Tune) : Tune.rev (oddTune x) = oddTune (Tune.rev x) := by
  rw [oddTune_ap, oddTune_ap, map_smul, map_sub, Tune.rev_inv]

theorem J_oddTune (x : Tune) : Tune.J (oddTune x) = oddTune (Tune.J x) := by
  rw [oddTune_ap, oddTune_ap, Tune.J.map_smul_of_tower, map_sub, Tune.inv_J]

theorem cut_oddTune (r : ℝ) (x : Tune) :
    Tune.cut r (oddTune x) = oddTune (Tune.cut r x) := by
  rw [oddTune_ap, oddTune_ap, (Tune.cut _).map_smul_of_tower, map_sub, Tune.inv_cut]

theorem oddTune_fixed {x : Tune} (h : Tune.inv x = -x) : oddTune x = x := by
  rw [oddTune_ap, h, sub_neg_eq_add, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

theorem oddTune_oddTune (x : Tune) : oddTune (oddTune x) = oddTune x :=
  oddTune_fixed (inv_oddTune _)

theorem norm_oddTune_le (x : Tune) : ‖oddTune x‖ ≤ ‖x‖ := by
  rw [oddTune_ap, norm_smul, norm_inv, Real.norm_ofNat, inv_mul_le_iff₀ zero_lt_two, two_mul]
  exact (norm_sub_le ..).trans (add_le_add le_rfl (Tune.norm_inv _).le)

variable [Tempo] [Dial]

theorem L_oddTune {s : Spool} {t : ℝ} (hs : s.FitsAt t) (x : Tune) :
    s.L t (oddTune x) = s.L t x := by
  rw [oddTune_ap, map_smul, map_sub, hs.odd_L, sub_neg_eq_add, ← two_smul ℝ,
      inv_smul_smul₀ two_ne_zero]

end

/-! ### Free pickup -/

section
variable [Moment] [Mode]

section
variable [JointAPI]

theorem net_csp (f) (x : Wave) :
    net (csp f x) =
      Tune.diag (fun i => f i.sign (ringKey i.tone) i.vol) (net x) := by
  ext i
  have d : (csp f)† = csp (fun s k n => conj (f s k n)) := by joint_norm
  rw [Tune.diag_apply, net_apply, net_apply, ← MatOp.dag_dag (csp f),
      ← MatOp.pair_finSupp (Mode.finite_note _), d, Mode.csp_note,
      pair_smul_left, starRingEnd_self_apply]
  rfl

theorem net_inversion (x : Wave) : net (reflectWave .inversion x) = Tune.inv (net x) := by
  ext i
  rw [Tune.inv_apply, net_apply, net_apply, ← dag_reflectWave,
      ← MatOp.pair_finSupp (Mode.finite_note _), Mode.inversion_note,
      pair_smul_left, Complex.conj_ofReal]
  rfl

theorem net_odd (x : Wave) : net (oddPart x) = oddTune (net x) := by
  rw [oddPart_ap, oddTune_ap, net.map_smul_of_tower, map_sub, net_inversion]

end

theorem net_cbar [BaseAPI] (x : Wave) : net (cbar x) = Tune.rev (net x) := by
  ext i
  rw [Tune.rev_apply, net_apply, net_apply, conj_pair, ← cbra_cbar_left,
      Mode.cbar_note, (Mode.finite_note _).cbra_comm, cbra_cbar_left]
  rfl

variable [TimeAPI]

theorem continuous_audible {x : Wave} (hx : Fits (temp 1) x) :
    Continuous (fun t => audible t x) :=
  Mode.continuous_hear.comp (continuous_id.prodMk (continuous_atTime_one hx))

theorem norm_audible_le {x : Wave} (hx : Fits (temp 1) x) (t : ℝ) :
    ‖audible t x‖ ≤ wnorm 1 (atTime x t) :=
  Mode.norm_hear_le _ (fits_atTime_one hx t)

theorem norm_net_le {x : Wave} (hx : Fits (temp 1) x) :
    ‖net x‖ ≤ calories x := by
  rw [Mode.net_integral _ (hx.wmono (temp.one_le zero_le_one))]
  exact norm_integral_le_of_norm_le (calories_integrable hx)
    (Filter.Eventually.of_forall (norm_audible_le hx))

end

section
omit [Request] [Design]
variable [TimeAPI] [Period]

theorem slice_bar {I : Type} [Swap I] {x : CField I} (hx : Fits 1 x) (t : ℝ) :
    atTime (cbar x) t = scbar (atTime x t) := by
  funext p
  rw [scbar_apply, ← atTime_barOp (sliceable_of_one hx), atTime_apply, atTime_apply]
  refine congrArg (fun a => ttoFn a t) ?_
  funext k
  exact cbar_apply x ((k, p.1), p.2)

variable [JointAPI]

theorem slice_tt (x : Wave) (t : ℝ) :
    atTime (projectTT x) t = sprojectTT (atTime x t) :=
  atTime_rowFin (rowFin_jointDegree _) x t

theorem slice_reflect (r) (x : Wave) (t : ℝ) :
    atTime (reflectWave r x) t = sreflectWave r (atTime x t) :=
  atTime_rowFin (rowFin_sreflectWave _) x t

theorem slice_csp (f) (x : Wave) (t : ℝ) :
    atTime (csp (fun s _ => f s) x) t = RM.sp f (atTime x t) := by
  unfold csp RM.sp
  exact atTime_rowFin (rowFin_jointDegree _) x t

end
section
variable [TimeAPI] [Moment] [Mode]

theorem audible_cbar (t : ℝ) {x : Wave} (hx : Fits 1 x) :
    audible t (cbar x) = Tune.rev (audible t x) := by
  rw [audible_apply, audible_apply, slice_bar hx, Mode.hear_scbar]

variable [JointAPI]

theorem audible_csp (t : ℝ) (f : Sense → ℕ → ℂ) (x : Wave) :
    audible t (csp (fun s _ => f s) x) =
      Tune.diag (fun i => f i.sign i.vol) (audible t x) := by
  rw [audible_apply, audible_apply, slice_csp, Mode.hear_sp]

theorem audible_odd (t : ℝ) (x : Wave) :
    audible t (oddPart x) = oddTune (audible t x) := by
  rw [oddPart_ap, oddTune_ap, (audible t).map_smul_of_tower, map_sub,
      audible_apply, audible_apply, slice_reflect, Mode.hear_inversion]

end

/-! ### Continuous reading

The ultra reading uses unevolved empty amplitudes on a slice. We only use
it on a cone, but need a continuous extension for the final degree argument.
-/

section
omit [Request] [Design]

theorem vol_le_slam {q : S3.Freq} {k} (h : degreeOK (S3.deg q) k) :
    (waveFreq (S3.deg q) k : ℝ) ≤ 3 * slam q := by
  have h' : waveFreq (S3.deg q) k ≤ 3 * (S3.deg q + 1) := by
    unfold degreeOK at h
    unfold waveFreq
    omega
  unfold slam
  exact_mod_cast h'

variable [Period]

theorem tau_le_cone {s k n} (h : coneOK 1 s k n) : |tau k| ≤ 2 * n := by
  rw [← one_mul |tau k|, ← Sense.abs_val s, ← abs_mul]
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

variable [JointAPI]

private theorem cone_vanish {p : RM.CIdx × WaveIx}
    (hp : ¬ |tau p.1.1| ≤ 6 * slam p.1.2) (x : Wave) :
    coneCut 1 x p = 0 := by
  have hz : (coneCut 1).col p = 0 := by
    funext q
    change (coneCut 1).get q p = 0
    joint_norm
    by_contra h
    obtain ⟨k,hk,g⟩ := (cjoint_support _ h).2.2.2
    split at g
    · rename_i he
      exact hp ((tau_le_cone he).trans (by linarith only [vol_le_slam hk]))
    · exact g rfl
  rw [MatOp.ap_eq, dag_coneCut, hz, pair_zero_left]

theorem continuous_cone_slice [BaseAPI] [TimeAPI] :
    Continuous (fun p : ℝ × Wave => atTime (coneCut 1 p.2) p.1) := by
  refine continuous_pi fun i => ?_
  have hs := finite_tau (6 * slam i.1)
  have eq (x : Wave) (t : ℝ) : atTime (coneCut 1 x) t i =
      ∑ k ∈ hs.toFinset, coneCut 1 x ((k,i.1),i.2) * tmode k t := by
    have h : (fun k => fiber k (coneCut 1 x) i) =
        ∑ k ∈ hs.toFinset, coneCut 1 x ((k,i.1),i.2) • unit k := by
      funext k
      simp [unit_apply]
      split
      · rfl
      · rename_i g
        exact cone_vanish (p := ((k,i.1),i.2)) g x
    rw [atTime_apply, h, map_sum, Finset.sum_apply]
    simp only [map_smul, ttoFn_unit, Pi.smul_apply, smul_eq_mul]
  simp only [eq]
  exact continuous_finsetSum _ (fun k _ =>
    ((continuous_apply _).comp ((rowFin_coneCut _).continuous.comp continuous_snd)).mul
      ((contDiff_tmode k).continuous.comp continuous_fst))

end

section
variable [Scene] [Pace] [Dial] [Rack]

class Tuned [Needle] : Prop where
  reads : Ev (∀ t x, InCone 1 x → dialRead t x = spool.discount t (spool.L t (audible t x)))

@[instance_reducible, expose] noncomputable def makeNeedle : Needle :=
  ⟨fun t x => spool.discount t (spool.L t (audible t (coneCut 1 x)))⟩

attribute [local instance] makeNeedle

theorem makeTuned : Tuned :=
  ⟨.of_forall (by
    intro _ t x hx
    exact congrArg (fun y => spool.discount t (spool.L t (audible t y))) hx.fixed)⟩

theorem makeNeedleOK [BaseAPI] [TimeAPI] [JointAPI] [ModeAPI] [RackOK] : NeedleOK := by
  constructor
  filter_upwards [RackOK.fits] with _ h
  let _ : NormedAlgebra ℚ (Dial.V →L[ℝ] Dial.V) := .restrictScalars ℚ ℝ _
  have hd : Continuous spool.discount :=
    NormedSpace.exp_continuous.comp ((continuous_const.mul continuous_id).smul continuous_const)
  exact (hd.comp continuous_fst).clm_apply ((h.smooth_L.continuous.comp continuous_fst).clm_apply
    (Mode.continuous_hear.comp (continuous_fst.prodMk continuous_cone_slice)))

end

section
variable [TimeAPI] [JointAPI]

private theorem mask_audible [Moment] [Mode] (hm : 2 ≤ mid) (t : ℝ) (x : Wave) :
    audible t (coneCut 1 (mask x)) = audible t (coneCut 1 x) := by
  let S := spectralCut (fun _ k n => |tau k| ≤ mid ^ 2 ∧ n ≤ mid ^ 2)
  let P := csp fun _ _ n => if n ≤ mid then 1 else 0
  have pr : P.RowFin := by unfold P; joint_norm; exact rowFin_cjoint _
  have sr : S.RowFin := by unfold S; joint_norm; exact rowFin_cjoint _
  have h : P ⊚ (coneCut 1 ⊚ S) = P ⊚ coneCut 1 := by
    unfold S P
    joint_norm
    apply cjoint_congr
    intro s k i j _
    split
    · rename_i hlo
      split
      · rename_i hc
        have h₁ : |tau k| ≤ mid ^ 2 := (tau_le_cone hc).trans (by nlinarith only [hlo, hm])
        have h₂ := hlo.trans (show mid ≤ mid ^ 2 by nlinarith only [hm])
        rw [ite_eq_left ⟨h₁, h₂⟩, mul_one, mul_one]
      · rw [zero_mul]
    · rw [zero_mul, zero_mul]
  have hp y : audible t (P y) = audible t y := by
    unfold P
    rw [audible_csp]
    ext i
    rw [Tune.diag_apply, ite_eq_left (show i.vol ≤ mid from i.le), one_mul]
  change audible _ (coneCut _ ((S ⊚ wallPart) x)) = _
  rw [sr.mul_ap, ← hp, ← (rowFin_coneCut _).mul_ap, ← pr.mul_ap, h, pr.mul_ap, hp]
  rw [wallPart, MatOp.smul_ap, MatOp.add_ap, MatOp.one_ap, map_smul, map_add,
      ← (rowFin_coneCut _).mul_ap, ← reflectWave_mul_coneCut,
      (rowFin_reflectWave _).mul_ap, map_smul, map_add, audible_apply, audible_apply,
      slice_reflect, Mode.hear_wall, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

open scoped Bay Years.TimePrice

attribute [local instance] makeNeedle

theorem makeMaskOK [ModeAPI] [Scene] [Pace] [Dial] [Rack] : MaskOK := by
  constructor
  filter_upwards [show Ev (2 ≤ mid) from by price []] with _ hm
  intro t x y he
  exact congrArg (fun z => spool.discount t (spool.L t z))
    ((mask_audible hm t x).symm.trans (he ▸ mask_audible hm t y))

end

/-! ### The approximate player

Lift the column estimates to arbitrary tune vectors.
-/

section
variable [Moment]

theorem exists_listen_test (x : Tune) :
    ∃ y, ‖y‖ ≤ 1 ∧ ‖⟪y, x⟫_ℂ‖ = ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  have hp := norm_pos_iff.mpr hx
  refine ⟨((‖x‖ : ℂ))⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_conj, norm_inv,
        norm_pow, Complex.norm_of_nonneg hp.le, sq]
    change _ * (‖(‖x‖ : ℂ)‖ * ‖(‖x‖ : ℂ)‖) = _
    rw [Complex.norm_of_nonneg hp.le, inv_mul_cancel_left₀ hp.ne']

theorem ball_player {I : Type} {w : Wt I} {T : Tune →ₗ[ℂ] Arr I}
    (x : Tune) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ i, x i ≠ 0 → Ball w (T (Tune.one i)) A) :
    Ball w (T x) (Fintype.card Cal * A * ‖x‖) := by
  have g : (Fintype.card Cal : ℝ) * A * ‖x‖ = ∑ _i : Cal, ‖x‖ * A := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  rw [g]
  have he : T x = ∑ i, x i • T (Tune.one i) := by
    simp only [← map_smul, ← map_sum, Tune.sum_one]
  rw [he]
  refine Ball.sum fun i _ => ?_
  by_cases hi : x i = 0
  · rw [hi, zero_smul]
    exact Ball.zero.mono (mul_nonneg (norm_nonneg _) ha)
  exact ((h i hi).smul _).mono (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) ha)

theorem tunePow_le (x : Tune) {s : ℝ} (hs : 0 ≤ s) :
    ‖tunePow s x‖ ≤ mid ^ s * ‖x‖ := by
  have h : ‖tunePow s x‖ ≤ ‖(mid ^ s) • x‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [tunePow_apply, norm_mul, PiLp.smul_apply, norm_smul,
        Complex.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        Real.norm_of_nonneg (Real.rpow_nonneg mid_pos.le _)]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) i.le hs)
        (norm_nonneg _)) _
  rwa [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg mid_pos.le _)] at h

end

open scoped Bay Years.TimePrice
variable [Scene]

theorem cardCal_le : Ev ((Fintype.card Cal : ℝ) ≤ mid ^ 4) :=
  (show Ev (2 * (mid + 5) ^ 3 ≤ mid ^ 4) from by price []).mono fun h =>
    le_trans (by exact_mod_cast Cal.card_le :
        (Fintype.card Cal : ℝ) ≤ 2 * ((⌊mid⌋₊ : ℝ) + 5) ^ 3)
      ((show _ ≤ 2 * (mid + 5) ^ 3 by gcongr; exact Nat.floor_le mid_pos.le).trans h)

omit [Scene] in
theorem ball_mixAt [Moment] [Mode] (t : ℝ) (x : Tune) :
    Ball 1 (mixAt t x) ‖x‖ :=
  ((Mode.finite_mixAt ..).fits _).self.mono (Mode.wnorm_mixAt ..).le

variable [Angel]

@[expose] noncomputable def choir [UIdx] : Tune →ₗ[ℂ] Wave := player angel

theorem choir_one [UIdx] (i : Cal) : choir (Tune.one i) = angel i := player_one ..

theorem pair_choir [UIdx] (y : Tune) (x : Wave) :
    pair (choir y) x = ⟪y, prize x⟫_ℂ := pair_player ..

attribute [local instance] cal_nonempty

variable [Kit] [Dial] [Rack] [AngelOK]

theorem cone_choir : Ev (∀ x, InCone 0.1 (choir x)) :=
  AngelOK.cone.mono fun h _ => InCone.sum (fun i _ => (h i).smul _)

theorem tt_choir : Ev (∀ x, IsTT (choir x)) :=
  AngelOK.tt.mono fun h _ => IsTT.sum (fun i _ => (h i).smul _)

theorem mirror_choir : Ev (∀ x, reflectWave .wall (choir x) = choir x) :=
  AngelOK.mirror.mono fun h x => by simp only [choir, player_apply, map_sum, map_smul, h]

theorem smooth_angel (s : ℝ) : Ev (∀ i, Fits (full s) (angel i)) :=
  ev_forall'.mpr fun i => AngelOK.smooth i s

theorem smooth_choir (s : ℝ) : Ev (∀ x, Fits (full s) (choir x)) :=
  (smooth_angel s).mono fun h _ => .sum (fun i _ => (h i).smul _)

theorem full_choir (x : HTune) : Full (choir x) :=
  fun s => (smooth_choir s).mono fun h => h _

theorem price_choir (x : HTune) :
    OBall coarse (full 8) (choir x) ‖x‖ := by
  obtain ⟨i, hi⟩ := ev_exists'.mp (show Ev (∃ i, ∀ j,
      wnorm (full 8) (angel j) ≤ wnorm (full 8) (angel i)) from .of_forall
        (Finite.exists_max _))
  have h : Ev (Ball (full 8) (choir x)
      (Fintype.card Cal * wnorm (full 8) (angel i) * ‖x‖)) := by
    filter_upwards [hi, smooth_angel 8] with _ g sm
    exact ball_player _ (wnorm_nonneg ..) (fun j _ => choir_one j ▸ (sm j).self.mono (g j))
  wprice [h, AngelOK.price i, cardCal_le]

variable [TimeAPI] [ModeAPI]

theorem close_choir : Ev (∀ x t, Ball (spat 2) (atTime (choir x) t - mixAt t x)
    (M ^ (0.40 : ℝ) * ‖x‖)) := by
  have g : Ev (Fintype.card Cal * M ^ (0.41 : ℝ) ≤ M ^ (0.40 : ℝ)) := by price [cardCal_le]
  filter_upwards [AngelOK.close, smooth_angel (2 + 1), g] with _ h sm g
  intro x t
  let T := LinearMap.proj t ∘ₗ atTime ∘ₗ choir - mixAt t
  refine (ball_player (T := T) x (Real.rpow_nonneg M_pos.le _) ?_).mono
    (mul_le_mul_of_nonneg_right g (norm_nonneg _))
  intro i _
  have f := fits_atTime_spat (show (0 : ℝ) ≤ 2 by norm_num)
    ((sm i).sub ((Mode.finite_note i.tone).fits _)) t
  have b := f.self.mono (h i t)
  change Ball _ (atTime (choir _) t - mixAt t _) _
  rwa [choir_one, mixAt_one, ← Mode.atTime_note, ← Pi.sub_apply, ← map_sub]

theorem close_one_choir : Ev (∀ x t, Ball 1 (atTime (choir x) t - mixAt t x)
    (M ^ (0.40 : ℝ) * ‖x‖)) :=
  close_choir.mono fun h x t => (h x t).wmono (spat.one_le (by norm_num))

theorem bound_choir : Ev (∀ x t, Ball 1 (atTime (choir x) t) (2 * ‖x‖)) := by
  filter_upwards [close_one_choir,
    show Ev (M ^ (0.40 : ℝ) ≤ 1) from by price []] with _ h g
  intro x t
  have b := ((h x t).mono (mul_le_of_le_one_left (norm_nonneg _) g)).add (ball_mixAt t x)
  rwa [sub_add_cancel, ← two_mul] at b

theorem bound_sob_choir : Ev (∀ x t, Ball (spat 2) (atTime (choir x) t) (mid ^ 3 * ‖x‖)) := by
  have h : Ev (M ^ (0.40 : ℝ) + 3 ^ |(2 : ℝ)| * mid ^ (2 : ℝ) ≤ mid ^ 3) := by price []
  filter_upwards [close_choir, h] with _ hc h
  intro x t
  have b := ((Mode.finite_mixAt t x).fits _).self.mono ((Mode.bound_mixAt 2 t x).trans
    (mul_le_mul_of_nonneg_left (tunePow_le x (by norm_num)) (by positivity)))
  have b' := (hc x t).add b
  rw [sub_add_cancel, ← mul_assoc, ← add_mul] at b'
  exact b'.mono (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem norm_prize_sub_net {x : Hy Wave} (hx : Ev (Fits (temp 1) x)) :
    Ev (‖prize x - net x‖ ≤ M ^ (0.40 : ℝ) * calories x) := by
  filter_upwards [hx, smooth_choir 0, close_one_choir] with _ hx sm h
  obtain ⟨y, hy, he⟩ := exists_listen_test (prize x - net x)
  have f := sm y
  rw [full.zero] at f
  rw [← he, inner_sub_right, ← pair_choir, ← pair_mix, ← pair_sub_left,
      pair_eq_atTime_one (f.sub ((Mode.finite_mix y).fits _)) (hx.wmono (temp.one_le zero_le_one)),
      calories, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((calories_integrable hx).const_mul _) ?_
  filter_upwards with t
  rw [map_sub, Pi.sub_apply, Mode.atTime_mix]
  exact ((h y t).mono (mul_le_of_le_one_right (Real.rpow_nonneg M_pos.le _) hy)).pair_le_one
    (fits_atTime_one hx t).self

variable [RoughAPI] [KitCost]

omit [TimeAPI] [ModeAPI] in
theorem price_image_choir (x : HTune) :
    OBall coarse (full 7) (opPi (choir x)) ‖x‖ := by
  have h : OMB .base (full 8) (full 7) opPi 1 :=
    KitCost.pi.shift.omb (show (7 : ℝ) + 1 ≤ 8 by norm_num)
  wprice [price_choir x, h]

omit [TimeAPI] [ModeAPI] in
theorem price_image_temp_choir (x : HTune) :
    OBall coarse (temp 1) (opPi (choir x)) ‖x‖ := by
  obtain ⟨r, hb, hr⟩ := price_image_choir x
  exact ⟨r, hb.mono fun h => h.wmono ((temp_le_full zero_le_one).trans
    (full.mono (by norm_num))), hr⟩

theorem image_choir : Ev (∀ x t, Tune.cut (mid / 2) x = x → |t| ≤ M ^ (-1.0015 : ℝ) →
    Ball 1 (atTime (opPi (choir x)) t - mixAt t (spool.B t x)) (M ^ (1.19 : ℝ) * ‖x‖)) := by
  have g : Ev (Fintype.card Cal * M ^ (1.2 : ℝ) ≤ M ^ (1.19 : ℝ)) := by price [cardCal_le]
  have sm : Ev (∀ x, Fits (temp 1) (opPi (choir x))) :=
    ev_forall'.mpr fun x => (price_image_temp_choir x).fits
  filter_upwards [AngelOK.image, sm, g] with _ h sm g
  intro x t hx ht
  let T := LinearMap.proj t ∘ₗ atTime ∘ₗ opPi.run ∘ₗ choir - mixAt t ∘ₗ (spool.B t).toLinearMap
  refine (ball_player (T := T) x (Real.rpow_nonneg M_pos.le _) ?_).mono
    (mul_le_mul_of_nonneg_right g (norm_nonneg _))
  intro i hi
  have il : i.vol ≤ mid / 2 := by
    by_contra hh
    exact hi (by rw [← hx, Tune.cut_apply, ite_eq_right hh])
  refine ((fits_atTime_one (sm _) t).sub
    ((Mode.finite_mixAt t (spool.B t (Tune.one i))).fits _)).self.mono ?_
  rw [choir_one]
  exact h i t il ht

variable [Pace] [RackOK]

private theorem image_small : Ev (∀ x t, Tune.cut (mid / 2) x = x → |t| ≤ M ^ (-1.0015 : ℝ) →
    Ball 1 (atTime (opPi (choir x)) t) (M ^ (0.95 : ℝ) * ‖x‖)) := by
  have g : Ev (M ^ (1.19 : ℝ) + M ^ (0.99 : ℝ) ≤ M ^ (0.95 : ℝ)) := by price []
  have h : Ev (M ^ (-1.0015 : ℝ) ≤ m⁻¹) := by price []
  filter_upwards [image_choir, RackOK.fits, g, h] with _ him sp g h
  intro x t hx ht
  have b := (ball_mixAt t (spool.B t x)).mono
    ((spool.B t).le_of_opNorm_le (sp.point (ht.trans h)).norm_B x)
  have b' := (him x t hx ht).add b
  rw [sub_add_cancel, ← add_mul] at b'
  exact b'.mono (mul_le_mul_of_nonneg_right g (norm_nonneg _))

variable [PaneAPI] [GalaxyAPI]

/-- Test of the image against localized fields. -/
theorem pair_image_choir {x : Hy Wave} (hx : OBall coarse (temp 1) x 1)
    {i : HPane} (hn : Near x i) (hl : Ev (|fold (mark i)| ≤ M ^ (-1.0014 : ℝ)))
    {A : Hy ℝ} (ha : 1 ≲[coarse] A)
    {y : HTune} (hy : Ev (Tune.cut (mid / 2) y = y)) (hy' : Ev (‖y‖ ≤ 1)) :
    Ev (‖pair (opPi (choir y)) x‖ ≤ M ^ (0.95 : ℝ) * calories x + |A|) := by
  have hyb : OBall coarse (temp 1) (opPi (choir y)) 1 := by
    wprice [price_image_temp_choir y, hy']
  suffices h : Ev (∀ t, ‖pair (atTime (opPi (choir y)) t) (atTime x t)‖ ≤
      M ^ (0.95 : ℝ) * wnorm 1 (atTime x t) + |A| / Period.len) by
    filter_upwards [hx.fits, hyb.fits, h] with _ f g h
    exact pair_calories (g.wmono (temp.one_le zero_le_one)) f h
  apply ev_forall.mpr
  intro t
  by_cases ht : Galaxy i (paneAt t)
  · rw [galaxy_paneAt_iff] at ht
    have ht' : Ev (|fold t| ≤ M ^ (-1.0015 : ℝ)) := by
      have h : Ev (|fold t| ≤ arc t (mark i) + |fold (mark i)|) :=
        .of_forall (by intro; simpa only [arc, sub_zero] using arc_triangle t (mark i) 0)
      price [ht, hl, h]
    filter_upwards [hx.fits, hy, hy', ht', image_small] with _ f low_ unit_ ht' him
    have b := (him y _ low_ ht').mono (mul_le_of_le_one_right (Real.rpow_nonneg M_pos.le _) unit_)
    obtain ⟨n, e⟩ := exists_fold t
    rw [e, (atTime_per _).zsmul n] at b
    exact (b.pair_le_one (fits_atTime_one f t).self).trans
      (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) Period.len_pos.le))
  · have h₁ : Ev (Fits 1 (atTime (opPi (choir y)) t)) :=
      hyb.fits.mono fun f => fits_atTime_one f _
    have h₂ : Ev (Fits 1 (atTime x t)) := hx.fits.mono fun f => fits_atTime_one f _
    wprice [h₁, h₂, slice_bound hyb t, slice_moot_pane hx (hn _ ht), length_bounds, ha]

/-- Picking up a localized image is small. -/
theorem valve_prize_pi [KitBasic]
    {x : Hy Wave} (hx : Full x) (hx' : OBall coarse (temp 1) x 1)
    {i : HPane} (hn : Near x i) (hl : Ev (|fold (mark i)| ≤ M ^ (-1.0014 : ℝ)))
    {A : Hy ℝ} (ha : 1 ≲[coarse] A) :
    Ev (‖valve (prize (opPi x))‖ ≤ M ^ (0.95 : ℝ) * calories x + |A|) := by
  obtain ⟨y, hy⟩ := ev_exists'.mp
    (Ev.of_forall (exists_listen_test (valve (prize (opPi x)))))
  have h : Ev (mid ^ (0.1 : ℝ) ≤ mid / 2) := by price []
  have hc : Ev (Tune.cut (mid / 2) (valve y) = valve y) :=
    h.mono fun g => by rw [valve, Tune.cut_cut, min_eq_right g]
  filter_upwards [hy, pi_pair (full_choir (valve y)) hx, pair_image_choir hx' hn hl ha hc
    (hy.mono fun f => (Tune.norm_cut_le ..).trans f.1)] with _ hy he hp
  rw [← hy.2, valve, ← Tune.cut_inner, ← pair_choir]
  rw [he] at hp
  exact hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Soft.makeNeedle
  SmoothBranching.ADS.Soft.makeTuned
  SmoothBranching.ADS.Soft.makeNeedleOK
  SmoothBranching.ADS.Soft.makeMaskOK

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
