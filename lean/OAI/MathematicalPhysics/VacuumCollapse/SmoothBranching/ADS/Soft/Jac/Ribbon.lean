module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIConeDeep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PastActionAPIConePane

/-!
# Probing the dressed system

Work with the centered geometric probes. They have small wave defects,
but to glue the probes across the whole evolution, we have to pay a
secular term dictated by their transition law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false
set_option linter.unusedSectionVars false -- work with the full dressing hypotheses

@[expose] public section
noncomputable section

section

open Action RM Years Wave.WStable WGeo Micro Ultra Filter
open scoped ComplexConjugate FastInstances FastInstances.Normed FastInstances.Euclidean

variable [Request] [Design] [Scene] [Dial] [Rack] [Kit]
  [RawKit] [Vac] [Yard] [Stage] [Lumen] [Gem]
  [Sparse] [PaneAPI] [GalaxyAPI] [RoughAPI] [KitBasic] [KitCost]
  [KitChange] [VacCost] [MirrorOK] [JointAPI] [BaseAPI]

def ribbon [UIdx] (s : ℝ) (i : Cal) : Wave := injectV† (gem s i)

variable {s t : Hy ℝ} {i : HCal}

section
variable {I J : Type} [Fintype I] [Fintype J] {l n : Lane} {p : HPane}
  {x : Hy (CField I)} {r m u a : ℝ} {T : Hy (COp J I)}

lemma dmaps (v w : ℝ) (t : Rough .base 1 m l n T) (h : w + m ≤ v) :
    Ev (MMaps (l.wt v) (n.wt w) T) := (t.shift.omb h).maps

lemma deep_dag (t : Rough .base 1 m l n T) (d : Deep T) : Deep (T†) :=
  d.dag (dmaps _ 0 t le_rfl)

lemma Bay.adj (hx : Bay p (n.wt r) x a)
    (t : Rough .base 1 m l n T) (d : Deep T) (h : u + m ≤ r) :
    Bay p (l.wt u) (T† x) a :=
  hx.map t.dag (deep_dag t d) h

end

lemma kit_rate : kitSize ≲[puff] M ^ (0.48 : ℝ) := by unfold kitSize; price []

lemma Bay.probe_delta {p : HPane} {x : Hy StateField} {a : ℝ}
    (hx : Bay p (RM.temp 64) x a) :
    Bay p (full 64) (injectV† x - freeV† x) (0.48+a) := by
  simp only [← MatOp.sub_ap]
  apply hx.map_price (l := .T) (l' := .F) _ ((deep_dag KitCost.v KitCost.v_deep).sub
    (deep_dag VacCost.v VacCost.v_deep)) kit_rate (by norm_num : (64:ℝ) + -0.5 ≤ 64)
  simpa only [MatOp.dag_sub] using KitChange.v.dag

/-! ## Exact meanings -/

namespace At
variable (h : At s i)
include h

lemma base (r : ℝ) : Ev (Fits (temp r) (gem s i)) :=
  (Gem.smooth h).mono fun g => g _

lemma r_full : Full (ribbon s i) := fun r =>
  ((dmaps _ r KitCost.v.dag le_rfl).and (h.base _)).mono fun g => g.1.ap g.2

omit h in
lemma r_cone : Ev (InCone 0.01 (ribbon s i)) :=
  KitBasic.v_cone.mono fun e => by
    rw [InCone, ribbon, ← (rowFin_coneCut _).mul_ap, ← dag_coneCut, ← MatOp.dag_mul, e]

omit h in
lemma r_tt : Ev (IsTT (ribbon s i)) :=
  KitBasic.v_tt.mono fun e => by
    rw [IsTT, ribbon, ← rowFin_projectTT.mul_ap, ← dag_projectTT, ← MatOp.dag_mul, e]

lemma r_real : Ev (cbar (ribbon s i) = ribbon s i.flip) := by
  filter_upwards [KitBasic.v_bar, Gem.real h, h.base 0,
    dmaps 0 0 KitCost.v.dag (by norm_num)] with _ e g x y
  rw [ribbon, ribbon, ← cbarMat_ap_cbar (.of_mmaps y x), ← dag_cbarMat, e, g]

lemma r_wall : Ev (reflectWave .wall (ribbon s i) = ribbon s i) := by
  filter_upwards [KitBasic.v_reflect .wall, Gem.mirror h, h.base 0,
    dmaps 0 0 KitCost.v.dag (by norm_num)] with _ e g x y
  rw [ribbon, ← (MirrorOK.wave.rowFin _).mul_ap, ← MirrorOK.wave.dag,
    ← MatOp.dag_mul, e, MatOp.dag_mul, MirrorOK.state.dag,
    y.mul_ap (MirrorOK.state.mbd_temp _ _).maps x, g]

lemma rule_pi : Ev (opPi (ribbon s i) = injectU† (opK (gem s i))) := by
  filter_upwards [KitBasic.pi_dag, KitBasic.k_dag, KitBasic.reduction,
    dmaps 0.5 (-0.5) KitCost.pi (by norm_num), dmaps 0 0.5 KitCost.v.dag (by norm_num),
    dmaps 0 (-0.5) KitCost.u.dag (by norm_num), dmaps 0 0 KitCost.k (by norm_num),
    h.base 0] with _ p k e mp mv mu mk x
  rw [ribbon, ← mp.mul_ap mv x, ← p, ← MatOp.dag_mul, ← e, MatOp.dag_mul,
    k, mu.mul_ap mk x]

lemma rule_u : Ev (injectU (ribbon s i) - gem s i = - regularE (opK (gem s i))) := by
  filter_upwards [KitBasic.reconstruction, dmaps 0 0 KitCost.e (by norm_num),
    dmaps 0.5 0 KitCost.u (by norm_num), dmaps 0 0.5 KitCost.v.dag (by norm_num),
    dmaps 0 0 KitCost.k (by norm_num), h.base 0] with _ e mr mu mv mk x
  have g : (injectU ⊚ injectV† + regularE ⊚ opK) (gem s i) = gem s i := by rw [e, MatOp.one_ap]
  rw [MatOp.add_ap, mu.mul_ap mv x, mr.mul_ap mk x] at g
  rw [ribbon]
  rw [sub_eq_iff_eq_add]
  nth_rw 3 [← g]
  abel

/-! ## Estimates -/

lemma r_price : Bay (paneAt s) (full 64) (ribbon s i) (-0.02) :=
  (Gem.price h).adj KitCost.v KitCost.v_deep (by norm_num)

lemma r_close : Bay (paneAt s) (full 64) (ribbon s i - note i.tone) 0.455 := by
  obtain ⟨v, e, w⟩ := Gem.close h
  refine (((Gem.price h).probe_delta.pay (by norm_num)).add
    (w.adj VacCost.v VacCost.v_deep (by norm_num))).congr ?_
  filter_upwards [e] with _ e
  rw [map_sub, e, ribbon]
  abel

lemma r_link (l : At t i) (g : Sight s t) :
    Bay (paneAt s) (full 64) (ribbon s i - ribbon t i - interval s t i) 1.36 := by
  obtain ⟨v, e, w, x⟩ := Gem.link h l g
  refine ((x.adj KitCost.v KitCost.v_deep (by norm_num)).add
    (w.probe_delta.pay (by norm_num))).congr ?_
  filter_upwards [e] with _ e
  rw [map_sub, map_sub, e, ribbon, ribbon]
  abel

lemma k_price : Bay (paneAt s) (temp 2) (opK (gem s i)) 1.32 := by
  have hi : Bay (paneAt s) (temp 64) (opK (gem s i)) (-0.02) :=
    (Gem.price h).map KitCost.k KitCost.k_deep (by norm_num)
  have lo : Bay (paneAt s) (temp 0) (opK (gem s i)) 1.37 :=
    ⟨(hi.lowerT (by norm_num)).world, fun j g => by simpa using Gem.k h j g⟩
  exact ((lo.blend (l := .T) hi (θ := 1/32) ⟨by norm_num, by norm_num⟩).lowerT
    (by norm_num)).pay (by norm_num)

lemma r_pi : Bay (paneAt s) (full 1) (opPi (ribbon s i)) 1.32 :=
  (h.k_price.adj KitCost.u KitCost.u_deep (by norm_num)).congr
    (h.rule_pi.mono fun e => e.symm)

lemma r_u : Bay (paneAt s) (temp 2) (injectU (ribbon s i) - gem s i) 1.32 :=
  (h.k_price.map KitCost.e KitCost.e_deep (by norm_num)).neg.congr
    (h.rule_u.mono fun e => e.symm)

end At

end

/-! ## Removing the secular transition

For a periodic surrogate of the secular function t−s we use
`Yradius * sin ((t−s)/Yradius)`. This is only a device for arranging
that, after gluing, the free image of the correction is particularly
simple *at the center*. Away from the center a high degree of coherence
is enough to determine the image up to the required error.
-/

section
open Action RM Years Wave.WStable WGeo Micro Ultra Filter
open scoped ComplexConjugate FastInstances FastInstances.Normed FastInstances.Euclidean

variable [Request] [Design]

section
variable [Moment]

def slant (j : ℤ) (s : ℝ) (i : Tone) :=
  tchar j (-s) • whistle (ringKey i + j) i

def offset : ℂ := -Complex.I * Yradius / 2

def swing (t : ℝ) := offset * (tchar 1 t - tchar (-1) t)

def reed (s : ℝ) (i : Tone) := offset • (slant 1 s i - slant (-1) s i)

def ramp (s : ℝ) (x : Tune) : Wave := ∑ i, x i • reed s i.tone

lemma radius_pos : 0 < Yradius := zero_lt_one.trans_le one_le_Yradius

lemma norm_offset : ‖offset‖ = Yradius / 2 := by simp [offset, abs_of_pos radius_pos]

lemma tau_one : tau 1 = -Yradius⁻¹ := by simp [tau, rad_eq, div_eq_mul_inv]

lemma offset_scale : 2 * offset * tau 1 = Complex.I := by
  have h : (Yradius : ℂ) ≠ 0 := by exact_mod_cast radius_pos.ne'
  rw [offset, tau_one]
  push_cast
  field_simp

lemma swing_error (t : ℝ) (h : Yradius⁻¹ * |t| ≤ 1) :
    ‖swing t - t‖ ≤ Yradius * (Yradius⁻¹ * |t|)^2 := by
  let z : ℂ := -Complex.I * tau 1 * t
  have hz : ‖z‖ = Yradius⁻¹ * |t| := by simp [z, tau_one, abs_of_pos radius_pos]
  have hn := hz.trans_le h
  have tz : offset * (z - -z) = t := by
    unfold z
    linear_combination -Complex.I * (t:ℂ) * offset_scale - (t:ℂ) * Complex.I_sq
  have e : swing t - t = offset * ((Complex.exp z - 1 - z) - (Complex.exp (-z) - 1 - -z)) := by
    rw [swing, show tchar (-1) t = Complex.exp (-z) by simp [tchar, z]]
    change offset * (Complex.exp z - _) - _ = _
    linear_combination tz
  rw [e, norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add
    (Complex.norm_exp_sub_one_sub_id_le hn)
    (Complex.norm_exp_sub_one_sub_id_le (x := -z) (by rwa [norm_neg]))))
    (norm_nonneg _)).trans ?_
  rw [norm_neg, hz, norm_offset]
  exact le_of_eq (by ring)

variable [TimeAPI] [TT.Theory] [JointAPI] [BaseAPI] [WaveTTAPI]

lemma slant_time (j s i t) : atTime (slant j s i) t = tchar j (t-s) • oneAt t i := by
  rw [slant, map_smul, Pi.smul_apply, at_whistle, tchar_freq_add,
    ← atTime_note, note_eq, at_whistle, sub_eq_add_neg, tchar_add]
  simp only [← mul_smul]
  congr 1
  ring

lemma reed_time (s i t) : atTime (reed s i) t = swing (t-s) • oneAt t i := by
  rw [reed, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, slant_time, slant_time,
    ← sub_smul, ← mul_smul, swing]

lemma ramp_time (s x t) : atTime (ramp s x) t = swing (t-s) • mixAt t x := by
  simp only [ramp, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, reed_time,
    mixAt_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

section
variable {j : ℤ} (h : j = 1 ∨ j = -1)
include h

lemma slant_tau : |tau j| = Yradius⁻¹ := by
  rcases h with rfl | rfl <;> simp [tau_one, abs_of_pos radius_pos]

lemma slant_ok (i : Tone) :
    |tau (ringKey i + j)| ≤ 2 * i.vol := by
  rw [tau_add]
  refine (abs_add_le ..).trans ?_
  rw [abs_ringKey, slant_tau h]
  linarith [vol_min i, inv_le_one_of_one_le₀ one_le_Yradius]

lemma slant_cone (s i) (v : Yradius⁻¹ ≤ 0.01) : InCone 0.01 (slant j s i) := by
  have e : coneOK 0.01 i.1 (ringKey i + j) i.vol := by
    rw [coneOK, tau_add, mul_add, signed_tau, add_sub_cancel_left, abs_mul,
      Sense.abs_val, one_mul, slant_tau h]
    linarith [vol_min i]
  rw [InCone, coneCut, spectralCut, slant, map_smul, whistle_csp, ite_eq_left e, one_smul]

lemma slant_D (s) (i : Tone) :
    atTime (opD (slant j s i)) s = (i.1.val * (tau j : ℂ)) • oneAt s i := by
  rw [slant, map_smul, whistle_opD _ _ (slant_ok h i), smul_comm, ← slant,
    map_smul, Pi.smul_apply, slant_time, tau_add, mul_add, signed_tau,
    add_sub_cancel_left, Complex.ofReal_mul, sub_self, tchar_zero, one_smul]

end

lemma reed_D (s) (i : Tone) :
    atTime (opD (reed s i)) s = (Complex.I * i.1.val) • oneAt s i := by
  simp only [reed, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply]
  rw [slant_D (.inl rfl), slant_D (.inr rfl), ← sub_smul, ← mul_smul,
    tau_neg, Complex.ofReal_neg, ← offset_scale]
  congr 1
  ring

lemma ramp_D (s x) :
    atTime (opD (ramp s x)) s = mixAt s (Tune.J x) := by
  simp only [ramp, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    reed_D, mixAt_apply, Tune.J_apply, ← mul_smul]
  exact Finset.sum_congr rfl fun _ _ => congrArg (· • _) (mul_comm _ _)

lemma ramp_cone (s x) (v : Yradius⁻¹ ≤ 0.01) : InCone 0.01 (ramp s x) :=
  InCone.sum fun _ _ => (((slant_cone (.inl rfl) _ _ v).sub
    (slant_cone (.inr rfl) _ _ v)).smul _).smul _

lemma ramp_finite (s x) : FinSupp (ramp s x) :=
  .sum fun _ _ => ((((finite_whistle ..).smul _).sub ((finite_whistle ..).smul _)).smul _).smul _

lemma ramp_tt (s x) : IsTT (ramp s x) := by
  simp only [IsTT, ramp, reed, slant, map_sum, map_smul, map_sub, whistle_tt]

lemma ramp_wall (s x) : reflectWave .wall (ramp s x) = ramp s x := by
  simp only [ramp, reed, slant, map_sum, map_smul, map_sub, whistle_wall]

lemma cbar_slant (j s) (i : Tone) :
    cbar (slant j s i) = slant (-j) s i.flip := by
  have e : ringKey i.flip = -ringKey i := by
    rcases i with ⟨p, _⟩
    cases p <;> simp [ringKey, Tone.flip, Tone.freq, Tone.vol]
  simp [slant, whistle_cbar, e, add_comm]

lemma cbar_reed (s i) : cbar (reed s i) = reed s i.flip := by
  have e : conj offset = -offset := by simp [offset, map_ofNat]; ring
  rw [reed, map_smulₛₗ, e, map_sub, cbar_slant, cbar_slant, neg_neg, neg_smul, ← smul_neg, neg_sub]
  rfl

lemma cbar_ramp (s x) : cbar (ramp s x) = ramp s (Tune.rev x) := by
  rw [ramp, ramp, map_sum, eq_comm, ← sum_flip]
  simp only [map_smulₛₗ, cbar_reed, Tune.rev_apply, Cal.flip_flip]
  rfl

end

variable [Scene] [TimeAPI] [TT.Theory] [JointAPI] [BaseAPI] [WaveTTAPI]
variable {s t : Hy ℝ} {i : HCal}

attribute [local instance] cal_nonempty

lemma y_price : Yperiod ≐ M ^ (-1.01 : ℝ) := by simpa only [len_eq] using length_price

lemma radius_price : Yradius ≐ M ^ (-1.01 : ℝ) := by unfold Yradius; price []

lemma radius_ev : Ev (0 < Yradius) := .of_forall radius_pos

lemma osc_price (i : HCal) :
    3 ^ |(64 : ℝ)| * (i.vol : ℝ) ^ (64 : ℝ) * Real.sqrt Yperiod ≲
      M ^ (-0.506 : ℝ) := by
  price [mid_cost, y_price, show Ev ((i.vol : ℝ) ≤ mid) from .of_forall i.le]

lemma note_hi (i : HCal) :
    OBall puff (full 64) (note i.tone) (M ^ (-0.506 : ℝ)) :=
  ⟨_, .of_forall (((finite_note _).fits _).self.mono (bound_note ..)),
   puff.of_bound (osc_price i)⟩

lemma slant_hi {j} (h : j = 1 ∨ j = -1) (s : Hy ℝ) (i : HCal) :
    OBall puff (full 64) (slant j s i.tone) (M ^ (-0.506 : ℝ)) :=
  ⟨_, .of_forall ((whistle_bound _ _ _ (slant_ok h _)).smul _),
   puff.of_bound (by simpa only [norm_tchar, one_mul] using! osc_price i)⟩

lemma reed_hi (s : Hy ℝ) (i : HCal) :
    OBall puff (full 64) (reed s i.tone) (M ^ (-1.516 : ℝ)) := by
  refine (((slant_hi (.inl rfl) s i).sub (slant_hi (.inr rfl) s i)).smul (.rfl)).trans_base ?_
  simp only [norm_offset]
  price [radius_price]

variable [Dial] [Rack]

def lineal [UIdx] (s : ℝ) (i : Cal) := ramp s (arrow s i)

variable [Pace] [RackOK] [Sparse]

lemma arrow_hi {a : ℝ} (hs : Center s)
    {f : [UIdx] → Cal → Wave}
    (h : ∀ j : HCal, OBall puff (full 64) (f j) (M ^ a)) (i : HCal) :
    OBall puff (full 64) (∑ j, arrow s i j • f j) (M ^ (a+0.989)) := by
  have c : Nat.cast (Finset.univ (α := Cal)).card ≲ M ^ (-0.0001 : ℝ) := by
    simpa using count_cal
  have e (j : HCal) : ‖arrow s i j‖ ≲ M ^ (0.99 : ℝ) := by
    simpa using arrow_single (c := 1) hs i j (.const _)
  exact (ball_sum (puff.of_bound c)
    (fun j _ => (h j).smul (puff.of_bound (e j)))).trans_base (by price [])

lemma interval_hi (hs : Center s) (g : Sight s t) (i : HCal) :
    OBall puff (full 64) (interval s t i) (M ^ (0.48 : ℝ)) :=
  ((arrow_hi hs note_hi i).smul (.rfl)).trans_base (by
    unfold Sight at g; simp only [Complex.norm_real, Real.norm_eq_abs]; price [g])

lemma lineal_hi (hs : Center s) (i : HCal) :
    OBall puff (full 64) (lineal s i) (M ^ (-0.527 : ℝ)) := by
  have e := arrow_hi (f := fun j => reed s j.tone) hs (reed_hi s) i
  rwa [show (-1.516 : ℝ) + 0.989 = -0.527 by norm_num] at e

lemma arrow_move (hs : Center s) (ht : Center t) (g : Sight s t) (i : HCal) :
    ‖arrow s i - arrow t i‖ ≲ M ^ (1.799 : ℝ) := by
  have c : M ^ (1.8 : ℝ) * ‖(s : ℝ) - t‖ ≲ M ^ (1.799 : ℝ) := by
    have h := g.symm; unfold Sight at h; price [h]
  refine Bound.trans (Bound.of_le (.of_forall (norm_nonneg _)) ?_) c
  filter_upwards [RackOK.fits, limited_time hs, limited_time ht] with _ b hs ht
  have p : ‖spool.B s - spool.B t‖ ≤ M ^ (1.8 : ℝ) * ‖s - t‖ :=
    (convex_Icc (-m⁻¹) m⁻¹).norm_image_sub_le_of_norm_deriv_le
      (fun _ _ => b.smooth_B.differentiable (by simp) _)
      (fun _ hx => (b.point (abs_le.mpr hx)).deriv_B)
      (abs_le.mp ht) (abs_le.mp hs)
  rw [arrow, arrow, Spool.rhs, Spool.rhs, ← map_sub, Tune.norm_J,
    ← sub_apply]
  exact ((spool.B s - spool.B t).le_opNorm _).trans (by simpa using p)

lemma swing_move (g : Sight s t) :
    ‖swing (t-s) - ((t-s : ℝ) : ℂ)‖ ≲ M ^ (1 : ℝ) := by
  unfold Sight at g
  have h : Ev (Yradius⁻¹ * |(t : ℝ) - s| ≤ 1) := by price [radius_price, radius_ev, g]
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (h.mono (swing_error _))).trans
    (by price [radius_price, radius_ev, g])

lemma swing_sight (g : Sight s t) : ‖swing (t-s)‖ ≲ M ^ (-0.001 : ℝ) := by
  have h : ‖((t-s : ℝ) : ℂ)‖ ≲ M ^ (-0.001 : ℝ) := by
    simp only [Complex.norm_real]
    unfold Sight at g
    price [g]
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_norm_sub_add ..))).trans
    (((swing_move g).trans (M_base (by norm_num))).add h)

lemma swing_sub {r : Hy ℝ} (g : Sight s r) (l : Sight t r) :
    ‖swing (r-s) - swing (r-t) - ((t-s : ℝ) : ℂ)‖ ≲ M ^ (1 : ℝ) := by
  refine Bound.trans (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_))
    ((swing_move g).add (swing_move l))
  intro
  push_cast
  refine le_trans ?_ (norm_sub_le ..)
  exact le_of_eq (congrArg _ (by abel))

lemma budget_mixAt {a : ℝ} {x : HTune} (h : ‖x‖ ≲ M ^ a) (r : Hy ℝ) :
    OBall puff 1 (mixAt r x) (M ^ a) :=
  ⟨_, .of_forall (((finite_mixAt ..).fits _).self.mono (wnorm_mixAt ..).le),
    puff.of_bound h⟩

lemma lineal_slice (hs : Center s) (g : Sight s t) (i : HCal) :
    OBall puff 1 (atTime (lineal s i) t) (M ^ (0.989 : ℝ)) := by
  simp only [lineal, ramp_time]
  exact ((budget_mixAt (arrow_cost hs i) t).smul (.rfl)).trans_base
    (by price [swing_sight g])

lemma lineal_delta (hs : Center s) (ht : Center t) (g : Sight s t) (i : HCal)
    {r : Hy ℝ} (l : Sight s r) :
    OBall puff 1 (atTime (lineal s i - lineal t i - interval s t i) r) (M ^ (1.79 : ℝ)) := by
  have l' := g.symm.trans l
  refine ((((budget_mixAt (arrow_cost hs i) r).smul
    (puff.of_bound (swing_sub l l'))).trans_base (by price [] : _ ≲ M ^ (1.79 : ℝ))).add
    (((budget_mixAt (arrow_move hs ht g i) r).smul (puff.of_bound (swing_sight l'))).trans_base
      (by price []))).congr (.of_forall ?_)
  intro
  simp only [lineal, interval, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, ramp_time,
    atTime_mix]
  rw [smul_sub, sub_smul, sub_smul]
  abel

variable [GalaxyAPI] [RoughAPI] [PaneAPI]

lemma two_scale {x : Hy Wave} {a b : ℝ} (hs : Center s)
    (hi : OBall puff (full 64) x (M ^ b))
    (lo : ∀ t : Hy ℝ, Sight s t → OBall puff 1 (atTime x t) (M ^ a))
    (θ r q : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hr : r ≤ 64 * θ)
    (hq : q ≤ a*(1-θ)+b*θ) :
    Bay (paneAt s) (full r) x q := by
  have h : Bay (paneAt s) (full 64) x b := bay_of_ball (l := .F) hi
  have l : Bay (paneAt s) (full 0) x a := by
    suffices v : Bay (paneAt s) 1 x a by simpa
    refine bay_of_atTime (by simpa using (h.lowerF (show (0:ℝ) ≤ 64 by norm_num)).world)
      fun t g => (lo _ (sky_sight hs g)).congr ?_
    exact .of_forall (periodic_fold (atTime_per _) _)
  exact ((l.blend (l := .F) h hθ).lowerF (by simpa)).pay hq

lemma lineal_2 (hs : Center s) (i : HCal) :
    Bay (paneAt s) (full 2) (lineal s i) 0.94 :=
  two_scale hs (lineal_hi hs i) (fun _ g => lineal_slice hs g i)
    (1/32) _ _ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)

lemma lineal_8 (hs : Center s) (i : HCal) :
    Bay (paneAt s) (full 8) (lineal s i) 0.79 :=
  two_scale hs (lineal_hi hs i) (fun _ g => lineal_slice hs g i)
    (1/8) _ _ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)

lemma lineal_link (hs : Center s) (ht : Center t) (g : Sight s t) (i : HCal) :
    Bay (paneAt s) (full 2) (lineal s i - lineal t i - interval s t i) 1.36 :=
  two_scale hs (((lineal_hi hs i).sub (lineal_hi ht i)).sub
    ((interval_hi hs g i).trans (puff_M (by norm_num))))
    (fun _ l => lineal_delta hs ht g i l) (1/32) _ _
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)

lemma lineal_cone (s : Hy ℝ) (i : HCal) : Ev (InCone 0.01 (lineal s i)) := by
  have v : Ev (Yradius⁻¹ ≤ 0.01) := by price [radius_price, radius_ev]
  exact v.mono fun v => ramp_cone _ _ v

lemma rev_one [UIdx] (i : Cal) : Tune.rev (Tune.one i) = Tune.one i.flip := by
  ext j
  have v : j.flip = i ↔ j = i.flip := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp only [Tune.rev_apply, Tune.one_apply, v]
  split <;> simp

lemma lineal_real (hs : Center s) (i : HCal) : Ev (cbar (lineal s i) = lineal s i.flip) := by
  filter_upwards [timed hs] with _ p
  rw [lineal, lineal, cbar_ramp, arrow, arrow, Spool.rhs, Spool.rhs, Tune.rev_J, p.proper_B.rev, rev_one]

lemma lineal_D [UIdx] (s i) :
    atTime (opD (lineal s i)) s = -mixAt s (spool.B s (Tune.one i)) := by
  rw [lineal, ramp_D, arrow, Spool.rhs, Tune.J_J, map_neg]

end

/-! ## Global columns -/

section
open Action RM Years Wave.WStable WGeo Micro Ultra Filter
open scoped ComplexConjugate FastInstances FastInstances.Normed FastInstances.Euclidean

attribute [local instance] cal_nonempty

variable [Request] [Design] [Scene] [Dial] [Rack] [Kit]
  [RawKit] [Vac] [Yard] [Stage] [Lumen] [Gem]
  [Sparse] [PaneAPI] [GalaxyAPI] [RoughAPI] [KitBasic] [KitCost]
  [KitChange] [VacCost] [MirrorOK] [JointAPI] [BaseAPI]
  [TimeAPI] [TT.Theory] [WaveTTAPI] [Pace] [RackOK] [BrightSky] [ConeDeep]
variable {s t : Hy ℝ} {i : HCal}

/-- A probe with the secular correction removed. -/
def thread [UIdx] (s : ℝ) (i : Cal) := ribbon s i - lineal s i

/- Outside our run or cutoff, default to the free mode. -/

open Classical in
def bobbin [UIdx] (s : ℝ) (i : Cal) :=
  if Geo.center s ∧ i.vol ≤ mid / 2 then thread s i else note i.tone

def flag [UIdx] (i : Cal) := paste (fun j => bobbin (mark j) i)

lemma At.set (h : At s i) : Ev (bobbin s i = thread s i) :=
  (h.time.and h.vol).mono fun h => ite_eq_left h

lemma default_set (h : ¬At s i) : Ev (bobbin s i = note i.tone) := by
  have e : ¬ Ev (Geo.center s ∧ i.vol ≤ mid / 2) :=
    fun x => h ⟨x.left, x.right⟩
  exact (ev_not.mpr e).mono fun x => ite_eq_right x

lemma note_world (i : HCal) : OBall coarse (full 64) (note i.tone) 1 :=
  ((note_hi i).mono puff_coarse).trans (coarse_M _)

lemma At.world (h : At s i) : OBall coarse (full 64) (thread s i) 1 :=
  h.r_price.world.sub (((lineal_hi h.time i).mono puff_coarse).trans (coarse_M _))

lemma bobbin_world (s : Hy ℝ) (i : HCal) : OBall coarse (full 64) (bobbin s i) 1 := by
  by_cases h : At s i
  · exact h.world.congr (h.set.mono fun e => e.symm)
  · exact (note_world i).congr ((default_set h).mono fun e => e.symm)

lemma bobbin_close (s : Hy ℝ) (i : HCal) :
    Bay (paneAt s) (full 8) (bobbin s i - note i.tone) 0.455 := by
  by_cases h : At s i
  · refine ((h.r_close.lowerF (by norm_num)).sub
      ((lineal_8 h.time i).pay (by norm_num))).congr ?_
    exact h.set.mono fun e => by rw [e, thread]; abel
  · exact Bay.zero.congr ((default_set h).mono fun e => by rw [e, sub_self])

lemma flag_world (i : HCal) : OBall coarse (full 8) (flag i) 1 :=
  lower_world (l := .F) (paste_world fun _ => bobbin_world _ i) (by norm_num)

lemma flag_close (g : HPane) (i : HCal) :
    Bay g (full 8) (flag i - note i.tone) 0.455 := by
  simp only [flag, ← paste_sub_const]
  exact bay_paste (l := .F) (fun _ => (bobbin_world _ _).sub (note_world i))
    (by norm_num) (by norm_num)
    fun j hj => (bobbin_close (mark j) i).move (Galaxy.trans SameSky.paneAt.symm hj.symm)

lemma At.localizes (h : At s i) (hs : Active s) :
    Bay (paneAt s) (full 2) (flag i - thread s i) 1.36 := by
  simp only [flag, ← paste_sub_const]
  refine bay_paste (l := .F) (fun _ => (bobbin_world _ _).sub h.world)
    (by norm_num) (by norm_num) fun j hj => ?_
  have g := mark_sight h.time hj
  have l := h.move (near_center hs g)
  refine ((lineal_link h.time l.time g i).sub
    ((h.r_link l g).lowerF (by norm_num))).congr ?_
  exact l.set.mono fun e => by rw [e, thread, thread]; abel

lemma bobbin_full (s : Hy ℝ) (i : HCal) : Full (bobbin s i) := by
  by_cases h : At s i
  · exact (h.r_full.sub (Full.of_fin (.of_forall (ramp_finite ..)))).congr
      (h.set.mono fun e => e.symm)
  · exact (Full.of_fin (.of_forall (finite_note _))).congr
      ((default_set h).mono fun e => e.symm)

lemma flag_full (i : HCal) : Full (flag i) := by
  intro r
  have e : Ev (∀ j, Fits (full r) (bobbin (mark j) i)) :=
    ev_forall'.mpr fun _ => bobbin_full _ _ _
  filter_upwards [e] with _ e
  rw [flag, paste]
  exact Fits.sum fun j _ => ((pane_narrow j).toShutter.full_maps r).ap (e j)

lemma bobbin_real (s : Hy ℝ) (i : HCal) :
    Ev (cbar (bobbin s i) = bobbin s i.flip) := by
  by_cases h : At s i
  · filter_upwards [h.set, h.flip.set, h.r_real, lineal_real h.time i] with _ e f x y
    rw [e, f, thread, map_sub, x, y, thread]
  · have k : ¬At s i.flip := fun k => h ⟨k.time, k.vol⟩
    filter_upwards [default_set h, default_set k] with _ e f
    rw [e, f, cbar_note]; rfl

lemma pane_cbar [UIdx] (j : Pane) (x : Wave) :
    cbar (pane j x) = pane j (cbar x) := by
  have n := pane_narrow j
  have e : cbarMat (pane (I := WaveIx) j) = pane j := by
    ext q p
    rw [cbarMat_get, n.toShutter.barMat_eq]
    simp only [pane, scalarOp_get (MeasureTheory.memLp_one_iff_integrable.mp n.toShutter.memLp)]
    have h : Function.Injective (Swap.rev (I := WaveIx)) :=
      (show Function.Involutive Swap.rev from Swap.involutive).injective
    simp [unit, Pi.single_apply, h.eq_iff]
  rw [← cbarMat_ap_cbar (.of_rowFin n.rowFin), e]

lemma flag_real (i : HCal) : Ev (cbar (flag i) = flag i.flip) := by
  have x : Ev (∀ j, cbar (bobbin (mark j) i) = bobbin (mark j) i.flip) :=
    ev_forall'.mpr fun _ => bobbin_real _ _
  exact x.mono fun x => by simp only [flag, paste, map_sum, pane_cbar, x]

def Sterling [UIdx] (w : ℝ) (x : Wave) :=
  InCone w x ∧ IsTT x ∧ reflectWave .wall x = x

lemma bobbin_pure (s : Hy ℝ) (i : HCal) :
    Ev (Sterling 0.01 (bobbin s i)) := by
  by_cases h : At s i
  · filter_upwards [h.set, At.r_cone (s := s) (i := i), At.r_tt (s := s) (i := i),
      h.r_wall, lineal_cone s i] with _ e c j r g
    rw [e, thread]
    exact ⟨c.sub g, j.sub (ramp_tt ..), by rw [map_sub, r, lineal, ramp_wall]⟩
  · filter_upwards [default_set h] with _ e
    rw [e]
    exact ⟨cone_note _ (by norm_num), tt_note _, mirror_note _⟩

lemma flag_pure (i : HCal) : Ev (Sterling 0.1 (flag i)) := by
  have x : Ev (∀ j, Sterling 0.01 (bobbin (mark j) i)) :=
    ev_forall'.mpr fun _ => bobbin_pure _ _
  filter_upwards [x] with _ x
  rw [flag, paste]
  refine ⟨.sum fun j _ => ((x j).1.map_pane j).mono (by norm_num),
    .sum fun j _ => (x j).2.1.map_pane j, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : reflectWave .wall ⊚ pane j = pane j ⊚ reflectWave .wall :=
    (pane_narrow j).toShutter.spatial _
  rw [← (rowFin_reflectWave _).mul_ap, e, (pane_narrow j).rowFin.mul_ap, (x j).2.2]

/-! ## Reading off the secular term -/

lemma puff_pay {u : Hy ℝ} {a b : ℝ} (h : u ≲[puff] M ^ a) (l : b < a) :
    Ev (u ≤ M ^ b) := by
  filter_upwards [huge_M.bound_subpow_iff.mp h (a-b) (.const _) (.of_forall (sub_pos.mpr l))]
    with _ g
  rw [abs_of_pos (Real.rpow_pos_of_pos M_pos _), Real.inv_rpow M_pos.le,
      ← Real.rpow_neg M_pos.le, ← Real.rpow_add M_pos,
      show -(a-b)+a=b by ring] at g
  exact (le_abs_self _).trans g

lemma slice_close (s : Hy ℝ) (i : HCal) :
    Ev (wnorm (spat 2) (atTime (flag i - note i.tone) s) ≤ M ^ (0.41 : ℝ)) :=
  puff_pay (bay_read (by norm_num)
    ((flag_close (paneAt s) i).lowerF (by norm_num))).norm (by norm_num)

namespace At
variable (h : At s i) (hs : Active s)
include h hs

lemma flag_pi : Bay (paneAt s) (full 1)
    (opPi (flag i) + opD (lineal s i)) 1.32 := by
  have f : Bay (paneAt s) (full 1) (opPi (flag i - thread s i)) 1.36 :=
    (h.localizes hs).map KitCost.pi KitCost.pi_deep (by norm_num)
  have g : Bay (paneAt s) (full 1)
      ((opPi - opD) (lineal s i)) (0.48+0.94) :=
    (lineal_2 h.time i).map_price KitCost.pi_sub
      (KitCost.pi_deep.sub deep_opD) kit_rate (by norm_num)
  refine (((f.pay (by norm_num)).add h.r_pi).sub (g.pay (by norm_num))).congr (.of_forall ?_)
  intro
  simp only [thread, map_sub, MatOp.sub_ap]
  abel

lemma image :
    Ev (wnorm 1 (atTime (opPi (flag i)) s - mixAt s (spool.B s (Tune.one i))) ≤ M ^ (1.2 : ℝ)) := by
  have x := bay_read le_rfl ((h.flag_pi hs).lowerF (by norm_num))
  simpa [lineal_D, sub_eq_add_neg] using puff_pay x.norm (show (1.2 : ℝ) < 1.32 by norm_num)

lemma flag_in : Bay (paneAt s) (temp 0)
    (injectU (flag i) - gem s i) 0.94 := by
  have g : Bay (paneAt s) (temp 0)
      (injectU ((flag i - thread s i) - lineal s i)) 0.94 :=
    (((h.localizes hs).pay (by norm_num)).sub (lineal_2 h.time i)).map
      KitCost.u KitCost.u_deep (by norm_num)
  refine (g.add ((h.r_u.lowerT (by norm_num)).pay (by norm_num))).congr (.of_forall ?_)
  intro
  simp only [thread, map_sub]
  abel

lemma flag_k : Bay (paneAt s) (temp 0) (opK (injectU (flag i))) 0.94 := by
  refine (((h.flag_in hs).map KitCost.k KitCost.k_deep (by norm_num : (0:ℝ) + 0 ≤ 0)).add
    ((h.k_price.lowerT (by norm_num)).pay (by norm_num))).congr (.of_forall ?_)
  intro; rw [map_sub, sub_add_cancel]

end At

@[instance_reducible] def patron : Angel where
  angel := flag

attribute [local instance] patron

theorem patron_ok : AngelOK where
  smooth := flag_full
  price := flag_world
  cone := ev_forall'.mpr fun i => (flag_pure i).mono fun h => h.1
  tt := ev_forall'.mpr fun i => (flag_pure i).mono fun h => h.2.1
  mirror := ev_forall'.mpr fun i => (flag_pure i).mono fun h => h.2.2
  real := ev_forall'.mpr flag_real
  close := ev_forall'.mpr fun i => ev_forall'.mpr fun s => slice_close s i
  image := by
    refine ev_forall'.mpr fun i => ev_forall'.mpr fun s => ?_
    rw [ev_imp, ev_imp]
    exact fun v a => At.image ⟨near_center a .refl, v⟩ a

/-! ## Identification on optical windows -/

variable {c : Hy ℂ}

lemma flag_combo (i : HCal) (c : Hy ℂ) :
    Ev (realAngel i c = (2 : ℂ)⁻¹ • (c • flag i + conj c • flag i.flip)) := by
  filter_upwards [flag_real i] with _ e
  change _ • (_ + cbar (c • flag i)) = _
  rw [map_smulₛₗ, e]
  rfl

lemma Bay.pair {I : Type} {w : Hy (Wt (CIdx × I))} {x y : Hy (CField I)} {a : ℝ}
    (hx : Bay (paneAt s) w x a) (hy : Bay (paneAt s) w y a) (hc : ‖(c : ℂ)‖ ≲ 1) :
    Bay (paneAt s) w ((2 : ℂ)⁻¹ • (c • x + conj c • y)) a :=
  ((hx.unit hc).add (hy.unit (by simpa))).unit (.const _)

theorem radiance : Lantern where
  glow {s i c} g v d := by
    have hs : Active s := by unfold Active; price [g]
    have h : At s i := ⟨near_center hs .refl, v⟩
    have hc : ‖(c : ℂ)‖ ≲ 1 := Bound.of_le (.of_forall (norm_nonneg _)) d
    obtain ⟨u, p, e⟩ := Gem.glow h hc
    refine ⟨u, p, ?_, ?_, ?_⟩
    · have b := (((Gem.price h).pair (Gem.price h.flip) hc).congr e).lowerT
        (by norm_num : (0:ℝ) ≤ 64)
      simpa using b.world
    · have b : Bay (paneAt s) (temp 0)
          (injectU (realAngel i c) - entryData u) 0.9 := by
        refine (((h.flag_in hs).pair (h.flip.flag_in hs) hc).pay (by norm_num)).congr ?_
        filter_upwards [flag_combo i c, e] with _ f e
        rw [f, ← e]
        simp only [map_smul, map_add, smul_sub, smul_add]
        abel
      intro j g
      simpa using b.cost j g.symm
    · have b : Bay (paneAt s) (temp 0) (opK (injectU (realAngel i c))) 0.9 := by
        refine (((h.flag_k hs).pair (h.flip.flag_k hs) hc).pay (by norm_num)).congr ?_
        filter_upwards [flag_combo i c] with _ f
        rw [f]
        simp only [map_smul, map_add]
      intro j g
      simpa using b.cost j g.symm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Jac.patron
  SmoothBranching.ADS.Soft.Jac.patron_ok SmoothBranching.ADS.Soft.Jac.radiance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
