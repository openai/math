module

import OAI.Analysis.AsymptoticField.Chain
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Band.Problem.Tubes


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Vertical.Band.Problem

open PressureFeedback Analysis.AsymptoticField Set PolarPhase MovingDomain NonlinearStack Principal
open Bus
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast

variable [Scale] [par : Params] [Separated par]
  (r : Problem) {ξ : 𝓡} {p : Pt KP}

/-! ## Spatial derivatives -/

private def sp (v) (a : r.R.A) := ((r.isAmp a).diff v).pack

private lemma amp_sp (hξ : ξ ∈ r.I) (hp : p ∈ r.w.sky) (v a) :
    r.amp (sp r v a) ξ p = dirDerivWithin univ (0, v) (r.amp a ξ) p :=
  ((r.isAmp a).diff v).amp_pack hξ hp

/-- Symbol differentiation in label and angle variables. -/
@[no_expose] def spatial (v : Bus.Space) : r.R.Op where
  toFun := sp r v
  map_add' a b := by
    apply r.amp_ext
    intro ξ hx p hp
    rw [r.amp_sp hx hp, r.amp_eq hx hp, map_add, ← r.amp_eq, ← r.amp_eq,
      r.amp_sp hx hp, r.amp_sp hx hp, ← (r.regAt a hx hp).cdr.dirDerivWithin_add
        (r.regAt b hx hp).cdr]
    exact dirDerivWithin_congr_open r.rig.sky_open hp (fun _ h => by simp [r.amp_eq hx h]) _
  map_smul' c a := by
    apply r.amp_ext
    intro ξ hx p hp
    rw [r.amp_sp hx hp, r.amp_eq hx hp, map_smul, smul_eq_mul, RingHom.id_apply, ← r.amp_eq,
      r.amp_sp hx hp, ← (r.regAt a hx hp).cdr.dirDerivWithin_const_mul]
    exact dirDerivWithin_congr_open r.rig.sky_open hp (fun _ h => by simp [r.amp_eq hx h]) _

lemma amp_spatial (hξ : ξ ∈ r.I) (hp : p ∈ r.w.sky) (v a) :
    r.amp (r.spatial v a) ξ p = dirDerivWithin univ (0, v) (r.amp a ξ) p := r.amp_sp hξ hp v a

/-- Label derivatives (not on sections: angles fixed). -/
abbrev dx (i : Fin 3) := r.spatial (asymptoticUnitVec i, 0)

/-- Vertical derivative. -/
abbrev z := r.dx 2

lemma angular (i) : r.R.d i = r.spatial (0, axis i) := by
  apply LinearMap.ext; intro a
  ext y θ
  rw [Realm.eval_d]
  conv_lhs => simp only [r.eval, (r.isAmp a).dirDerivWithin_glow]
  exact (Realm.eval_pack ..).symm

lemma commute (v w a) : r.spatial v (r.spatial w a) = r.spatial w (r.spatial v a) := by
  apply r.amp_ext; intro ξ hx p hp
  have e u := dirDerivWithin_congr_open r.rig.sky_open hp (fun _ h => r.amp_spatial hx h u a)
  rw [r.amp_spatial hx hp, r.amp_spatial hx hp, e, e]
  exact (r.regAt a hx hp).dirDerivWithin_comm ..

lemma spatial_mul (v a b) :
    r.spatial v (a * b) = r.spatial v a * b + a * r.spatial v b := by
  apply r.amp_ext; intro ξ hx p hp
  rw [r.amp_spatial hx hp, r.amp_eq hx hp, map_add, map_mul, map_mul]
  simp only [← r.amp_eq, r.amp_spatial hx hp]
  rw [← (r.regAt a hx hp).cdr.dirDerivWithin_mul (r.regAt b hx hp).cdr]
  exact dirDerivWithin_congr_open r.rig.sky_open hp (fun _ h => by simp [r.amp_eq hx h]) _

lemma spatial_prim (v a) : r.spatial v (r.R.P a) = r.R.P (r.spatial v a) := by
  apply r.amp_ext
  intro ξ hx p hp
  rw [r.amp_spatial hx hp, r.prim _ hx hp,
    dirDerivWithin_congr_open r.rig.sky_open hp (fun _ h => r.prim a hx h),
      (r.isAmp a).dirDerivWithin_primitive hx hp]
  exact intervalIntegral_congr fun t ht => (r.amp_spatial hx (p := (t, p.2))
    ⟨r.rig.ord.uIcc_subset r.rig.anchor hp.1 ht, hp.2⟩ _ _).symm

private lemma split_spatial (v a) (s : 𝓡) :
    r.spatial v a = r.spatial (v - (mark s).2) a + (s : 𝓒) • r.z a := by
  apply r.amp_ext; intro ξ hx p hp
  rw [r.amp_spatial hx hp, r.amp_eq hx hp, map_add, map_smul, ← r.amp_eq, ← r.amp_eq]
  rw [r.amp_spatial hx hp, z, dx, r.amp_spatial hx hp]
  have d : ((0, v - (mark s).2) : Pt KP) = (0, v) - mark s := by simp [mark]
  rw [d, mark_eq, smul_eq_mul, ← Algebra.smul_def]
  rw [dirDerivWithin, dirDerivWithin, dirDerivWithin, map_sub, map_smul, sub_add_cancel]

/-! ### Cost -/

lemma spatial_price {ξ a k B} (hx : ξ ∈ r.I) (hk : Wind.hLog ≤ k)
    (h : MovingDomain.LineExtensionBound (r.w.ledger k) (r.amp a ξ) B) (v) :
    MovingDomain.LineExtensionBound (r.w.ledger k)
      (r.amp (r.spatial v a) ξ) (‖(r.w.ledger k).cap 0 v‖ * B) := by
  rw [mul_comm]
  exact (dirDerivWithin_price r hk h v).congr (fun _ hp => r.amp_spatial hx hp v a)

lemma spatial_le (v a) : ‖r.spatial v a‖ ≤ ‖r.Ledger.cap 0 v‖ * ‖a‖ :=
  (r.norm_iff _ (by positivity)).mpr fun ξ hx => r.spatial_price hx r.tall_ge (r.price a ξ hx) v

lemma z_continuous : Continuous r.z :=
  (r.z.mkContinuous _ (r.spatial_le _)).continuous

lemma axis_le {k} (hk : Wind.hLog ≤ k) (i : Fin 3) :
    ‖(r.w.ledger k).cap 0 (asymptoticUnitVec i, 0)‖ ≤ exp k :=
  (Wind.Rigged.cap_upper hk).trans (by simp [Prod.norm_def, asymptoticUnitVec, Pi.norm_single])

lemma z_price {a k B} (hx : ξ ∈ r.I) (hk : Wind.hLog ≤ k)
    (h : MovingDomain.LineExtensionBound (r.w.ledger k) (r.amp a ξ) B) :
    MovingDomain.LineExtensionBound (r.w.ledger k) (r.amp (r.z a) ξ) (exp k * B) :=
  (r.spatial_price hx hk h _).mono (mul_le_mul_of_nonneg_right (r.axis_le hk 2) h.nonneg)

/-- Price at another vertical rate. Only membership is needed:
norm bound follows from estimates along time disks. -/
lemma price_on {a k} (hx : ξ ∈ r.I) (hk : Wind.hLog ≤ k)
    (h : MovingDomain.HasLineExtensionBound (r.w.ledger k) (r.amp a ξ)) :
    MovingDomain.LineExtensionBound (r.w.ledger k) (r.amp a ξ) ‖a‖ :=
  h.improve (r.rig.ok hk) (norm_nonneg _)
    (fun p hp => (r.price a ξ hx).timely r.ok p hp)

/-! ## The cheaper packet bandwidth -/

/-- Vertical bandwidth requested on packet amplitudes. -/
abbrev W := exp (width r.h)

abbrev cheap := r.w.ledger (width r.h)

lemma slack : par.B 454.99 + par.B 363 ≤ width r.h :=
  le_sub_iff_add_le.mpr (le_trans (by separate) r.high.large)

lemma width_ge : Wind.hLog ≤ width r.h :=
  le_trans (by unfold Wind.hLog; separate) r.slack

lemma cheap_ok : r.cheap.OK := r.rig.ok r.width_ge

variable {r}

/-- Control through order `n`, with packet bandwidth `W`. -/
def Sharp (n : ℕ) (a : r.R.A) (B : ℝ) : Prop :=
  ∀ k ≤ n, ‖(r.z ^ k) a‖ ≤ r.W ^ k * B

namespace Sharp

variable {n : ℕ} {a b : r.R.A} {A B : ℝ}

lemma norm (ha : Sharp n a A) : ‖a‖ ≤ A := by simpa using ha 0 (Nat.zero_le _)

lemma nn (ha : Sharp n a A) : 0 ≤ A := (norm_nonneg _).trans ha.norm

lemma mono (ha : Sharp n a A) (h : A ≤ B) : Sharp n a B :=
  fun k hk => (ha k hk).trans (mul_le_mul_of_nonneg_left h (pow_nonneg (Real.exp_pos _).le _))

lemma prev (ha : Sharp (n + 1) a A) : Sharp n a A :=
  fun k hk => ha k (Nat.le_succ_of_le hk)

lemma d (ha : Sharp (n + 1) a A) : Sharp n (r.z a) (r.W * A) :=
  fun k hk => by
    simpa only [pow_succ, Module.End.mul_apply, mul_assoc] using
      ha _ (Nat.succ_le_succ hk)

lemma base (ha : ‖a‖ ≤ A) : Sharp 0 a A := by
  simpa [Sharp]

lemma step (ha : Sharp n a A) (hd : Sharp n (r.z a) (r.W * A)) :
    Sharp (n + 1) a A := by
  intro k hk
  cases k with
  | zero => exact ha _ (Nat.zero_le _)
  | succ k =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, mul_assoc]
    exact hd k (Nat.le_of_succ_le_succ hk)

lemma add (ha : Sharp n a A) (hb : Sharp n b A) : Sharp n (a + b) A := by
  intro k hk
  rw [map_add]
  exact um_add (ha k hk) (hb k hk)

lemma sub (ha : Sharp n a A) (hb : Sharp n b A) : Sharp n (a - b) A := by
  intro k hk
  rw [map_sub]
  exact um_sub (ha k hk) (hb k hk)

lemma sum {a : Vec r.R.A} (h : ∀ i, Sharp n (a i) A) : Sharp n (∑ i, a i) A := by
  intro k hk
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (h 0).nn)
    fun i _ => h i _ hk

lemma op (ha : Sharp n a A) (L : r.R.A → r.R.A)
    (hc : Function.Commute r.z L) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖L x‖ ≤ C * ‖x‖) :
    Sharp n (L a) (C * A) := by
  intro k hk
  rw [Module.End.pow_apply, hc.iterate_left k a, ← Module.End.pow_apply, mul_left_comm]
  exact (h _).trans (mul_le_mul_of_nonneg_left (ha k hk) hC)

lemma mul (ha : Sharp n a A) (hb : Sharp n b B) : Sharp n (a * b) (A * B) := by
  induction n generalizing a b A B with
  | zero =>
    exact base (norm_mul_le_of_le ha.norm hb.norm)
  | succ n ih =>
    refine (ih ha.prev hb.prev).step ?_
    rw [z, dx, r.spatial_mul]
    exact add ((ih ha.d hb.prev).mono (mul_assoc ..).le)
      ((ih ha.prev hb.d).mono (mul_left_comm ..).le)

lemma smul (ha : Sharp n a A) (c : 𝓒) : Sharp n (c • a) (‖c‖ * A) := by
  intro k hk
  rw [map_smul, norm_smul, mul_left_comm _ ‖c‖]
  exact mul_le_mul_of_nonneg_left (ha k hk) (norm_nonneg c)

/-- The key estimate. Commute horizontal and angular derivatives;
spend one order on the vertical derivative. -/
lemma spatial (ha : Sharp (n + 1) a A) (v) :
    Sharp n (r.spatial v a) (‖r.cheap.cap 0 v‖ * A) := by
  rw [r.split_spatial v a (v.1 2)]
  refine add ((ha.prev.op _ (r.commute _ _) (norm_nonneg _) (r.spatial_le _)).mono
    (mul_le_mul_of_nonneg_right Wind.cap_rest ha.nn)) ((ha.d.smul _).mono ?_)
  rw [norm_algebraMap, norm_one, mul_one, ← mul_assoc, mul_comm _ r.W]
  apply mul_le_mul_of_nonneg_right _ ha.nn
  exact Wind.pitch_le_cap 2

lemma dx (ha : Sharp (n + 1) a A) (i) : Sharp n (r.dx i a) (r.W * A) :=
  (ha.spatial _).mono (mul_le_mul_of_nonneg_right (r.axis_le r.width_ge i) ha.nn)

end Sharp

variable (r) {B : ℝ}

/-- Recovered bandwidth. -/
lemma vertical_iff (a : r.R.A) (hn : 0 ≤ B) :
    (∀ n, Sharp n a B) ↔ ∀ ξ ∈ r.I, MovingDomain.LineExtensionBound r.cheap (r.amp a ξ) B := by
  constructor
  · intro h ξ hx
    have orig := (r.price a ξ hx).mono (h 0).norm
    -- eta to avoid comparing Timely for two ledgers in kernel replay
    refine LineExtensionBound.of_slice r.cheap_ok hn orig.ni ?_
      (fun p hp => orig.timely r.ok p hp)
    intro t ht
    have reg b := (r.reg b hx).comp ((RegularOn.const t).prod .id)
      (show MapsTo _ (r.cheap.slice t).dom _ from fun _ h => h)
    refine (LineExtensionBound.slice_of_cjet r.cheap_ok ht hn
      (reg a) (fun x hp => ?_)).filed
    have nh := (r.cheap_ok.slice ht).open_dom.mem_nhds hp
    refine ⟨(reg a).regAt nh, fun vs hv => ?_⟩
    clear orig
    induction vs using List.reverseRecOn generalizing a with
    | nil => exact ((r.price a ξ hx).bound hp).trans (h 0).norm
    | append_singleton vs v ih =>
      rw [cds_append, cds_singleton, cds_congr_nhds (Filter.eventually_of_mem nh
        (fun y hy => ((r.regAt a hx hy).dirDerivWithin_right v).trans
          (r.amp_spatial hx hy v a).symm))]
      exact ih _ (fun n => ((h (n + 1)).spatial v).mono
        (mul_le_of_le_one_left hn (hv v (by simp)))) (fun u hm => hv u (by simp [hm]))
  · rintro h _ k -
    apply (r.norm_iff _ (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) hn)).mpr
    intro ξ hx
    apply LineExtensionBound.restrict _ (Wind.ledger_sub (le_max_right ..))
    induction k with
    | zero => simpa using h ξ hx
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, mul_assoc]
      exact r.z_price hx r.width_ge ih

/-- The best price is always the algebra norm. -/
lemma improve {a : r.R.A} (h : ∀ n, Sharp n a B) :
    ∀ n, Sharp n a ‖a‖ :=
  (r.vertical_iff a (norm_nonneg _)).mpr fun ξ hx =>
    r.price_on hx r.width_ge ((r.vertical_iff a (h 0).nn).mp h ξ hx).filed

end PressureFeedback.Vertical.Band.Problem

end

end OAI.MathematicalPhysics.NavierStokes
