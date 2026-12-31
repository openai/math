module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cut.CartanInitialADM
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeCurv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Boosts, split insertion, parity

When changing the data in physical gauge with Λ = 0, keep the old curvature
as low variable and put the exact spin change in the high variable: spatial
CEFE gives precisely the right exterior correction.

Also verify parity at both spacetime and data level; assemble `InitialAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Matrix
open Cartan

namespace Cut
open SmoothBranching.Extensions
open scoped PolyFamily VRing

variable {Q : Mat 4 4} {k : ℕ∞ω} {h : Mat 3 3}
variable {d : Data} {L : V 3 → Mat 4 4} {u : V 3 → RawSp} {x : V 3}

lemma boost_Q (Q : Mat 4 4) : quotientMap (boostGauge Q) = Q := parabolic_quotientMap ..

lemma boost_M (Q : Mat 4 4) : gaugeM (boostGauge Q) = Q := by
  rw [gaugeM, boost_Q, factor_boostGauge, one_smul]

lemma boost_future (hi : pull (eta 4) Q = eta 4) (ht : 0 < Q 0 0) :
    FutureGauge (boostGauge Q) := by
  refine futureGauge_of_time (isGauge_parabolic _ one_ne_zero hi) time_T ?_
  rw [boost_M]
  refine timelike_iff_time.mpr ⟨?_,?_⟩
  · rw [← bil_pull, hi]; exact (timelike_iff_time.mp time_T).1
  · rw [T_axis, unit_col]; exact ht

lemma boostGauge_spec (hq : LorentzBoost Q) :
    FutureGauge (boostGauge Q) ∧ (∀ y, gaugeY (boostGauge Q) y = Q *ᵥ y) := by
  refine ⟨boost_future hq.iso hq.future, fun y => ?_⟩
  rw [gaugeY, factor_boostGauge, boost_Q, hq.det, inv_one, mul_one, one_smul]

lemma cd_boostGauge : ContDiff ℝ k boostGauge :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    cd_parabolic contDiffAt_const one_ne_zero contDiffAt_id contDiffAt_const

lemma cd_boostLeg (hp : h.PosDef) (Q : Mat 4 4) :
    ContDiffAt ℝ k (fun z => boostLeg z.1 z.2) (h,Q) :=
  contDiffAt_pi.mpr fun i => contDiffAt_snd.matrix_mulVec
    (contDiffAt_pi.mp ((cd_admLeg hp).fun_comp (h,Q) contDiffAt_fst) i)

lemma cd_boostGamma (hp : h.PosDef) (hne : Q.det ≠ 0)
    (s : Mat 3 3) (dh : Sp3 (Mat 3 3)) (dQ : Sp3 (Mat 4 4)) :
    ContDiffAt ℝ k (fun z => boostGamma z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (h,Q,s,dh,dQ) := by
  have c : ContDiffAt ℝ k id (h,Q,s,dh,dQ) := contDiffAt_id
  have ca := (cd_admGamma hp s dh).comp₂ c.fst
    (c.snd.snd.fst.prodMk c.snd.snd.snd.fst)
  exact contDiffAt_pi.mpr fun i => LorAlg.cd_ofMat
    (((c.snd.fst.matrix_mul (LorAlg.cd_mat (contDiffAt_pi.mp ca i))).sub
      (contDiffAt_pi.mp c.snd.snd.snd.snd i)).matrix_mul (c.snd.fst.matrix_inv hne))

lemma linear_boostGamma (h : Mat 3 3) (Q : Mat 4 4) :
    IsLinearMap ℝ (fun z : Mat 3 3 × Sp3 (Mat 3 3) × Sp3 (Mat 4 4) =>
      boostGamma h Q z.1 z.2.1 z.2.2) := by
  let g := IsLinearMap.mk' _ (linear_admGamma h)
  change IsLinearMap ℝ (fun z : Mat 3 3 × Sp3 (Mat 3 3) × Sp3 (Mat 4 4) =>
    fun i => LorAlg.ofMatCL ((Q * LorAlg.matCL (g (z.1,z.2.1) i) - z.2.2 i) * Q⁻¹))
  constructor
  · intro a b
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Prod.mk_add_mk, map_add, Matrix.mul_add,
      add_sub_add_comm, Matrix.add_mul]
  · intro t a
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, ← Prod.smul_mk, map_smul,
      Matrix.mul_smul, ← smul_sub, Matrix.smul_mul]

lemma linear_insertLegGamma :
    IsLinearMap ℝ (fun z : RawSp × Sp3 (V 4) × Sp3 LorAlg =>
      insertLegGamma z.1 z.2.1 z.2.2) := by unfold insertLegGamma; poly_fam

lemma cd_insertBoost
    (hu : ContDiffAt ℝ k u x) (hd : ContDiffAt ℝ (k+1) d x)
    (hp : (d.h x).PosDef) (hl : ContDiffAt ℝ (k+1) L x)
    (hne : (L x).det ≠ 0) :
    ContDiffAt ℝ k (fun z => insertBoost (u z) d L z) x := by
  have ch := hd.of_le le_self_add
  have cl := hl.of_le le_self_add
  have cg := (cd_boostGamma hp hne _ _ _).comp (f := fun z =>
    (d.h z, L z, d.k z, parts3 d.h z, parts3 L z)) x (ch.fst.prodMk
      (cl.prodMk (ch.snd.prodMk ((cd_parts3 hd.fst).prodMk (cd_parts3 hl)))))
  have cm := (cd_boostLeg hp _).comp (f := fun z => (d.h z,L z)) x (ch.fst.prodMk cl)
  exact (IsLinearMap.mk' _ linear_insertLegGamma).toContinuousLinearMap.contDiff.comp_contDiffAt x
    (hu.prodMk (cm.prodMk cg))

lemma boost_I (Q : Mat 4 4) (κ : ℝ) :
    gaugeI (boostGauge Q) (unitTractor κ) = unitTractor κ := by
  apply Tcr.vec_injective
  rw [gaugeI_vec, boostGauge, parabolic_mulVec]
  simp [unitTractor,Tcr.vec,Tcr.n,Tcr.s,Tcr.Ω,middle_tx,bil_zero_left]
  rfl

def boosted (κ : ℝ) (d : Data) (L : V 3 → Mat 4 4) :=
  gaugeSp (adm κ d) (fun z => boostGauge (L z))

def spin (u : V 3 → RawSp) (x : V 3) (i : Fin 3) := ((u x).A i).γ

structure Boost (d : Data) (L : V 3 → Mat 4 4) (x : V 3) : Prop where
  data : DataAt 4 d x
  cd : ContDiffAt ℝ 3 L x
  iso : ∀ᶠ z in 𝓝 x, LorentzBoost (L z)

structure Phys (u : V 3 → RawSp) (x : V 3) : Prop where
  diff : DifferentiableAt ℝ u x
  I : (fun z => (u z).I) =ᶠ[𝓝 x] fun _ => unitTractor 0
  ex : ∃ y, ExactSp u 0 x y

lemma phys_adm [BridgeAPI] [SecondAPI] [CurvatureAPI] (hd : DataAt 4 d x) :
    Phys (adm 0 d) x :=
  ⟨diff_adm (hd.of_le (by decide)) 0, .rfl, _, exact_adm hd 0⟩

lemma near_data (hd : DataAt 4 d x) : ∀ᶠ z in 𝓝 x, DataAt 4 d z := by
  filter_upwards [hd.cd.eventually (by decide),hd.valid.eventually_nhds]
  exact fun _ => DataAt.mk

namespace Boost
variable (b : Boost d L x)
include b

lemma near : ∀ᶠ z in 𝓝 x, Boost d L z := by
  filter_upwards [near_data b.data, b.cd.eventually (by decide), b.iso.eventually_nhds]
  exact fun _ => Boost.mk

lemma change : Change (fun z => boostGauge (L z)) x :=
  ⟨cd_boostGauge.comp_contDiffAt x (b.cd.of_le (by decide)),
    b.iso.mono fun _ hz => (boostGauge_spec hz).1⟩

lemma phys [BridgeAPI] [SecondAPI] [CurvatureAPI] [TransformAPI] :
    Phys (boosted 0 d L) x where
  diff := diff_gaugeSp (phys_adm b.data).diff b.change.cd b.change.g
  I := Eventually.of_forall fun z => boost_I (L z) 0
  ex := ⟨_, (b.change.adm_spec b.data).1⟩

lemma legs : (boosted 0 d L x).leg = boostLeg (d.h x) (L x) := by
  funext i
  rw [boosted, gaugeSp_leg b.change.diff b.change.gs, boost_M, adm_leg]
  rfl

lemma gamma : spin (boosted 0 d L) x =
    boostGamma (d.h x) (L x) (d.k x) (parts3 d.h x) (parts3 L x) := by
  funext i
  have hd : IsUnit (L x).det := by rw [b.iso.self_of_nhds.det]; exact isUnit_one
  have e := (Cov.gaugeA_slots b.change.diff b.change.gs ((adm 0 d x).A i) i).2.2.2
  have shift0 : shift (boostGauge (L x)) = 0 := parabolic_shift _ _ _ hd.ne_zero
  have skew0 : ∀ v, skew v 0 = 0 := by intro; vring
  rw [boost_Q, shift0, skew0, add_zero, show quotientMap ∘ (fun z => boostGauge (L z)) = L
    from funext fun _ => boost_Q _] at e
  change (spin (boosted 0 d L) x i).mat * L x =
    L x * (admGamma _ _ _ i).mat - parts3 L x i at e
  rw [boostGamma, ← e, Matrix.mul_assoc, mul_nonsing_inv _ hd, mul_one, LorAlg.ofMat_mat]

end Boost

def bare (e : Sp3 (V 4)) (g : Sp3 LorAlg) (i : Fin 3) : TAlg := (0, e i, 0, g i)

def gammaCL : Sp3 TAlg →L[ℝ] Sp3 LorAlg :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun a i => (a i).γ, fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma gamma_pair (e : Sp3 (V 4)) (g : Sp3 LorAlg) :
    gammaCL (pair3 TAlg.br (bare e g)) = pair3 LorAlg.br g := by
  have h (i j : Fin 3) : ((bare e g i).br (bare e g j)).γ = (g i).br (g j) := by
    change (g i).br (g j) - skew 0 (e j) - skew (e i) 0 = _
    rw [show skew 0 (e j) = 0 by vring, show skew (e i) 0 = 0 by vring, sub_zero, sub_zero]
  funext i; fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

lemma gamma_curl (da : Sp3 (Sp3 TAlg)) :
    gammaCL (curl3 da) = curl3 (fun i => gammaCL (da i)) := by
  funext i; fin_cases i <;> rfl

namespace Phys
variable (p : Phys u x)
include p

lemma diff_spin : DifferentiableAt ℝ (spin u) x :=
  gammaCL.differentiableAt.comp x p.diff.snd.fst

lemma EF : selectorEF 0 u x = 0 := by obtain ⟨_,e⟩ := p.ex; exact exact_EF e

lemma A : (u x).A = bare (u x).leg (spin u x) := by
  funext i
  have h : pd i (fun z => (u z).I) x + ((u x).A i).act (u x).I = 0 :=
    congrArg (fun e => e.2.1 i) p.EF
  rw [p.I.pd_eq, pd_const, zero_add, p.I.eq_of_nhds] at h
  have e : ((u x).A i).lam * 1 - mdot ((u x).A i).e 0 = 0 := congrArg Tcr.Ω h
  have n : (1:ℝ) • ((u x).A i).p + ((u x).A i).γ.act 0 +
      ((0:ℝ)/2) • ((u x).A i).e = 0 := congrArg Tcr.n h
  rw [mul_one, m_zero, sub_zero] at e
  rw [one_smul, ← LorAlg.mat_mulVec, mulVec_zero, zero_div,
    zero_smul, add_zero, add_zero] at n
  exact Prod.ext e (Prod.ext rfl (Prod.ext n rfl))

lemma r :
    (u x).r = curl3 (parts3 (spin u) x) + pair3 LorAlg.br (spin u x) := by
  have dr : parts3 (spin u) x =
      (fun i => gammaCL (parts3 (fun z => (u z).A) x i)) :=
    funext fun _ => pd_clm_comp gammaCL p.diff.snd.fst
  rw [dr, ← gamma_curl, ← gamma_pair (u x).leg, ← map_add, ← p.A]
  funext i
  have eo : (u x).I.Ω = 1 := congrArg Tcr.Ω p.I.eq_of_nhds
  rw [seated_r eo 0, p.EF]
  exact sub_zero _

end Phys

lemma bare_A (e : Sp3 (V 4)) (g h : Sp3 LorAlg) :
    bare e g + insertJSp (unitTractor 0) (h - g) = bare e h := by
  funext i
  refine Prod.ext (add_zero _) (Prod.ext (add_zero _) (Prod.ext ?_ ?_))
  · change 0 + -(h i - g i).act 0 = 0
    rw [← LorAlg.mat_mulVec, mulVec_zero, neg_zero, add_zero]
  · change g i + (1:ℝ) • (h i - g i) = h i
    rw [one_smul, add_sub_cancel]

lemma br_diff (a b c d : LorAlg) :
    a.br (d-b) - b.br (c-a) + (c-a).br (d-b) = c.br d - a.br b := by vring

lemma bare_shift (e : Sp3 (V 4)) (g h : Sp3 LorAlg) :
    rShiftSp (unitTractor 0) (bare e g) (h - g) =
      pair3 LorAlg.br h - pair3 LorAlg.br g := by
  have op (i : Fin 3) (v : LorAlg) : (bare e g i).op v = (g i).br v := by
    change (g i).br v - (0:ℝ) • v = _
    rw [zero_smul, sub_zero]
  rw [rShiftSp, show (unitTractor 0).Ω = 1 from rfl, one_smul]
  simp only [w11Sp, op]
  funext i; fin_cases i
  · exact br_diff (g 1) (g 2) (h 1) (h 2)
  · exact br_diff (g 2) (g 0) (h 2) (h 0)
  · exact br_diff (g 0) (g 1) (h 0) (h 1)

lemma split_change {v : V 3 → RawSp} (p : Phys u x) (q : Phys v x) :
    rawSpAt (fun z => insertLegGamma (u z) (v z).leg (spin v z)) x = v x := by
  let w z := insertLegGamma (u z) (v z).leg (spin v z)
  have eI : (w x).I = unitTractor 0 := p.I.eq_of_nhds
  have eU : (w x).U = bare (v x).leg (spin u x) :=
    congrArg (fun a : Sp3 TAlg =>
      (fun i => (((a i).lam,(v x).leg i,(a i).p,(a i).γ) : TAlg))) p.A
  have ea : (w x).a = spin v x - spin u x := rfl
  have eb : (w x).b = (u x).r := rfl
  have lc : IsLinearMap ℝ (@curl3 LorAlg _) := by poly_fam
  have ec : curl3 (parts3 (fun z => (w z).a) x) =
      curl3 (parts3 (spin v) x) - curl3 (parts3 (spin u) x) := by
    rw [← lc.map_sub]
    exact congrArg curl3 (funext fun _ => pd_fun_sub q.diff_spin p.diff_spin)
  refine Prod.ext (eI.trans q.I.eq_of_nhds.symm) (Prod.ext (show (w x).A = (v x).A from ?_) ?_)
  · rw [SplitSp.A, eU, eI, ea, bare_A, q.A]
  · change curl3 (parts3 (fun z => (w z).a) x) +
      (rShiftSp (w x).I (w x).U (w x).a + (w x).b) = (v x).r
    rw [ec, eI,eU,ea,eb,bare_shift,p.r,q.r]
    abel

lemma raw_insertBoost [BridgeAPI] [SecondAPI] [CurvatureAPI] [TransformAPI]
    {d₀ : Data} (hold : DataAt 4 d₀ x)
    (hd : DataAt 4 d x) (hl : ContDiffAt ℝ 3 L x)
    (hb : ∀ᶠ z in 𝓝 x, LorentzBoost (L z)) :
    rawSpAt (fun z => insertBoost (adm 0 d₀ z) d L z) x =
      gaugeSp (adm 0 d) (fun z => boostGauge (L z)) x := by
  change _ = boosted 0 d L x
  have b := Boost.mk hd hl hb
  refine (rawSpAt_congr ?_).trans (split_change (phys_adm hold) b.phys)
  filter_upwards [b.near] with z bz
  rw [insertBoost, bz.legs, bz.gamma]

/-! ## Parity in spacetime -/

lemma lin_pull (p : Mat 4 4) : IsLinearMap ℝ (pullRawAt p) := by poly_fam
lemma lin_gauge (h : Mat 6 6) : IsLinearMap ℝ (gaugeRawAt h 0) := by
  unfold gaugeRawAt
  simp only [Pi.zero_apply]
  poly_fam

lemma linear_parityRaw : IsLinearMap ℝ parityRaw :=
  (lin_gauge _).comp (lin_pull _)

lemma linear_paritySp : IsLinearMap ℝ paritySp :=
  (show IsLinearMap ℝ Raw.spatial by poly_fam).comp
    (linear_parityRaw.comp (show IsLinearMap ℝ RawSp.incl by poly_fam))

lemma linear_parityRes : IsLinearMap ℝ parityRes := by poly_fam

lemma Q_sq : parityQ * parityQ = 1 := by simp [parityQ, eta_mul_eta]

lemma H_v (v : V 6) :
    parityH *ᵥ v = tx (v 0) (tx (v 1) (parityQ *ᵥ middle v)) := by
  rw [parityH, parabolic_mulVec]
  simp [bil_zero_left]

lemma H_sq : parityH * parityH = 1 := by
  apply Matrix.ext_of_mulVec_single
  have e (v : V 6) : (parityH * parityH) *ᵥ v = (1 : Mat 6 6) *ᵥ v := by
    rw [← mulVec_mulVec, H_v, H_v, middle_tx, mulVec_mulVec, Q_sq, one_mulVec, one_mulVec]
    funext i
    fin_cases i <;> rfl
  intros; apply e

def refl : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap parityQ.mulVecLin

lemma refl_twice (z : V 4) : refl (refl z) = z := by
  change parityQ *ᵥ parityQ *ᵥ z = _
  rw [mulVec_mulVec, Q_sq, one_mulVec]

lemma jac_refl (z : V 4) : jacmat refl z = parityQ := by
  apply Matrix.ext_of_mulVec_single
  intros
  rw [jacmat_mulVec, refl.fderiv]; rfl

def P (v : V 4 → Raw) (z : V 4) := parityRaw (v (refl z))

lemma P_eq (v : V 4 → Raw) :
    P v = gaugeRaw (pullRaw v refl) (fun _ => parityH) := by
  funext z
  rw [gaugeRaw, pullRaw, jac_refl, show parts (fun _ => parityH) z = 0 from
    funext fun _ => pd_const _]
  rfl

lemma g_parity {n : ℕ} (z : V n) : ∀ᶠ _ in 𝓝 z, IsGauge parityH :=
  Eventually.of_forall fun _ => parityGauge

lemma parity_cof (a : Raw) :
    (parityRaw a).cof = parityQ * a.cof * parityQ := by
  change (P (fun _ => a) 0).cof = _
  rw [P_eq, gaugeRaw_cof _ (differentiableAt_const _) (g_parity _),
    pullRaw_cof, jac_refl, ← Matrix.mul_assoc, show gaugeM parityH = _ from boost_M parityQ]

section
variable [TransformAPI]

lemma parity_involutive (a : Raw) : parityRaw (parityRaw a) = a := by
  let v : V 4 → Raw := fun _ => a
  change P (P v) 0 = a
  have e : pullRaw (P v) refl = gaugeRaw v (fun _ => parityH) := by
    have h : pullRaw (pullRaw v refl) refl = v := by
      funext z
      rw [← pullRaw_comp _ refl.differentiableAt refl.differentiableAt,
        show refl ∘ refl = id from funext refl_twice, pullRaw_id]
    funext z
    rw [P_eq, pullRaw_gaugeRaw _ refl.differentiableAt (differentiableAt_const _) (g_parity _), h]
    rfl
  rw [P_eq, e, gaugeRaw_comp _ (differentiableAt_const _) (differentiableAt_const _)
    (g_parity _) (g_parity _), H_sq, gaugeRaw_one]

lemma unsplit_parity {v : V 4 → Raw} {z : V 4}
    (hu : DifferentiableAt ℝ v (parityQ *ᵥ z)) (Y : Current) :
    unsplitAt (fun p => parityRaw (v (parityQ *ᵥ p))) z (parityY Y) =
      parityRes (unsplitAt v (parityQ *ᵥ z) Y) := by
  change DifferentiableAt ℝ v (refl z) at hu
  have dv : DifferentiableAt ℝ (pullRaw v refl) z := by
    have e : pullRaw v refl = fun p => pullRawAt parityQ (v (refl p)) := by
      funext p; rw [pullRaw, jac_refl]
    rw [e]
    exact (IsLinearMap.mk' _ (lin_pull parityQ)).toContinuousLinearMap.differentiableAt.comp z
      (hu.comp z refl.differentiableAt)
  change unsplitAt (P v) z (parityY Y) = gaugeRes parityH (pullRes parityQ (unsplitAt v (refl z) Y))
  rw [P_eq, parityY, unsplit_gaugeRaw dv contDiffAt_const (g_parity _),
    ← jac_refl z, unsplit_pullRaw hu refl.contDiff.contDiffAt]

end

/-! ## Spatial inversion -/

lemma parity_future : FutureGauge parityH :=
  boost_future parityQ_iso (by simp [parityQ,eta])

lemma parity_col (i : Fin 3) (j : Fin 4) :
    parityQ j i.succ = if j = i.succ then -1 else 0 := by
  simp [parityQ, eta, diagonal_apply]
  split <;> simp_all

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma tail_pull (a : Frm E) : tail (pull₁ parityQ a) = -tail a := by
  funext i
  simp [pull₁, tail, push, sum4_eq, parity_col, ite_smul]

lemma pull_sp (a : Two E) : (pull₂ parityQ a).2 = a.2 := by
  have e (i j : Fin 3) :
      (sum4 fun b => sum4 fun c => parityQ b i.succ • parityQ c j.succ • a.get b c) =
        a.get i.succ j.succ := by
    simp [sum4_eq, parity_col, ite_smul]
  funext i; fin_cases i
  · exact e 1 2
  · exact e 2 0
  · exact e 0 1
end

def reflectAt (a : RawSp) : RawSp := (a.I, -a.A, a.r)

lemma linear_reflect : IsLinearMap ℝ reflectAt := by unfold reflectAt; poly_fam

lemma pull_spatial (a : Raw) :
    (pullRawAt parityQ a).spatial = reflectAt a.spatial :=
  Prod.ext rfl (Prod.ext (tail_pull a.A) (pull_sp a.r))

lemma parity_spatial (a : Raw) :
    (parityRaw a).spatial = gaugeSpAt parityH 0 (reflectAt a.spatial) := by
  rw [← pull_spatial]; rfl

lemma paritySp_eq (a : RawSp) : paritySp a = gaugeSpAt parityH 0 (reflectAt a) := by
  have h : a.incl.spatial = a :=
    Prod.ext rfl (Prod.ext (by funext i; fin_cases i <;> rfl) rfl)
  rw [paritySp, parity_spatial, h]

lemma spatial_parity (a : Raw) : (parityRaw a).spatial = paritySp a.spatial := by
  rw [parity_spatial, paritySp_eq]

def reflect (u : V 3 → RawSp) (z : V 3) := reflectAt (u (-z))
def reflectGauge (u : V 3 → RawSp) (z : V 3) := paritySp (u (-z))

lemma diff_reflect (hu : DifferentiableAt ℝ u (-x)) :
    DifferentiableAt ℝ (reflect u) x :=
  (IsLinearMap.mk' _ linear_reflect).toContinuousLinearMap.differentiableAt.comp x
    (hu.comp (f := fun z => -z) x differentiableAt_id.neg)

lemma cd_reflectGauge (hu : ContDiffAt ℝ k u (-x)) :
    ContDiffAt ℝ k (reflectGauge u) x :=
  (IsLinearMap.mk' _ linear_paritySp).toContinuousLinearMap.contDiff.comp_contDiffAt x
    (hu.comp (f := fun z => -z) x contDiffAt_id.neg)

lemma reflectGauge_eq (u : V 3 → RawSp) :
    reflectGauge u = gaugeSp (reflect u) (fun _ => parityH) := by
  funext x
  rw [reflectGauge, paritySp_eq, gaugeSp, reflect,
    show parts3 (fun _ => parityH) x = 0 from funext fun _ => pd_const _]

lemma pd_reflect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : V 3 → E}
    (hv : DifferentiableAt ℝ v (-x)) (i : Fin 3) : pd i (fun z => v (-z)) x = -pd i v (-x) := by
  rw [pd_fun_comp (f := fun z => -z) hv differentiableAt_id.neg, pd_fun_neg, map_neg]
  simp [pd]

lemma reflect_leg (a : RawSp) (i : Fin 3) :
    (reflectAt a).leg i = -a.leg i := rfl

lemma reflect_mat (a : RawSp) : (reflectAt a).mat = -a.mat := rfl

lemma reflect_gram (a : RawSp) : (reflectAt a).gram = a.gram := by
  simp [RawSp.gram, pull, reflect_mat]

lemma reflect_N (a : RawSp) : (reflectAt a).N = a.N := by
  simp only [RawSp.N, reflect_gram, reflect_mat, transpose_neg, neg_mulVec, mulVec_neg, neg_neg]

lemma reflect_inside {a : RawSp} (hi : a.Inside) : (reflectAt a).Inside :=
  ⟨by rw [RawSp.Spacelike,reflect_gram]; exact hi.1, hi.2⟩

lemma reflect_bent (hu : DifferentiableAt ℝ u (-x)) :
    bent (reflect u) x = bent u (-x) := by
  ext i j
  have d : DifferentiableAt ℝ (fun z => (u z).leg j) (-x) :=
    (legCL j).differentiableAt.comp _ hu
  rw [bent_apply (diff_reflect hu), bent_apply hu, legD, legD]
  simp only [reflect, reflect_N, reflect_leg]
  rw [pd_fun_neg, pd_reflect d, neg_neg, ← LorAlg.mat_mulVec,
    show ((reflectAt (u (-x))).A i).γ = -((u (-x)).A i).γ from rfl,
    LorAlg.mat_neg, neg_mulVec, mulVec_neg, neg_neg, LorAlg.mat_mulVec]

lemma selector_reflect (hu : DifferentiableAt ℝ u (-x)) :
    selector (reflect u) x = selector u (-x) := by
  simp only [selector, selectorSlot_eq, readB]
  rw [← bent, reflect_bent hu]
  simp only [reflect, reflect_N, reflect_gram]; rfl

lemma selector_parity (hu : DifferentiableAt ℝ u (-x)) (hi : (u (-x)).Inside) :
    selector (fun z => paritySp (u (-z))) x = selector u (-x) := by
  change selector (reflectGauge u) x = _
  rw [reflectGauge_eq, (selector_gauge (diff_reflect hu) (reflect_inside hi) contDiffAt_const
    (Eventually.of_forall fun _ => parity_future)).2, selector_reflect hu]

abbrev OddInput := Sp3 TAlg × Sp3 Tcr × LorAlg × V 4

def oddRes (I : Tcr) (r : Sp3 LorAlg) (z : OddInput) : Sp3 Tcr × LorAlg × HP :=
  let a := unsplitSp (I, z.1, r) z.2.1 0 z.2.2.1 z.2.2.2
  (a.1, a.2.2)

lemma linear_odd (I : Tcr) (r : Sp3 LorAlg) : IsLinearMap ℝ (oddRes I r) := by
  unfold oddRes unsplitSp
  dsimp only [RawSp.I, RawSp.A, RawSp.r]
  poly_fam

lemma pair_neg (a : Sp3 TAlg) : pair3 TAlg.br (-a) = pair3 TAlg.br a := by
  have e (g h : TAlg) : (-g).br (-h) = g.br h := by
    have l : IsLinearMap ℝ (fun g => TAlg.br g (-h)) := by poly_fam
    have r : IsLinearMap ℝ (TAlg.br g) := by poly_fam
    exact (l.map_neg g).trans (by rw [r.map_neg, neg_neg])
  simp only [pair3, Pi.neg_apply, e]

lemma reflect_unsplit {a : RawSp} {dI : Sp3 Tcr} {dA : Sp3 TAlg} {dr : LorAlg} {y : V 4}
    (h : unsplitSp a dI dA dr y = 0) :
    unsplitSp (reflectAt a) (-dI) dA (-dr) (-y) = 0 := by
  have e : oddRes a.I a.r (a.A,dI,dr,y) = 0 :=
    congrArg (fun e => (e.1,e.2.2)) h
  have e' : oddRes a.I a.r (-(a.A,dI,dr,y)) = 0 := by rw [(linear_odd ..).map_neg,e,neg_zero]
  have e1 := congrArg Prod.fst e'
  have e2 := congrArg Prod.snd e'
  refine Prod.ext e1 (Prod.ext ?_ e2)
  change dA + pair3 TAlg.br (-a.A) - (fun i => insertJ a.I (a.r i)) = 0
  rw [pair_neg]
  exact congrArg (fun e => e.2.1) h

lemma reflect_exact {κ : ℝ} {y : V 4} (hu : DifferentiableAt ℝ u (-x))
    (he : ExactSp u κ (-x) y) : ExactSp (reflect u) κ x (-y) := by
  refine ⟨he.normEq,unsplitSpAt_zero_iff.mp ?_⟩
  have di : parts3 (fun z => (reflect u z).I) x =
      -parts3 (fun z => (u z).I) (-x) :=
    funext fun i => pd_reflect hu.fst i
  have dr : parts3 (fun z => (reflect u z).r) x =
      -parts3 (fun z => (u z).r) (-x) :=
    funext fun i => pd_reflect hu.snd.snd i
  have da : parts3 (fun z => (reflect u z).A) x =
      parts3 (fun z => (u z).A) (-x) := by
    funext i
    have d : DifferentiableAt ℝ (fun z => (u z).A) (-x) := hu.snd.fst
    change pd i (fun z => -(u (-z)).A) x = pd i (fun z => (u z).A) (-x)
    rw [pd_fun_neg, pd_reflect d, neg_neg]
  have l : IsLinearMap ℝ (@div3 LorAlg _) := by poly_fam
  rw [unsplitSpAt, di,da,dr,l.map_neg]
  exact reflect_unsplit he.cons

lemma reflectGauge_seated (ha : Seated (u (-x))) :
    Seated (reflectGauge u x) := by
  rw [reflectGauge_eq]
  refine ⟨aligned_leg ha.aligned.1 ?_, ?_, ?_⟩
  · funext i
    rw [gaugeSp_leg (differentiableAt_const _) (g_parity x),
      show gaugeM parityH = _ from boost_M parityQ,
      reflect, reflect_leg, ha.aligned.2, mulVec_neg, admLeg, parityQ_tx]
    funext j
    cases j using Fin.cases <;> simp
  · rw [gaugeSp_I, gaugeI_Ω _ parityGauge,
      show factor parityH = _ from factor_boostGauge parityQ, one_mul]
    exact ha.omega
  · have hb : shift parityH = 0 := parabolic_shift _ _ _ (Cov.lor_det parityQ_iso)
    rw [gaugeSp_I, gaugeI_n _ parityGauge, hb, smul_zero, add_zero,
      show (reflect u x).I.n = 0 from ha.zero, mulVec_zero]

section
variable [TransformAPI] [BridgeAPI] [SecondAPI] [CurvatureAPI]

lemma reflectGauge_adm_exact (hd : DataAt 4 d (-x)) (κ : ℝ) :
    ∃ y, ExactSp (reflectGauge (adm κ d)) κ x y := by
  have du := diff_adm (hd.of_le (by decide)) κ
  rw [reflectGauge_eq]
  exact ⟨_, exact_gaugeSp (diff_reflect du) contDiffAt_const (g_parity x)
    (reflect_exact du (exact_adm hd κ))⟩

lemma adm_parity (hd : DataAt 4 d (-x)) (κ : ℝ) :
    adm κ (fun z => d (-z)) x = paritySp (adm κ d (-x)) := by
  let v := reflectGauge (adm κ d)
  have hn : ∀ᶠ z in 𝓝 x, DataAt 4 d (-z) :=
    continuousAt_id.neg.eventually (near_data hd)
  have hs : ∀ᶠ z in 𝓝 x, Seated (v z) :=
    hn.mono fun _ hz => reflectGauge_seated (seated_adm hz.valid.self_of_nhds.pos κ)
  have he : selector v =ᶠ[𝓝 x] fun z => d (-z) := by
    filter_upwards [hn] with z hz
    have h3 := hz.of_le (show (3 : ℕ∞ω) ≤ 4 by decide)
    exact (selector_parity (diff_adm h3 κ)
      (seated_adm hz.valid.self_of_nhds.pos κ).inside).trans (selector_adm h3 κ)
  rw [← adm_congr he]
  symm
  refine eq_matching (u := v) ?_ (hn.mono fun _ hz => reflectGauge_adm_exact hz κ)
  filter_upwards [hn,hs.eventually_nhds] with z hz hs'
  exact match_seated ((cd_reflectGauge (cd_adm (k := 2) hz.cd hz.valid.self_of_nhds.pos κ)).differentiableAt
    (by decide)) hs'

end
end Cut

theorem initial [TransformAPI] [BridgeAPI] [SecondAPI] [CurvatureAPI] [CoreAPI] :
    InitialAPI where
  cd_gaugeSpAt := Cut.cd_gaugeSpAt
  cd_gaugeSp := Cut.cd_gaugeSp
  gaugeSp_leg := Cut.gaugeSp_leg
  gaugeSp_one := Cut.gaugeSp_one
  gaugeSp_comp := Cut.gaugeSp_comp
  unsplit_gaugeSp := Cut.unsplit_gaugeSp
  exact_gaugeSp := Cut.exact_gaugeSp
  cd_gram := Cut.cd_gram
  open_spacelike := Cut.open_spacelike
  open_inside := Cut.open_inside
  cd_selectorSlot := Cut.cd_selectorSlot
  cd_selector := Cut.cd_selector
  cd_physicalGauge := Cut.cd_physicalGauge
  physicalGauge_future := Cut.physicalGauge_future
  physicalGauge_factor := Cut.physicalGauge_factor
  selector_gauge := Cut.selector_gauge
  selector_cut := Cut.selector_cut
  charge_sliceData := Cut.charge_sliceData
  current_zero_iff := Cut.current_zero_iff
  cd_admLeg := Cut.cd_admLeg
  cd_admGamma := Cut.cd_admGamma
  cd_admASlot := Cut.cd_admASlot
  cd_admFromA := Cut.cd_admFromA
  cd_charge := Cut.cd_charge
  cd_adm := Cut.cd_adm
  adm_gram := Cut.adm_gram
  selector_adm := Cut.selector_adm
  exact_adm := Cut.exact_adm
  eq_back := Cut.eq_back
  selector_charge := Cut.selector_charge Cut.liftCorrect
  eq_adm := Cut.eq_adm
  selector_estimate := Cut.selector_estimate Cut.liftCorrect
  canonical_of_cof := Cut.canonical_of_cof
  cof_of_canonical := Cut.cof_of_canonical
  make_lam := Cut.make_lam
  cd_nilGauge := Cut.cd_nilGauge
  future_nilGauge := Cut.future_nilGauge
  cd_fixGauge := Cut.cd_fixGauge
  normalized_fixGauge := Cut.normalized_fixGauge
  cd_normGaugeSlot hn dw _ hp := Cut.cd_normGaugeSlot hn dw hp
  future_normGauge := Cut.future_normGauge
  cd_normGauge := Cut.cd_normGauge
  cd_normADM := Cut.cd_normADM
  cd_nilADM := Cut.cd_nilADM
  normADM_spec := Cut.normADM_spec
  nilADM_spec := Cut.nilADM_spec
  eq_normADM := Cut.eq_normADM
  eq_nilADM := Cut.eq_nilADM
  cd_boostGauge := Cut.cd_boostGauge
  boostGauge_spec := Cut.boostGauge_spec
  cd_boostLeg := Cut.cd_boostLeg
  cd_boostGamma hp _ hn := Cut.cd_boostGamma hp hn
  linear_boostGamma := Cut.linear_boostGamma
  linear_insertLegGamma := Cut.linear_insertLegGamma
  cd_insertBoost := Cut.cd_insertBoost
  raw_insertBoost := Cut.raw_insertBoost
  spatial_parity := Cut.spatial_parity
  parity_involutive := Cut.parity_involutive
  parity_cof := Cut.parity_cof
  linear_parityRaw := Cut.linear_parityRaw
  linear_paritySp := Cut.linear_paritySp
  linear_parityRes := Cut.linear_parityRes
  unsplit_parity := Cut.unsplit_parity
  adm_parity := Cut.adm_parity
  selector_parity := Cut.selector_parity
  exact_of_torsion := Manufacture.exact_of_torsion

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CEFE.initial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
