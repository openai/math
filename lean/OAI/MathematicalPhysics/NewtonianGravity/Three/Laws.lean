module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Data
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Fields
import OAI.MathematicalPhysics.NewtonianGravity.Three.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.NC.At

/-!
# Laws of normalized bases

## Analytic bounds in normalized coordinates (§CF.1)

Uniform estimates (`GEst`, on locales with fixed buffer at each center) and
representatives of all normalized germ data, by reducing to regular profiles
at zero widths. Validity and these estimates persist on reindexing.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter Topology Asymptotics NC

open scoped FastNormed FastBox FastBoxCLM FastCoord FastCore
set_option maxSynthPendingDepth 3

variable {ι : Type} {l : Filter ι} {D : Dim}

variable {E F : Type} [FastBox E] [FastBox F]
attribute [local irreducible] AEst GEst AGerm.Rep AnalyticAt

private lemma fixedRep {f : D.NB → F} (h : ∀ x, x.Mem → AnalyticAt ℝ f x) :
    LocEst l D.nbDom 1 (fun _ => f) :=
  fun x hx => AEst.fixed (h x hx) tendsto_const_nhds

namespace NB

def straight : NGerm D l D.NB := AGerm.safe (fun _ p => p.straight)

private lemma q_ok : LocEst l D.nbDom 1 (fun _ p => p.q) :=
  fixedRep fun _ _ => AnalyticAt.ngFst analyticAt_fst

open ContinuousLinearMap in
private lemma yaw_ok : LocEst l D.nbDom 1 (fun _ p => p.yawField) := by
  let A : Config D.Ext D.d →L[ℝ] Config D.Ext D.d :=
    pi fun i => -(spin (north D.d)).comp (proj i)
  let S : Spinor D.d →L[ℝ] Spinor D.d := (2 : ℝ)⁻¹ • Spinor.halfTurnGen
  refine fixedRep fun p _ => ?_
  have h := AnalyticAt.ngSnd (AnalyticAt.ngSnd (AnalyticAt.ngSnd
    (AnalyticAt.ngFst (analyticAt_id (z := p) (𝕜 := ℝ)))))
  exact (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod
    ((AnalyticAt.ngClm (AnalyticAt.ngFst h) A).prod (AnalyticAt.ngClm (AnalyticAt.ngSnd h) A))))).prod
      (AnalyticAt.ngClm analyticAt_snd S)

private lemma inertia_ok : LocEst l D.nbDom 1 (fun _ p => p.spin.I) :=
  fixedRep fun p _ => p.analytic_I

private lemma moment_ok (m : ℕ) : LocEst l D.nbDom 1 (fun _ p => p.moment m) :=
  fixedRep fun p h => p.analytic_moment h.data.nz m

private lemma straight_ok : LocEst l D.nbDom 1 (fun _ p => p.straight) := by
  refine fixedRep fun p _ => ?_
  have h := AnalyticAt.ngSnd (AnalyticAt.ngSnd (AnalyticAt.ngSnd
    (AnalyticAt.ngSnd (AnalyticAt.ngFst (analyticAt_id (z := p) (𝕜 := ℝ))))))
  exact (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod
    (h.prod analyticAt_const)))).prod analyticAt_const

theorem q_rep : (q : NGerm D l ℝ).Rep (fun _ p => p.q) :=
  q_ok.safe_rep

theorem gest_q : GEst 1 (q : NGerm D l ℝ) :=
  q_ok.gest

theorem yaw_rep : (yaw : NGerm D l D.NB).Rep (fun _ p => p.yawField) :=
  yaw_ok.safe_rep

theorem gest_yaw : GEst 1 (yaw : NGerm D l D.NB) :=
  yaw_ok.gest

theorem inertia_rep : (inertia : NGerm D l ℝ).Rep (fun _ p => p.spin.I) :=
  inertia_ok.safe_rep

theorem gest_inertia : GEst 1 (inertia : NGerm D l ℝ) :=
  inertia_ok.gest

theorem moment_rep (m : ℕ) : (moment m : NGerm D l ℂ).Rep (fun _ p => p.moment m) :=
  (moment_ok m).safe_rep

theorem gest_moment (m : ℕ) : GEst 1 (moment m : NGerm D l ℂ) :=
  (moment_ok m).gest

theorem straight_rep : (straight : NGerm D l D.NB).Rep (fun _ p => p.straight) :=
  straight_ok.safe_rep

theorem gest_straight : GEst 1 (straight : NGerm D l D.NB) :=
  straight_ok.gest

theorem gest_alpha : GEst 1 (alpha : NGerm D l Alpha) :=
  alpha_rep.gest fun _ _ => AEst.fixed ((projAlpha D).analyticAt _) tendsto_const_nhds

end NB

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]

theorem AGerm.Rep.lift {a : AlphaGerm l R} {f} (h : a.Rep f) (D : Dim) :
    (NB.lift D a).Rep (fun i p => f i p.alpha) :=
  h.pull NB.alpha_rep NB.alpha_into

theorem GEst.lift {w} {a : AlphaGerm l R} (ha : GEst w a) (D : Dim) :
    GEst w (NB.lift D a) :=
  ha.pull NB.gest_alpha NB.alpha_rep (fun _ _ => .of_tendsto tendsto_const_nhds trivial)
    NB.alpha_into

namespace NBScale

variable {s : ι → NBScale D} {s₀ : NBScale D}

/-- Family with collapsed limit. -/
structure FamilyLimit (l : Filter ι) (s : ι → NBScale D) (s₀ : NBScale D) : Prop where
  idx : ∀ᶠ i in l, (s i).idx = s₀.idx
  record : Tendsto (fun i => (s i).record) l (𝓝 s₀.record)
  dq : s₀.dq = 0
  good : ∀ x ∈ D.nbDom, s₀.Good x

private lemma collapsed (I : D.Idx) {a : Alpha} (ha : a.Valid)
    {p : D.NB} (hp : p.Mem) :
    Good ⟨I, a, 0, 0, 0⟩ p := by
  refine ⟨?_, hp.spin⟩
  have e : cf ⟨I, a, 0, 0, 0⟩ p = (a, p.data.2) := by
    unfold cf rawCF raw
    rw [zero_mul, zero_smul, Prod.mk_zero_zero, add_zero]
  rw [e]
  exact ⟨hp.data, ha⟩

lemma Valid.limit (h : Valid s l) : ∃ s₀, FamilyLimit l s s₀ := by
  obtain ⟨I, hi⟩ := h.idx
  obtain ⟨a, ha, ht⟩ := h.center
  exact ⟨⟨I, a, 0, 0, 0⟩, hi, ht.prodMk_nhds (h.ell.prodMk_nhds
    (h.ellμ.prodMk_nhds h.dq)), rfl, fun _ => collapsed I ha⟩

lemma FamilyLimit.aest [Coord E] [Coord F] (h : FamilyLimit l s s₀) {p : E}
    {f : NBScale D → E → F} (hf : Regular s₀ p f) :
    AEst l (fun _ => p) 1 (fun i => f (s i)) 1 := by
  have hp : ∀ᶠ _i in l, (0 : ℝ) < 1 := .of_forall fun _ => zero_lt_one
  have hx := (AEst.const hp (h.record.isBigO_one ℝ)).prodMk
    (AEst.id hp (isBigO_const_one ℝ p l))
  apply ((AEst.fixed hf.analyticAt (h.record.prodMk_nhds tendsto_const_nhds)).comp hx).congr
  rw [near_const]
  filter_upwards [tendsto_fst.eventually h.idx] with z hz
  rw [← hz]
  rfl

end NBScale

private lemma big_of_interval {w v : ι → ℝ}
    (h : ∀ᶠ i in l, 0 ≤ v i ∧ v i ≤ w i) : v =O[l] w := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [h] with i hi
  rw [one_mul, Real.norm_of_nonneg hi.1]
  exact hi.2.trans (le_abs_self _)

private lemma scaled {p : E} {f : ι → E → F} {v w}
    (hv : v =O[l] w) (hf : AEst l (fun _ => p) 1 f 1) :
    AEst l (fun _ => p) 1 (fun i y => (v i : ℝ) • f i y) (w : ι → ℝ) :=
  mul_one w ▸ (AEst.const hf.pos hv).smul hf

attribute [local irreducible] HSMul.hSMul HAdd.hAdd

lemma NBScale.Good.reg_scInv {s : NBScale D} {p : D.NB} (h : s.Good p) :
    s.Regular p (fun t x => (t.sc x)⁻¹) :=
  h.reg_sc.inv h.sc_pos.ne'

namespace NBScale.Valid
variable {s : ι → NBScale D} (h : Valid s l)
include h

theorem good : ∀ᶠ z in (ADom.local l D.nbDom).filter, (s z.1).Good z.2 := by
  obtain ⟨s₀, hs⟩ := h.limit
  refine ADom.eventually_local.mpr fun x hx => ?_
  have e := ((hs.record.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually
    (hs.good _ hx).eventually_joint
  filter_upwards [e, tendsto_fst.eventually hs.idx] with z hz hi
  rw [← hi] at hz
  exact hz

private lemma ell_big : (1 : ι → ℝ) =O[l] (fun i => (s i).ell⁻¹) :=
  big_of_interval <| (h.pos.and (h.ell.eventually_lt_const zero_lt_one)).mono
    fun _ hi => ⟨zero_le_one, (one_le_inv₀ hi.1.ell).mpr hi.2.le⟩

theorem aest_pack (r : D.NBPar) (b : D.Base)
    (hb : ∀ᶠ i in l, (D.phys 0 r.2.1 r.2.2).Good (s i).idx b) :
    AEst l (fun _ => (r, b)) 1 (fun i => Function.uncurry (s i).pack)
      (fun i => (s i).ell⁻¹ + (s i).ellμ⁻¹) := by
  rcases l.eq_or_neBot with he | hn
  · refine (AEst.zero (.of_forall fun _ => zero_lt_one)).congr ?_
    rw [near_const, he, bot_prod]
    exact eventually_bot
  obtain ⟨s₀, hs⟩ := h.limit
  have hg : (s₀.phys r).Good s₀.idx b := by
    obtain ⟨i, hi, hi'⟩ := (hb.and hs.idx).exists
    rw [phys, hs.dq, zero_mul, ← hi']
    exact hi
  have h₁ : (fun i => (s i).ell⁻¹) =O[l] fun i => (s i).ell⁻¹ + (s i).ellμ⁻¹ :=
    big_of_interval <| h.pos.mono fun _ hi => ⟨inv_nonneg.mpr hi.ell.le,
      le_add_of_nonneg_right (inv_nonneg.mpr hi.ellμ.le)⟩
  have h₂ : (fun i => (s i).ellμ⁻¹) =O[l] fun i => (s i).ell⁻¹ + (s i).ellμ⁻¹ :=
    big_of_interval <| h.pos.mono fun _ hi => ⟨inv_nonneg.mpr hi.ellμ.le,
      le_add_of_nonneg_left (inv_nonneg.mpr hi.ell.le)⟩
  have h₀ := (hs.aest (reg_pack0 (x := (r, b)) hg)).mono (h.ell_big.trans h₁)
  exact ((h₀.add (scaled h₁ (hs.aest (reg_packJ hg)))).add
    (scaled h₂ (hs.aest (reg_packM ..)))).congr
      (.of_forall fun _ => pack_sum ..)

private lemma bounded [Coord F] {f : NBScale D → D.NB → F}
    (hf : ∀ {t p}, Good t p → Regular t p f) :
    LocEst l D.nbDom 1 (fun i => f (s i)) := by
  obtain ⟨_, hs⟩ := h.limit
  exact fun _ hx => hs.aest (hf (hs.good _ hx))

private lemma bounded_j :
    LocEst l Set.univ 1 (fun i a => ((s i).raw a).1) := by
  obtain ⟨_, hs⟩ := h.limit
  exact fun _ _ => hs.aest (reg_jRaw ..)

theorem par_rep : h.par.Rep (fun i => (s i).par) :=
  (h.bounded Good.reg_par).safe_rep

theorem gest_par : GEst 1 h.par :=
  (h.bounded Good.reg_par).gest

theorem base_rep : h.base.Rep (fun i => (s i).base) :=
  (h.bounded Good.reg_base).safe_rep

theorem gest_base : GEst 1 h.base :=
  (h.bounded Good.reg_base).gest

theorem inputs_rep : h.inputs.Rep (fun i => (s i).inputs) :=
  (h.bounded Good.reg_inputs).safe_rep

theorem gest_inputs : GEst 1 h.inputs :=
  (h.bounded Good.reg_inputs).gest

theorem sc_rep : h.sc.Rep (fun i => (s i).sc) :=
  (h.bounded Good.reg_sc).safe_rep

theorem gest_sc : GEst 1 h.sc :=
  (h.bounded Good.reg_sc).gest

theorem scInv_rep : h.scInv.Rep (fun i p => ((s i).sc p)⁻¹) :=
  (h.bounded Good.reg_scInv).safe_rep

theorem gest_scInv : GEst 1 h.scInv :=
  (h.bounded Good.reg_scInv).gest

theorem lam_rep : h.lam.Rep (fun i => (s i).lam) :=
  (AGerm.const_rep _).mul NB.q_rep

theorem gest_lam : GEst (fun i => (s i).dq) h.lam := by
  rw [← mul_one (fun i => (s i).dq)]
  exact (GEst.const (isBigO_refl (fun i => (s i).dq) l)).mul NB.gest_q

theorem j_rep : h.j.Rep (fun i a => ((s i).raw a).1) :=
  h.bounded_j.safe_rep

theorem gest_j : GEst 1 h.j :=
  h.bounded_j.gest

theorem tensor_rep : h.tensor.tensor.Rep (fun i => (s i).tensor) :=
  Tensor.safe_rep (h.good.mono fun _ hg => hg.analytic_tensor)
    ((h.good.and (ADom.tendsto_local_fst.eventually h.pos)).mono
      fun _ ⟨hg, hs⟩ => hg.poisson hs)

theorem gest_tensor : GEst (fun i => (s i).ell⁻¹) h.tensor.tensor := by
  obtain ⟨_, hs⟩ := h.limit
  refine h.tensor_rep.gest fun p hp => ?_
  have hg := hs.good p hp
  apply (((hs.aest hg.reg_thick).mono h.ell_big).add
    (scaled (isBigO_refl (fun i => (s i).ell⁻¹) l) (hs.aest hg.reg_thin))).congr
  erw [near_const p]
  exact (ADom.eventually_local.mp h.good p hp).mono fun _ hg => tensor_sum hg.inputs

private lemma propField_expand : ∃ a : NGerm D l D.NB,
    GEst 1 a ∧ (NB.straight + h.lam • a).Rep (fun i => (s i).propField) := by
  obtain ⟨R, hR⟩ := exists_correction D
  have hc := h.bounded (f := R) fun hg => (hR _ _ hg).1
  exact ⟨_, hc.gest, (NB.straight_rep.add (h.lam_rep.smul hc.safe_rep)).congr
    (h.good.mono fun _ hg => (hR _ _ hg).2.symm)⟩

theorem propField_rep : h.propField.Rep (fun i => (s i).propField) := by
  obtain ⟨_, _, hr⟩ := h.propField_expand
  exact AGerm.safe_rep hr.analytic

theorem propField_straight : ∃ a : NGerm D l D.NB,
    GEst 1 a ∧ h.propField = NB.straight + h.lam • a := by
  obtain ⟨_, ha, hr⟩ := h.propField_expand
  exact ⟨_, ha, h.propField_rep.eq' hr⟩

theorem gest_propField : GEst 1 h.propField := by
  obtain ⟨a, ha, he⟩ := h.propField_straight
  rw [he]
  apply NB.gest_straight.add
  rw [← one_mul (1 : ι → ℝ)]
  exact (h.gest_lam.mono (h.dq.isBigO_one ℝ)).smul ha

end NBScale.Valid
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Exact identities of normalized-base germs

* Hamiltonians for comparison motion.
* Charge calculus (rotation rate, equivariance of exterior propagation).
* Homogeneity under similarities.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
set_option maxSynthPendingDepth 3
open Filter Topology Symp AGerm

variable {ι : Type} {D : Dim} {l : Filter ι} {s : ι → NBScale D}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]

/-- Filter for two-point assertions. -/
abbrev NB.twin (D : Dim) (l : Filter ι) := (ADom.local l (D.nbDom ×ˢ D.nbDom)).filter

open scoped FastNormed FastBox FastBoxCLM FastCore

theorem NB.ofReal_lift (D : Dim) (a : AlphaGerm l ℝ) :
    ofReal (lift D a) = lift D (ofReal a) :=
  (a.rep_ok.lift D).ofReal.eq' (a.rep_ok.ofReal.lift D)

namespace NBScale.Valid
variable (h : Valid s l)

include h in
private theorem good_pos :
    ∀ᶠ z in (ADom.local l D.nbDom).filter, (s z.1).Good z.2 ∧ (s z.1).Pos :=
  h.good.and (ADom.tendsto_local_fst.eventually h.pos)

theorem sc_mul_inv : h.sc * h.scInv = 1 :=
  (h.sc_rep.mul h.scInv_rep).eq one_rep (h.good.mono fun _ h ↦ mul_inv_cancel₀ h.sc_pos.ne')

-- Avoid unnecessary expansion of pointwise arithmetic
attribute [local irreducible] HSMul.hSMul HAdd.hAdd Neg.neg

theorem ham_inertia : h.tensor.ham NB.inertia = NB.yaw :=
  (h.tensor_rep.ham NB.inertia_rep).eq NB.yaw_rep
    (h.good_pos.mono fun _ hg ↦ hg.1.tensor_I hg.2)

theorem ham_sc : h.tensor.ham h.sc = -(h.lam • h.propField) :=
  (h.tensor_rep.ham h.sc_rep).eq (h.lam_rep.smul h.propField_rep).neg
    (h.good_pos.mono fun _ hg ↦ hg.1.tensor_sc hg.2)

theorem ham_q : h.tensor.ham NB.q = 0 := by
  apply (h.tensor_rep.ham NB.q_rep).eq zero_rep
  refine h.good_pos.mono ?_
  rintro ⟨i, p⟩ ⟨hg, hp⟩
  change (s i).tensor p (fderiv ℝ Dim.NB.q p) = 0
  rw [hg.tensor_of_leaf hp (Y := 0) (T := 0), mul_zero, zero_smul, zero_smul, add_zero]
  intro v hv
  rw [zero_mul, zero_mul, sub_self]
  let L : D.NBPar →L[ℝ] ℝ := ContinuousLinearMap.fst ..
  change fderiv ℝ (L ∘ (s i).par) p v = 0
  rw [(L.hasFDerivAt.comp _ hg.analytic_par.differentiableAt.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, hv, map_zero]

theorem ham_lam : h.tensor.ham h.lam = 0 := by
  rw [lam, h.tensor.ham_mul, h.ham_q, h.tensor.ham_const, smul_zero, smul_zero, add_zero]

theorem act_sc [CompleteSpace F] (f : NGerm D l F) :
    h.tensor.act f h.sc = -(h.lam • f.dir h.propField) := by
  rw [Tensor.act_eq, h.ham_sc, dir_neg, dir_smul]

theorem delta_rep [CompleteSpace F] {a : AlphaGerm l F} {f} (ha : a.Rep f) :
    (h.delta a).Rep (fun i x ↦ fderiv ℝ (f i) x ((s i).ell⁻¹, 0)) :=
  ha.dir (const_rep _)

theorem sc_smul_ham_lift (a : AlphaGerm l ℝ) :
    h.sc • h.tensor.ham (NB.lift D a) = NB.lift D (h.delta a) •
      (NB.yaw + (NB.lift D h.j * h.lam) • h.propField) := by
  apply (h.sc_rep.smul (h.tensor_rep.ham (a.rep_ok.lift D))).eq
    (((h.delta_rep a.rep_ok).lift D).smul
      (NB.yaw_rep.add (((h.j_rep.lift D).mul h.lam_rep).smul h.propField_rep)))
  have hm := NB.alpha_rep.into_iff.mp (NB.alpha_into (D := D) (l := l))
  filter_upwards [h.good_pos, hm.eventually a.analytic_rep] with z hg ha
  exact hg.1.tensor_alpha hg.2 ha.differentiableAt

theorem sc_smul_act_lift [CompleteSpace F] (f : NGerm D l F) (a : AlphaGerm l ℝ) :
    h.sc • h.tensor.act f (NB.lift D a) = NB.lift D (h.delta a) •
      (f.dir NB.yaw + (NB.lift D h.j * h.lam) • f.dir h.propField) := by
  rw [Tensor.act_eq, ← dir_smul, h.sc_smul_ham_lift, dir_smul, dir_add, dir_smul]

theorem yaw_sc : h.sc.dir NB.yaw = 0 :=
  (h.sc_rep.dir NB.yaw_rep).eq zero_rep (h.good_pos.mono fun _ hg ↦ hg.1.yaw_sc hg.2)

end NBScale.Valid

namespace NB

private theorem dir_lift_zero [CompleteSpace R] (a : AlphaGerm l R) {v : NGerm D l D.NB} {V}
    (hv : v.Rep V)
    (h : ∀ᶠ z in (ADom.local l D.nbDom).filter, (V z.1 z.2).alpha = 0) :
    (lift D a).dir v = 0 := by
  apply ((a.rep_ok.lift D).dir hv).eq zero_rep
  have hm := alpha_rep.into_iff.mp (alpha_into (D := D) (l := l))
  filter_upwards [h, hm.eventually a.analytic_rep] with z h ha
  change AnalyticAt ℝ (a.rep z.1) (projAlpha D z.2) at ha
  change projAlpha D (V _ _) = 0 at h
  change fderiv ℝ (a.rep z.1 ∘ projAlpha D) z.2 _ = 0
  rw [(ha.differentiableAt.hasFDerivAt.comp _ (projAlpha D).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, h, map_zero]

theorem lift_dir_yaw [CompleteSpace R] (D : Dim) (a : AlphaGerm l R) : (lift D a).dir yaw = 0 :=
  dir_lift_zero a yaw_rep (.of_forall fun _ ↦ rfl)

end NB

namespace NBScale.Valid
variable (h : Valid s l)

theorem lift_dir_prop [CompleteSpace R] (a : AlphaGerm l R) :
    (NB.lift D a).dir h.propField = 0 :=
  NB.dir_lift_zero a h.propField_rep (h.good_pos.mono fun _ hg ↦ hg.1.alpha_prop hg.2)

theorem lam_cancel {a b : NGerm D l F} (e : h.lam • a = h.lam • b) : a = b := by
  have he := ((h.lam_rep.smul a.rep_ok).iff (h.lam_rep.smul b.rep_ok)).mp e
  apply AGerm.ext
  filter_upwards [h.good_pos, a.analytic_rep, b.analytic_rep,
    (ADom.local l D.nbDom).thick he]
  rintro ⟨i, p⟩ ⟨-, hp⟩ ha hb he
  by_cases hq : p.q = 0
  · let path (t : ℝ) : D.NB := ((t, p.data), p.spin)
    have ht : Tendsto path (𝓝[≠] p.q) (𝓝 p) :=
      ((tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds).mono_left
        nhdsWithin_le_nhds
    apply tendsto_nhds_unique_of_eventuallyEq (ha.continuousAt.tendsto.comp ht)
      (hb.continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin, ht.eventually he] with t hne ht
    exact smul_right_injective _ (mul_ne_zero hp.dq.ne' (hq ▸ (show t ≠ p.q from hne))) ht
  · exact smul_right_injective _ (mul_ne_zero hp.dq.ne' hq) he.self_of_nhds

end NBScale.Valid

namespace NB

namespace Charge

open Complex (I)
variable {m n : ℤ} {a b : NGerm D l ℂ}

theorem zero : Charge m (0 : NGerm D l ℂ) := by
  rw [Charge, zero_dir, smul_zero]

theorem add (ha : Charge m a) (hb : Charge m b) : Charge m (a + b) := by
  rw [Charge, add_dir, ha, hb, smul_add]

theorem neg (ha : Charge m a) : Charge m (-a) := by rw [Charge, neg_dir, ha, smul_neg]

theorem mul (ha : Charge m a) (hb : Charge n b) : Charge (m + n) (a * b) := by
  rw [Charge, mul_dir, ha, hb, mul_smul_comm, mul_smul_comm, Int.cast_add, mul_add, add_smul,
    mul_comm b a, add_comm]

theorem smul (ha : Charge m a) {b : NGerm D l ℝ} (hb : b.dir yaw = 0) :
    Charge m (b • a) := by
  rw [Charge, smul_dir, ha, hb, zero_smul, add_zero, smul_comm]

theorem const (c : ι → ℂ) : Charge 0 (AGerm.const c : NGerm D l ℂ) := by
  rw [Charge, const_dir, Int.cast_zero, mul_zero, zero_smul]

theorem ofReal {a : NGerm D l ℝ} (ha : a.dir yaw = 0) : Charge 0 (AGerm.ofReal a) := by
  rw [Charge, ofReal_dir, ha, map_zero, Int.cast_zero, mul_zero, zero_smul]

theorem lift (D : Dim) (a : AlphaGerm l ℂ) : Charge 0 (NB.lift D a) := by
  rw [Charge, lift_dir_yaw, Int.cast_zero, mul_zero, zero_smul]

end Charge

theorem q_dir_yaw : (q : NGerm D l ℝ).dir yaw = 0 :=
  (q_rep.dir yaw_rep).eq zero_rep (.of_forall fun z ↦ by
    let L : D.NB →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)
    change fderiv ℝ L _ _ = 0
    rw [L.fderiv]; rfl)

theorem charge_moment (m : ℕ) : Charge m (moment m : NGerm D l ℂ) := by
  apply ((moment_rep m).dir yaw_rep).eq ((moment_rep m).const_smul _)
  apply ADom.eventually_local.mpr
  intro p hp
  change p.Mem at hp
  have h : ∀ᶠ y : D.NB in 𝓝 p, ∀ i, y.X i ≠ 0 :=
    eventually_all.mpr fun i ↦
      (continuous_apply i |>.comp
        continuous_fst.snd.snd.snd.fst).continuousAt.eventually_ne (hp.data.nz i)
  filter_upwards [tendsto_snd.eventually h] with z hz
  rw [Dim.NB.deriv_moment z.2 hz m, Int.cast_natCast, smul_eq_mul]

end NB

namespace NBScale.Valid
variable (h : Valid s l)

theorem lam_dir_yaw : h.lam.dir NB.yaw = 0 := by
  rw [lam, mul_dir, const_dir, NB.q_dir_yaw, mul_zero, mul_zero, add_zero]

theorem cpb_inertia (a : NGerm D l ℂ) :
    h.tensor.cpb a (ofReal NB.inertia) = a.dir NB.yaw := by
  rw [Tensor.cpb_ofReal, Tensor.act_eq, h.ham_inertia]

theorem yaw_cpb (a b : NGerm D l ℂ) :
    (h.tensor.cpb a b).dir NB.yaw =
      h.tensor.cpb (a.dir NB.yaw) b + h.tensor.cpb a (b.dir NB.yaw) := by
  rw [← h.cpb_inertia, ← h.cpb_inertia, ← h.cpb_inertia, h.tensor.cpb_jacobi a b,
    h.tensor.cpb_skew b, add_left_comm, add_neg_cancel, add_zero]

end NBScale.Valid

namespace NB.Charge

variable {a b : NGerm D l ℂ} {m n : ℤ}

theorem cpb (ha : Charge m a) (hb : Charge n b) (h : NBScale.Valid s l) :
    Charge (m + n) (h.tensor.cpb a b) := by
  rw [Charge, h.yaw_cpb, ha, hb, h.tensor.smul_cpb, h.tensor.cpb_smul,
    Int.cast_add, mul_add, add_smul]

theorem prop (ha : Charge m a) (h : NBScale.Valid s l) : Charge m (a.dir h.propField) := by
  have hc := (ha.cpb (Charge.ofReal h.yaw_sc) h).neg
  rw [add_zero, Tensor.cpb_ofReal, h.act_sc, neg_neg, Charge, smul_dir, h.lam_dir_yaw,
    zero_smul, add_zero, smul_comm (Complex.I * _)] at hc
  exact h.lam_cancel hc

end NB.Charge

/-! ### Similarities -/

namespace NB

theorem twin1 :
    Tendsto (fun z ↦ (z.1, z.2.1)) (twin D l) (ADom.local l D.nbDom).filter :=
  ADom.tendsto_local_map (ρ := id) (g := Prod.fst) tendsto_id
    (fun _ _ ↦ continuous_fst.continuousAt) (fun _ h ↦ h.1)

theorem twin2 :
    Tendsto (fun z ↦ (z.1, z.2.2)) (twin D l) (ADom.local l D.nbDom).filter :=
  ADom.tendsto_local_map (ρ := id) (g := Prod.snd) tendsto_id
    (fun _ _ ↦ continuous_snd.continuousAt) (fun _ h ↦ h.2)

theorem invariant_iff {a : NGerm D l F} {f w} (ha : a.Rep f) :
    Invariant w a ↔
      ∀ᶠ z in twin D l, ∀ g : D.Symmetry, g.Diag → z.2.2 = g.nb z.2.1 →
        f z.1 z.2.2 = g.factor ^ w • f z.1 z.2.1 := by
  apply eventually_congr
  filter_upwards [twin1.eventually ha.rep_eq, twin2.eventually ha.rep_eq] with z h₁ h₂
  rw [h₁, h₂]

namespace Invariant

variable {a b : NGerm D l F} {w w' : ℤ}

theorem zero : Invariant w (0 : NGerm D l F) :=
  (invariant_iff zero_rep).mpr (.of_forall fun _ _ _ _ ↦ (smul_zero _).symm)

theorem add (ha : Invariant w a) (hb : Invariant w b) : Invariant w (a + b) := by
  apply (invariant_iff (a.rep_ok.add b.rep_ok)).mpr
  filter_upwards [ha, hb] with z h k g hg he
  rw [h g hg he, k g hg he, smul_add]

theorem neg (ha : Invariant w a) : Invariant w (-a) := by
  apply (invariant_iff a.rep_ok.neg).mpr
  filter_upwards [ha] with z h g hg he
  rw [h g hg he, smul_neg]

theorem sub (ha : Invariant w a) (hb : Invariant w b) : Invariant w (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem mul {a b : NGerm D l R} (ha : Invariant w a) (hb : Invariant w' b) :
    Invariant (w + w') (a * b) := by
  apply (invariant_iff (a.rep_ok.mul b.rep_ok)).mpr
  filter_upwards [ha, hb] with z h k g hg he
  rw [h g hg he, k g hg he, smul_mul_assoc, mul_smul_comm, zpow_add₀ g.pos.ne', mul_smul]

theorem lift (D : Dim) (a : AlphaGerm l R) : Invariant 0 (NB.lift D a) :=
  (invariant_iff (a.rep_ok.lift D)).mpr (.of_forall fun _ _ _ e ↦ by
    rw [zpow_zero, one_smul, e]; rfl)

theorem const (f : ι → F) : Invariant 0 (AGerm.const f : NGerm D l F) :=
  (invariant_iff (const_rep f)).mpr (.of_forall fun _ _ _ _ ↦ by rw [zpow_zero, one_smul])

theorem fderiv_cov (ha : Invariant w a) :
    ∀ᶠ z in twin D l, ∀ g : D.Symmetry, g.Diag → z.2.2 = g.nb z.2.1 →
      (fderiv ℝ (a.rep z.1) z.2.2).comp g.nb = g.factor ^ w • fderiv ℝ (a.rep z.1) z.2.1 := by
  filter_upwards [(ADom.local l _).thick ha, twin1.eventually a.analytic_rep,
    twin2.eventually a.analytic_rep] with z h h1 h2 g hg he
  rw [he] at h2 ⊢
  have ht : Tendsto (fun x ↦ (x, g.nb x)) (𝓝 z.2.1) (𝓝 z.2) := by
    have t := tendsto_id.prodMk_nhds (g.nb.continuous.tendsto z.2.1)
    rw [← he] at t
    exact t
  have hi : a.rep z.1 ∘ g.nb =ᶠ[𝓝 z.2.1] g.factor ^ w • a.rep z.1 := by
    filter_upwards [ht.eventually h] with y hy
    exact hy g hg rfl
  rw [← (h2.differentiableAt.hasFDerivAt.comp _ g.nb.hasFDerivAt).fderiv,
    hi.fderiv_eq, fderiv_const_smul h1.differentiableAt]

private theorem ham_cov_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : Bivec E} {f g : E →L[ℝ] ℝ} {L : E →L[ℝ] E} {c : ℝ} (hc : c ≠ 0)
    (hp : Sharp.push p L = c ^ 2 • q) (hg : g.comp L = c ^ w • f) :
    q g = c ^ (w - 2) • L (p f) := by
  have e := DFunLike.congr_fun hp g
  rw [Sharp.push_apply, hg, map_smul, map_smul, smul_apply] at e
  rw [zpow_sub₀ hc, zpow_ofNat, div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ (pow_ne_zero _ hc)]

theorem ham_cov {b : NGerm D l ℝ} (hb : Invariant w b) (h : NBScale.Valid s l) :
    ∀ᶠ z in twin D l, ∀ g : D.Symmetry, g.Diag → z.2.2 = g.nb z.2.1 →
      (h.tensor.ham b).rep z.1 z.2.2 =
        g.factor ^ (w - 2) • g.nb ((h.tensor.ham b).rep z.1 z.2.1) := by
  have e := (h.tensor_rep.ham b.rep_ok).rep_eq
  filter_upwards [hb.fderiv_cov, twin1.eventually h.good, twin1.eventually e,
    twin2.eventually e] with z hb hg h1 h2 g dg he
  rw [h1, h2]
  have ht := hg.tensor_nb dg
  rw [← he] at ht
  exact ham_cov_aux g.pos.ne' ht (hb g dg he)

theorem act [CompleteSpace F] {b : NGerm D l ℝ} (ha : Invariant w a) (hb : Invariant w' b)
    (h : NBScale.Valid s l) : Invariant (w + w' - 2) (h.tensor.act a b) := by
  rw [Tensor.act_eq]
  apply (invariant_iff (a.rep_ok.dir (h.tensor.ham b).rep_ok)).mpr
  filter_upwards [ha.fderiv_cov, hb.ham_cov h] with z ha hb g dg he
  rw [hb g dg he, map_smul, ← ContinuousLinearMap.comp_apply, ha g dg he, smul_apply,
    smul_smul, mul_comm, add_sub_assoc, zpow_add₀ g.pos.ne']

theorem pb {a b : NGerm D l ℝ} (ha : Invariant w a) (hb : Invariant w' b)
    (h : NBScale.Valid s l) : Invariant (w + w' - 2) (h.tensor.pb a b) :=
  ha.act hb h

end Invariant
end NB

namespace NBScale.Valid

variable (h : Valid s l)

theorem invariant_sc : NB.Invariant 2 h.sc := by
  apply (NB.invariant_iff h.sc_rep).mpr
  filter_upwards [NB.twin1.eventually h.good] with z hg g dg he
  rw [he, hg.sc_nb, zpow_ofNat]
  rfl

theorem invariant_scInv : NB.Invariant (-2) h.scInv := by
  apply (NB.invariant_iff h.scInv_rep).mpr
  filter_upwards [NB.twin1.eventually h.good] with z hg g dg he
  rw [he, hg.sc_nb, zpow_neg, zpow_ofNat, mul_inv]
  rfl

end NBScale.Valid
end OAI.MathematicalPhysics.NewtonianGravity.Three
