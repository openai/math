module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CalDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Analytic

/-!
# Elementary properties of calibration data

Basic properties of closeness, construction and estimates for the offset
scale, and some useful estimates and reindexing identities for other data.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cal
open Filter Asymptotics

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}

namespace Est

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {s : Scale l}
  {a : LGerm l S F} {p q : ℝ}
variable {π : Tensor (ADom.local l S)} {x : LGerm l S ℝ} {c : ℝ}

theorem ham (hπ : Est s c π.tensor) (hx : Est s p x) :
    Est s (p + c) (π.ham x) := by
  rw [add_comm]
  exact hπ.app hx.der

theorem act [CompleteSpace F] (hπ : Est s c π.tensor)
    (ha : Est s p a) (hx : Est s q x) : Est s (p + q + c) (π.act a x) := by
  rw [add_assoc]
  exact ha.dir (hπ.ham hx)

end Est

/-! ## Closeness -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b : LGerm l S F} {w v : ι → ℝ}

namespace Close

private theorem center_eq {f} (h : a.Rep f) {x} (hx : x ∈ S) :
    (fun i => a.rep i x) =ᶠ[l] fun i => f i x :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually
    (ADom.eventually_local.mp h.rep_eq x hx)

theorem rep_iff {f} (h : a.Rep f) : Close w a ↔
    ∀ x ∈ S, AEst l (fun _ => x) 1 f w ∧ (fun i => f i x) =o[l] w := by
  constructor
  · intro ha x hx
    exact ⟨ha.bound.aest h hx, (ha.little x hx).congr' (center_eq h hx) .rfl⟩
  · intro ha
    exact ⟨h.gest fun x hx => (ha x hx).1, fun x hx =>
      (ha x hx).2.congr' (center_eq h hx).symm .rfl⟩

theorem mono (ha : Close w a) (h : w =O[l] v) : Close v a :=
  ⟨ha.bound.mono h, fun x hx => (ha.little x hx).trans_isBigO h⟩

theorem of_small (ha : GEst w a) (h : w =o[l] v) : Close v a :=
  ⟨ha.mono h.isBigO, fun _ hx => (ha.isBigO hx).trans_isLittleO h⟩

private theorem mk_of_rep {f} (hg : GEst w a) (h : a.Rep f)
    (ho : ∀ x ∈ S, (fun i => f i x) =o[l] w) :
    Close w a :=
  (rep_iff h).mpr (fun x hx => ⟨hg.aest h hx, ho x hx⟩)

theorem zero : Close w (0 : LGerm l S F) :=
  mk_of_rep GEst.zero AGerm.zero_rep fun _ _ => isLittleO_zero ..

theorem add (ha : Close w a) (hb : Close w b) : Close w (a + b) :=
  mk_of_rep (ha.bound.add hb.bound) (a.rep_ok.add b.rep_ok) fun x hx =>
    (ha.little x hx).add (hb.little x hx)

theorem neg (ha : Close w a) : Close w (-a) :=
  mk_of_rep ha.bound.neg a.rep_ok.neg fun x hx => (ha.little x hx).neg_left

theorem sub (ha : Close w a) (hb : Close w b) : Close w (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem scale (ha : Close w a) {r : ι → ℝ} (hr : r =O[l] (1 : ι → ℝ)) :
    Close w ((AGerm.const r : LGerm l S ℝ) • a) := by
  rw [← one_mul w]
  exact mk_of_rep ((GEst.const hr).smul ha.bound) ((AGerm.const_rep r).smul a.rep_ok)
    fun x hx => hr.smul_isLittleO (ha.little x hx)

theorem reidx (ha : Close w a) (h : Tendsto ρ u l) :
    Close (w ∘ ρ) (a.reidx h) :=
  mk_of_rep (ha.bound.reidx h) (a.rep_ok.reidx h)
    fun x hx => (ha.little x hx).comp_tendsto h

theorem const {c : ι → F} (h : c =o[l] w) : Close w (AGerm.const c : LGerm l S F) :=
  mk_of_rep (GEst.const h.isBigO) (AGerm.const_rep c) fun _ _ => h

theorem aggregate {J : ι → Type} [∀ i, Fintype (J i)] {f : LGerm (widen l J) S F}
    (h : Close (w ∘ Sigma.fst) f)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] (1 : ι → ℝ)) :
    Close w (f.aggregate J v) := by
  apply mk_of_rep (h.bound.aggregate_bdd hv) (f.rep_ok.aggregate J v)
  intro x hx
  have hs : (fun i => ∑ j, f.rep ⟨i, j⟩ x) =o[l] (fun i => Fintype.card (J i) * w i) := by
    refine isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [eventually_widen.mp ((h.little x hx).def hc)] with i hi
    have hsum : ‖∑ j, f.rep ⟨i, j⟩ x‖ ≤ ∑ _j : J i, c * ‖w i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hi j)
    rwa [norm_mul, Real.norm_natCast, mul_left_comm c, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
  refine ((isBigO_refl v l).smul_isLittleO hs).trans_isBigO ?_
  simpa only [smul_eq_mul, ← mul_assoc, Pi.one_apply, one_mul] using hv.mul (isBigO_refl w l)

end Close
end

variable {D : Dim}

theorem Est.lift {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]
    {X : Scale l} {p : ℝ} {f : AlphaGerm l R} (hf : Est X p f) (D : Dim) :
    Est X p (NB.lift D f) :=
  hf.gest.lift D

theorem reidx_lift {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]
    (h : Tendsto ρ u l) (D : Dim) (f : AlphaGerm l R) :
    (NB.lift D f).reidx h = NB.lift D (f.reidx h) :=
  ((f.rep_ok.lift D).reidx h).eq' ((f.rep_ok.reidx h).lift D)

/-! ## Positive scales

Matching positive lower bound at each center suffices for taking the
square root, inverting, and constructing a positive unit germ.
-/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private structure PosEst (l : Filter ι) (S : Set E) (w : ι → ℝ) (f : ι → E → ℝ) : Prop where
  aest : ∀ x ∈ S, AEst l (fun _ => x) 1 f w
  lower : ∀ x ∈ S, w =O[l] (fun i => f i x)
  pos : ∀ x ∈ S, ∀ᶠ i in l, 0 < f i x

namespace PosEst

variable {S : Set E} {f g : ι → E → ℝ} {w v : ι → ℝ}

private theorem inv (h : PosEst l S w f) (x) (hx : x ∈ S) :
    AEst l (fun _ => x) 1 (fun i y => (f i y)⁻¹) w⁻¹ :=
  (h.aest x hx).inv (h.lower x hx) ((h.pos x hx).mono fun _ => ne_of_gt)

private theorem mul (h : PosEst l S w f) (k : PosEst l S v g) :
    PosEst l S (w * v) (f * g) where
  aest x hx := (h.aest x hx).mul (k.aest x hx)
  lower x hx := (h.lower x hx).mul (k.lower x hx)
  pos x hx := ((h.pos x hx).and (k.pos x hx)).mono fun _ hi => mul_pos hi.1 hi.2

private theorem eventually_pos (h : PosEst l S w f) :
    ∀ᶠ z in (ADom.local l S).filter, 0 < f z.1 z.2 := by
  apply ADom.eventually_local.mpr
  intro x hx
  have ho := (h.aest x hx).littleO
  change _ =o[near l (fun _ => x) (fun _ => 1)] _ at ho
  rw [near_const] at ho
  have hb := ho.trans_isBigO ((h.lower x hx).comp_tendsto tendsto_fst)
  filter_upwards [hb.def (show (0 : ℝ) < 1 / 2 by norm_num),
    tendsto_fst.eventually (h.pos x hx)] with z hz hp
  change ‖f z.1 z.2 - f z.1 x‖ ≤ 1 / 2 * ‖f z.1 x‖ at hz
  est [hz, hp]

private theorem root (h : PosEst l S (w ^ 2) f) (hw : ∀ᶠ i in l, 0 < w i) :
    PosEst l S w (fun i x => √(f i x)) := by
  have hw' : 0 ≤ᶠ[l] w ^ 2 := .of_forall fun i => sq_nonneg (w i)
  have hw'' : (fun i => √((w ^ 2) i)) =ᶠ[l] w :=
    hw.mono fun _ hi => Real.sqrt_sq hi.le
  refine ⟨?_, fun x hx => ?_, fun x hx =>
    (h.pos x hx).mono fun _ hi => Real.sqrt_pos_of_pos hi⟩
  · intro x hx
    have hf := h.aest x hx
    have hz := (h.pos x hx).mono fun _ hi => hi.ne'
    let F i y := f i y / f i x
    have hn : AEst l (fun _ => x) 1 F 1 :=
      (hf.div (.const hf.pos hf.isBigO) (h.lower x hx) hz).mono
        ((isBigO_refl 1 l).congr'
          (hw.mono fun _ hi => (div_self (pow_ne_zero _ hi.ne')).symm) .rfl)
    have ha : AnalyticAt ℝ Real.sqrt 1 := AnalyticAt.ngSqrt analyticAt_id one_ne_zero
    have ht : Tendsto (fun i => F i x) l (nhds 1) :=
      tendsto_const_nhds.congr' (hz.mono fun _ hi => (div_self hi).symm)
    have he := (hf.isBigO.sqrt hw').congr' .rfl hw''
    rw [← mul_one w]
    refine ((AEst.const hf.pos he).mul ((AEst.fixed ha ht).comp hn)).congr ?_
    rw [show (1 : ι → ℝ) = fun _ => 1 from rfl, near_const]
    filter_upwards [tendsto_fst.eventually (h.pos x hx)] with z hz'
    rw [← Real.sqrt_mul hz'.le]
    unfold F
    rw [mul_div_cancel₀ _ hz'.ne']
  · exact ((h.lower x hx).sqrt ((h.pos x hx).mono fun _ hi => hi.le)).congr' hw'' .rfl

private theorem unit (h : PosEst l S w f) :
    let a : (LGerm l S ℝ)ˣ := (AGerm.safe f).unit
    a.val.Rep f ∧ a⁻¹.val.Rep (fun i x => (f i x)⁻¹) := by
  have hf := LocEst.safe_rep h.aest
  have hg := LocEst.safe_rep h.inv
  have eq := (hf.mul hg).eq AGerm.one_rep
    (h.eventually_pos.mono fun _ hi => mul_inv_cancel₀ hi.ne')
  let u := Units.mk _ _ eq ((mul_comm ..).trans eq)
  have hu : (AGerm.safe f).unit = u :=
    Units.ext (AGerm.val_unit_of_isUnit u.isUnit)
  rw [hu]
  exact ⟨hf, hg⟩

end PosEst
end

/-! ## The offset unit -/

namespace Model

variable (M : Model D l)

private theorem positive_action :
    PosEst l Set.univ (M.rad ^ 2) M.action :=
  ⟨fun x _ => M.action_est x, fun x _ => M.action_lower x, fun x _ => M.action_pos x⟩

theorem action_rep : M.actionGerm.val.Rep M.action := M.positive_action.unit.1

theorem action_inv_rep : M.actionGerm⁻¹.val.Rep (fun i x => (M.action i x)⁻¹) :=
  M.positive_action.unit.2

private theorem action_gest : GEst (M.rad ^ 2) M.actionGerm.val :=
  M.action_rep.gest M.positive_action.aest

private theorem lifted_action :
    PosEst l D.nbDom (M.rad ^ 2) (fun i x => M.action i x.alpha) :=
  ⟨((M.action_rep.lift D).gest_iff.mp (M.action_gest.lift D)),
    fun _ _ => M.action_lower _, fun _ _ => M.action_pos _⟩

private theorem pos_sc {x} (hx : x ∈ D.nbDom) : ∀ᶠ i in l, 0 < (M.nb i).sc x := by
  have hg := ADom.eventually_local.mp M.valid.good x hx
  exact (tendsto_id.prodMk tendsto_const_nhds).eventually (hg.mono fun _ h => h.sc_pos)

private theorem positive_sc : PosEst l D.nbDom 1 (fun i => (M.nb i).sc) where
  aest := M.valid.sc_rep.gest_iff.mp M.valid.gest_sc
  pos _ hx := M.pos_sc hx
  lower x hx := by
    have hi := (M.valid.gest_scInv.aest M.valid.scInv_rep hx).isBigO
    simpa only [Pi.one_apply, inv_one, inv_inv] using!
      hi.inv_rev ((M.pos_sc hx).mono fun _ h e => (inv_ne_zero h.ne' e).elim)

private theorem positive_s : PosEst l D.nbDom M.rad M.sFun := by
  have h := M.positive_sc.mul M.lifted_action
  rw [one_mul] at h
  exact h.root M.rad_pos

theorem s_rep : M.s.val.Rep M.sFun := M.positive_s.unit.1

theorem s_inv_rep : M.s⁻¹.val.Rep (fun i x => (M.sFun i x)⁻¹) :=
  M.positive_s.unit.2

theorem sFun_pos : ∀ᶠ z in (ADom.local l D.nbDom).filter, 0 < M.sFun z.1 z.2 :=
  M.positive_s.eventually_pos

private theorem sq_sFun :
    ∀ᶠ z in (ADom.local l D.nbDom).filter,
      M.sFun z.1 z.2 ^ 2 = (M.nb z.1).sc z.2 * M.action z.1 z.2.alpha :=
  M.sFun_pos.mono fun _ hz => Real.sq_sqrt (Real.sqrt_pos.mp hz).le

theorem s_sq : M.s.val ^ 2 = M.valid.sc * NB.lift D M.actionGerm.val :=
  (M.s_rep.pow 2).eq (M.valid.sc_rep.mul (M.action_rep.lift D)) M.sq_sFun

theorem s_inv_sq : M.s⁻¹.val ^ 2 = M.valid.scInv * NB.lift D M.actionGerm⁻¹.val :=
  (M.s_inv_rep.pow 2).eq (M.valid.scInv_rep.mul (M.action_inv_rep.lift D))
    (M.sq_sFun.mono fun _ hz => by rw [inv_pow, hz, mul_inv])

theorem gest_s : GEst M.rad M.s.val :=
  M.s_rep.gest M.positive_s.aest

theorem gest_s_inv : GEst M.rad⁻¹ M.s⁻¹.val :=
  M.s_inv_rep.gest M.positive_s.inv

theorem est_s : Est M.scale (-0.99995) M.s.val :=
  M.gest_s.mono M.rad_upper

private theorem inv_upper {r : ι → ℝ} {p : ℝ} (h : M.w (-p) =O[l] r) :
    r⁻¹ =O[l] M.w p := by
  have hi : r⁻¹ =O[l] (M.w (-p))⁻¹ :=
    h.inv_rev (.of_forall fun _ e => ((M.w_pos _ _).ne' e).elim)
  rwa [M.w_neg, inv_inv] at hi

theorem est_s_inv : Est M.scale 1.00005 M.s⁻¹.val :=
  M.gest_s_inv.mono (M.inv_upper M.rad_lower)

theorem est_action : Est M.scale (-1.9999) M.actionGerm.val := by
  rw [show (-1.9999 : ℝ) = -0.99995 * ((2 : ℕ) : ℝ) by norm_num, Est, Scale.w_mul_nat]
  exact M.action_gest.mono (M.rad_upper.pow 2)

theorem est_action_inv : Est M.scale 2.0001 M.actionGerm⁻¹.val := by
  have hi := M.action_inv_rep.gest M.positive_action.inv
  rw [show (2.0001 : ℝ) = 1.00005 * ((2 : ℕ) : ℝ) by norm_num, Est, Scale.w_mul_nat]
  rw [← inv_pow] at hi
  exact hi.mono ((M.inv_upper M.rad_lower).pow 2)

theorem invariant_s : NB.Invariant 1 M.s.val := by
  apply (NB.invariant_iff M.s_rep).mpr
  filter_upwards [NB.twin1.eventually M.valid.good] with z hz g hd he
  rw [zpow_one, smul_eq_mul, he, sFun, sFun, hz.sc_nb, mul_assoc,
    Dim.Symmetry.action, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq g.pos.le]
  rfl

theorem invariant_s_inv : NB.Invariant (-1) M.s⁻¹.val := by
  apply (NB.invariant_iff M.s_inv_rep).mpr
  filter_upwards [(NB.invariant_iff M.s_rep).mp M.invariant_s] with z hz g hd he
  rw [hz g hd he, zpow_neg, smul_eq_mul, mul_inv, smul_eq_mul]

/-! ## More estimates -/

theorem ell_inv_upper : (fun i => (M.nb i).ell⁻¹) =O[l] M.w 1.001 :=
  M.inv_upper M.ell_lower

theorem est_j : Est M.scale 0 M.valid.j := M.valid.gest_j.est _

theorem est_lam : Est M.scale (-10) M.valid.lam :=
  M.valid.gest_lam.mono M.dq_upper

theorem est_tensor : Est M.scale 1.001 M.tensor.tensor :=
  M.valid.gest_tensor.mono M.ell_inv_upper

theorem est_delta {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ} {a : AlphaGerm l E} (ha : Est M.scale p a) :
    Est M.scale (p + 1.001) (M.valid.delta a) := by
  refine ha.dir (.const ?_)
  exact M.ell_inv_upper.prod_left (isBigO_zero ..)

private theorem probe_aest (i : Axis D.d) (x : Alpha) :
    AEst l (fun _ => x) 1 (fun k y => M.V k y i) (M.w (-0.001)) := by
  rw [← mul_one (M.w _)]
  have p : ∀ᶠ _ in l, (0 : ℝ) < 1 := .of_forall fun _ => zero_lt_one
  exact ((AEst.const p M.V_upper).clm_apply
    (AEst.id p (isBigO_const_one ℝ x l))).clm (ContinuousLinearMap.proj i)

theorem probe_rep (i : Axis D.d) : (M.probe i).Rep (fun k x => M.V k x i) :=
  LocEst.safe_rep fun x _ => M.probe_aest i x

theorem est_probe (i : Axis D.d) : Est M.scale (-0.001) (M.probe i) :=
  (M.probe_rep i).gest (fun x _ => M.probe_aest i x)

/-! ## Reindexing of the calibration data -/

variable (h : Tendsto ρ u l)

theorem reidx_tensor : M.tensor.reidx h = (M.reindex h).tensor :=
  Tensor.ext ((M.tensor.reidx_tensor h).trans ((M.valid.tensor_rep.reidx h).eq
    (M.reindex h).valid.tensor_rep (.of_forall fun _ => rfl)))

theorem reidx_sc : M.valid.sc.reidx h = (M.reindex h).valid.sc :=
  (M.valid.sc_rep.reidx h).eq' (M.reindex h).valid.sc_rep

theorem reidx_scInv : M.valid.scInv.reidx h = (M.reindex h).valid.scInv :=
  (M.valid.scInv_rep.reidx h).eq' (M.reindex h).valid.scInv_rep

theorem reidx_s : M.s.val.reidx h = (M.reindex h).s.val :=
  (M.s_rep.reidx h).eq' (M.reindex h).s_rep

theorem reidx_s_inv : M.s⁻¹.val.reidx h = (M.reindex h).s⁻¹.val :=
  (M.s_inv_rep.reidx h).eq' (M.reindex h).s_inv_rep

theorem map_s :
    Units.map (AlgHom.toMonoidHom' (AGerm.reidxHom h)) M.s = (M.reindex h).s :=
  Units.ext (M.reidx_s h)

theorem reidx_probe (i : Axis D.d) : (M.probe i).reidx h = (M.reindex h).probe i :=
  ((M.probe_rep i).reidx h).eq' ((M.reindex h).probe_rep i)

end Model

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {f : LGerm l S ℝ} {X : Scale l} {p : ℝ}

theorem Est.unit_near_one (h : Est X p (f - 1)) (hp : p < 0) :
    ∃ u : (LGerm l S ℝ)ˣ, u.val = f ∧ Est X 0 u⁻¹.val := by
  have he : Est X 0 f := sub_add_cancel f 1 ▸ (h.mono hp.le).add Est.one
  have ht (x : E) (hx : x ∈ S) : (fun i => f.rep i x) ~[l] 1 := by
    have hl : X.w p =o[l] 1 := X.w_zero ▸ X.little hp
    have ho := h.gest.aest (f.rep_ok.sub AGerm.one_rep) hx
    exact ho.isBigO.trans_isLittleO hl
  have hf : PosEst l S 1 f.rep :=
    ⟨est_zero.mp he, fun x hx => (ht x hx).symm.isBigO, fun x hx =>
      ((ht x hx).symm.tendsto_nhds tendsto_const_nhds).eventually (lt_mem_nhds zero_lt_one)⟩
  refine ⟨_, hf.unit.1.eq' f.rep_ok, est_zero.mpr ?_⟩
  exact (inv_one (G := ι → ℝ)) ▸ hf.unit.2.gest hf.inv

end
end OAI.MathematicalPhysics.NewtonianGravity.Three.Cal
