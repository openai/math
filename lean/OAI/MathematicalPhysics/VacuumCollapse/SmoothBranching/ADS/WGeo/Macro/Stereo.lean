module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Frame

/-!
# Stereo coordinates and meridian Lyapunov function at the primary return

For the marked-ray analysis of ADS H. We use separate antipodal charts
and scale the position by the narrow primary width. This computes the
momentum moment map and the Hamilton equations in those coordinates,
including the conversion back to the right-invariant frame.

* `send_spin`: angular momentum in the two charts.
* `dtaut_launch`: symplectic form.
* `run_chart`: Hamiltonian evolution in the chart. `run` is the
  chart vector field oriented for stepping **against** generated
  delay motion, with the chart dilation factor removed. Uses
  `recoup`, a smooth family up to u=0.

Also here is the real-calculus part of the weight construction.
The chart weight `wt` is homogeneous on fibers and assembled without
smoothing transitions, using minima and maxima. `shield` gives
the global weight; the cutoff to bare energy ensures agreement
between charts. `Ready.near` and `Ready.far` are local sufficient
criteria on active components. `Falls.extend` handles all switches
on a segment by a one-sided estimate. This will be used for
both the discrete step estimate and Lipschitz regularity.

The analysis supplying parameters, justifying cutoffs,
and applying these estimates comes later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped TangentTactic

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Matrix Topology

/-! ## Quaternion algebra of the chart -/

def den (x : V 3) := 1 + x ⬝ᵥ x

def turn (x p : V 3) :=
  imQ (mulQ (mulQ (packQ x 1) (packQ p 0)) (packQ (-x) 1))

variable (x p q : V 3)

lemma den_pos : 0 < den x := sph.one_add_dot_pos x

lemma den_neg : den (-x) = den x := by simp [den]

lemma qprod :
    mulQ (packQ (-x) 1) (packQ x 1) = den x • oneQ := by
  have h := conj_mulQ (packQ x 1)
  rw [conjQ, reQ_packQ, imQ_packQ, dot_packQ, one_mul, add_comm] at h
  rw [h, oneQ, ← packQ_smul, smul_zero, mul_one]; rfl

lemma qprod' :
    mulQ (packQ x 1) (packQ (-x) 1) = den x • oneQ := by
  simpa only [neg_neg, den_neg] using qprod (-x)

lemma turnQ :
    packQ (turn x p) 0 =
      mulQ (mulQ (packQ x 1) (packQ p 0)) (packQ (-x) 1) := by
  apply Qext (by rw [imQ_packQ]; rfl)
  rw [mulQ_re_swap, ← mulQ_assoc, qprod, smul_mulQ, one_mulQ, reQ_smul,
    reQ_packQ, reQ_packQ, mul_zero]

lemma turn_dot :
    turn x p ⬝ᵥ turn x q = den x ^ 2 * (p ⬝ᵥ q) := by
  have h := dot_packQ (turn x p) (turn x q) 0 0
  rw [turnQ, turnQ, dot_mulQ_right, dot_mulQ_left,
    dot_packQ, dot_packQ, dot_packQ, neg_dotProduct, dotProduct_neg] at h
  unfold den
  linear_combination -h

lemma turn_turn :
    turn (-x) (turn x p) = den x ^ 2 • p := by
  rw [turn, neg_neg, turnQ, ← mulQ_assoc, ← mulQ_assoc, qprod, smul_mulQ, one_mulQ,
    mulQ_assoc, qprod, mulQ_smul, mulQ_one, imQ_smul, imQ_smul, imQ_packQ, smul_smul, sq]

lemma turn_smul (r : ℝ) :
    turn x (r • p) = r • turn x p := by
  have h : packQ (r • p) 0 = r • packQ p 0 := by rw [← packQ_smul, mul_zero]
  rw [turn, h, mulQ_smul, smul_mulQ, imQ_smul]; rfl

lemma turn_eq :
    turn x p = (1 - x ⬝ᵥ x) • p + (2 : ℝ) • ((x ⬝ᵥ p) • x + cross3 x p) := by
  simp only [turn, mulQ_im, mulQ_re, imQ_packQ, reQ_packQ]
  rw [one_smul, one_smul, zero_smul, add_zero,
      cross3_swap _ (-x), neg_cross3, cross3_add, cross3_cross3]
  module

lemma turn_zero : turn 0 p = p := by
  change imQ (mulQ (mulQ oneQ (packQ p 0)) (packQ (-0) 1)) = _
  rw [one_mulQ, neg_zero]
  change imQ (mulQ _ oneQ) = p
  rw [mulQ_one, imQ_packQ]

lemma param_eq :
    sph.param true x = packQ (sph.factor x • x) (sph.factor x - 1) := by
  apply Qext
  · rw [imQ_packQ]; exact funext (sph.param_castSucc true x)
  · rw [reQ_packQ]
    change sph.param true x (Fin.last 3) = _
    simpa only [show sph.sign true = 1 from rfl, one_mul] using sph.param_last true x

lemma param_qprod :
    mulQ (sph.param true x) (packQ (-x) 1) = packQ x 1 ∧
    mulQ (packQ (-x) 1) (sph.param true x) = packQ x 1 := by
  rw [param_eq]
  constructor <;> apply Qext <;> simp only [mulQ_im, mulQ_re, imQ_packQ, reQ_packQ]
  · rw [smul_cross3, cross3_neg, cross3_self]; module
  · rw [smul_dotProduct, dotProduct_neg, smul_eq_mul]
    linear_combination sph.factor_mul x
  · rw [cross3_smul, neg_cross3, cross3_self]; module
  · rw [dotProduct_smul, neg_dotProduct, smul_eq_mul]
    linear_combination sph.factor_mul x

lemma stereo_diff (v : V 3) :
    imQ (mulQ (fderiv ℝ (sph.param true) x v) (conjQ (sph.param true x))) =
      (sph.factor x ^ 2 / 2) • turn x v := by
  have snoc (v : V 3) (r : ℝ) : (Fin.snoc v r : V 4) = packQ v r := by
    funext i; fin_cases i <;> rfl
  rw [sph.fderiv_param, snoc, snoc, show sph.sign true = 1 from rfl]
  change imQ (mulQ
    (sph.factor x • packQ v 0 - (sph.factor x ^ 2 * (x ⬝ᵥ v)) • packQ x 1 : V 4)
    _) = _
  rw [mulQ_im, param_eq, turn_eq]
  simp only [sub_eq_add_neg, imQ_add, reQ_add, imQ_neg, reQ_neg, imQ_smul, reQ_smul,
    conjQ, imQ_packQ, reQ_packQ]
  rw [cross3_swap, neg_cross3, smul_cross3, cross3_add, cross3_neg, cross3_smul,
    cross3_smul, cross3_self]
  have h : sph.factor x ^ 2 / 2 * (1 + -(x ⬝ᵥ x)) =
      sph.factor x * (sph.factor x + -1) := by
    linear_combination -(sph.factor x / 2) * sph.factor_mul x
  conv_rhs => rw [smul_add, smul_smul, h]
  module

/-! ## Opposite charts -/

abbrev Strip := V 3 × V 3

open Ray

def face (b : Bool) (x : V 3) : S3 :=
  let q := (sph.stereo true).symm x
  if b then q else -q

variable (b : Bool) (u : ℝ)

def cell (u : ℝ) (z : Strip) : V 3 := (-u/2) • z.1

/-- Scaled stereographic chart. `true`: the north chart. -/
def send (z : Strip) : Point :=
  (face b (cell u z), turn (cell u z) z.2)

def launch (z : Strip) : Space := pack (send b u z)

-- Use denominator 1+facing to judge chart location

def front (x : Space) : ℝ :=
  sph.denom true (sph.sign b • x.1)

def site (x : Space) : V 3 :=
  sph.proj true (sph.sign b • x.1)

/-- Chart inverse. Debits one power of u Lipschitz. -/
def land (x : Space) : Strip :=
  ((-u/2)⁻¹ • site b x, (den (site b x) ^ 2)⁻¹ • turn (-site b x) x.2)

lemma face_val : (face b x).1 = sph.sign b • sph.param true x := by
  cases b
  · rw [show sph.sign false = -1 from rfl, neg_one_smul]; rfl
  · rw [show sph.sign true = 1 from rfl, one_smul]; rfl

variable (z : Strip)

lemma launch_fst :
    (launch b u z).1 = sph.sign b • sph.param true (cell u z) :=
  face_val _ _

lemma launch_face :
    sph.sign b • (launch b u z).1 = sph.param true (cell u z) := by
  rw [launch_fst, smul_smul, sph.sign_mul_self, one_smul]

lemma front_launch :
    front b (launch b u z) = sph.factor (cell u z) := by
  rw [front, launch_face, sph.denom_param]

lemma front_pos : 0 < front b (launch b u z) := by
  rw [front_launch]; exact sph.factor_pos _

lemma site_launch : site b (launch b u z) = cell u z := by
  rw [site, launch_face, sph.proj_param]

lemma front_eq (x : Space) : front b x = 1 + sph.sign b * reQ x.1 := by
  rw [front, sph.denom, show sph.sign true = 1 from rfl, one_mul]; rfl

lemma launch_unit : (launch b u z).1 ⬝ᵥ (launch b u z).1 = 1 :=
  (send b u z).1.2

lemma launch_ne : (launch b u z).1 ≠ 0 := by
  apply rad_eq_zero.not.mp
  rw [rad_eq_one.mpr (launch_unit ..)]
  exact one_ne_zero

lemma send_zero (p : V 3) : send true u (0, p) = (1, p) := by
  rw [send, cell]
  change (face true ((-u/2) • 0), turn _ p) = _
  rw [smul_zero, turn_zero]
  refine Prod.ext (Subtype.ext ?_) rfl
  change sph.param true 0 = oneQ
  rw [param_eq]
  norm_num [sph.factor, oneQ]

lemma rad_turn :
    rad (turn x p) = den x * rad p :=
  (sq_eq_sq₀ (rad_nonneg _) (mul_nonneg (den_pos x).le (rad_nonneg _))).mp (by
    rw [mul_pow, rad_sq, rad_sq, turn_dot])

lemma rad_launch :
    rad (launch b u z).2 = den (cell u z) * rad z.2 :=
  rad_turn ..

lemma send_smul (r : ℝ) :
    send b u (z.1, r • z.2) = ((send b u z).1, r • (send b u z).2) :=
  Prod.ext rfl (turn_smul ..)

lemma land_smul (a : Space) (r : ℝ) :
    land b u (a.1, r • a.2) = ((land b u a).1, r • (land b u a).2) := by
  refine Prod.ext rfl ?_
  change _ • turn (-site b a) (r • a.2) = _
  rw [turn_smul, smul_comm _ r]; rfl

variable {u}

lemma land_launch (hu : u ≠ 0) : land b u (launch b u z) = z := by
  rw [land, site_launch]
  change ((-u/2)⁻¹ • ((-u/2) • z.1), _ • turn _ (turn _ _)) = _
  rw [turn_turn, inv_smul_smul₀ (pow_ne_zero _ (den_pos _).ne'),
    inv_smul_smul₀ (div_ne_zero (neg_ne_zero.mpr hu) two_ne_zero)]

lemma launch_land (hu : u ≠ 0) {a : Space}
    (ha : a.1 ⬝ᵥ a.1 = 1) (hf : front b a ≠ 0) :
    launch b u (land b u a) = a := by
  have e : cell u (land b u a) = site b a :=
    smul_inv_smul₀ (div_ne_zero (neg_ne_zero.mpr hu) two_ne_zero) _
  apply Prod.ext
  · have hb : (sph.sign b • a.1) ⬝ᵥ (sph.sign b • a.1) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_smul, sph.sign_mul_self, one_smul, ha]
    rw [launch_fst, e, site, sph.param_proj true hb hf, smul_smul, sph.sign_mul_self,
      one_smul]
  · have t := turn_turn (-site b a) a.2
    rw [neg_neg, den_neg] at t
    change turn (cell u (land b u a)) (_ • turn _ _) = _
    rw [e, turn_smul, t, inv_smul_smul₀ (pow_ne_zero _ (den_pos _).ne')]

lemma send_land (hu : u ≠ 0) {a : Point} (hf : front b (pack a) ≠ 0) :
    send b u (land b u (pack a)) = a :=
  let e := launch_land b hu (a := pack a) a.1.2 hf
  Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun v : Space => v.2) e)

lemma left_momentum :
    S3.rotate (face b x)⁻¹ *ᵥ turn x p = turn (-x) p := by
  have e : mulQ (face b x)⁻¹.1 (packQ x 1) = sph.sign b • packQ (-x) 1 := by
    have h : mulQ (face b x).1 (packQ (-x) 1) = sph.sign b • packQ x 1 := by
      rw [face_val, smul_mulQ, (param_qprod x).1]
    have h' : packQ x 1 = sph.sign b • mulQ (face b x).1 (packQ (-x) 1) := by
      rw [h, smul_smul, sph.sign_mul_self, one_smul]
    rw [h', mulQ_smul, ← mulQ_assoc, S3.mulQ_inv_left, one_mulQ]
  rw [← imQ_packQ (turn x p) 0, ← S3.adj_im, turnQ, S3.adj]
  rw [inv_inv, ← mulQ_assoc, ← mulQ_assoc, e, mulQ_assoc _ (packQ (-x) 1), face_val,
      mulQ_smul (packQ (-x) 1), (param_qprod x).2, smul_mulQ, mulQ_smul,
      smul_mulQ, smul_smul, sph.sign_mul_self, one_smul]
  rw [turn, neg_neg]

variable (u)

lemma send_spin :
    (2 : ℝ)⁻¹ •
      ((send b u z).2 - S3.rotate (send b u z).1⁻¹ *ᵥ (send b u z).2) =
      -u • cross3 z.1 z.2 := by
  change _ • (turn (cell u z) _ - S3.rotate (face b _)⁻¹ *ᵥ turn (cell u z) _) = _
  rw [left_momentum, turn_eq, turn_eq, neg_cross3, neg_dotProduct, dotProduct_neg,
    neg_dotProduct, cell, smul_cross3]
  module

/-! ## Scale-independent smooth chart maps -/

/-- Smooth extension of u times `land`. -/
def recoup (a : Space) : Strip :=
  ((-2:ℝ) • site b a, u • (land b 1 a).2)

lemma launch_at_cell :
    launch b u z = launch b (-2) (cell u z, z.2) := by
  rw [launch, launch, send, send]
  simp only [cell, show (- -2 / 2 : ℝ) = 1 by norm_num, one_smul]

lemma recoup_eq (hu : u ≠ 0) (a : Space) :
    recoup b u a = u • land b u a := by
  refine Prod.ext ?_ rfl
  change (-2:ℝ) • site b a = u • ((-u/2)⁻¹ • site b a)
  rw [smul_smul]
  congr 1
  field_simp

open scoped FastInstances FastInstances.Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω} {e : E}

lemma cd_den {x : E → V 3} (hx : ContDiffAt ℝ k x e) :
    ContDiffAt ℝ k (fun y => den (x y)) e :=
  contDiffAt_const.add (hx.dotProduct hx)

lemma cd_turn {x p : E → V 3} (hx : ContDiffAt ℝ k x e) (hp : ContDiffAt ℝ k p e) :
    ContDiffAt ℝ k (fun y => turn (x y) (p y)) e := by
  simp_rw [turn_eq]
  exact (((contDiffAt_const.sub (hx.dotProduct hx)).smul hp).add
    ((contDiffAt_const (c := (2:ℝ))).smul (((hx.dotProduct hp).smul hx).add
      (cross_bilin.contDiffAt_comp hx hp))))

lemma continuous_front : Continuous (front b) := by
  rw [show front b = _ from funext (front_eq b)]
  exact continuous_const.add (continuous_const.mul
    ((continuous_apply (3 : Fin 4)).comp continuous_fst))

lemma cd_site {a : Space} (h : front b a ≠ 0) :
    ContDiffAt ℝ k (site b) a :=
  (sph.contDiffAt_proj true _ h).comp (f := fun x => sph.sign b • x.1) a
    ((contDiffAt_const (c := sph.sign b)).smul contDiffAt_fst)

lemma cd_launch : ContDiff ℝ k (launch b u) := by
  have h : ContDiff ℝ k (cell u) := (contDiff_const (c := -u/2)).smul contDiff_fst
  rw [contDiff_iff_contDiffAt]
  intro z
  have hq : ContDiffAt ℝ k (fun v => (launch b u v).1) z := by
    simp_rw [launch_fst]
    exact ((contDiff_const (c := sph.sign b)).smul
      ((sph.contDiff_param true _).comp h)).contDiffAt
  exact hq.prodMk (cd_turn h.contDiffAt contDiffAt_snd)

lemma diff_launch : Differentiable ℝ (launch b u) :=
  (cd_launch b u).differentiable one_ne_zero

lemma cd_land {a : Space} (h : front b a ≠ 0) :
    ContDiffAt ℝ k (land b u) a :=
  let hs := cd_site b (k := k) h
  ((contDiffAt_const (c := (-u/2)⁻¹)).smul hs).prodMk
    ((((cd_den hs).pow 2).inv (pow_ne_zero _ (den_pos _).ne')).smul
      (cd_turn hs.neg contDiffAt_snd))

lemma diff_land {a : Space} (h : front b a ≠ 0) :
    DifferentiableAt ℝ (land b u) a :=
  (cd_land b u h).differentiableAt one_ne_zero

lemma cd_recoup {a : Space} (h : front b a ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry (recoup b)) (u, a) :=
  ((contDiffAt_const (c := (-2:ℝ))).smul
    ((cd_site b h).comp (f := Prod.snd) (u, a) contDiffAt_snd)).prodMk
    (contDiffAt_fst.smul
      (((cd_land b 1 h).comp (f := Prod.snd) (u, a) contDiffAt_snd).snd))

/-! ## Pullback of the tautological form -/

variable (v w : Strip)

lemma tan_cell : HasTan z v (cell u) (cell u v) := by
  unfold cell
  simpa only [zero_smul, zero_add] using
    (HasTan.const z v (-u/2)).smul (HasTan.id z v).fst

lemma Dlaunch_fst :
    (fderiv ℝ (launch b u) z v).1 =
      sph.sign b • fderiv ℝ (sph.param true) (cell u z) (cell u v) := by
  have h := (tan_cell u z v).comp
    (.of_diff ((sph.contDiff_param true 1).differentiable one_ne_zero _))
  have t := (HasTan.const z v (sph.sign b)).smul h
  rw [zero_smul, zero_add] at t
  exact tan_eq (HasTan.of_diff (diff_launch b u z)).fst t
    (.of_forall fun _ => launch_fst ..)

lemma taut_launch :
    taut (launch b u z) (fderiv ℝ (launch b u) z v) = -u * (z.2 ⬝ᵥ v.1) := by
  rw [taut, coframe, launch_unit, inv_one, one_smul, Dlaunch_fst, launch_fst,
    conjQ_smul, smul_mulQ, mulQ_smul, smul_smul, sph.sign_mul_self, one_smul,
    stereo_diff, dotProduct_smul]
  change _ * (turn (cell u z) _ ⬝ᵥ _) = _
  rw [turn_dot, show cell u v = _ • v.1 from rfl, dotProduct_smul, smul_eq_mul]
  generalize cell u z = x
  change (2 / den x) ^ 2 / 2 * _ = _
  have := den_pos x
  field_simp

lemma dtaut_launch :
    dtaut (launch b u z) (fderiv ℝ (launch b u) z v) (fderiv ℝ (launch b u) z w) =
      -u * (v.2 ⬝ᵥ w.1) - -u * (w.2 ⬝ᵥ v.1) := by
  let L : Strip →L[ℝ] Strip →L[ℝ] ℝ :=
    -u • isBoundedBilinearMap_dotProduct.toContinuousLinearMap.bilinearComp
      (ContinuousLinearMap.snd ℝ (V 3) (V 3))
      (ContinuousLinearMap.fst ℝ (V 3) (V 3))
  have h := pull_alt (x := z) (cd_launch b u).contDiffAt
    (diff_taut (launch_ne b u z)) L.differentiableAt
    (.of_forall fun _ w => taut_launch _ _ _ w) v w
  rw [alt_taut (launch_ne b u z), alt_apply, L.fderiv] at h
  exact h

lemma Dlaunch_surj {u : ℝ} (hu : u ≠ 0) {t : Space} (ht : t.1 ⬝ᵥ (launch b u z).1 = 0) :
    fderiv ℝ (launch b u) z (fderiv ℝ (land b u) (launch b u z) t) = t := by
  let a := launch b u z
  have ha : normalize a = a := congrArg pack (unpack_pack _)
  have ht' : HasTan a t normalize t := by
    have h := tan_normalize (launch_ne b u z) t
    rw [fderiv_dir (launch_ne b u z)] at h
    have e := rad_eq_one.mpr (launch_unit b u z)
    rw [dir_eq e, dotProduct_comm, ht, zero_smul, sub_zero, e, inv_one, one_smul] at h
    exact h
  have hl : HasTan a t (fun x => land b u (normalize x))
      (fderiv ℝ (land b u) a t) := by
    exact ht'.comp (by rw [ha]; exact .of_diff (diff_land _ _ (front_pos ..).ne'))
  have e : land b u (normalize a) = z := by rw [ha]; exact land_launch b z hu
  apply tan_eq (hl.comp (g := launch b u) ?_) ht'
  · have he : ContinuousAt (front b ∘ normalize) a :=
      (continuous_front b).continuousAt.comp ht'.diff.continuousAt
    exact (he.eventually_ne (by rw [Function.comp_apply, ha]; exact (front_pos ..).ne')).mono
      fun x hx => launch_land b hu (unpack x).1.2 hx
  · rw [e]; exact .of_diff (diff_launch ..)

/-! ## Hamiltonian in chart coordinates -/

def gx (f : Strip → ℝ) (z : Strip) (i : Fin 3) : ℝ :=
  fderiv ℝ f z (Pi.single i 1, 0)

def gp (f : Strip → ℝ) (z : Strip) (i : Fin 3) : ℝ :=
  fderiv ℝ f z (0, Pi.single i 1)

/-- Chart velocity in a step against the motion generated by delay. -/
def run (f : Strip → ℝ) (z : Strip) : Strip :=
  (-gp f z, gx f z)

variable {u}

/-- Suppose `t` is the velocity generated by action `f` in the
motion convention. Here `f` is in chart coordinates. -/
lemma run_land (hu : u ≠ 0) {f : Strip → ℝ} {t : Space}
    (ht : t.1 ⬝ᵥ (launch b u z).1 = 0)
    (gen : ∀ v : Strip, fderiv ℝ f z v =
      dtaut (launch b u z) t (fderiv ℝ (launch b u) z v)) :
    run f z = -u • fderiv ℝ (land b u) (launch b u z) t := by
  conv at gen => intro v; rhs; arg 2; rw [← Dlaunch_surj b z hu ht]
  simp_rw [dtaut_launch] at gen
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change -(gp f z i) = _
    rw [gp, gen, dotProduct_zero, mul_zero, single_dotProduct, one_mul,
      zero_sub, neg_neg]
    rfl
  · change gx f z i = _
    rw [gx, gen, zero_dotProduct, mul_zero, sub_zero, dotProduct_single, mul_one]
    rfl

lemma run_chart (hu : u ≠ 0) {F : Point → ℝ} (r : ℝ)
    (hf : DifferentiableAt ℝ (F ∘ unpack) (launch b u z)) :
    run (fun w => r * F (send b u w)) z =
      fderiv ℝ (recoup b u) (launch b u z) (r • vector (F ∘ unpack) (launch b u z)) := by
  have he := euler_q (F ∘ unpack) hf (fun s hs => by
    change F (unit (s • _), _) = _
    rw [unit_smul hs]; rfl)
  rw [run_land b z hu (t := (-r) • vector (F ∘ unpack) (launch b u z))]
  · rw [neg_smul r, map_neg, smul_neg, neg_smul, neg_neg]
    rw [show recoup b u = u • land b u from funext (recoup_eq b u hu),
      fderiv_const_smul (diff_land b u (front_pos ..).ne')]
    rfl
  · rw [Prod.smul_fst, smul_dotProduct, vector_radial, smul_zero]
  · intro v
    have e (w) : send b u w = unpack (launch b u w) := (unpack_pack _).symm
    simp_rw [e]
    change fderiv ℝ (fun w => r * ((F ∘ unpack) ∘ launch b u) w) z v = _
    rw [fderiv_const_mul (hf.comp _ (diff_launch ..)), fderiv_comp _ hf (diff_launch ..)]
    rw [← alt_taut (launch_ne b u z), map_smul]
    rw [smul_apply, ContinuousLinearMap.comp_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    rw [alt_taut (launch_ne b u z), dtaut_swap,
      dtaut_vector _ (launch_ne b u z) he, neg_mul_neg]

/-! ## At the north mark -/

lemma launch_zero (p : V 3) : launch true u (0, p) = (oneQ, p) := by
  rw [launch, send_zero]; rfl

lemma front_one (p : V 3) : front true (oneQ, p) = 2 := by
  rw [front_eq]
  norm_num [sph.sign, oneQ]

lemma site_true (a : Space) :
    site true a = (front true a)⁻¹ • imQ a.1 := by
  rw [site, front, show sph.sign true = 1 from rfl, one_smul]
  rfl

lemma site_one (p : V 3) : site true (oneQ, p) = 0 := by
  rw [site_true, oneQ, imQ_packQ, smul_zero]

lemma tan_site_one (p : V 3) (v : Space) :
    HasTan (oneQ, p) v (site true) ((2:ℝ)⁻¹ • imQ v.1) := by
  rw [funext site_true]
  have hf : DifferentiableAt ℝ (front true) (oneQ, p) := by
    rw [funext (front_eq true)]
    unfold reQ
    fun_prop
  have hi : HasTan (oneQ, p) v (fun x => imQ x.1) (imQ v.1) :=
    (HasTan.id _ _).fst.clm imL
  have h := ((HasTan.of_diff hf).inv (by rw [front_one]; norm_num)).smul hi
  rw [front_one] at h
  simpa only [oneQ, imQ_packQ, smul_zero, zero_add] using h

lemma tan_cross {x p : E → V 3} {v : E} {a d : V 3}
    (hx : HasTan e v x a) (hp : HasTan e v p d) :
    HasTan e v (fun y => cross3 (x y) (p y)) (cross3 a (p e) + cross3 (x e) d) :=
  hx.bilinear cross_bilin hp

lemma Drecoup_one (p : V 3) (v : Space) :
    fderiv ℝ (recoup true u) (oneQ, p) v =
      (-imQ v.1, u • (v.2 - cross3 (imQ v.1) p)) := by
  rw [show recoup true u = fun a =>
    ((-2:ℝ) • site true a,
     u • ( (den (site true a) ^ 2)⁻¹ • turn (-site true a) a.2)) from rfl]
  simp_rw [turn_eq, den]
  tangent_deriv [tan_cross, tan_site_one]
  · have h0 (x : V 3) : cross3 0 x = 0 := by
      simpa only [zero_smul] using smul_cross3 x x 0
    simp only [site_one, neg_zero, zero_dotProduct, dotProduct_zero, add_zero, zero_add,
      sub_zero, mul_zero, one_pow, inv_one, zero_smul, smul_zero, one_smul, h0, neg_cross3,
      smul_cross3]
    congr 1 <;> module
  · exact pow_ne_zero _ (den_pos _).ne'

/-! ## Homogeneity -/

def loft (r : ℝ) (z : Strip) : Strip := (z.1, r • z.2)

/-- Positive homogeneity for nonzero momenta. -/
def Degree (f : Strip → ℝ) : Prop :=
  ∀ ⦃z : Strip⦄, z.2 ≠ 0 → ∀ ⦃r : ℝ⦄, 0 < r → f (loft r z) = r * f z

structure Hamilton (f : Strip → ℝ) : Prop where
  diff : ∀ ⦃z : Strip⦄, z.2 ≠ 0 → DifferentiableAt ℝ f z
  degree : Degree f

lemma loft_add (r : ℝ) : loft r (z + v) = loft r z + loft r v :=
  Prod.ext rfl (smul_add ..)

lemma loft_smul (r s : ℝ) : loft r (s • z) = s • loft r z :=
  Prod.ext rfl (smul_comm ..)

lemma tan_loft (r : ℝ) : HasTan z v (loft r) (loft r v) := by
  unfold loft
  tangent_deriv
  rw [zero_smul, zero_add]

variable {z v w} {f g : Strip → ℝ} {r : ℝ}

lemma loft_ne (h : z.2 ≠ 0) (hr : 0 < r) : (loft r z).2 ≠ 0 :=
  smul_ne_zero hr.ne' h

lemma Hamilton.deriv_loft (hf : Hamilton f) (hz : z.2 ≠ 0) (hr : 0 < r) (v : Strip) :
    fderiv ℝ f (loft r z) (loft r v) = r * fderiv ℝ f z v := by
  have h := (HasTan.const z v r).mul (.of_diff (hf.diff hz))
  rw [zero_mul, zero_add] at h
  exact tan_eq ((tan_loft z v r).comp (.of_diff (hf.diff (loft_ne hz hr)))) h
    ((continuousAt_snd.eventually_ne hz).mono fun _ h => hf.degree h hr)

lemma Hamilton.run_loft (hf : Hamilton f) (hz : z.2 ≠ 0) (hr : 0 < r) :
    run f (loft r z) = loft r (run f z) := by
  refine Prod.ext (congrArg Neg.neg (funext fun i => ?_)) (funext fun i => ?_)
  · have e (p : V 3) : loft r (0, p) = r • (0, p) := Prod.ext (smul_zero ..).symm rfl
    have h := hf.deriv_loft hz hr (0, Pi.single i 1)
    rw [e, map_smul] at h
    exact mul_left_cancel₀ hr.ne' h
  · have e (p : V 3) : loft r (p, 0) = (p, 0) := Prod.ext rfl (smul_zero ..)
    have h := hf.deriv_loft hz hr (Pi.single i 1, 0)
    rw [e] at h
    exact h

lemma D_of_run (f : Strip → ℝ) (z v : Strip) :
    fderiv ℝ f z v = (run f z).2 ⬝ᵥ v.1 - (run f z).1 ⬝ᵥ v.2 := by
  have h (f : V 3 →L[ℝ] ℝ) (v : V 3) :
      (fun i => f (Pi.single i 1)) ⬝ᵥ v = f v :=
    congrFun (mulVec_of_cols (fun x (_ : Fin 1) => f x)
      (fun x y => funext fun _ => map_add f x y)
      (fun r x => funext fun _ => map_smul f r x) v) 0
  have hl : gx f z ⬝ᵥ v.1 = fderiv ℝ f z (v.1, 0) :=
    h ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ _ _)) _
  have hr : gp f z ⬝ᵥ v.2 = fderiv ℝ f z (0, v.2) :=
    h ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ _ _)) _
  change _ = gx f z ⬝ᵥ v.1 - (-gp f z) ⬝ᵥ v.2
  rw [neg_dotProduct, hl, hr, sub_neg_eq_add, ← map_add,
    Prod.mk_add_mk, zero_add, add_zero]

/-! ## Dini estimate -/

structure Falls (r : ℝ) (f : Strip → ℝ) (z v : Strip) : Prop where
  cont : ContinuousAt f z
  falls : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (z + t • v) ≤ Real.exp (r * t) * f z

lemma right_line : Tendsto (fun t : ℝ => z + t • v) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  have hi : Tendsto (fun t=>t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [zero_smul, add_zero] using
    (tendsto_const_nhds (x := z)).add (hi.smul
      (tendsto_const_nhds (x := v)))

namespace Falls

lemma congr (h : Falls r f z v) (he : g =ᶠ[𝓝 z] f) : Falls r g z v where
  cont := h.cont.congr he.symm
  falls := by
    filter_upwards [h.falls, right_line.eventually he] with t ht e
    rw [he.eq_of_nhds, e]; exact ht

lemma of_deriv (hf : DifferentiableAt ℝ f z)
    (h : fderiv ℝ f z v < r * f z) : Falls r f z v := by
  refine ⟨hf.continuousAt, ?_⟩
  have ha : HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => z + t • v) 0 ?_ ?_
    · rw [zero_smul, add_zero]; exact hf.hasFDerivAt
    · simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hb : HasDerivAt (fun t => Real.exp (r * t) * f z) (r * f z) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul r).exp.mul_const (f z))
  filter_upwards [ha.tendsto_slope_zero_right.eventually_lt hb.tendsto_slope_zero_right h,
    self_mem_nhdsWithin] with t ht ht'
  rw [smul_eq_mul, smul_eq_mul, zero_smul, add_zero, zero_add, mul_zero, Real.exp_zero,
      one_mul, mul_lt_mul_iff_right₀ (inv_pos.mpr ht'), sub_lt_sub_iff_right] at ht
  exact ht.le

lemma mul {a : ℝ} (ha : 0 ≤ a) (hf : Falls r f z v) :
    Falls r (fun x => a * f x) z v :=
  ⟨continuousAt_const.mul hf.cont, hf.falls.mono fun _ h =>
    (mul_le_mul_of_nonneg_left h ha).trans_eq (mul_left_comm ..)⟩

lemma min_left (he : f z ≤ g z) (hf : Falls r f z v) (cg : ContinuousAt g z) :
    Falls r (fun x => min (f x) (g x)) z v :=
  ⟨hf.cont.min cg, hf.falls.mono fun _ h => by
    rw [min_eq_left he]; exact min_le_of_left_le h⟩

lemma min_right (he : g z ≤ f z) (cf : ContinuousAt f z) (hg : Falls r g z v) :
    Falls r (fun x => min (f x) (g x)) z v := by
  simpa only [min_comm] using min_left he hg cf

lemma max (cf : ContinuousAt f z) (cg : ContinuousAt g z)
    (hf : f z = max (f z) (g z) → Falls r f z v)
    (hg : g z = max (f z) (g z) → Falls r g z v) :
    Falls r (fun x => max (f x) (g x)) z v := by
  rcases lt_trichotomy (f z) (g z) with hl|he|hl
  · refine (hg (max_eq_right hl.le).symm).congr ?_
    exact (cf.eventually_lt cg hl).mono fun _ h => max_eq_right h.le
  · have a := hf (max_eq_left he.ge).symm
    have d := hg (max_eq_right he.le).symm
    refine ⟨cf.max cg, ?_⟩
    filter_upwards [a.falls, d.falls] with t ht ht'
    rw [max_eq_right he.le]
    exact max_le (ht.trans_eq (by rw [he])) ht'
  · refine (hf (max_eq_left hl.le).symm).congr ?_
    exact (cg.eventually_lt cf hl).mono fun _ h => max_eq_left h.le

lemma extend {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t ∈ Icc 0 s, Falls r f (z + t • v) v) :
    f (z + s • v) ≤ Real.exp (r * s) * f z := by
  let q := {t | f (z + t • v) ≤ Real.exp (r * t) * f z}
  have hc : IsClosed (q ∩ Icc 0 s) := by
    rw [inter_comm]
    change IsClosed {t | t ∈ Icc 0 s ∧ f (z + t • v) ≤ Real.exp (r * t) * f z}
    apply isClosed_Icc.isClosed_le
    · intro t ht
      exact ((h t ht).cont.comp (f := fun t => z+t • v) (by fun_prop)).continuousWithinAt
    · fun_prop
  apply hc.Icc_subset_of_forall_mem_nhdsWithin (by simp [q]) _ ⟨hs, le_rfl⟩
  rintro t ⟨hq, ht⟩
  have ht' : Tendsto (fun y => y - t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, mem_of_superset self_mem_nhdsWithin fun y h => show 0 < y-t from sub_pos.mpr h⟩
    simpa using
      (show Tendsto id (𝓝[>] t) (𝓝 t) from tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t
  filter_upwards [ht'.eventually (h t (Ico_subset_Icc_self ht)).falls] with y hy
  rw [add_assoc, ← add_smul, add_sub_cancel] at hy
  exact (hy.trans (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le)).trans_eq
    (by rw [← mul_assoc, ← Real.exp_add, mul_sub, sub_add_cancel])

lemma of_loft {a : ℝ} (hf : Degree f) (hz : z.2 ≠ 0) (ha : 0 < a)
    (h : Falls r f (loft a z) (loft a v)) : Falls r f z v := by
  have g : Falls r (fun z => f (loft a z)) z v := by
    refine ⟨h.cont.comp (tan_loft z v a).diff.continuousAt,
      h.falls.mono fun _ h => by rwa [loft_add, loft_smul]⟩
  refine (g.mul (inv_nonneg.mpr ha.le)).congr ?_
  exact (continuousAt_snd.eventually_ne hz).mono fun _ hy => by
    dsimp only
    rw [hf hy ha, inv_mul_cancel_left₀ ha.ne']

/-- Modulus leaf criterion. -/
lemma scaled_abs {a : ℝ} (ha : 0 ≤ a)
    (hf : DifferentiableAt ℝ f z) (h : |fderiv ℝ f z v| < r * |f z|) :
    Falls r (fun z => a * |f z|) z v := by
  refine mul ha (max hf.continuousAt hf.continuousAt.neg ?_ ?_)
  · intro he
    refine of_deriv hf ((le_abs_self _).trans_lt ?_)
    exact h.trans_eq (congrArg (r * ·) he.symm)
  · intro he
    refine of_deriv hf.neg ?_
    rw [fderiv_fun_neg]
    exact (neg_le_abs _).trans_lt (h.trans_eq (congrArg (r * ·) he.symm))

end Falls

/-! ## Weight ingredients -/

def energy (u : ℝ) (z : Strip) : ℝ :=
  den (cell u z) * rad z.2

def flux (z : Strip) : ℝ :=
  cross3 z.1 z.2 2

def merit (g : Strip → ℝ) (z : Strip) : ℝ :=
  rad z.2 * Real.exp (g (z.1, dir z.2))

lemma energy_loft (u : ℝ) (z : Strip) (r : ℝ) :
    energy u (loft r z) = |r| * energy u z := by
  change den (cell u z) * rad (r • z.2) = _
  rw [rad_smul, mul_left_comm]; rfl

lemma flux_loft (z : Strip) (r : ℝ) :
    flux (loft r z) = r * flux z := by
  change cross3 z.1 (r • z.2) 2 = _
  rw [cross3_smul]; rfl

lemma merit_degree : Degree (merit g) := by
  intro z _ r hr
  have e : dir (r • z.2) = dir z.2 := by
    rw [dir, rad_smul, abs_of_pos hr, mul_inv_rev, mul_smul,
      inv_smul_smul₀ hr.ne']; rfl
  change rad (r • z.2) * Real.exp (g (z.1, dir (r • z.2))) = _
  rw [rad_smul, abs_of_pos hr, e, mul_assoc]; rfl

lemma tan_flux (z v : Strip) :
    HasTan z v flux (cross3 v.1 z.2 2 + cross3 z.1 v.2 2) :=
  (tan_cross (HasTan.id _ _).fst (HasTan.id _ _).snd).eval 2

lemma diff_flux (z : Strip) : DifferentiableAt ℝ flux z :=
  (tan_flux z 0).diff

lemma tan_weight (v : Strip) (hz : z.2 ≠ 0) :
    HasTan z v (fun z => rad z.2) (dir z.2 ⬝ᵥ v.2) :=
  (HasTan.id _ _).snd.comp ⟨(contDiffAt_rad hz).differentiableAt one_ne_zero, fderiv_rad hz _⟩

lemma tan_energy (u : ℝ) (v : Strip) (hz : z.2 ≠ 0) :
    HasTan z v (energy u)
      (-u * (cell u z ⬝ᵥ v.1) * rad z.2 + den (cell u z) * (dir z.2 ⬝ᵥ v.2)) := by
  refine HasTan.mul ?_ (tan_weight v hz)
  have h := tan_cell u z v
  have t := (HasTan.const _ _ 1).add (h.dot h)
  rw [zero_add, dotProduct_comm (cell u v), show cell u v = _ • v.1 from rfl,
    dotProduct_smul, smul_eq_mul,
    show ∀ a : ℝ, -u/2*a + -u/2*a = -u*a by intros;ring] at t
  exact t

lemma cd_merit (hg : ContDiff ℝ k g) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ k (merit g) z :=
  ((contDiffAt_rad hz).comp z contDiffAt_snd).mul
    (hg.contDiffAt.comp z
      (contDiffAt_fst.prodMk ((contDiffAt_dir hz).comp z contDiffAt_snd))).exp

lemma D_merit (hg : ContDiff ℝ 1 g) (hz : rad z.2 = 1) (v : Strip) :
    fderiv ℝ (merit g) z v =
      (z.2 ⬝ᵥ v.2 + fderiv ℝ g z (v.1, v.2 - (z.2 ⬝ᵥ v.2) • z.2)) * merit g z := by
  have hn : z.2 ≠ 0 := rad_eq_zero.not.mp (hz.symm ▸ one_ne_zero)
  have e := dir_eq hz
  have hi := HasTan.id z v
  have t := tan_weight v hn
  have td := hi.fst.prod (hi.snd.comp (.of_diff (differentiableAt_dir hn)))
  have h := (t.mul (td.comp (.of_diff (hg.differentiable one_ne_zero _))).exp).eq
  rw [fderiv_dir hn, hz, inv_one, one_smul, e, Prod.mk.eta] at h
  unfold merit
  rw [h, e, hz, Prod.mk.eta]
  ring

/-! ## Two approximate integrals and a classical merit -/

/-- Blindness test. Inside we only need the axial estimate, not
boundedness of Hamiltonian gradients. -/
def blind (R : ℝ) (z : Strip) : ℝ :=
  min (2 * R - rad z.1) (|flux z| - (2*R)⁻¹ * rad z.2)

lemma continuous_blind (R : ℝ) : Continuous (blind R) :=
  let hc : Continuous flux := continuous_iff_continuousAt.mpr
    fun z => (diff_flux z).continuousAt
  (continuous_const.sub (continuous_rad.comp continuous_fst)).min
    (hc.abs.sub (continuous_const.mul (continuous_rad.comp continuous_snd)))

lemma blind_loft (R : ℝ) (z : Strip) (hr : 0 < r) :
    0 < blind R (loft r z) ↔ 0 < blind R z := by
  rw [blind, lt_min_iff, flux_loft, abs_mul]
  change (_ ∧ 0 < _ - _ * rad (r • z.2)) ↔ _
  rw [rad_smul, abs_of_pos hr, mul_left_comm (2 * R)⁻¹ r, ← mul_sub,
    mul_pos_iff_of_pos_left hr, blind, lt_min_iff]
  rfl

structure Lens where
  D : Strip → ℝ
  g : Strip → ℝ
  u : ℝ
  R : ℝ
  B : ℝ

/-- Coefficients multiplying |reference delay|, |axial momentum|,
and energy (saturation threshold), respectively. -/
structure Dial where
  a : ℝ
  k : ℝ
  c : ℝ

namespace Lens

variable (l : Lens) (d : Dial)

def middle (z : Strip) : ℝ :=
  if 0 < blind l.R z then d.k * |flux z|
  else max (merit l.g z) (max (d.a * |l.D z|) (d.k * |flux z|))

def wt (z : Strip) : ℝ :=
  if rad z.1 ≤ l.B then min (d.c * energy l.u z) (l.middle d z)
  else d.c * energy l.u z

def side (x : Space) : Bool :=
  decide (0 ≤ reQ x.1)

def shield (x : Point) : ℝ :=
  l.wt d (land (side (pack x)) l.u (pack x))

structure Ready (m : ℝ) : Prop where
  book : Hamilton l.D
  smooth : ContDiff ℝ 1 l.g
  floor : ∀ z, m ≤ Real.exp (l.g z)
  m_pos : 0 < m
  c_big : m ≤ d.c
  a_pos : 0 < d.a
  R_pos : 0 < l.R
  k_big : (2*l.R) * m ≤ d.k
  u_pos : 0 < l.u
  cutoff : l.u * l.B ≤ 1

namespace Ready

variable {l : Lens} {d : Dial} {m : ℝ} (h : l.Ready d m)
include h

lemma c_pos : 0 < d.c := h.m_pos.trans_le h.c_big

lemma k_pos : 0 < d.k :=
  (mul_pos (mul_pos (by norm_num) h.R_pos) h.m_pos).trans_le h.k_big

lemma middle_degree : Degree (l.middle d) := by
  intro z hz r hr
  simp only [middle, blind_loft _ _ hr]
  rw [flux_loft, abs_mul, abs_of_pos hr,
    mul_left_comm d.k r]
  split
  · rfl
  · rw [merit_degree hz hr, h.book.degree hz hr, abs_mul, abs_of_pos hr,
        mul_left_comm d.a r, mul_max_of_nonneg _ _ hr.le, mul_max_of_nonneg _ _ hr.le]

lemma degree : Degree (l.wt d) := by
  intro z hz r hr
  simp only [wt, show (loft r z).1 = z.1 from rfl]
  rw [h.middle_degree hz hr, energy_loft, abs_of_pos hr, mul_left_comm d.c r,
    ← mul_min_of_nonneg _ _ hr.le]
  split <;> rfl

lemma middle_floor (z : Strip) : m * rad z.2 ≤ l.middle d z := by
  rw [middle]
  split
  case isTrue he =>
    have hJ := sub_pos.mp (lt_min_iff.mp he).2
    have hR : (0:ℝ) < 2*l.R := mul_pos (by norm_num) h.R_pos
    rw [inv_mul_lt_iff₀ hR] at hJ
    calc
      _ ≤ m * (2*l.R * |flux z|) := mul_le_mul_of_nonneg_left hJ.le h.m_pos.le
      _ = 2*l.R * m * |flux z| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.k_big (abs_nonneg _)
  · apply le_max_of_le_left
    rw [merit, mul_comm]
    exact mul_le_mul_of_nonneg_left (h.floor _) (rad_nonneg _)

lemma den_cut {z : Strip} (hz : rad z.1 ≤ l.B) :
    den (cell l.u z) ≤ 5 / 4 := by
  have ht : rad (cell l.u z) ≤ 1/2 := by
    rw [cell, rad_smul, abs_div, abs_neg, abs_of_pos h.u_pos,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [(mul_le_mul_of_nonneg_left hz h.u_pos.le).trans h.cutoff]
  rw [den, ← rad_sq]
  linarith [pow_le_pow_left₀ (rad_nonneg _) ht 2]

lemma front_cut (b : Bool) {z : Strip} (hz : rad z.1 ≤ l.B) :
    3 / 2 < front b (launch b l.u z) := by
  rw [front_launch]
  change 3/2 < 2 / den (cell l.u z)
  rw [lt_div_iff₀ (den_pos _)]
  linarith [h.den_cut hz]

lemma wt_floor (z : Strip) : (m/2) * energy l.u z ≤ l.wt d z := by
  have low : (m/2) * energy l.u z ≤ d.c * energy l.u z :=
    mul_le_mul_of_nonneg_right (le_trans (half_le_self h.m_pos.le) h.c_big)
      (mul_nonneg (den_pos _).le (rad_nonneg _))
  rw [wt]
  split
  · rename_i hz
    refine le_min low (le_trans ?_ (h.middle_floor z))
    rw [energy, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (rad_nonneg _)
    have e : den (cell l.u z) ≤ 2 := le_trans (h.den_cut hz) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left e h.m_pos.le]
  · exact low

omit h in
lemma side_front (a : Space) : 1 ≤ front (side a) a := by
  rw [front_eq, side, sph.sign]
  by_cases hp : 0 ≤ reQ a.1 <;> simp [hp]
  exact le_of_not_ge hp

lemma wt_center (a : Point) (b : Bool) (hf : 1/2 ≤ front b (pack a))
    (hf' : front b (pack a) ≤ 3/2) :
    l.wt d (land b l.u (pack a)) = d.c * rad a.2 := by
  let z := land b l.u (pack a)
  have e : launch b l.u z = pack a := launch_land b h.u_pos.ne' a.1.2 (by linarith)
  have far : ¬rad z.1 ≤ l.B := by
    intro hz
    rw [← e] at hf'
    exact (h.front_cut b hz).not_ge hf'
  change l.wt d z = d.c * rad (pack a).2
  rw [wt, ite_eq_right far]
  exact congrArg (d.c * ·)
    ((rad_launch b l.u z).symm.trans (congrArg (rad ∘ Prod.snd) e))

lemma shield_eq (a : Point) (b : Bool) (hf : 1/2 ≤ front b (pack a)) :
    l.shield d a = l.wt d (land b l.u (pack a)) := by
  unfold shield
  have he := side_front (pack a)
  by_cases hb : side (pack a) = b
  · rw [hb]
  have s : front (side (pack a)) (pack a) + front b (pack a) = 2 := by
    rw [front_eq, front_eq]
    revert hb
    cases b <;> cases side (pack a) <;> simp [sph.sign] <;> ring
  rw [h.wt_center _ _ hf (by linarith),
    h.wt_center _ _ (by linarith) (by linarith)]

lemma shield_bounds (a : Point) :
    l.shield d a ∈ Icc ((m/2) * rad a.2) (d.c * rad a.2) := by
  let b := side (pack a)
  let z := land b l.u (pack a)
  have e := launch_land b h.u_pos.ne' (a := pack a) a.1.2
    (one_pos.trans_le (side_front _)).ne'
  have er : rad a.2 = energy l.u z :=
    (congrArg (rad ∘ Prod.snd) e.symm).trans (rad_launch ..)
  rw [er]
  exact ⟨h.wt_floor z, show l.wt d z ≤ _ by rw [wt]; split; exact min_le_left ..; exact le_rfl⟩

lemma wt_zero {z : Strip} (hz : z.2 = 0) : l.wt d z = 0 := by
  have e : energy l.u z = 0 := by rw [energy, hz, rad_zero, mul_zero]
  refine le_antisymm ?_ (by simpa only [e, mul_zero] using h.wt_floor z)
  rw [wt, e, mul_zero]
  split
  · exact min_le_left ..
  · exact le_rfl

lemma wt_smul (z : Strip) (hr : 0 ≤ r) :
    l.wt d (loft r z) = r * l.wt d z := by
  rcases hr.eq_or_lt with e|e
  · subst r
    rw [zero_mul]
    exact h.wt_zero (zero_smul ..)
  by_cases hz : z.2 = 0
  · rw [h.wt_zero hz, mul_zero]
    exact h.wt_zero (by rw [loft]; simp only [hz, smul_zero])
  exact h.degree hz e

lemma shield_smul (a : Point) (hr : 0 ≤ r) :
    l.shield d (a.1, r • a.2) = r * l.shield d a := by
  let b := side (pack a)
  change l.wt d (land b l.u ((pack a).1, r • (pack a).2)) = _
  rw [land_smul]
  exact h.wt_smul _ hr

/-! ## Sufficient pointwise rate tests -/

lemma near (hr : 0 < r) (hz : rad z.2 = 1)
    (hb : rad z.1 < l.B)
    (gap : blind l.R z = 0 →
      max (merit l.g z) (d.a * |l.D z|) < d.k * |flux z|)
    (he : d.c ≤ l.middle d z →
      fderiv ℝ (energy l.u) z v < r)
    (hj : d.k * |fderiv ℝ flux z v| < r * m)
    (hd : blind l.R z ≤ 0 → d.a * |fderiv ℝ l.D z v| < r * m)
    (hg : blind l.R z ≤ 0 → d.a * |l.D z| ≤ merit l.g z → d.k * |flux z| ≤ merit l.g z →
      fderiv ℝ (merit l.g) z v < r * merit l.g z) :
    Falls r (l.wt d) z v := by
  have hn : z.2 ≠ 0 := rad_eq_zero.not.mp (hz.symm ▸ one_ne_zero)
  have hdiff := h.book.diff hn
  have hm := (cd_merit h.smooth hn).differentiableAt one_ne_zero
  let D := fun z => d.a * |l.D z|
  let J := fun z => d.k * |flux z|
  let G := merit l.g
  let F := fun z => max (G z) (max (D z) (J z))
  have dc : ContinuousAt D z := continuousAt_const.mul hdiff.continuousAt.abs
  have jc : ContinuousAt J z := continuousAt_const.mul (diff_flux z).continuousAt.abs
  have hl : m ≤ l.middle d z := by simpa only [hz, mul_one] using h.middle_floor z
  have fj (e : l.middle d z = J z) : Falls r J z v := by
    refine Falls.scaled_abs h.k_pos.le (diff_flux z)
      ((mul_lt_mul_iff_right₀ h.k_pos).mp (hj.trans_le ?_))
    rw [mul_left_comm d.k]
    exact mul_le_mul_of_nonneg_left (hl.trans_eq e) hr.le
  have cb := (continuous_blind l.R).continuousAt (x := z)
  have fm : Falls r (l.middle d) z v := by
    rcases lt_or_ge 0 (blind l.R z) with ha | ha
    · refine (fj (by rw [middle, ite_eq_left ha])).congr
        ((continuousAt_const.eventually_lt cb ha).mono fun y hy => ite_eq_left hy)
    · have e : (l.middle d) =ᶠ[𝓝 z] F := by
        rcases ha.lt_or_eq with hlt | he
        · exact (cb.eventually_lt continuousAt_const hlt).mono fun y hy => ite_eq_right hy.not_gt
        filter_upwards [(hm.continuousAt.max dc).eventually_lt jc (gap he)] with y hy
        rw [middle]
        split
        · change J y = max (G y) (max (D y) (J y))
          obtain ⟨hg', hd'⟩ := max_lt_iff.mp hy
          rw [max_eq_right hd'.le, max_eq_right hg'.le]
        · rfl
      refine Falls.congr (Falls.max hm.continuousAt (dc.max jc) ?_ ?_ ) e
      · intro eq
        have hh : max (D z) (J z) ≤ G z := le_max_right _ _ |>.trans_eq eq.symm
        exact .of_deriv hm (hg ha (max_le_iff.mp hh).1 (max_le_iff.mp hh).2)
      · intro eq
        refine Falls.max dc jc ?_ (fun ej => fj (e.eq_of_nhds.trans
          (eq.symm.trans ej.symm)))
        intro ed
        have hlow : m ≤ D z := hl.trans_eq
          (e.eq_of_nhds.trans (eq.symm.trans ed.symm))
        refine Falls.scaled_abs h.a_pos.le hdiff
          ((mul_lt_mul_iff_right₀ h.a_pos).mp ((hd ha).trans_le ?_))
        rw [mul_left_comm d.a]
        exact mul_le_mul_of_nonneg_left hlow hr.le
  have ew : (l.wt d) =ᶠ[𝓝 z] (fun y => min (d.c * energy l.u y) (l.middle d y)) :=
    ((continuous_rad.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_const hb).mono fun _ hy => ite_eq_left hy.le
  refine Falls.congr ?_ ew
  have hed := (tan_energy l.u v hn).diff
  rcases le_total (d.c * energy l.u z) (l.middle d z) with hj | hj
  · refine Falls.min_left hj (Falls.mul h.c_pos.le (Falls.of_deriv hed ?_)) fm.cont
    have h1 : 1 ≤ energy l.u z := by
      rw [energy, hz, mul_one, den, ← rad_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (he ((le_mul_of_one_le_right h.c_pos.le h1).trans hj)).trans_le
      (le_mul_of_one_le_right hr.le h1)
  · exact Falls.min_right hj (continuousAt_const.mul hed.continuousAt) fm

lemma far (hr : 0 < r) (hz : rad z.2 = 1)
    (hb : 2 * l.R < rad z.1)
    (hm : rad z.1 ≤ l.B → d.c * energy l.u z < d.a * |l.D z|)
    (he : fderiv ℝ (energy l.u) z v < r) :
    Falls r (l.wt d) z v := by
  have hn : z.2 ≠ 0 := rad_eq_zero.not.mp (hz.symm ▸ one_ne_zero)
  have h1 : 1 ≤ energy l.u z := by
    rw [energy, hz, mul_one, den, ← rad_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have he' := (tan_energy l.u v hn).diff
  refine (Falls.mul h.c_pos.le (Falls.of_deriv he'
    (he.trans_le (le_mul_of_one_le_right hr.le h1)))).congr ?_
  have cr : ContinuousAt (fun z : Strip => rad z.1) z :=
    (continuous_rad.comp continuous_fst).continuousAt
  rcases lt_or_ge l.B (rad z.1) with hz | hz
  · exact (continuousAt_const.eventually_lt cr hz).mono fun _ hy => ite_eq_right hy.not_ge
  filter_upwards [continuousAt_const.eventually_lt cr hb,
    (continuousAt_const.mul he'.continuousAt).eventually_lt
      (continuousAt_const.mul (h.book.diff hn).continuousAt.abs) (hm hz)] with y hy high
  rw [wt]
  split
  · have hblind : ¬0 < blind l.R y :=
      not_lt_of_ge (min_le_of_left_le (sub_nonpos.mpr hy.le))
    refine min_eq_left (high.le.trans ?_)
    rw [middle, ite_eq_right hblind]
    exact le_max_of_le_right (le_max_left ..)
  · rfl

end Ready
end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro
