module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge.Quadratic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Matching
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCharges
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.MaxwellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Exact charge formula

Evaluate the wall integral from transgression and identify the
charge. This uses just the explicit wall definitions, not the
charge conservation theory.

The formula is given for compact metrics on either of the two
skins in `Geo`, assuming a regular representative in unsplit
variables through the wall which solves the equations and reads
off the compact metric and Weyl tensor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily TensorRing.Gen VRing

open _root_.Set
open _root_.Filter hiding map₂
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open MeasureTheory
open scoped Real

open KV Geo Action.Internal

variable {p : ESU} {I : Set ℝ} {v : ESU → Phase} {t : ℝ}

/-! ## Weyl algebra -/

def Pure (r : Two LorAlg) : Prop :=
  hWedge flatLegs r = 0

def prism (y : Phase) : Two LorAlg :=
  pull₂ y.solder⁻¹ y.F

def topSlot (u : LorAlg) : CEFE.Slot := (u, 0)

lemma topSlot_lin : IsLinearMap ℝ topSlot := by unfold topSlot; poly_fam

lemma slot_high (A F) :
    w12 slotAct A (high F) = fun i =>
      (opWedge A F i, hWedge (fun j => (A j).e) F i) := by
  vring

section
variable [GeoExterior]

lemma Actual.high (h : Actual I v) :
    ∀ p ∈ iSlab I,
      Ed₂ (fun q => Charge.high (v q).F) p +
        w12 slotAct (ESU.A₀ + (v p).a) (Charge.high (v p).F) = 0 := by
  have l := (regF h.reg).map high_lin
  have r := (show Reg I (fun p => ESU.A₀ + (v p).a) from
    fun p hp => cmAt_const.add (regA h.reg p hp)).map₂ l slot_bil
  have k : Reg I (Ed₂ (fun q => Charge.high (v q).F)) :=
    fun p hp => GeoExterior.cmAt_Ed₂ le_rfl (l p hp)
  apply fun (e : EqOn _ 0 _) => (show ∀ p ∈ iSlab I, _ from fun _ hp => e hp)
  refine EqOn.of_subset_closure ?_ (k.add r).cont continuousOn_const interior_subset
    (SlabLaw.thick_iSlab (by rw [h.op.interior_eq]; exact subset_closure))
  intro p hp
  have hi := interior_subset hp
  have m : (fun q => momenta (v q)) =ᶠ[𝓝 p] fun q => Charge.high (v q).F := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hp] with q hq
    exact plane_unsplit (h.plain q hq) _
  have a := wave_eq (h.reg.one hi)
  rw [h.res p hi, wave_lin.map_zero, jun (h.plain p hi), (source_lin _).map_zero, add_zero,
    GeoExterior.Ed₂_congr m, show momenta _ = _ from m.self_of_nhds] at a
  exact a.symm

lemma Actual.bianchi (h : Actual I v) (hp : p ∈ iSlab I) :
    Ed₂ (fOf v) p + opWedge (ESU.A₀ + (v p).a) (v p).F = 0 ∧
      hWedge (v p).solder.col (v p).F = 0 := by
  have k := h.high p hp
  have e (r) : Charge.high r = map₂ topSlot r := by rfl
  have d : Ed₂ (fun q => Charge.high (v q).F) p =
      (fun i => topSlot (Ed₂ (fOf v) p i)) := by
    simp only [e]
    exact GeoExterior.Ed₂_linear topSlot_lin ((regF h.reg).one hp)
  rw [slot_high, d] at k
  constructor
  · funext i; exact congrArg Prod.fst (congrFun k i)
  · funext i
    have a : 0 + hWedge (v p).solder.col (v p).F i = 0 := congrArg Prod.snd (congrFun k i)
    rwa [zero_add] at a

lemma Actual.pure (h : Actual I v) (hp : p ∈ iSlab I)
    (hd : (v p).solder.det ≠ 0) : Pure (prism (v p)) := by
  have w : hWedge (colegs (v p).solder) (v p).F = 0 := (h.bianchi hp).2
  rw [Pure, prism, ← pull₁_colegs_inv hd, hWedge_pull, w, pull₃_zero]

end

variable {r : Two LorAlg}

lemma Pure.dual (h : Pure r) (i) : (r.2 i).dual = r.1 i := by
  symm
  rw [← sub_eq_zero]
  change anti r i = 0
  rw [← readH_hWedge, h, show readH 0 = 0 by vring]
  rfl

def probe (r : Two LorAlg) (v w : V 4) : LorAlg :=
  ∑ i, ∑ j, v i • w j • r.get i j

lemma pull₂_probe (P) (i j) :
    (pull₂ P r).get i j = probe r (P.col i) (P.col j) := by
  simp only [pull₂_get, sum4_eq]
  rfl

lemma eval_lowerR (m) (r : Two LorAlg) (a b c d) :
    eval4 (lowerR m r) a b c d =
      mdot (m *ᵥ a) ((probe r c d).act (m *ᵥ b)) := by
  rw [mdot_eq_bil, ← LorAlg.mat_mulVec, bil_mulVec_right, probe,
    show LorAlg.mat = LorAlg.matCL from rfl]
  simp only [map_sum, map_smul]
  rw [← bil_pull]
  unfold lowerR eval4 SmoothBranching.bil pull
  simp only [show LorAlg.mat = LorAlg.matCL from rfl, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  tensor_ring

lemma lowerR_pull (m) (r : Two LorAlg) (J) :
    pull4 (lowerR m r) J = lowerR (m * J) (pull₂ J r) := by
  funext l k i j
  rw [pull4, eval_lowerR, ← pull₂_probe, lowerR, pull_apply, mdot_eq_bil,
    ← LorAlg.mat_mulVec, bil_mulVec_right]
  rfl

lemma lowerR_sensor (y : Phase) (hd : y.solder.det ≠ 0) (J a b c d) :
    let e := y.solder * J
    eval4 (lowerR e (pull₂ J y.F)) a b c d =
      mdot (e *ᵥ a) ((probe (prism y) (e *ᵥ c) (e *ᵥ d)).act (e *ᵥ b)) := by
  intro e
  have t : pull₂ J y.F = pull₂ e (prism y) := by
    unfold e prism
    rw [← pull₂_mul, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]
  rw [t, show lowerR e _ = pull4 (lowerR 1 (prism y)) e by rw [lowerR_pull, one_mul],
    eval4_pull4, eval_lowerR, Matrix.one_mulVec, Matrix.one_mulVec]

lemma probe_cycle (h : Pure r) (u v w) :
    (probe r u v).act w + (probe r v w).act u + (probe r w u).act v = 0 := by
  let P : Mat 4 4 := (Matrix.of ![(0:V 4), u, v, w])ᵀ
  have e := hWedge_pull P flatLegs r
  rw [h, pull₃_zero, show pull₁ P flatLegs = P.col by generalize P = Q; vring] at e
  have a := congrArg Prod.fst (congrFun e 0)
  change ((pull₂ P r).get 1 2).act (P.col 3) + ((pull₂ P r).get 2 3).act (P.col 1) +
    ((pull₂ P r).get 3 1).act (P.col 2) = 0 at a
  simp only [pull₂_probe] at a
  exact a

lemma cycle_mdot (A B C : LorAlg) (y n t) (h : A.act t + B.act n + C.act y = 0) :
    mdot n (A.act t) = mdot y (C.act n) := by
  have e : mdot n (A.act t) =
      mdot y (C.act n) + mdot n (A.act t + B.act n + C.act y) := by vring
  rw [e, h, show mdot n 0 = 0 by vring, add_zero]

lemma Pure.score (h : Pure r) (y n t) :
    mdot n ((probe r n y).act t) = mdot y ((probe r t n).act n) :=
  cycle_mdot _ _ _ _ _ _ (probe_cycle h n y t)

lemma wedge_taper (n : V 4) (x : Two ℝ) :
    w12 (· • ·) n (pull₂ (1-Recipe.taper n) x) 0 = w12 (· • ·) n x 0 := by
  vring

lemma solder_mul (y : Phase) (P) :
    y.solder * P = P + legsMat (legs (pull₁ P y.a)) := by
  -- VRing via sum4
  vring

lemma Actual.solder_tan (h : Actual I v) (hp : p ∈ iSlab I) (hz : ESU.z p = 0) :
    (v p).solder * tangent p = tangent p := by
  rw [solder_mul, h.wall p hp hz]
  exact add_zero _

lemma Actual.prism_tan (h : Actual I v) (hp : p ∈ iSlab I) (hz : ESU.z p = 0)
    (hd : (v p).solder.det ≠ 0) :
    pull₂ (tangent p) (prism (v p)) = pull₂ (tangent p) (v p).F := by
  have e : (v p).solder⁻¹ * tangent p = tangent p :=
    Eq.trans (congrArg _ (h.solder_tan hp hz).symm)
      (Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd))
  rw [prism, ← pull₂_mul, e]

def shade (e n : V 4) (m : LorAlg) : ℝ :=
  mdot e (m.dual.act n)

lemma shade_lin (e n) : IsLinearMap ℝ (shade e n) := by unfold shade; poly_fam

lemma shade_color (n : V 4) (s : ℝ) (X : TAlg) (m : LorAlg) :
    algPair X (-insertJ (0, n, s) m.dual) = shade X.e n m := by
  vring

lemma color_eq (X : TAlg) (r) (hz : ESU.z p = 0) :
    color X (sealB p r) = map₂ (shade X.e (ESU.I₀ p).n) r := by
  rw [sealB_eq, ESU.I₀, hz]
  exact Prod.ext (funext fun _ => shade_color ..) (funext fun _ => shade_color ..)

lemma wedge_shade (e n : V 4) (r) (h : Pure r) :
    w12 (· • ·) n (map₂ (shade e n) r) 0 = mdot e ((probe r (ESU.leg 0) n).act n) := by
  have a : (map₂ (shade e n) r).2 = fun i => mdot e ((r.1 i).act n) := by
    funext i
    rw [← h.dual i]
    rfl
  rw [show map₂ (shade e n) r = (_, _) from (congrArg (Prod.mk (map₂ (shade e n) r).1) a)]
  show _ = _
  vring

lemma Actual.field_wedge [EdgeAPI] [GeoExterior] (h : Actual I v) (hp : p ∈ iSlab I)
    (hz : ESU.z p = 0) (hd : (v p).solder.det ≠ 0) (x) :
    let n := (ESU.I₀ p).n
    let Y := (genAt x p).e
    mdot n ((probe (prism (v p)) n Y).act (ESU.leg 0)) =
      w12 (· • ·) n (Charge.paint x v p) 0 := by
  have e (a : Two ℝ) :
      w12 (· • ·) (ESU.I₀ p).n (pull₂ (tangent p) a) 0 = w12 (· • ·) (ESU.I₀ p).n a 0 := by
    rw [EdgeAPI.tangent_eq hz]
    exact wedge_taper ..
  have r := h.pure hp hd
  dsimp only
  rw [Charge.paint, h.paper.dual p hp, color_eq _ _ hz, fOf, r.score, ← wedge_shade _ _ _ r]
  conv_rhs => rw [← e]
  rw [← e, Sym.pull₂_map (shade_lin ..), Sym.pull₂_map (shade_lin ..),
    h.prism_tan hp hz hd]

/-! ## Coordinates at the boundary -/

def shore (s : Skin) : cyl → V 4 :=
  match s with
  | .disk => cylMap
  | .polar => Canvas.edge 1

def canvas (s : Skin) (g : Rep) : Wall (flat 4) :=
  match s with
  | .disk => g.wall
  | .polar => Canvas.wall 1 g

def ink (s : Skin) (g : Rep) :=
  (canvas s g).stressIn (shore s)

lemma z_boundary (q : cyl) : ESU.z (boundary q) = 0 := z_rim q.1 q.2

lemma cd_boundary : Cd cyl ESU 1 boundary :=
  fun q => (cd_fst reg_line q).prodMk ((S3.cd_equator _).comp _ (cd_snd S2.reg q))

lemma shore_eq (s : Skin) : shore s = s.back ∘ boundary := by
  funext q
  cases s with
  | disk =>
    show tx _ _ = ESU.stereo (boundary q)
    rw [ESU.stereo_apply, sph.stereo_apply]
    simp [sph.proj, boundary]
    have e : sph.denom true (S3.equator q.2).1 = 1 := by
      simp [sph.denom]
      exact Or.inr rfl
    rw [e, inv_one, one_smul]
    funext i; fin_cases i <;> rfl
  | polar =>
    show Canvas.edge 1 q = vecT q.1 (S3.log (S3.equator q.2))
    simp [Canvas.edge, S3.log, S3.chi, S3.z_equator, S3.xyz_equator, Real.sinc]
    funext i; fin_cases i <;> rfl

lemma chart_shore [Geo.Atlas] (s : Skin) (q : cyl) :
    s.ChartAt (shore s q) (boundary q) := by
  rw [shore_eq]
  exact s.at_back (by rw [z_boundary]; norm_num)

lemma ckv_time (q : cyl) : ckv (.time 1) q = Pi.single 0 1 := by
  simp [ckv, ChargeVec.time, ChargeVec.coeff, ChargeVec.coeff']
  funext i; fin_cases i <;> rfl

lemma gen_time [TractorAPI] (p) : (genAt (.time 1) p).e = ESU.leg 0 := by
  rw [ChargeVec.time, TractorAPI.compact_e]
  vring

variable {s : Skin} {q : cyl}

def visor (s : Skin) (v : ESU → Phase) (x) :=
  (v (s.showP x)).solder * s.jac x

def gain (s : Skin) (v : ESU → Phase) (x) :=
  lowerR (visor s v x) (pull₂ (s.jac x) (v (s.showP x)).F)

def gate (s : Skin) (q) := jac cyl (flat 4) (shore s) q

lemma Actual.voice [Geo.Atlas] [TractorAPI] (h : Actual I v)
    (hp : boundary q ∈ iSlab I) (s : Skin) (x) :
    visor s v (shore s q) *ᵥ gate s q *ᵥ ckv x q = (genAt x (boundary q)).e := by
  have c := chart_shore s q
  have hz := z_boundary q
  have l : gate s q *ᵥ ckv x q = (s.toCoord (boundary q)) *ᵥ (genAt x (boundary q)).e := by
    rw [gate, shore_eq, jac_comp q (c.back_cd.of_le (by decide)) (cd_boundary q),
      ← Matrix.mulVec_mulVec, TractorAPI.wall, Matrix.mulVec_mulVec]
    rfl
  rw [l, visor, c.showP, c.jac_eq_inv, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr c.coord_det), mul_one]
  conv_lhs => rw [← tangentY hz]
  rw [Matrix.mulVec_mulVec, h.solder_tan hp hz, tangentY hz]

variable {x : V 4}

lemma dz_visor (c : s.ChartAt x p) (hz : ESU.z p = 0) (hg : (v p).Good p) :
    s.dz x = (visor s v x)ᵀ *ᵥ Recipe.normal p := by
  have n : ((v p).solder)ᵀ *ᵥ Recipe.normal p = Recipe.normal p := by
    have a : ((v p).solder)ᵀ *ᵥ Recipe.normal p = Recipe.normal p -
        (fun i => (((v p).a i).act (ESU.I₀ p)).Ω) := by
      rw [Recipe.normal, ESU.I₀, hz]
      show _ = _
      vring
    simp only [hg.fixes] at a
    exact a.trans (sub_zero _)
  have d := s.dz_toCoord c.mem
  rw [c.showP] at d
  rw [visor, c.showP, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, n, ← d,
    Matrix.mulVec_mulVec, ← Matrix.transpose_mul, c.jac_eq_inv,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr c.coord_det),
    Matrix.transpose_one, Matrix.one_mulVec]

lemma canvas_mat (s : Skin) (g) : (canvas s g).h.mat = g := by cases s <;> rfl
lemma canvas_z (s : Skin) (g) : (canvas s g).Ω = s.z := by
  cases s
  · rfl
  · exact funext fun _ => div_one _

lemma normal_eq (s : Skin) (g) (x) :
    (canvas s g).normal x = (g x)⁻¹ *ᵥ s.dz x := by
  rw [Wall.normal, Mfd.gradUp, canvas_mat, canvas_z, Mfd.inChart_flat]
  rfl

structure Print (s : Skin) (g : Rep) (v : ESU → Phase) (x : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ g x
  metric : g x = pull (eta 4) (visor s v x)
  weyl : 0 < s.z x → Coord.weyl g x = s.z x • gain s v x

structure Inscribed (s : Skin) (g : Rep) (I : Set ℝ) (v : ESU → Phase) : Prop extends Actual I v where
  read : ∀ x ∈ s.dom, 0 ≤ s.z x → x 0 ∈ I → Print s g v x

variable {g : Rep}

lemma det_visor (c : s.ChartAt x p) (hd : (v p).solder.det ≠ 0) :
    (visor s v x).det ≠ 0 := by
  rw [visor, c.showP, Matrix.det_mul, c.jac_eq_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero hd (inv_ne_zero c.coord_det)

lemma Print.inward (a : Print s g v x) (c : s.ChartAt x p)
    (hd : (v p).solder.det ≠ 0) (hz : ESU.z p = 0) (hg : (v p).Good p) :
    visor s v x *ᵥ (canvas s g).normal x = Recipe.normal p := by
  have e := isUnit_iff_ne_zero.mpr (det_visor c hd)
  have u := isUnit_iff_ne_zero.mpr (det_pull_eta (det_visor c hd))
  have j : pull (eta 4) (visor s v x) *ᵥ (visor s v x)⁻¹ *ᵥ Recipe.normal p = s.dz x := by
    rw [Matrix.mulVec_mulVec, pull, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ e, mul_one, ← Matrix.mulVec_mulVec,
      show eta 4 *ᵥ Recipe.normal p = Recipe.normal p by vring, dz_visor c hz hg]
  rw [normal_eq, ← j, a.metric, Matrix.mulVec_mulVec _ _ (pull _ _),
    Matrix.nonsing_inv_mul _ u, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ e, Matrix.one_mulVec]

lemma Print.inward_unit (a : Print s g v x) (c : s.ChartAt x p)
    (hd : (v p).solder.det ≠ 0) (hz : ESU.z p = 0) (hg : (v p).Good p) :
    fderiv ℝ s.z x ((canvas s g).normal x) = 1 := by
  rw [s.deriv_z, dz_visor c hz hg, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    a.inward c hd hz hg, Recipe.normal_dot, hz]
  norm_num

namespace Inscribed
open Geo.Extensions
variable (h : Inscribed s g I v) (c : s.ChartAt x p) (hp : p ∈ iSlab I)
include h c hp

lemma print : Print s g v x :=
  h.read _ c.mem (by rw [c.z]; exact hp.2) (by rw [c.time]; exact hp.1)

variable [PairingAPI]

lemma gain_cd : ContDiffAt ℝ ∞ (gain s v) x := by
  have a : s.showP x ∈ iSlab I := c.showP.symm ▸ hp
  have b := (h.reg _ a).comp _ c.show_cd
  have d := (regF h.reg _ a).comp _ c.show_cd
  rw [cmAt_flat_iff] at b d
  have l : ContDiff ℝ ∞ (fun x : Mat 4 4 × Two LorAlg => pull₂ x.1 x.2) := by poly_fam
  exact cd_lowerR
    ((b.then_geo PairingAPI.solder_smooth.contDiffAt).matrix_mul c.jac_cd)
    ((c.jac_cd.prodMk d).then_geo l.contDiffAt)

variable [Geo.Atlas]

lemma fderiv_weyl (hd : (v p).solder.det ≠ 0) :
    fderiv ℝ (Coord.weyl g) x = fderiv ℝ (fun y => s.z y • gain s v y) x := by
  have a := h.print c hp
  have dg : (g x).det ≠ 0 := by rw [a.metric]; exact det_pull_eta (det_visor c hd)
  have cg := (Skin.cd_curvature (k := ∞) a.cd dg).2
  have cw := s.cd_z.contDiffAt.smul (h.gain_cd c hp)
  apply tendsto_nhds_unique_of_frequently_eq (cg.continuousAt_fderiv (by decide))
    (cw.continuousAt_fderiv (by decide))
  have hz : 0 ≤ s.z x := by rw [c.z]; exact hp.2
  have e : ∀ᶠ y in 𝓝 x, y ∈ s.dom ∧ y 0 ∈ I := by
    apply (s.open_dom.eventually_mem c.mem).and
    exact (continuous_apply 0).continuousAt.eventually
      (h.op.eventually_mem (show x 0 ∈ I by rw [c.time]; exact hp.1))
  refine ((s.frequently_pos c.mem hz).and_eventually e.eventually_nhds).mono fun y hy => ?_
  apply EventuallyEq.fderiv_eq
  filter_upwards [hy.2, s.cd_z.continuous.continuousAt.eventually (lt_mem_nhds hy.1)] with z hz hw
  exact (h.read _ hz.1 hw.le hz.2).weyl hw

lemma rWeyl_eq (hd : (v p).solder.det ≠ 0) (hz : ESU.z p = 0) :
    (canvas s g).rWeyl x = gain s v x := by
  have w : s.z x = 0 := c.z.trans hz
  rw [Wall.rWeyl, canvas_z, ite_eq_left w, canvas_mat, Mfd.inChart_flat]
  change fderiv ℝ (Coord.weyl g) x _ = _
  rw [h.fderiv_weyl c hp hd, fderiv_fun_smul (s.cd_z.differentiable (by decide) _)
    ((h.gain_cd c hp).differentiableAt (by decide)), w, zero_smul, zero_add,
    ContinuousLinearMap.smulRight_apply, (h.print c hp).inward_unit c hd hz (h.good p hp),
    one_smul]

end Inscribed

lemma stress0_bil (W : Wall (flat 4)) (x u v) :
    SmoothBranching.bil (W.stress0 x) u v =
      -2 / 3 * eval4 (W.rWeyl x) (W.normal x) u (W.normal x) v := by
  rw [Wall.stress0, smul_bil]
  congr 1
  unfold SmoothBranching.bil Matrix.mulVec dotProduct eval4
  simp [Pi.single_apply]
  tensor_ring

namespace Inscribed

variable [Geo.Atlas] [TractorAPI]
variable (h : Inscribed s g I v)

include h
lemma timbre (hp : boundary q ∈ iSlab I) :
    visor s v (shore s q) *ᵥ gate s q *ᵥ Pi.single 0 1 = ESU.leg 0 := by
  rw [← ckv_time q, h.voice hp, gen_time]

lemma scale (hp : boundary q ∈ iSlab I) :
    (canvas s g).scale (shore s) q = 1 := by
  rw [Wall.scale, Lor.first, Mfd.pullback, canvas_mat,
    (h.print (chart_shore ..) hp).metric, pull_apply, bil_pull]

  change Real.sqrt (-SmoothBranching.bil _ (visor s v _ *ᵥ (gate s q).col 0)
    (visor s v _ *ᵥ (gate s q).col 0)) = _
  rw [← Matrix.mulVec_single_one, h.timbre hp]
  rw [show -SmoothBranching.bil (eta 4) (ESU.leg 0) (ESU.leg 0) = 1 by vring, Real.sqrt_one]

variable [EdgeAPI] [GeoExterior] [PairingAPI]

lemma stroke (hp : boundary q ∈ iSlab I) (hd : (v (boundary q)).solder.det ≠ 0) (x) :
    SmoothBranching.bil (ink s g q) (Pi.single 0 1) (ckv x q) =
      2 / 3 * flux q.2 (paint x v (boundary q)) := by
  have c := chart_shore s q
  have z := z_boundary q
  have score (a b c' d) :
      eval4 (gain s v (shore s q)) a b c' d =
        let e := visor s v (shore s q)
        mdot (e *ᵥ a) ((probe (prism (v (boundary q))) (e *ᵥ c') (e *ᵥ d)).act (e *ᵥ b)) := by
    unfold gain visor
    rw [c.showP]
    exact lowerR_sensor _ hd ..
  dsimp only at score
  rw [ink, Wall.stressIn, h.scale hp, one_smul, Mfd.pullback, bil_pull, stress0_bil,
    h.rWeyl_eq c hp hd z, score, ← gate, (h.print c hp).inward c hd z (h.good _ hp), h.timbre hp,
    h.voice hp, Recipe.normal, h.field_wedge hp z hd]
  rw [show (ESU.I₀ (boundary q)).n = -normal q.2 from inward q.1 q.2, flux_eq,
    neg_div, neg_mul_neg]

lemma charge_eq (ht : t ∈ I) (hd : ∀ p ∈ slice t, (v p).solder.det ≠ 0) (x) :
    charge (ink s g) t (ckv x) = 2/3 * beta t x v v := by
  rw [transgress h.toActual ht, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => h.stroke ?_ (hd _ ?_) x)
  · exact ⟨ht, (z_boundary _).ge⟩
  · exact ⟨rfl, (z_boundary _).ge⟩

end Inscribed

lemma decode_pair (τ : cyl → Mat 3 3)
    (l : IsLinearMap ℝ (fun x => charge τ t (ckv x))) (x : ChargeVec) :
    (charges τ t).pair x = charge τ t (ckv x) := by
  have e : x =
      x.1 • (.time 1 : ChargeVec) +
      (∑ i, x.2.1 i • ChargeVec.rot (Pi.single i 1)) +
      (∑ i, x.2.2.1 i • ChargeVec.boost (Pi.single i 1) 0) +
      (∑ i, x.2.2.2 i • ChargeVec.boost 0 (Pi.single i 1)) := by vring
  conv_rhs => rw [e]
  simp only [l.map_add, l.map_smul, l.map_sum]
  simp only [ChargeVec.pair, dotProduct, charges, smul_eq_mul, mul_comm]

theorem Inscribed.charge_beta [Geo.Atlas] [TractorAPI] [EdgeAPI] [GeoExterior] [PairingAPI]
    (h : Inscribed s g I v) (ht : t ∈ I) (hd : ∀ p ∈ slice t, (v p).solder.det ≠ 0) (x) :
    (charges (ink s g) t).pair x = 2/3 * beta t x v v := by
  rw [decode_pair, h.charge_eq ht hd]
  simp only [h.charge_eq ht hd]
  have l := h.reg.atSlice ht
  exact ((2/3:ℝ) • (beta_lin l l).mk').isLinear

lemma ink_congr [Geo.Atlas] {g' : Rep} (e : g =ᶠ[𝓝 (shore s q)] g') :
    ink s g q = ink s g' q := by
  have z := (chart_shore s q).z.trans (z_boundary q)
  have w (f) : (canvas s f).rWeyl (shore s q) =
      fderiv ℝ (Coord.weyl f) (shore s q) ((canvas s f).normal (shore s q)) := by
    rw [Wall.rWeyl, canvas_z, ite_eq_left z, canvas_mat, Mfd.inChart_flat]
    rfl
  unfold ink Wall.stressIn Wall.scale Lor.first Mfd.pullback Wall.stress0
  rw [canvas_mat, canvas_mat, w, w, normal_eq, normal_eq, e.self_of_nhds]
  have a : Coord.weyl g =ᶠ[𝓝 (shore s q)] Coord.weyl g' :=
    e.eventually_nhds.mono fun _ => Coord.weyl_congr
  rw [a.fderiv_eq]

lemma charges_congr [Geo.Atlas] {g' : Rep} (e : ∀ u, g =ᶠ[𝓝 (shore s (t, u))] g') :
    charges (ink s g) t = charges (ink s g') t := by
  simp only [charges, charge, ink_congr (e _)]

lemma transgress_sub [PairingAPI] [TractorAPI] [GeoExterior]
    {w : ESU → Phase} (h : Actual I v) (k : Actual I w) (ht : t ∈ I) (x) :
    beta t x v v - beta t x w w =
      ∫ u, flux u ((paint x v - paint x w) (rim t u)) ∂area2 := by
  have a := h.reg.paint x
  have b := k.reg.paint x
  have c := h.reg.atSlice ht
  have d := k.reg.atSlice ht
  rw [beta_eq, beta_eq, ← integral_sub (kernel_int c c x) (kernel_int d d x),
    ← stokes₂ ((a.sub b).atSlice ht)]
  apply integral_congr_ae
  filter_upwards [aeH] with q hq
  have hp : (t, q) ∈ iSlab I := ⟨ht, hq⟩
  have e := GeoExterior.Ed₂_add ((a.sub b).one hp) (b.one hp)
  rw [sub_add_cancel, h.paint hp, k.paint hp] at e
  exact sub_eq_of_eq_add (congrFun e 0)

lemma flux_bound (u : S2) (f : Two ℝ) : ‖flux u f‖ ≤ 3 * ‖f‖ := by
  refine (norm_sum_le ..).trans ?_
  apply (Finset.sum_le_card_nsmul _ _ ‖f‖ ?_).trans
  · simp
  intro i _
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sph.abs_le_one u i)).trans
    ((norm_le_pi_norm _ _).trans (norm_snd_le _))

theorem beta_boundary_bound [PairingAPI] [TractorAPI] [GeoExterior] :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Set ℝ} {t} {v w D},
      Actual I v → Actual I w → t ∈ I → 0 ≤ D →
      (∀ p ∈ slice t, ESU.z p = 0 → ‖v p - w p‖ ≤ D) →
      ∀ x, |beta t x v v - beta t x w w| ≤ C * ‖x‖ * D := by
  obtain ⟨C, hc, hg⟩ := gen_bound
  let B (X : TAlg) (v : Phase) := color X v.b
  have b : IsBilinearMap ℝ B := by unfold B color; poly_fam
  refine ⟨3 * ‖bil b‖ * C * area2.real univ + 1, by positivity, ?_⟩
  intro I t v w D hv hw ht hd h x
  rw [transgress_sub hv hw ht, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := 3 * (‖bil b‖ * (C * ‖x‖) * D)) ?_).trans
  · rw [add_mul, add_mul]
    apply le_add_of_le_of_nonneg (by apply le_of_eq; ring) (by positivity)
  filter_upwards with u
  refine (flux_bound u _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change ‖bil b _ _ - bil b _ _‖ ≤ _
  rw [← map_sub]
  refine ((bil b).le_opNorm₂ _ _).trans ?_
  gcongr
  · exact hg ..
  · exact h _ (rim_mem rfl u) (z_rim ..)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge
