module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Equation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Lift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Matching properties of the canonical lift

* Comparison of two lifts at the wall. The square root keeps the
  tangential solder synchronized for equal induced metrics,
  so wall connection uniqueness gives matching connection.
* Inversion symmetry. Off the wall we use uniqueness for three
  components of the residual.
* Change of coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action

namespace Skin
open Geo.Extensions SmoothBranching.Extensions
open Recipe Cartan Action.Adapter

variable {s : Skin} {x : V 4} {g r g' r' : V 4 → Mat 4 4}

/-! ## Tangential solder and scale -/

lemma tangent_eq [EdgeAPI] {p : ESU} (hz : ESU.z p = 0) :
    tangent p = 1 - taper (normal p) :=
  EdgeAPI.tangent_eq hz

lemma Seat.scale_transverse [ConformalAPI] [GeoExterior] (h : s.Seat g r x) (hz : 0 ≤ s.z x) :
    let p := s.showP x
    let n := normal p
    let k := strain (taper n) (s.framed g p)
    (1 - taper n) *ᵥ scale (s.framed g) p = (s.z x / 2) • (kᵀ *ᵥ n) := by
  have cn := (s.cd_normal.contDiffAt (x := x)).of_le (show 0 ≤ _ by simp)
  have ct : ContDiffAt ℝ 0 (fun y => taper (normal (s.showP y))) x := by
    exact cn.then_geo (show ContDiff ℝ 0 taper by poly_fam).contDiffAt
  have ck := (ct.prodMk (Seat.pull_cm (s.cm_framed h.mem h.smooth))).then_geo
    ((readyAt h.close).smooth.of_le zero_le)
  dsimp only
  refine h.extend hz ((contDiffAt_const.sub ct).matrix_mulVec (Seat.pull_cm h.regSpin.scale_cd))
    ((s.contDiff_z.contDiffAt.div_const _).smul (ck.matrix_transpose.matrix_mulVec cn)) ?_
  intro y hy hp
  apply smul_right_injective _ hp.ne'
  dsimp only [Function.comp, Function.uncurry, Pi.smul_apply']
  rw [← Matrix.mulVec_smul, hy.z_scale, frame, scaleNum_eq, coframeAt_normal]
  have e (n : V 4) (k : Mat 4 4) : n ⬝ᵥ (kᵀ *ᵥ n) = n ⬝ᵥ k *ᵥ n := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, taper_apply, normal_dot, s.z_showP, e]
  module

lemma dz_tangent [EdgeAPI] (hx : x ∈ s.dom) (hz : ESU.z (s.showP x) = 0) (v : V 4) :
    fderiv ℝ s.z x (s.toCoord (s.showP x) *ᵥ tangent (s.showP x) *ᵥ v) = 0 := by
  rw [s.deriv_z_toCoord hx, tangent_eq hz, Matrix.sub_mulVec, Matrix.one_mulVec,
    taper_apply, dotProduct_sub, dotProduct_smul, normal_dot, hz]
  simp

lemma Seat.frame_tangent [EdgeAPI] (h : s.Seat g r x) (h' : s.Seat g' r' x)
    (hz : ESU.z (s.showP x) = 0) (he : s.matchWall x (g x) (g' x)) :
    let p := s.showP x
    frame (s.framed g) p * tangent p = frame (s.framed g') p * tangent p := by
  dsimp only
  rw [tangent_eq hz]
  apply coframeAt_tangent (readyAt h.close) (readyAt h'.close) hz
  rw [← tangent_eq hz, s.framed_showP _ h.mem, s.framed_showP _ h.mem]
  exact bil_ext fun v w => by
    simp only [bil_pull]
    exact he _ _ (dz_tangent h.mem hz _) (dz_tangent h.mem hz _)

lemma conn_leg (f : ESU → Mat 4 4) (p : ESU) (P) (i) :
    (pull₁ P (conn f p) i).e = (frame f p * P).col i := by
  change (legsMat (legs (pull₁ P (conn f p)))).col i = _
  rw [legs_pull, legsMat_pull]
  rfl

lemma conn_lam (f : ESU → Mat 4 4) (p : ESU) (P) (i) :
    (pull₁ P (conn f p) i).lam = (Pᵀ *ᵥ scale f p) i := by
  rw [congrFun (map_pull₁ (b := TAlg.lam) (by poly_fam) P (conn f p)) i]
  simp only [pull₁, push, sum4_eq]
  rfl

section
variable [ConformalAPI] [GeoExterior] [EdgeAPI]

lemma Seat.conn_lam_zero (h : s.Seat g r x) (hz : ESU.z (s.showP x) = 0)
    {P} (hp : tangent (s.showP x) * P = P) (i) :
    (pull₁ P (conn (s.framed g) (s.showP x)) i).lam = 0 := by
  have hs : s.z x = 0 := by rw [← s.z_showP, hz]
  rw [conn_lam, ← hp, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    EdgeAPI.tangent_symm hz, tangent_eq hz, h.scale_transverse hs.ge]
  simp [hs]

end

lemma pullback_coordinate {y : V 4 → V 4} (hy : y x ∈ s.dom) (g) :
    pullback (rawConn (s.coordinate g)) y x =
      TAlg.mat ∘ pull₁ (s.jac (y x) * jacmat y x) (conn (s.framed g) (s.showP (y x))) := by
  rw [← pullRaw_conn, jac_frameJac hy, pull₁_mul]
  rfl

lemma tangent_jac [EdgeAPI] {y : V 4 → V 4} (hy : y x ∈ s.dom)
    (hd : DifferentiableAt ℝ y x) (hz : s.z ∘ y =ᶠ[𝓝 x] 0) :
    tangent (s.showP (y x)) * (s.jac (y x) * jacmat y x) = s.jac (y x) * jacmat y x := by
  have hw : ESU.z (s.showP (y x)) = 0 := (s.z_showP _).trans hz.self_of_nhds
  refine Matrix.ext_of_mulVec_single ?_
  intro v
  rw [tangent_eq hw, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    taper_apply, ← s.deriv_z_toCoord hy, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    s.toCoord_mul_jac hy, Matrix.one_mul, jacmat_mulVec, ← ContinuousLinearMap.comp_apply,
    ← fderiv_comp _ ((s.contDiff_z (k := 1)).differentiable one_ne_zero _) hd,
    hz.fderiv_eq]
  simp

lemma Seat.pullback_e [ConformalAPI] [GeoExterior] [EdgeAPI]
    {y : V 4 → V 4} (h : s.Seat g r (y x)) (h' : s.Seat g' r' (y x))
    (hd : DifferentiableAt ℝ y x) (hz : s.z ∘ y =ᶠ[𝓝 x] 0)
    (he : s.matchWall (y x) (g (y x)) (g' (y x))) :
    e (pullback (rawConn (s.coordinate g)) y x) = e (pullback (rawConn (s.coordinate g')) y x) := by
  have hw : ESU.z (s.showP (y x)) = 0 := (s.z_showP _).trans hz.self_of_nhds
  have ht := tangent_jac h.mem hd hz
  rw [pullback_coordinate h.mem, pullback_coordinate h.mem]
  funext i
  simp only [Cartan.e, Function.comp_apply, TAlg.mulVec_X, conn_leg, h.conn_lam_zero hw ht,
    h'.conn_lam_zero hw ht]
  rw [← ht, ← Matrix.mul_assoc, h.frame_tangent h' hw he, Matrix.mul_assoc]

/-! ## Wall connection uniqueness -/

lemma retract_wall (hx : x ∈ s.dom) (hz : s.z x = 0) :
    ∃ y : V 4 → V 4, ContDiffAt ℝ 2 y x ∧ y x = x ∧ s.z ∘ y =ᶠ[𝓝 x] 0 ∧
      (∀ v, fderiv ℝ s.z x v = 0 → fderiv ℝ y x v = v) := by
  have h := (s.contDiff_z (k := 2)).contDiffAt (x := x)
  obtain ⟨q, hc, he, hw⟩ := Division.section_exists (by decide) h (s.deriv_z_ne hx hz)
  refine ⟨_, hc.comp x (contDiffAt_id.prodMk (contDiffAt_const (c := s.z x))),
    he.self_of_nhds, ?_, ?_⟩
  · exact ((continuousAt_id.prodMk_nhds tendsto_const_nhds).eventually hw).mono
      fun _ h' => h'.trans hz
  intro v hv
  have h₁ := hc.differentiableAt (by decide)
  have h₂ := h.differentiableAt (by decide)
  have e := (h₁.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk h₂.hasFDerivAt))
  rw [(h₁.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x))).fderiv]
  simpa [hv] using DFunLike.congr_fun
    ((e.congr_of_eventuallyEq (EventuallyEq.symm he)).unique (hasFDerivAt_id x)) v

lemma rank_three (f : V 4 →L[ℝ] ℝ) {g : V 4 →L[ℝ] V 4} (h : ∀ v, f v = 0 → g v = v) :
    3 ≤ Module.finrank ℝ g.range := by
  have e := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
  have i := Submodule.finrank_le (LinearMap.range f.toLinearMap)
  rw [show Module.finrank ℝ (V 4) = 4 by simp [V]] at e
  rw [Module.finrank_self] at i
  have hle : 3 ≤ Module.finrank ℝ (LinearMap.ker f.toLinearMap) := by omega
  exact hle.trans (Submodule.finrank_mono fun v hv => ⟨v, h v hv⟩)

lemma coordinate_I (s : Skin) (g x) :
    (s.coordinate g x).I = ESU.I₀ (s.showP x) := rfl

section
variable [ConformalAPI] [GeoExterior] [RawAPI] [InitialAPI] [EdgeAPI] [Sweep.Gauge.WallFrameAPI]

lemma Seat.conn_tangent (h : s.Seat g r x) (h' : s.Seat g' r' x) (hz : s.z x = 0)
    (he : ∀ᶠ y in 𝓝 x, s.z y = 0 → s.matchWall y (g y) (g' y)) :
    let p := s.showP x
    pull₁ (tangent p) (conn (s.framed g) p) = pull₁ (tangent p) (conn (s.framed g') p) := by
  obtain ⟨y, hd, hy, hw, ht⟩ := retract_wall h.mem hz
  have hc : Tendsto y (𝓝 x) (𝓝 x) := by simpa only [hy] using hd.continuousAt.tendsto
  have unique : pullback (rawConn (s.coordinate g)) y x = pullback (rawConn (s.coordinate g')) y x := by
    apply Sweep.Gauge.wall_unique _ _ hd (rank_three _ ht)
    · filter_upwards [hw, hc.eventually h.eventually, hc.eventually h'.eventually] with v hzv ha hb
      exact ⟨⟨_, ha.coordinate_exact hzv.ge⟩, ⟨_, hb.coordinate_exact hzv.ge⟩⟩
    · exact hw.mono fun _ hv => (s.coordinate_Ω _).trans hv
    · exact Eventually.of_forall fun _ => (coordinate_I ..).trans (coordinate_I ..).symm
    · filter_upwards [hw.eventuallyEq_nhds, hc.eventually h.eventually,
        hc.eventually h'.eventually, hc.eventually he, hd.eventually (by decide)] with v hv ha hb hm hf
      exact ha.pullback_e hb (hf.differentiableAt (by decide)) hv (hm hv.self_of_nhds)
    · rw [hy]; exact h.coordinate_cd.of_le (by decide)
    · rw [hy]; exact h'.coordinate_cd.of_le (by decide)

  have hym : y x ∈ s.dom := hy.symm ▸ h.mem
  rw [pullback_coordinate hym, pullback_coordinate hym, hy] at unique
  let p := s.showP x
  have hfac : s.jac x * jacmat y x * (s.toCoord p * tangent p) = tangent p := by
    have hp := (s.z_showP x).trans hz
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, jacmat_mulVec,
      ← Matrix.mulVec_mulVec, ht _ (dz_tangent h.mem hp _),
      Matrix.mulVec_mulVec, s.jac_mul_toCoord h.mem, Matrix.one_mulVec]
  dsimp only
  rw [← hfac, pull₁_mul, pull₁_mul (P := s.jac x * jacmat y x)]
  exact congrArg _ (funext fun i => TAlg.mat_injective (congrFun unique i))

end

lemma square_eq (a : Frm TAlg) :
    tSquare a = ((1:ℝ)/2) • w11 TAlg.br a a := by vring

lemma linear_one (P) : IsLinearMap ℝ (pull₁ P (E := TAlg)) := by poly_fam
lemma linear_two (P) : IsLinearMap ℝ (pull₂ P (E := TAlg)) := by poly_fam

lemma square_pull (P) (a : Frm TAlg) :
    pull₂ P (tSquare a) = tSquare (pull₁ P a) := by
  rw [square_eq, square_eq (pull₁ P a), (linear_two P).map_smul, w11_pull]
  poly_fam

lemma tangent_curvature [GeoExterior] {p : ESU} {a b : ESU → Frm TAlg}
    (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) (hz : ESU.z p = 0)
    (he : ∀ᶠ q in 𝓝 p, ESU.z q = 0 → pull₁ (tangent q) (a q) = pull₁ (tangent q) (b q)) :
    pull₂ (tangent p) (rcurv a p) = pull₂ (tangent p) (rcurv b p) := by
  have h : pull₂ (tangent p) (Ed₁ (a-b) p) = 0 := by
    refine tangent_Ed₁ (ha.sub hb) hz ?_
    filter_upwards [he] with q hq hzq
    change pull₁ (tangent q) (a q - b q) = 0
    rw [(linear_one _).map_sub, hq hzq, sub_self]
  have k := Ed₁_add (f := a - b) (ha.sub hb) hb
  rw [sub_add_cancel] at k
  simp only [rcurv, curv, k, (linear_two _).map_add, square_pull, he.self_of_nhds hz, h, zero_add]

lemma Seat.wall_match [ConformalAPI] [GeoExterior] [RawAPI] [InitialAPI] [EdgeAPI] [Sweep.Gauge.WallFrameAPI]
    (h : s.Seat g r x) (h' : s.Seat g' r' x) (hz : s.z x = 0)
    (he : ∀ᶠ y in 𝓝 x, s.z y = 0 → s.matchWall y (g y) (g' y)) :
    let p := s.showP x
    Edge p (s.rep g p - s.rep g' p) ∧
    pull₂ (tangent p) (curvature (s.rep g) p) = pull₂ (tangent p) (curvature (s.rep g') p) := by
  intro p
  have hp : ESU.z p = 0 := (s.z_showP _).trans hz
  have hc : pull₂ (tangent p) (curvature (s.rep g) p) = pull₂ (tangent p) (curvature (s.rep g') p) := by
    simp only [rep, curvature_lift]
    apply tangent_curvature (h.regular.conn_cd.of_le (by decide))
      (h'.regular.conn_cd.of_le (by decide)) hp
    rw [s.eventually_showP h.mem]
    filter_upwards [h.eventually, h'.eventually, he.eventually_nhds] with y ha hb hm hw
    exact ha.conn_tangent hb ((s.z_showP y).symm.trans hw) hm
  refine ⟨⟨?_, ?_, ?_⟩, hc⟩
  · change pull₁ _ ((lift (s.framed g) p).a - (lift (s.framed g') p).a) = 0
    rw [lift_a, lift_a, sub_sub_sub_cancel_right, (linear_one _).map_sub, h.conn_tangent h' hz he, sub_self]
  · change traceOne p ((0 : Frm LorAlg) - 0)
    rw [sub_zero]
    exact EdgeAPI.traceOne_zero _
  · rw [EdgeAPI.traceTwo_iff hp]
    have hl : IsLinearMap ℝ (map₂ (insertJ (ESU.I₀ p))) := by poly_fam
    change pull₂ _ (map₂ _ ((s.rep g p).F - (s.rep g' p).F)) = 0
    rw [hl.map_sub, ← h.conclusion.curvature_eq hz.ge, ← h'.conclusion.curvature_eq hz.ge,
      (linear_two _).map_sub, hc, sub_self]

/-! ## Coordinate changes -/

lemma cd_pencil {k : ℕ∞ω} {v : V 4 → Mat 4 4} (hg : ContDiffAt ℝ k g x)
    (hv : ContDiffAt ℝ k v x) (t : ℝ) :
    ContDiffAt ℝ k (fun q => (g + q.1 • v) q.2) (t, x) :=
  (contDiffAt_snd.then_geo hg).add (contDiffAt_fst.smul (contDiffAt_snd.then_geo hv))

lemma Pencil.seats {s : Skin} {g v r x} (h : s.Pencil g v r x) :
    ∀ᶠ q : ℝ × V 4 in 𝓝 (0, x), s.Seat (g + q.1 • v) (r q.1) q.2 := by
  have hd := (cd_pencil h.smooth h.var 0).of_le (show 10 ≤ ∞ by decide)
  have hr := h.resid.of_le (show 10 ≤ ∞ by decide)
  have hn : s.Near x ((g + (0 : ℝ) • v) x) := by simpa using h.near
  have tendsto_snd : Tendsto Prod.snd (𝓝 ((0:ℝ), x)) (𝓝 x) := continuousAt_snd
  filter_upwards [tendsto_snd.eventually (s.nhds_dom h.mem), hd.eventually (by decide),
    hr.eventually (by decide),
    (tendsto_snd.prodMk_nhds hd.continuousAt).eventually (s.near_eventually h.mem hn),
    tendsto_snd.eventually h.symm.eventually_nhds, h.euler.eventually_nhds]
    with q hx hg hr' hn' hs he
  have ci : ContDiffAt ℝ 10 (Prod.mk q.1) q.2 := contDiffAt_const.prodMk contDiffAt_id
  exact ⟨hx, ci.then_geo hg, ci.then_geo hr', hn',
    hs.mono fun _ hy hp => (hy hp).1.add ((hy hp).2.smul q.1), ci.continuousAt.eventually he⟩

section
variable [CurvatureAPI] {t : Skin} {f : V 4 → V 4}

lemma Euler.change (h : t.Euler g r (f x))
    (hd : ContDiffAt ℝ 3 f x) (hj : (jacmat f x).det ≠ 0)
    (hm : Coord.IsMetricAt 2 (t.physical g) (f x))
    (he : s.physical g' =ᶠ[𝓝 x] Coord.pullback f (t.physical g))
    (hr : s.z x ^ 2 • r' x = t.z (f x) ^ 2 • Coord.pullback f r x) :
    s.Euler g' r' x := by
  rw [Euler, Coord.ricci_congr he, he.self_of_nhds, hm.ricci_pullback hd hj, hr]
  simp only [Coord.pullback]
  rw [← smul_pull, ← add_pull, h, smul_pull]

lemma Euler.of_change (h : t.Seat g r (f x)) (hd : ContDiffAt ℝ 3 f x)
    (hj : (jacmat f x).det ≠ 0) (hz : t.z ∘ f =ᶠ[𝓝 x] s.z)
    (hp : 0 < s.z x) :
    s.Euler (Coord.pullback f g) (Coord.pullback f r) x := by
  have ht : 0 < t.z (f x) := lt_of_lt_of_eq hp hz.self_of_nhds.symm
  refine (h.euler.self_of_nhds ht).change hd hj
    ((t.physical_metric (h.inside ht).metric ht.ne').of_le (by decide)) ?_ ?_
  · filter_upwards [hz] with y hy
    simp only [physical, Coord.pullback, smul_pull, show t.z (f y) = _ from hy]
  · rw [← hz.self_of_nhds]; rfl
end

structure Transition (s t : Skin) (f : V 4 → V 4) (x : V 4) : Prop where
  mem : x ∈ s.dom
  cd : ContDiffAt ℝ ∞ f x
  det : ∀ᶠ y in 𝓝 x, (jacmat f y).det ≠ 0
  z : t.z ∘ f =ᶠ[𝓝 x] s.z

namespace Transition
variable {t : Skin} {f : V 4 → V 4} (h : Transition s t f x)
include h

lemma smooth {k : ℕ∞ω} (hk : k ≤ ∞) (hg : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (Coord.pullback f g) x :=
  ((h.cd.of_le hk).then_geo hg).pull ((h.cd.jacmat (show ∞ + 1 ≤ ∞ from le_rfl)).of_le hk)

variable [CurvatureAPI]

lemma seat (hs : t.Seat g r (f x)) (hn : s.Near x (Coord.pullback f g x)) :
    s.Seat (Coord.pullback f g) (Coord.pullback f r) x := by
  refine ⟨h.mem, h.smooth (by decide) hs.smooth, h.smooth (by decide) hs.resid, hn, ?_, ?_⟩
  · filter_upwards [h.z, h.cd.continuousAt.eventually hs.symm] with y hz hy hp
    exact (hy (hp.trans_eq hz.symm)).pull _
  · filter_upwards [h.cd.continuousAt.eventually hs.eventually,
      (h.cd.of_le (show 3 ≤ ∞ by decide)).eventually (by decide), h.det, h.z.eventuallyEq_nhds]
      with y hy hd hj hz
    exact Euler.of_change hy hd hj hz

lemma fits (hs : t.Fits g r (f x)) (hn : s.Near x (Coord.pullback f g x)) :
    s.Fits (Coord.pullback f g) (Coord.pullback f r) x :=
  { h.seat hs.seat hn with smooth := h.smooth le_rfl hs.smooth, resid := h.smooth le_rfl hs.resid }

lemma pencil {g v r} (hs : t.Pencil g v r (f x)) (hn : s.Near x (Coord.pullback f g x)) :
    s.Pencil (Coord.pullback f g) (Coord.pullback f v) (fun c => Coord.pullback f (r c)) x := by
  have hc := (contDiffAt_snd (𝕜 := ℝ) (p := ((0:ℝ), x)) (n := ∞))
  have hf := contDiffAt_fst.prodMk (hc.then_geo h.cd)
  refine ⟨h.mem, h.smooth le_rfl hs.smooth, h.smooth le_rfl hs.var,
    (hf.then_geo hs.resid).pull (hc.then_geo (h.cd.jacmat le_rfl)), hn, ?_, ?_⟩
  · filter_upwards [h.z, h.cd.continuousAt.eventually hs.symm] with y hz hy hp
    exact (hy (hp.trans_eq hz.symm)).imp (·.pull _) (·.pull _)
  filter_upwards [hf.continuousAt.eventually hs.seats,
    hc.continuousAt.eventually ((h.cd.of_le (show 3 ≤ ∞ by decide)).eventually (by decide)),
    hc.continuousAt.eventually h.det, hc.continuousAt.eventually h.z.eventuallyEq_nhds]
    with q hq hd hj hz hp
  have e : Coord.pullback f (g + q.1 • v) = Coord.pullback f g + q.1 • Coord.pullback f v :=
    funext fun y => by simp [Coord.pullback, add_pull, smul_pull]
  rw [← e]
  exact Euler.of_change hq hd hj hz hp

end Transition

lemma transition_change (s t : Skin) (hx : x ∈ s.dom) : Transition s t (s.change t) x where
  mem := hx
  cd := s.contDiffAt_change t hx
  det := (s.nhds_dom hx).mono fun _ hy => s.det_change t hy
  z := (s.nhds_dom hx).mono fun _ hy => s.z_change t hy

lemma near_read (s t : Skin) (hx : x ∈ s.dom) (hn : t.Near (s.change t x) (g (s.change t x))) :
    s.Near x (s.read t g x) := by
  rwa [Near, s.pull_read t hx, ← s.showP_change t hx, t.framed_showP _ (s.change_mem t hx)]

lemma Fits.read_chart [CurvatureAPI] (s t : Skin) {x} (hx : x ∈ s.dom) {g r}
    (h : t.Fits g r (s.change t x)) :
    s.Fits (s.read t g) (s.read t r) x :=
  (s.transition_change t hx).fits h (s.near_read t hx h.near)

lemma Pencil.read_chart [CurvatureAPI] (s t : Skin) {x} (hx : x ∈ s.dom) {g v r}
    (h : t.Pencil g v r (s.change t x)) :
    s.Pencil (s.read t g) (s.read t v) (fun c => s.read t (r c)) x :=
  (s.transition_change t hx).pencil h (s.near_read t hx h.near)

lemma transition_twist (hx : twist x ∈ s.dom) : Transition s s twist x where
  mem := s.twist_mem_iff.mp hx
  cd := contDiff_twist.contDiffAt
  z := Eventually.of_forall fun _ => s.z_twist _
  det := Eventually.of_forall fun _ => by
    rw [jacmat_twist]
    norm_num [eta, Fin.prod_univ_succ]

lemma twisted_eq : twisted = Coord.pullback twist := by
  funext g x
  rw [Coord.pullback, jacmat_twist]
  rfl

lemma Seat.twist_chart [CurvatureAPI] (h : s.Seat g r (twist x))
    (hn : s.Near x (twisted g x)) :
    s.Seat (twisted g) (twisted r) x := by
  rw [twisted_eq] at hn ⊢
  exact (transition_twist h.mem).seat h hn

lemma Fits.twist_chart [CurvatureAPI] (h : s.Fits g r (twist x))
    (hn : s.Near x (twisted g x)) :
    s.Fits (twisted g) (twisted r) x := by
  rw [twisted_eq] at hn ⊢
  exact (transition_twist h.mem).fits h hn

lemma Pencil.twist_chart [CurvatureAPI] {g v r} (h : s.Pencil g v r (twist x))
    (hn : s.Near x (twisted g x)) :
    s.Pencil (twisted g) (twisted v) (fun c => twisted (r c)) x := by
  rw [twisted_eq] at hn ⊢
  exact (transition_twist h.mem).pencil h hn

end Skin

/-! ## Inversion -/

namespace Recipe

/-- Gauge and directly prescribed curvature components of a lift. -/
structure Trim (u : ESU → Phase) (p : ESU) : Prop where
  smooth : CmAt ESU 1 u p
  good : (u p).Good p
  c : (u p).c = 0
  torsion : map₂ TAlg.e (curvature u p) = 0
  spin : map₂ TAlg.γ (curvature u p) = ESU.z p • (u p).F

variable {p : ESU} {u : ESU → Phase} {f : ESU → Mat 4 4}

lemma trim_lift [GeoExterior] (hc : Close f p) (h : Regular 6 f p) (hz : ESU.z p ≠ 0) :
    Trim (lift f) p where
  smooth := h.lift_cd.of_le (by decide)
  good := phase_good (fixes_off f hz) _
  c := rfl
  torsion := by
    rw [curvature_lift]
    exact torsion_conn hc (h.conn_cd.of_le (by decide))
  spin := by rw [curvature_lift, lift_F, z_field_off _ hz]; rfl

section
variable {u v : Phase} (hz : ESU.z p ≠ 0) (hu : u.Good p) (hv : v.Good p)
  (he : u.solder = v.solder)

include he

lemma leg_unique (i) : (u.a i).e = (v.a i).e :=
  add_left_cancel (a := (ESU.A₀ i).e) (congrArg (fun m => Matrix.col m i) he)

include hz hu hv

lemma scale_unique (i) : (u.a i).lam = (v.a i).lam := by
  have h := congrArg Tcr.Ω ((hu.fixes i).trans (hv.fixes i).symm)
  change _ * _ - _ = _ * _ - _ at h
  rw [leg_unique he] at h
  exact mul_right_cancel₀ hz (sub_left_inj.mp h)

lemma a_unique (hg : ∀ i, (u.a i).γ = (v.a i).γ) : u.a = v.a := by
  funext i
  have h := congrArg Tcr.n ((hu.fixes i).trans (hv.fixes i).symm)
  change _ + _ + _ = _ + _ + _ at h
  rw [leg_unique he, hg] at h
  have hp : (u.a i).p = (v.a i).p :=
    smul_right_injective _ hz (add_right_cancel (add_right_cancel h))
  exact Prod.ext (scale_unique hz hu hv he i)
    (Prod.ext (leg_unique he i) (Prod.ext hp (hg i)))

omit he hz in
lemma good_ext (ha : u.a = v.a) (hc : u.c = v.c) (hf : u.F = v.F) : u = v := by
  have hb : u.b = v.b := by rw [hu.dual, hv.dual]; simp only [Phase.split, ha, hf, hc]
  exact Prod.ext ha (Prod.ext hb (Prod.ext hc hf))

end

def whole (u : Phase) := ESU.A₀ + u.a

lemma whole_lift (f : ESU → Mat 4 4) (p) : whole (lift f p) = conn f p := by
  rw [whole, lift_a, add_sub_cancel]

lemma curvature_eq (u : ESU → Phase) (p) :
    curvature u p = curv (whole (u p)) (Ed₁ (whole ∘ u) p) := by
  have e : (fun x => (toSplit u x).U) = whole ∘ u := rfl
  rw [curvature, e]
  simp only [curv, Function.comp_apply]

lemma whole_gamma (x : Phase) (i) : (whole x i).γ = (ESU.A₀ i).γ + (x.a i).γ := rfl
lemma whole_lam (x : Phase) (i) : (whole x i).lam = (ESU.A₀ i).lam + (x.a i).lam := rfl

lemma Trim.same_a [GeoExterior] (h : Trim u p) (hz : ESU.z p ≠ 0) (hc : Close f p)
    (he : ∀ᶠ q in 𝓝 p, (u q).solder = frame f q) :
    (u p).a = (lift f p).a := by
  have hv : (lift f p).Good p := phase_good (fixes_off f hz) _
  have hs := he.self_of_nhds.trans (lift_solder f p).symm
  have hd : CmAt ESU 1 (whole ∘ u) p := cmAt_const.add h.smooth.fst
  have hscale : (fun i => (whole (u p) i).lam) = scale f p := by
    funext i
    rw [← show (conn f p i).lam = scale f p i from rfl, ← whole_lift]
    rw [whole_lam, whole_lam, scale_unique hz h.good hv hs]
  have hgamma := (torsion_iff hc hd (he.mono fun _ hq => congrArg Matrix.col hq) hscale).mp
    (by simpa only [curvature_eq, Function.comp_apply] using h.torsion)
  apply a_unique hz h.good hv hs
  intro i
  have h₁ : (whole (u p) i).γ = (conn f p i).γ := congrFun hgamma i
  rw [← whole_lift] at h₁
  rw [whole_gamma, whole_gamma] at h₁
  exact add_left_cancel h₁

lemma Trim.unique [GeoExterior]
    (h : ∀ᶠ q in 𝓝 p, Trim u q ∧ ESU.z q ≠ 0 ∧ Close f q)
    (he : ∀ᶠ q in 𝓝 p, (u q).solder = frame f q) :
    u p = lift f p := by
  have ha : ∀ᶠ q in 𝓝 p, (u q).a = (lift f q).a := by
    filter_upwards [h, he.eventually_nhds] with q hq heq
    exact hq.1.same_a hq.2.1 hq.2.2 heq
  have hw : whole ∘ u =ᶠ[𝓝 p] conn f := ha.mono fun q hq =>
    (congrArg (ESU.A₀ + ·) hq).trans (whole_lift ..)
  obtain ⟨hu, hz, _⟩ := h.self_of_nhds
  refine good_ext hu.good (phase_good (fixes_off f hz) _) ha.self_of_nhds hu.c
    (smul_right_injective _ hz ?_)
  change _ • _ = _ • (lift f p).F
  rw [← hu.spin, curvature_eq, Ed₁_congr hw,
    show whole (u p) = conn f p from hw.self_of_nhds, lift_F, z_field_off _ hz]
  rfl

open Reflection

local notation "ι" => Reflection.inversion

lemma pull_a (u : ESU → Phase) :
    (fun q => (pullPhase ι u q).a) =
      (ι).pull (turnOne turnAlg) (fun q => (u q).a) :=
  funext fun _ => one_smul ℝ _

lemma pull_smooth [ReflectionAPI] {k : ℕ∞ω} (hk : k ≤ ∞) (h : CmAt ESU k u ((ι).map p)) :
    CmAt ESU k (pullPhase ι u) p :=
  ReflectionAPI.pull_smooth hk (ReflectionAPI.viaPhase_unit ι).toTurns ι h

lemma square_add (a b : Frm TAlg) :
    tSquare (a+b) = tSquare a + w11 TAlg.br a b + tSquare b := by
  have h (x y z w : TAlg) :
      (x+z).br (y+w) = x.br y + (x.br w - y.br z) + z.br w := by vring
  unfold tSquare w11
  simp only [Pi.add_apply, h]
  apply Prod.ext
  · rfl
  · funext i; fin_cases i <;> rfl

lemma curvature_diff [GeoExterior] (h : CmAt ESU 1 u p) :
    curvature u p = connDiff (fun q => (u q).a) p + tSquare (u p).a := by
  let a := fun q => (u q).a
  have e : whole ∘ u = (fun _ => ESU.A₀) + a := rfl
  rw [curvature_eq, e]
  unfold whole curv connDiff
  rw [Ed₁_add cmAt_const (show CmAt ESU 1 a p from h.fst), square_add,
    ← add_assoc, ← add_assoc, add_right_comm _ (Ed₁ a p), flat_A₀, zero_add]

lemma pull_curvature [GeoExterior] [ReflectionAPI] [CovarianceAPI]
    (h : CmAt ESU 1 u ((ι).map p)) :
    curvature (pullPhase ι u) p = turnTwo turnAlg p.2 (curvature u ((ι).map p)) := by
  have ha : CmAt ESU 1 (fun q => (u q).a) ((ι).map p) := h.fst
  have hl := ReflectionAPI.turnTwo_turns ReflectionAPI.turnAlg_unit.toTurns
  rw [curvature_diff (pull_smooth (by decide) h), curvature_diff h, pull_a,
    congrFun (pull_a u) p, connDiff_reflect ι ha, (hl.lin _).map_add]
  unfold Reflection.pull
  rw [CovarianceAPI.tSquare_turn]

lemma leg_turn (q) (x) :
    map₂ TAlg.e (turnTwo turnAlg q x) = turnTwo turnLeg q (map₂ TAlg.e x) := by
  unfold turnTwo
  rw [map_pull₂ (by poly_fam)]
  rfl

lemma spin_turn (q) (x) :
    map₂ TAlg.γ (turnTwo turnAlg q x) = turnTwo turnLor q (map₂ TAlg.γ x) := by
  unfold turnTwo
  rw [map_pull₂ (by poly_fam)]
  rfl

lemma Trim.invert [GeoExterior] [ReflectionAPI] [CovarianceAPI] (h : Trim u ((ι).map p)) :
    Trim (pullPhase ι u) p where
  smooth := pull_smooth (by decide) h.smooth
  good := (CovarianceAPI.good_inversion _ _).mpr h.good
  c := by
    change turnOne turnLor _ (u ((ι).map p)).c = 0
    have hl := ReflectionAPI.turnOne_turns ReflectionAPI.turnLor_unit.toTurns
    rw [h.c, (hl.lin _).map_zero]
  torsion := by
    have hl := ReflectionAPI.turnTwo_turns ReflectionAPI.turnLeg_unit.toTurns
    rw [pull_curvature h.smooth, leg_turn, h.torsion, (hl.lin _).map_zero]
  spin := by
    have hl := ReflectionAPI.turnTwo_turns ReflectionAPI.turnLor_unit.toTurns
    rw [pull_curvature h.smooth, spin_turn, h.spin, (hl.lin _).map_smul,
      ReflectionAPI.map_z, show connSign ι = 1 from rfl, one_mul]
    rfl

variable {g : ESU → Mat 4 4} [ReflectionAPI] [CovarianceAPI]

lemma frame_invert (hc : Close f ((ι).map p))
    (he : g p = pull (f ((ι).map p)) (rot4 p.2)) :
    frame g p = turnSolder p.2 (frame f ((ι).map p)) := by
  rw [frame, he]
  refine coframeAt_pull (readyAt hc) (ReflectionAPI.rot4_orth' _) (Skin.mirrorRot_eta p)
    (.inl ?_)
  have hi := CovarianceAPI.turn_I ι p
  rw [show connSign ι = 1 from rfl, one_smul] at hi
  exact congrArg Tcr.n hi

variable [GeoExterior]

lemma invert
    (hf : ∀ᶠ q in 𝓝 p, Close f ((ι).map q) ∧ Regular 6 f ((ι).map q))
    (hg : ∀ᶠ q in 𝓝 p, Close g q ∧ Regular 6 g q)
    (he : ∀ᶠ q in 𝓝 p, g q = pull (f ((ι).map q)) (rot4 q.2)) :
    lift g p = pullPhase ι (lift f) p := by
  have hs : ∀ᶠ q in 𝓝 p, (pullPhase ι (lift f) q).solder = frame g q := by
    filter_upwards [hf, he] with q hq eq
    change (viaPhase _ _ _).solder = _
    rw [CovarianceAPI.solder_inversion, lift_solder, frame_invert hq.1 eq]
  have cu := (pull_smooth (by decide) hf.self_of_nhds.2.lift_cd).continuousAt
  have cg := hg.self_of_nhds.2.lift_cd.continuousAt
  have := nhds_off_neBot p
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{q | ESU.z q ≠ 0}] p)
    cg.continuousWithinAt cu.continuousWithinAt ?_
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [hf.eventually_nhds, hg.eventually_nhds, hs.eventually_nhds]
    with q hfq hgq hsq hz
  symm
  apply Trim.unique _ hsq
  filter_upwards [hfq, hgq, (ESU.cm_z (k := 0) q).continuousAt.eventually_ne
    (show ESU.z q ≠ 0 from hz)] with y hy hy' hz'
  have hi : ESU.z ((ι).map y) ≠ 0 := by
    rwa [ReflectionAPI.map_z, show connSign ι = 1 from rfl, one_mul]
  exact ⟨(trim_lift hy.1 hy.2 hi).invert, hz', hy'.1⟩

end Recipe

namespace Skin.Seat
open Cartan Action.Adapter Recipe

lemma rep_twisted_eq [ConformalAPI] [CurvatureAPI] [InitialAPI] [RawAPI]
    [GeoExterior] [CovarianceAPI] [ReflectionAPI]
    {s : Skin} {g r x} (h : s.Seat g r (twist x)) (hn : s.Near x (twisted g x)) :
    s.rep (twisted g) (s.showP x) = pullPhase .inversion (s.rep g) (s.showP x) := by
  have h' := h.twist_chart hn
  apply Recipe.invert <;> rw [s.eventually_showP h'.mem]
  · filter_upwards [(contDiff_twist (k := 0)).continuous.continuousAt.eventually h.eventually]
      with y hy
    rw [← show s.showP (twist y) = Reflection.inversion.map (s.showP y) from s.showP_twist y]
    exact ⟨hy.close, hy.regular⟩
  · exact h'.eventually.mono fun _ hy => ⟨hy.close, hy.regular⟩
  · exact h'.eventually.mono fun _ hy => s.framed_twisted g hy.mem

end Skin.Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo
