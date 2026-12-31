module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.CurvatureFn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Lift equation and regularity through conformal infinity

1. The prescription ensures three components of the residual vanish off the
   wall: the parallel tractor equation, torsion and rotation curvature.
   Consequently the entire residual there on the physical side follows
   from `exact_of_torsion`. We invoke it in coordinates and transport.
2. Use the defect and interior identities to show the vanishing needed
   for divisions by the defining function.
3. Continue the equations through the wall. This gives `Output`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing

open _root_.Set
open _root_.Filter hiding map₂
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action Action.Adapter

local notation "MM" => Mat 4 4

section
variable {k : ℕ∞ω} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma Extensions.ContDiffAt.then_geo {x : E} {f : E → F} {g : F → G}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (g ∘ f) x := hg.comp x hf

end

lemma linear_hWedge (e : Frm (V 4)) : IsLinearMap ℝ (hWedge e) := by poly_fam

namespace Recipe

variable {p : ESU} {k : ℕ∞ω}

def underlying (f : ESU → MM) (p : ESU) : Raw := (ESU.I₀ p, conn f p, field f p)

def rcurv (A : ESU → Frm TAlg) (p : ESU) := curv (A p) (Ed₁ A p)

/-- The phase source contribution in terms of the current. -/
def source (I : Tcr) (Y : Current) : Res :=
  (0, 0, -gSource I Y, hTarget I.Ω Y)

lemma linear_source (I : Tcr) : IsLinearMap ℝ (source I) := by poly_fam

private lemma unsplit_zero (x : Raw) (dI dA dr) (Y : Current) :
    unsplit x dI dA dr 0 = unsplit x dI dA dr Y + source x.I Y := by
  unfold unsplit source
  apply Prod.ext (add_zero _).symm
  apply Prod.ext (add_zero _).symm
  apply Prod.ext
  · change _ + gSource _ _ = (_ + gSource _ _) + _
    rw [add_neg_cancel_right]
    rw [show gSource x.I 0 = 0 by vring, add_zero]
  · change _ - hTarget _ _ = (_ - hTarget _ _) + _
    rw [sub_add_cancel, show hTarget x.I.Ω 0 = 0 by vring, sub_zero]

private lemma raw_null (I : Tcr) (A : Frm TAlg) (r : Two LorAlg) :
    Split.raw (I, A, r, 0) 0 = (I, A, r) := by vring

private lemma toRawError_zero (r : Res) : toRawError 0 r = r := by vring

variable {f : ESU → MM} {Y : Current}

def Solved (f : ESU → MM) (p : ESU) (Y : Current) : Prop :=
  rawError (underlying f) p Y = 0

lemma curvature_lift (f : ESU → MM) (p : ESU) :
    curvature (lift f) p = rcurv (conn f) p := by
  rw [curvature, split_lift]
  rfl

lemma Solved.rcurv_eq (h : Solved f p Y) :
    rcurv (conn f) p = map₂ (insertJ (ESU.I₀ p)) (field f p) :=
  sub_eq_zero.mp (congrArg Res.F h)

lemma Solved.hw (h : Solved f p Y) :
    hWedge (frame f p).col (field f p) = hTarget (ESU.z p) Y :=
  sub_eq_zero.mp (congrArg Res.H h)

variable [GeoExterior]

lemma underlying_cm (hk : k ≤ ∞) (h : Regular k f p) :
    CmAt ESU k (underlying f) p :=
  ((cm_I₀ p).of_le hk).prodMk
    ((h.conn_cd.of_le (le_trans le_self_add le_self_add)).prodMk h.field_cd)

lemma toRaw_lift (f : ESU → MM) : toRaw (lift f) = underlying f := by
  funext q
  have hd : Ed₁ (fun _ => (0 : Frm LorAlg)) q = 0 :=
    Ed₁_linear (b := fun _ : LorAlg => (0 : LorAlg)) (by poly_fam)
      (cmAt_const (y := 0))
  rw [toRaw, split_lift]
  change Split.raw _ (Ed₁ (fun _ => 0) _) = _
  rw [hd]
  exact raw_null ..

lemma Solved.residual_eq [RawAPI] (h : Solved f p Y) (hcd : CmAt ESU 2 (lift f) p) :
    residual (lift f) p = source (ESU.I₀ p) Y := by
  have e : rawError (underlying f) p 0 = residual (lift f) p := by
    rw [← toRaw_lift, rawError_toRaw hcd]
    exact toRawError_zero _
  rw [← e, rawError, unsplit_zero _ _ _ _ Y, ← rawError, show _ from h, zero_add]
  rfl

end Recipe

/-! ## Some exterior algebra -/

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {b : E → F}

omit [Module ℝ E] in
lemma two_ext {v w : Two E} (h : ∀ i j, v.get i j = w.get i j) : v = w := by
  rw [← v.two_get, ← w.two_get, show v.get = w.get from funext fun i => funext (h i)]

lemma get_map₂ (hb : IsLinearMap ℝ b) (v : Two E) (i j : Fin 4) :
    (map₂ b v).get i j = b (v.get i j) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact hb.map_zero.symm | exact (hb.map_neg _).symm

lemma get_zero (i j : Fin 4) : (0 : Two E).get i j = 0 :=
  get_map₂ (b := fun _ : ℝ => (0 : E)) (by constructor <;> simp) 0 i j

lemma map_pull₂ (hb : IsLinearMap ℝ b) (P : MM) (v : Two E) :
    map₂ b (pull₂ P v) = pull₂ P (map₂ b v) :=
  two_ext fun _ _ => by simp only [pull₂_get, get_map₂ hb, sum4_eq, hb.map_sum, hb.map_smul]

lemma pull₂_zero (P : MM) : pull₂ P (0 : Two E) = 0 :=
  two_ext fun _ _ => by simp only [pull₂_get, get_zero, sum4_eq, smul_zero, Finset.sum_const_zero]

lemma map_pull₁ (hb : IsLinearMap ℝ b) (P : MM) (v : Frm E) :
    (fun i => b (pull₁ P v i)) = pull₁ P (b ∘ v) := by
  funext i
  simp only [pull₁, push, sum4_eq, Function.comp_apply, hb.map_sum, hb.map_smul]

lemma push_zero (P : MM) : push P (0 : Frm E) = 0 := by
  funext i; simp [push, sum4_eq]

lemma pull₁_zero (P : MM) : pull₁ P (0 : Frm E) = 0 := push_zero _

lemma pull₃_zero (P : MM) : pull₃ P (0 : Tri E) = 0 := push_zero _
end

lemma pullRes_cancel {P Q : MM} (hp : P * Q = 1) (x : Res) :
    pullRes Q (pullRes P x) = x := by
  simp only [pullRes, Res.E, Res.F, Res.G, Res.H, ← pull₁_mul, ← pull₂_mul, ← pull₃_mul,
    hp, pull₁_one, pull₂_one, pull₃_one]
  rfl

lemma pullRes_zero (P : MM) : pullRes P 0 = 0 :=
  Prod.ext (pull₁_zero _) (Prod.ext (pull₂_zero _) (Prod.ext (pull₃_zero _) (pull₃_zero _)))

namespace Recipe

variable {f : ESU → MM} {p : ESU}

/-- The residual components zero by construction off-wall. -/
structure Built (x : Res) : Prop where
  E : x.E = 0
  e : map₂ TAlg.e x.F = 0
  spin : map₂ TAlg.γ x.F = 0

lemma Built.torsion {x : Res} (h : Built x) (i j) : (x.F.get i j).e = 0 := by
  rw [← get_map₂ (b := TAlg.e) (by poly_fam), h.e, get_zero]

lemma Built.rotation {x : Res} (h : Built x) (i j) : (x.F.get i j).γ = 0 := by
  rw [← get_map₂ (b := TAlg.γ) (by poly_fam), h.spin, get_zero]

lemma Built.pull {x : Res} (h : Built x) (P : MM) : Built (pullRes P x) := by
  constructor
  · change pull₁ _ _ = _
    rw [h.E, pull₁_zero]
  · change map₂ _ (pull₂ _ _) = _
    rw [map_pull₂ (by poly_fam), h.e, pull₂_zero]
  · change map₂ _ (pull₂ _ _) = _
    rw [map_pull₂ (by poly_fam), h.spin, pull₂_zero]

private lemma par_shift (I : Tcr) (A B : Frm TAlg) (dI : Frm Tcr) :
    par I A dI = par I B dI + tAct (A - B) I := by vring

lemma e_err (I : Tcr) (r : Two LorAlg) (C : Two TAlg) :
    map₂ TAlg.e (C - map₂ (insertJ I) r) = map₂ TAlg.e C := by vring

lemma gamma_err (I : Tcr) (r : Two LorAlg) (C : Two TAlg) :
    map₂ TAlg.γ (C - map₂ (insertJ I) r) = map₂ TAlg.γ C - I.Ω • r := by vring

lemma built [GeoExterior] (hc : Close f p) (hz : ESU.z p ≠ 0)
    (h : CmAt ESU 1 (conn f) p) (Y : Current) :
    Built (rawError (underlying f) p Y) := by
  constructor
  · change par (ESU.I₀ p) (conn f p) (Ed ESU.I₀ p) = _
    rw [par_shift _ _ ESU.A₀, par_I₀, fixes_off f hz, add_zero]
  · change map₂ _ (_ - map₂ _ _) = _
    rw [e_err]
    exact torsion_conn hc h
  · change map₂ _ (_ - map₂ _ _) = _
    rw [gamma_err]
    exact sub_eq_zero.mpr (z_field_off f hz).symm

end Recipe

open Geo.Extensions

namespace Skin

open Recipe

/-! ## Solder and current -/

/-- Solder in coordinates. -/
def actual (s : Skin) (x : V 4) (g : MM) : MM := s.solderAt x g * s.jac x

/-- Cartan current in frame components. -/
def message (s : Skin) (x : V 4) (g r : MM) : Current :=
  let e := s.actual x g
  pull₃ (s.toCoord (s.showP x)) (current e (reverseTr (pull ESU.eta e) r))

variable {s : Skin} {x : V 4} {k : ℕ∞ω}

lemma frame_framed (hx : x ∈ s.dom) (g : V 4 → MM) :
    frame (s.framed g) (s.showP x) = s.solderAt x (g x) := by
  rw [frame, s.framed_showP _ hx]
  rfl

lemma solder_rep (hx : x ∈ s.dom) (g : V 4 → MM) :
    (s.rep g (s.showP x)).solder = s.solderAt x (g x) :=
  (lift_solder ..).trans (frame_framed hx _)

section

variable {g : MM}

lemma Near.det_solder (h : s.Near x g) : (s.solderAt x g).det ≠ 0 :=
  (readyAt h).det

lemma Near.det_actual (h : s.Near x g) (hx : x ∈ s.dom) : (s.actual x g).det ≠ 0 := by
  rw [actual, Matrix.det_mul]
  exact mul_ne_zero h.det_solder (s.det_jac hx)

lemma Near.pull_solder (h : s.Near x g) (hg : g.IsSymm) :
    pull ESU.eta (s.solderAt x g) = pull g (s.toCoord (s.showP x)) :=
  (readyAt h).pull_eta (taper_transpose _) (hg.pull _)

lemma Near.pull_actual (h : s.Near x g) (hx : x ∈ s.dom) (hg : g.IsSymm) :
    pull ESU.eta (s.actual x g) = g := by
  rw [actual, pull_mul, h.pull_solder hg, ← pull_mul, s.toCoord_mul_jac hx, pull_one]

lemma Near.det_metric (h : s.Near x g) (hx : x ∈ s.dom) :
    (pull ESU.eta (s.actual x g)).det ≠ 0 := by
  rw [Recipe.eta_eq]
  exact det_pull_eta (h.det_actual hx)

lemma Near.det (h : s.Near x g) (hx : x ∈ s.dom) (hg : g.IsSymm) : g.det ≠ 0 := by
  rw [← h.pull_actual hx hg]
  exact h.det_metric hx
end

section

variable (s)

lemma sourceAt_eq (x : V 4) (g r : MM) :
    s.sourceAt x g r = Recipe.source (ESU.I₀ (s.showP x)) (s.message x g r) := by
  unfold sourceAt
  rw [← s.z_showP]
  rfl

lemma linear_message (x : V 4) (g : MM) : IsLinearMap ℝ (s.message x g) := by
  let e := s.actual x g
  have hp : IsLinearMap ℝ (pull₃ (s.toCoord (s.showP x)) : Current → Current) := by poly_fam
  have hr : IsLinearMap ℝ (reverseTr (pull ESU.eta e)) :=
    ⟨fun _ _ => reverseTr_add .., fun _ _ => reverseTr_smul ..⟩
  have hc : IsLinearMap ℝ (current e) :=
    ⟨fun _ _ => current_add .., fun _ _ => current_smul ..⟩
  exact hp.comp (hc.comp hr)

lemma linear_sourceAt (x : V 4) (g : MM) : IsLinearMap ℝ (s.sourceAt x g) := by
  rw [funext (s.sourceAt_eq x g)]
  exact (linear_source _).comp (s.linear_message _ _)

variable [GeoExterior]

lemma cd_I : ContDiff ℝ ∞ (ESU.I₀ ∘ s.showP) :=
  cm_flat_iff.mp (cm_I₀.comp s.cd_showP)

lemma cd_normal : ContDiff ℝ ∞ (normal ∘ s.showP) :=
  cm_flat_iff.mp (cm_normal.comp s.cd_showP)

/-- Slotwise smooth dependence. -/
lemma contDiffAt_solder (hx : x ∈ s.dom) {g} (hg : s.Near x g) :
    ContDiffAt ℝ ∞ (Function.uncurry s.solderAt) (x, g) := by
  have hc := (s.coordContDiffAt (k := ∞) hx).comp (x,g) contDiffAt_fst
  have ht : ContDiff ℝ ∞ taper := by poly_fam
  have h := ((ht.comp s.cd_normal).comp contDiff_fst).contDiffAt.prodMk (contDiffAt_snd.pull hc)
  exact h.then_geo (cd_coframe (readyAt hg).smooth)

lemma contDiffAt_scale (hx : x ∈ s.dom) {g} (hg : s.Near x g) :
    ContDiffAt ℝ ∞ (Function.uncurry s.scaleAt) (x, g) := by
  have ht : ContDiff ℝ ∞ (Function.uncurry scaleNum) := by poly_fam
  exact ((s.cd_normal.comp contDiff_fst).contDiffAt.prodMk
    (s.contDiffAt_solder hx hg)).then_geo ht.contDiffAt

lemma contDiffAt_message (hx : x ∈ s.dom) {g} (hg : s.Near x g) (r) :
    ContDiffAt ℝ ∞ (fun q => s.message q.1 q.2.1 q.2.2) (x,g,r) := by
  have h1 : ContDiffAt ℝ ∞ Prod.fst (x,g,r) := contDiffAt_fst
  have he := ((h1.prodMk contDiffAt_snd.fst).then_geo (s.contDiffAt_solder hx hg)).matrix_mul
    (h1.then_geo (s.contDiffAt_jac hx))
  have hy := cd_current he (hg.det_actual hx)
    (cd_reverseTr (contDiffAt_const.pull he) (hg.det_metric hx) contDiffAt_snd.snd)
  have hp : ContDiff ℝ ∞ (Function.uncurry (pull₃ : MM → Current → Current)) := by poly_fam
  exact ((h1.then_geo (s.coordContDiffAt hx)).prodMk hy).then_geo hp.contDiffAt

lemma contDiffAt_source (hx : x ∈ s.dom) {g} (hg : s.Near x g) (r) :
    ContDiffAt ℝ ∞ (fun q => s.sourceAt q.1 q.2.1 q.2.2) (x,g,r) := by
  simp only [sourceAt_eq]
  have hs : ContDiff ℝ ∞ (Function.uncurry Recipe.source) := by poly_fam
  exact ((s.cd_I.comp contDiff_fst).contDiffAt.prodMk
    (s.contDiffAt_message hx hg r)).then_geo hs.contDiffAt
end

variable {g : V 4 → MM}

/-! ## Coordinate calculation -/

/-- Positive-side patch hypotheses, prior to identifying defect. -/
structure Inside (s : Skin) (g : V 4 → MM) (x : V 4) : Prop where
  mem : x ∈ s.dom
  pos : 0 < s.z x
  cd : ContDiffAt ℝ 10 g x
  near : s.Near x (g x)
  symm : ∀ᶠ y in 𝓝 x, (g y).IsSymm

lemma pos_nhds (hz : 0 < s.z x) : ∀ᶠ y in 𝓝 x, 0 < s.z y :=
  (s.contDiff_z (k := 1)).continuous.continuousAt.eventually (lt_mem_nhds hz)

lemma Seat.inside {r} (h : s.Seat g r x) (hz : 0 < s.z x) : s.Inside g x :=
  ⟨h.mem, hz, h.smooth, h.near,
    (h.symm.and (pos_nhds hz)).mono fun _ hy => hy.1 hy.2.le⟩

def coordinate (s : Skin) (g : V 4 → MM) :=
  rawPull s.showP (underlying (s.framed g))

lemma jac_frameJac (hx : x ∈ s.dom) :
    s.jac x = ESU.frameJac s.showP x := s.jac_full hx

lemma coordinate_cof (hx : x ∈ s.dom) :
    (s.coordinate g x).cof = s.actual x (g x) := by
  rw [coordinate, rawPull, pullRawAt_cof, ← jac_frameJac hx, actual, ← frame_framed hx]
  rfl

lemma coordinate_Ω (s : Skin) (x : V 4) :
    (s.coordinate g x).I.Ω = s.z x := s.z_showP _

lemma coordinate_cap (hx : x ∈ s.dom) (hn : s.Near x (g x)) (hg : (g x).IsSymm) :
    (cap (s.coordinate g)).g x = g x := by
  change pull (eta 4) (s.coordinate g x).cof = _
  rw [coordinate_cof hx, ← Recipe.eta_eq]
  exact hn.pull_actual hx hg

lemma coordinate_d (hx : x ∈ s.dom) :
    (s.coordinate g x).d =
      lowerR (s.actual x (g x)) (pull₂ (s.jac x) (field (s.framed g) (s.showP x))) := by
  rw [← coordinate_cof (g := g) hx, jac_frameJac hx]
  rfl

lemma coordinate_dot [GeoExterior] (s : Skin) (g) (x : V 4) :
    (s.coordinate g x).I.dot (s.coordinate g x).I = 1 :=
  dot_I₀ _

lemma coordinate_unsplit [RawAPI] (hx : x ∈ s.dom)
    (h : CmAt ESU 1 (underlying (s.framed g)) (s.showP x)) (Y : Current) :
    unsplitAt (s.coordinate g) x (pull₃ (s.jac x) Y) =
      pullRes (s.jac x) (rawError (underlying (s.framed g)) (s.showP x) Y) := by
  rw [jac_frameJac hx]
  exact unsplit_rawPull (s.cd_showP _) h Y

lemma kulkarni_adjustP {g : MM} (hg : g.IsSymm) (hd : g.det ≠ 0)
    (p : MM) (w : ℝ) (r : MM) :
    kulkarni g (adjustP g p w (reverseTr g r)) =
      kulkarni g p - (w^2 / 2) • correction g r := by
  rw [adjustP, kulkarni_sub, kulkarni_smul, correction, metricTrace_reverseTr hg hd,
    reverseTr, sub_sub, ← add_smul]
  rw [show ∀ a : ℝ, a/2 + -a/3 = a/6 by intro; ring]

namespace Inside

variable (h : s.Inside g x)
include h

lemma eventually : ∀ᶠ y in 𝓝 x, s.Inside g y := by
  filter_upwards [s.nhds_dom h.mem, pos_nhds h.pos, h.cd.eventually (by decide),
    (continuousAt_id.prodMk_nhds h.cd.continuousAt).eventually (s.near_eventually h.mem h.near),
    h.symm.eventually_nhds] with _ hm hp hc hn hs
  exact ⟨hm, hp, hc, hn, hs⟩

lemma compact_eq : (cap (s.coordinate g)).g =ᶠ[𝓝 x] g :=
  h.eventually.mono fun _ hy => coordinate_cap hy.mem hy.near hy.symm.self_of_nhds

lemma physical_eq : (cap (s.coordinate g)).physical =ᶠ[𝓝 x] s.physical g := by
  filter_upwards [h.compact_eq] with y he
  rw [physical, Cartan.Cap.physical, inv_pow, ← s.coordinate_Ω (g := g), he]
  rfl

lemma close : Close (s.framed g) (s.showP x) := (s.near_iff h.mem g).mp h.near

lemma off : ESU.z (s.showP x) ≠ 0 := by rw [s.z_showP]; exact h.pos.ne'

variable [GeoExterior]

lemma regular : Regular 6 (s.framed g) (s.showP x) :=
  regular_off h.off (by decide) h.close (s.cm_framed h.mem h.cd)

lemma underlying_cd : CmAt ESU 1 (underlying (s.framed g)) (s.showP x) :=
  (underlying_cm (by decide) h.regular).of_le (by decide)

variable [RawAPI]

lemma coordinate_cd : ContDiffAt ℝ 3 (s.coordinate g) x :=
  contDiffAt_rawPull (by decide) (s.cd_showP _)
    ((underlying_cm (by decide) h.regular).of_le (by decide))

lemma coordinate_built : Built (unsplitAt (s.coordinate g) x 0) := by
  rw [← pull₃_zero (s.jac x), coordinate_unsplit h.mem h.underlying_cd]
  exact (built h.close h.off (h.regular.conn_cd.of_le (by decide)) _).pull _

lemma solved_of_exact {Y} (he : Exact (s.coordinate g) 1 x Y) :
    Solved (s.framed g) (s.showP x) (pull₃ (s.toCoord (s.showP x)) Y) := by
  rw [Solved, ← pullRes_cancel (s.jac_mul_toCoord h.mem) (rawError ..),
    ← coordinate_unsplit h.mem h.underlying_cd,
    ← pull₃_mul, s.toCoord_mul_jac h.mem, pull₃_one, he.eqn, pullRes_zero]

/-- Full sourced equations and curvature formula on the physical interior. -/
lemma interior [InitialAPI] {r} (he : s.Euler g r x) :
    Solved (s.framed g) (s.showP x) (s.message x (g x) (r x)) ∧
    s.z x • (s.coordinate g x).d =
      Coord.weyl g x + (s.z x ^ 2 / 2) • correction (g x) (r x) := by
  have hg := h.symm.self_of_nhds
  obtain ⟨hx, hw⟩ := exact_of_torsion (s := r x) h.coordinate_cd
    (by rw [coordinate_cof h.mem]; exact h.near.det_actual h.mem)
    (by rw [coordinate_Ω]; exact h.pos.ne') (s.coordinate_dot ..)
    (h.eventually.mono fun _ hy => hy.coordinate_built.E)
    (h.eventually.mono fun _ hy => hy.coordinate_built.torsion)
    (h.eventually.mono fun _ hy => hy.coordinate_built.rotation) (by
      rw [Coord.ricci_congr h.physical_eq, h.physical_eq.self_of_nhds, coordinate_Ω, mul_one]
      exact he)
  constructor
  · rw [coordinate_cof h.mem, h.compact_eq.self_of_nhds] at hx
    rw [message, h.near.pull_actual h.mem hg]
    exact h.solved_of_exact hx
  · rw [coordinate_Ω, h.compact_eq.self_of_nhds, Coord.schouten_congr h.compact_eq,
      Coord.riemann_congr h.compact_eq, kulkarni_adjustP hg (h.near.det h.mem hg),
      sub_sub_eq_add_sub] at hw
    rw [hw, Coord.weyl]
    abel

end Inside

lemma message_ne {g r} (hx : x ∈ s.dom) (hn : s.Near x g)
    (h : s.message x g r = 0) : r = 0 := by
  have e := congrArg (pull₃ (s.jac x)) h
  rw [message, ← pull₃_mul, s.toCoord_mul_jac hx, pull₃_one, pull₃_zero,
    ← current_zero (s.actual x g)] at e
  have e' := current_injective (hn.det_actual hx) e
  have hs : (pull ESU.eta (s.actual x g)).IsSymm := Matrix.IsSymm.pull eta_transpose _
  rw [← reverseTr_invol hs (hn.det_metric hx) r, e', reverseTr_zero]

lemma fits_background [GeoExterior] [RawAPI] [InitialAPI]
    (s : Skin) (hx : x ∈ s.dom) : s.Fits s.bg 0 x := by
  have hs := s.isSymm_bg
  refine ⟨hx, s.contDiff_bg.contDiffAt, contDiffAt_const, s.near_background hx,
    .of_forall (fun y _ => hs y), ?_⟩
  filter_upwards [s.nhds_dom hx] with y hy hz
  have hi : s.Inside s.bg y :=
    ⟨hy, hz, s.contDiff_bg.contDiffAt, s.near_background hy, .of_forall hs⟩
  let g := s.physical s.bg
  let r := (s.z y ^ 2)⁻¹ • (Coord.ricci g y + (3 : ℝ) • g y)
  have he : s.Euler s.bg (fun _ => r) y :=
    (smul_inv_smul₀ (pow_ne_zero 2 hz.ne') _).symm
  have hw := (hi.interior he).1.hw
  have he' : field (s.framed s.bg) (s.showP y) = 0 := by
    rw [field_congr (s.framed_background hy), field_empty]
    rfl
  rw [he', s.z_showP] at hw
  have er : r = 0 := by
    apply message_ne hy hi.near
    rw [(linear_hWedge _).map_zero] at hw
    funext i
    have e : s.z y • s.message y (s.bg y) r i = 0 := congrArg Prod.snd (congrFun hw.symm i)
    exact (smul_eq_zero.mp e).resolve_left hz.ne'
  rw [er] at he
  exact he

/-! ## Compact Ricci equation

Clear its singular powers to read the wall normalization.
-/

open Cartan (metricTrace cd_metricTrace metricTrace_smul_right metricTrace_self)

lemma physical_smul (hz : s.z x ≠ 0) : s.z x ^ 2 • s.physical g x = g x :=
  smul_inv_smul₀ (pow_ne_zero _ hz) _

lemma physical_metric (s : Skin) (h : Coord.IsMetricAt k g x) (hz : s.z x ≠ 0) :
    Coord.IsMetricAt k (s.physical g) x where
  contDiffAt :=
    ((s.contDiff_z.contDiffAt.pow 2).inv (pow_ne_zero _ hz)).smul h.contDiffAt
  eventually_isSymm := h.eventually_isSymm.mono fun _ hg => hg.smul _
  det_ne := by
    rw [physical, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hz))) h.det_ne

lemma Inside.metric (h : s.Inside g x) : Coord.IsMetricAt 10 g x :=
  ⟨h.cd, h.symm, h.near.det h.mem h.symm.self_of_nhds⟩

def gradSq (s : Skin) (g : V 4 → MM) (x : V 4) : ℝ :=
  bil (g x)⁻¹ (s.dz x) (s.dz x)

def compactP (s : Skin) (g : V 4 → MM) (x : V 4) : MM :=
  s.z x ^ 2 • Coord.schouten g x +
    (s.z x • Coord.hessian g s.z x - (s.gradSq g x / 2) • g x)

def compactRic (s : Skin) (g : V 4 → MM) (x : V 4) : MM :=
  (2 : ℝ) • s.compactP g x + metricTrace (g x) (s.compactP g x) • g x

lemma trace_smul {c : ℝ} (hc : c ≠ 0) (g p : MM) :
    metricTrace (c • g) (c • p) = metricTrace g p := by
  simp only [metricTrace, Coord.inv_smul, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hc, one_mul]

lemma compactP_eq [ConformalAPI] (hg : Coord.IsMetricAt 2 g x) (hz : s.z x ≠ 0) :
    s.compactP g x = s.z x ^ 2 • Coord.schouten (s.physical g) x := by
  have he := ConformalAPI.conformal_schouten hg (s.physical_metric hg hz)
    s.contDiff_z.contDiffAt hz
    (((s.contDiff_z (k := 1)).continuous.continuousAt.eventually_ne hz).mono
      fun _ hy => (physical_smul hy).symm)
  change _ = _ - s.gradSq g x • _ at he
  rw [compactP]
  linear_combination (norm := module) - (1/2 : ℝ) • he

lemma compactRic_eq [ConformalAPI] (hg : Coord.IsMetricAt 2 g x) (hz : s.z x ≠ 0) :
    s.compactRic g x = s.z x ^ 2 • Coord.ricci (s.physical g) x := by
  rw [compactRic, compactP_eq hg hz, ← physical_smul (g := g) hz, trace_smul (pow_ne_zero _ hz),
    (s.physical_metric hg hz).ricci_schouten, smul_add]
  exact congrArg₂ (· + ·) (smul_comm ..) (smul_comm ..)

lemma compactRic_wall {g : V 4 → MM} (hg : (g x).IsSymm) (hd : (g x).det ≠ 0)
    (hz : s.z x = 0) :
    s.compactRic g x = (-3 * s.gradSq g x) • g x := by
  rw [compactRic, compactP, hz, sq, mul_zero, zero_smul, zero_smul, zero_sub, zero_add,
    ← neg_smul, metricTrace_smul_right, metricTrace_self hg hd, smul_smul, ← add_smul]
  exact congrArg (· • g x) (by ring)

lemma cd_correction {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω} {g r : E → MM} {x : E}
    (hg : ContDiffAt ℝ k g x) (hd : (g x).det ≠ 0) (hr : ContDiffAt ℝ k r x) :
    ContDiffAt ℝ k (fun y => correction (g y) (r y)) x :=
  hg.kulkarni (hr.sub (((Cartan.cd_metricTrace hg hd hr).div_const _).smul hg))

section CompactCD

open Coord.CurvatureFn

lemma cd_curvature (hg : ContDiffAt ℝ (k+1+1) g x) (hd : (g x).det ≠ 0) :
    ContDiffAt ℝ k (Coord.schouten g) x ∧ ContDiffAt ℝ k (Coord.weyl g) x := by
  have h2 : ContDiffAt ℝ 2 g x :=
    hg.of_le (add_le_add_left (add_le_add_left (show 0 ≤ k from zero_le) 1) 1)
  have he := (h2.eventually (by decide)).and (hg.matrix_det.continuousAt.eventually_ne hd)
  exact ⟨((cd_j2 hg).then_geo (cd_schouten hd)).congr_of_eventuallyEq
      (he.mono fun _ hy => (schouten_j2 hy.1 hy.2).symm),
    ((cd_j2 hg).then_geo (cd_weyl hd)).congr_of_eventuallyEq
      (he.mono fun _ hy => (weyl_j2 hy.1 hy.2).symm)⟩

lemma contDiff_dz (s : Skin) : ContDiff ℝ k s.dz :=
  contDiff_pi.mpr fun i => s.contDiff_z.pd i le_rfl

lemma cd_hessian (s : Skin) (hg : ContDiffAt ℝ (k+1) g x) (hd : (g x).det ≠ 0) :
    ContDiffAt ℝ k (Coord.hessian g s.z) x := by
  have hc : ContDiffAt ℝ k (Coord.christ g) x :=
    (cd_j1 hg).then_geo (cd_christ hd)
  refine contDiffAt_matrix.mpr fun i j => ?_
  have h (a : Fin 4) := contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hc a) i) j
  exact ((s.contDiff_z.pd j le_rfl).pd i le_rfl).contDiffAt.sub
    (ContDiffAt.sum fun a _ => (h a).mul (s.contDiff_z.pd a le_rfl).contDiffAt)

lemma cd_compactRic (s : Skin) (hg : ContDiffAt ℝ (k+1+1) g x) (hd : (g x).det ≠ 0) :
    ContDiffAt ℝ k (s.compactRic g) x := by
  have hg' : ContDiffAt ℝ k g x := hg.of_le (le_trans le_self_add le_self_add)
  have hz : ContDiffAt ℝ k s.z x := s.contDiff_z.contDiffAt
  have hn : ContDiffAt ℝ k (s.gradSq g) x :=
    (hg'.matrix_inv hd).bil s.contDiff_dz.contDiffAt s.contDiff_dz.contDiffAt
  have hp : ContDiffAt ℝ k (s.compactP g) x :=
    ((hz.pow _).smul (cd_curvature hg hd).1).add
      ((hz.smul (s.cd_hessian (hg.of_le le_self_add) hd)).sub ((hn.div_const _).smul hg'))
  exact ((contDiffAt_const (c := (2:ℝ))).smul hp).add ((cd_metricTrace hg' hd hp).smul hg')

end CompactCD

namespace Seat
variable {r : V 4 → MM} (h : s.Seat g r x)
include h

lemma close : Close (s.framed g) (s.showP x) := (s.near_iff h.mem g).mp h.near

lemma symmetric (hz : 0 ≤ s.z x) : (g x).IsSymm := h.symm.self_of_nhds hz

lemma det (hz : 0 ≤ s.z x) : (g x).det ≠ 0 := h.near.det h.mem (h.symmetric hz)

/-- Extension of identities from the positive side. -/
lemma extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hz : 0 ≤ s.z x)
    {a b : V 4 → E} (ha : ContDiffAt ℝ 0 a x) (hb : ContDiffAt ℝ 0 b x)
    (he : ∀ y, s.Seat g r y → 0 < s.z y → a y = b y) :
    a x = b x :=
  tendsto_nhds_unique_of_frequently_eq ha.continuousAt hb.continuousAt
    (((s.frequently_pos h.mem hz).and_eventually h.eventually).mono fun y hy => he y hy.2 hy.1)

omit h in
lemma pull_cm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} (hf : CmAt ESU k f (s.showP x)) :
    ContDiffAt ℝ 0 (f ∘ s.showP) x :=
  cmAt_flat_iff.mp ((hf.of_le zero_le).comp (M := flat 4) (p := s.showP) x (s.cd_showP _))

lemma cd_message [GeoExterior] :
    ContDiffAt ℝ 0 (fun y => s.message y (g y) (r y)) x :=
  (contDiffAt_id.prodMk ((h.smooth.prodMk h.resid).of_le zero_le)).then_geo
    ((s.contDiffAt_message h.mem h.near _).of_le zero_le)

variable [ConformalAPI]

lemma compact_eq (hz : 0 ≤ s.z x) :
    s.compactRic g x + (3:ℝ) • g x = s.z x ^ 4 • r x := by
  refine h.extend hz
    ((s.cd_compactRic (h.smooth.of_le (by decide)) (h.det hz)).add
      ((contDiffAt_const (c := (3:ℝ))).smul (h.smooth.of_le zero_le)))
    ((s.contDiff_z.contDiffAt.pow 4).smul (h.resid.of_le zero_le)) ?_
  intro y hy hp
  change s.compactRic g y + (3:ℝ) • g y = s.z y ^ 4 • r y
  rw [compactRic_eq ((hy.inside hp).metric.of_le (by decide)) hp.ne',
    ← physical_smul (g := g) hp.ne', smul_comm (3:ℝ), ← smul_add,
    hy.euler.self_of_nhds hp, ← mul_smul, ← pow_add]

lemma unit (hz : s.z x = 0) : s.gradSq g x = 1 := by
  have hd := h.det hz.ge
  have he := h.compact_eq hz.ge
  rw [compactRic_wall (h.symmetric hz.ge) hd hz, ← add_smul,
    hz, zero_pow (by decide : 4 ≠ 0), zero_smul, smul_eq_zero] at he
  rcases he with he|he
  · linarith
  · exact (hd (he.symm ▸ Matrix.det_zero)).elim

/-! ## First vanishing

Triangular coframe and normalization give the first test.
-/

lemma test1 : Test1 (s.framed g) (s.showP x) := by
  intro hz
  have he := (s.z_showP x).symm.trans hz
  rw [frame, s.framed_showP _ h.mem]
  apply scaleNum_wall (readyAt h.near) ((h.symmetric he.ge).pull _) hz
  have hd := s.det_toCoord (s.showP_off h.mem)
  rw [inv_pull, show ∀ a b : MM, a * b * aᵀ = pull b aᵀ from fun a b => by
        rw [pull, Matrix.transpose_transpose],
    bil_pull, ← s.dz_toCoord h.mem, Matrix.transpose_nonsing_inv,
    inv_mulVec_mulVec₀ (A := (_ : MM)ᵀ) (by rwa [Matrix.det_transpose])]
  exact h.unit he

omit [ConformalAPI] in
lemma eventually_test {P : ESU → Prop}
    (hp : ∀ {y}, s.Seat g r y → P (s.showP y)) :
    ∀ᶠ q in 𝓝 (s.showP x), P q :=
  (s.eventually_showP h.mem).mpr (h.eventually.mono fun _ => hp)

lemma regSpin [GeoExterior] : RegSpin 9 (s.framed g) (s.showP x) :=
  Recipe.regSpin (by decide) h.close (s.cm_framed h.mem h.smooth) (h.eventually_test fun _h => _h.test1)

end Seat

end Skin

/-! ## Second vanishing

Ricci has now supplied divisibility to get the scale slot; hence the
rotation slot of the connection is also regular. To divide for the
Schouten slot, use the H-equation (algebraic curvature constraint),
exploiting that curvature is only algebraic in the Schouten slot here.
-/

namespace Recipe

lemma linear_pWedge (e : MM) : IsLinearMap ℝ (pWedge e) := by poly_fam

lemma spinCurv_eq [GeoExterior] {f : ESU → MM} {p : ESU} (h : CmAt ESU 1 (conn f) p) :
    spinCurv (conn f) p =
      Ed₁ (gamma f) p + spinSquare (gamma f p) - pWedge (frame f p) (regularP (frame f p))
        + pWedge (frame f p) (correctionP f p) := by
  rw [spinCurv, conn_eq, curv_spin, ← Ed₁_linear (b := TAlg.γ) (by poly_fam) h]
  rfl

/-- Once-weighted rotation curvature from regular slots. -/
def weighted (I : Tcr) (e : MM) (γ : Frm LorAlg) (dγ : Two LorAlg) : Two LorAlg :=
  I.Ω • (dγ + spinSquare γ - pWedge e (regularP e)) + pWedge e (spinNum I.n γ)

def checkSpin (I : Tcr) (e : MM) (γ : Frm LorAlg) (dγ : Two LorAlg) (Y : Current) : Tri HP :=
  hWedge e.col (weighted I e γ dγ) - I.Ω ^ 2 • hTarget I.Ω Y

variable {p : ESU} {f : ESU → MM} {Y : Current}

lemma Solved.checkSpin_zero [GeoExterior] (h : Solved f p Y) (hz : ESU.z p ≠ 0)
    (hc : CmAt ESU 1 (conn f) p) :
    checkSpin (ESU.I₀ p) (frame f p) (gamma f p) (Ed₁ (gamma f) p) Y = 0 := by
  have e : weighted (ESU.I₀ p) (frame f p) (gamma f p) (Ed₁ (gamma f) p) =
      ESU.z p ^ 2 • field f p := by
    rw [weighted, sq, mul_smul, z_field_off f hz, spinCurv_eq hc, smul_add,
      ← (linear_pWedge _).map_smul, z_correctionP_off f hz]
    rfl
  rw [checkSpin, e, (linear_hWedge _).map_smul, h.hw]
  exact sub_self _

lemma test2_of_check (hc : Close f p) (hz : ESU.z p = 0)
    (he : checkSpin (ESU.I₀ p) (frame f p) (gamma f p) (Ed₁ (gamma f) p) Y = 0) :
    spinNum (normal p) (gamma f p) = 0 := by
  rw [checkSpin, weighted, show (ESU.I₀ p).Ω = 0 from hz, zero_smul, zero_add,
    sq, mul_zero, zero_smul, sub_zero] at he
  apply pWedge_inj hc.det
  beta_reduce
  rw [(linear_pWedge _).map_zero, (linear_hWedge _).map_zero]
  exact he

end Recipe

namespace Skin.Seat
open Recipe

variable {s : Skin} {g r : V 4 → MM} {x : V 4}
variable [ConformalAPI] [GeoExterior] [RawAPI] [InitialAPI]
variable (h : s.Seat g r x)
include h

omit [ConformalAPI] in
lemma solved_pos (hz : 0 < s.z x) :
    Solved (s.framed g) (s.showP x) (s.message x (g x) (r x)) :=
  ((h.inside hz).interior (h.euler.self_of_nhds hz)).1

lemma test2 : Test2 (s.framed g) (s.showP x) := by
  intro hz
  have hd : ContDiff ℝ 0 (fun q : Tcr × MM × Frm LorAlg × Two LorAlg × Current =>
      checkSpin q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by poly_fam
  have hc := h.regSpin
  apply test2_of_check (Y := s.message x (g x) (r x)) h.close hz
  have hg := cmAt_Ed₁ (k := 8) (by decide) hc.gamma_cd
  have hi := (pull_cm (cm_I₀ (s.showP x))).prodMk ((pull_cm hc.frame_cd).prodMk
    ((pull_cm hc.gamma_cd).prodMk ((pull_cm hg).prodMk h.cd_message)))
  refine h.extend (by rw [← s.z_showP, hz]) (hi.then_geo hd.contDiffAt) contDiffAt_const ?_
  intro y hy hp
  exact (hy.solved_pos hp).checkSpin_zero (hy.inside hp).off
    ((hy.inside hp).regular.conn_cd.of_le (by decide))

lemma regConn : RegConn 8 (s.framed g) (s.showP x) :=
  h.regSpin.conn (by decide) (h.eventually_test test2)

end Skin.Seat

/-! ## Third vanishing

Now all connection slots regular, so can examine curvature on the wall.
Use its constrained form and algebraic constraint.
-/

namespace Recipe

def checkCurv (I : Tcr) (e : MM) (C : Two TAlg) (Y : Current) : Two (V 4) × Tri HP :=
  let S := map₂ TAlg.γ C
  (map₂ (fun b => b.act I.n) S + I.Ω • map₂ TAlg.p C,
   hWedge e.col S - I.Ω • hTarget I.Ω Y)

private lemma checkCurv_insert (I : Tcr) (e : MM) (F : Two LorAlg) (Y : Current)
    (h : hWedge e.col F = hTarget I.Ω Y) :
    checkCurv I e (map₂ (insertJ I) F) Y = 0 := by
  have he : map₂ TAlg.γ (map₂ (insertJ I) F) = I.Ω • F := rfl
  rw [checkCurv, he]
  apply Prod.ext
  · change _ + _ = 0
    vring
  · exact sub_eq_zero.mpr (by rw [(linear_hWedge _).map_smul, h])

variable {p : ESU} {f : ESU → MM} {Y : Current}

lemma Solved.checkCurv_zero (h : Solved f p Y) :
    checkCurv (ESU.I₀ p) (frame f p) (rcurv (conn f) p) Y = 0 := by
  rw [h.rcurv_eq]
  exact checkCurv_insert _ _ _ _ h.hw

lemma normal_mdot (p : ESU) : mdot (normal p) (normal p) = 1 - ESU.z p ^ 2 := by
  rw [mdot_eq_bil, bil, ← Recipe.eta_eq, eta_normal, normal_dot]

lemma test3_of_check (hc : Close f p) (hz : ESU.z p = 0)
    (he : checkCurv (ESU.I₀ p) (frame f p) (rcurv (conn f) p) Y = 0) :
    spinCurv (conn f) p = 0 := by
  have hn : mdot (normal p) (normal p) ≠ 0 := by rw [normal_mdot, hz]; norm_num
  simp only [checkCurv, show (ESU.I₀ p).Ω = 0 from hz, zero_smul, add_zero, sub_zero] at he
  rw [← peel_hWedge hc.det hn (spinCurv _ _), ← peel_hWedge hc.det hn 0]
  apply congrArg₂
  · have h0 (n : V 4) : map₂ (fun b : LorAlg => b.act n) 0 = 0 := by vring
    rw [h0]
    exact congrArg Prod.fst he
  · rw [(linear_hWedge _).map_zero]
    exact congrArg Prod.snd he

end Recipe

namespace Skin.Seat
open Recipe

variable {s : Skin} {g r : V 4 → MM} {x : V 4}
variable [ConformalAPI] [GeoExterior] [RawAPI] [InitialAPI]
variable (h : s.Seat g r x)
include h

lemma test3 : Test3 (s.framed g) (s.showP x) := by
  intro hz
  apply test3_of_check (Y := s.message x (g x) (r x)) h.close hz
  have hd : ContDiff ℝ 0 (fun q : Tcr × MM × Two TAlg × Current =>
      checkCurv q.1 q.2.1 q.2.2.1 q.2.2.2) := by poly_fam
  have hc := cm_curv (k := 7) (by decide) h.regConn.conn_cd
  have hi := (pull_cm (cm_I₀ (s.showP x))).prodMk ((pull_cm h.regSpin.frame_cd).prodMk
    ((pull_cm hc).prodMk h.cd_message))
  exact h.extend (by rw [← s.z_showP, hz]) (hi.then_geo hd.contDiffAt) contDiffAt_const
    (fun _ hy hp => (hy.solved_pos hp).checkCurv_zero)

/-! ## Conclusion -/

lemma regular : Regular 6 (s.framed g) (s.showP x) :=
  h.regConn.regular (by decide) (h.eventually_test test3)

lemma solved (hz : 0 ≤ s.z x) :
    Solved (s.framed g) (s.showP x) (s.message x (g x) (r x)) := by
  have hd : ContDiff ℝ 0 (fun q : Raw × Frm Tcr × Two TAlg × Tri LorAlg × Current =>
      unsplit q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by poly_fam
  have hu := (underlying_cm (by decide) h.regular).of_le (show 0+1 ≤ (6:ℕ∞ω) by decide)
  have hi := (pull_cm hu).prodMk
    ((pull_cm (cmAt_Ed (k := 0) zero_le hu.fst)).prodMk
      ((pull_cm (cmAt_Ed₁ (k := 0) zero_le hu.snd.fst)).prodMk
        ((pull_cm (cmAt_Ed₂ (k := 0) zero_le hu.snd.snd)).prodMk h.cd_message)))
  have hr : ContDiffAt ℝ 0 (fun y =>
      rawError (underlying (s.framed g)) (s.showP y) (s.message y (g y) (r y))) x :=
    hi.then_geo hd.contDiffAt
  exact h.extend hz hr contDiffAt_const (fun _ hy => hy.solved_pos)

lemma coordinate_cd : ContDiffAt ℝ 6 (s.coordinate g) x :=
  contDiffAt_rawPull (by decide) (s.cd_showP _) (underlying_cm (by decide) h.regular)

lemma fixes : tAct (conn (s.framed g) (s.showP x) - ESU.A₀) (ESU.I₀ (s.showP x)) = 0 := by
  by_cases hz : ESU.z (s.showP x) = 0
  · have he := congrArg Res.E (h.solved (by rw [← s.z_showP, hz]))
    change par (ESU.I₀ _) _ (Ed ESU.I₀ _) = 0 at he
    rwa [par_shift _ _ ESU.A₀, par_I₀, zero_add] at he
  · exact fixes_off _ hz

lemma coordinate_exact (hz : 0 ≤ s.z x) :
    Exact (s.coordinate g) 1 x (pull₃ (s.jac x) (s.message x (g x) (r x))) where
  det := by rw [coordinate_cof h.mem]; exact h.near.det_actual h.mem
  normEq := s.coordinate_dot ..
  eqn := by
    rw [coordinate_unsplit h.mem ((underlying_cm (by decide) h.regular).of_le (by decide)),
      show _ from h.solved hz, pullRes_zero]

lemma weyl (hz : 0 ≤ s.z x) :
    s.z x • (s.coordinate g x).d =
      Coord.weyl g x + (s.z x ^ 2 / 2) • correction (g x) (r x) := by
  have hc := s.contDiff_z (k := 0) |>.contDiffAt (x := x)
  exact h.extend hz (hc.smul (cd_rawd (h.coordinate_cd.of_le zero_le)))
    ((cd_curvature (h.smooth.of_le (by decide)) (h.det hz)).2.add
      (((hc.pow 2).div_const 2).smul
        (cd_correction (h.smooth.of_le zero_le) (h.det hz) (h.resid.of_le zero_le))))
    (fun _ hy hp => ((hy.inside hp).interior (hy.euler.self_of_nhds hp)).2)

omit [GeoExterior] [RawAPI] [InitialAPI] in
lemma z_scale :
    s.z x • scale (s.framed g) (s.showP x) =
      scaleNum (normal (s.showP x)) (frame (s.framed g) (s.showP x)) := by
  rw [← s.z_showP]
  by_cases hz : ESU.z (s.showP x) = 0
  · rw [hz, zero_smul, h.test1 hz]
  · exact z_scale_off _ hz

omit [ConformalAPI] [GeoExterior] [RawAPI] [InitialAPI] in
lemma metric (hg : (g x).IsSymm) :
    (s.rep g (s.showP x)).metric = s.framed g (s.showP x) := by
  rw [Phase.metric, solder_rep h.mem, s.framed_showP _ h.mem]
  exact h.near.pull_solder hg

lemma conclusion : s.Output g r x (s.showP x) where
  cd := h.regular.lift_cd.of_le (by decide)
  good := phase_good h.fixes _
  c_zero := rfl
  det := by rw [solder_rep h.mem]; exact h.near.det_solder
  solder := solder_rep h.mem g
  lam i := by
    rw [scaleAt, ← frame_framed (g := g) h.mem, ← h.z_scale]
    change s.z x * (scale _ _ _ - 0) = _
    rw [sub_zero]
    rfl
  metric_symm := h.metric
  metric hz := h.metric (h.symmetric hz)
  residual_eq hz := by
    rw [s.sourceAt_eq]
    exact (h.solved hz).residual_eq (h.regular.lift_cd.of_le (by decide))
  curvature_eq hz := (curvature_lift ..).trans (h.solved hz).rcurv_eq
  weyl hz := by
    rw [solder_rep h.mem, ← h.weyl hz, coordinate_d h.mem]
    rfl

end Skin.Seat

open Recipe in
lemma Skin.Fits.regular [ConformalAPI] [GeoExterior] [RawAPI] [InitialAPI]
    {s : Skin} {g r x} (h : s.Fits g r x) :
    Regular ∞ (s.framed g) (s.showP x) :=
  Recipe.regular le_rfl h.seat.close (s.cm_framed h.mem h.smooth)
    (h.seat.eventually_test fun h' => h'.test1)
    (h.seat.eventually_test fun h' => h'.test2)
    (h.seat.eventually_test fun h' => h'.test3)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo
