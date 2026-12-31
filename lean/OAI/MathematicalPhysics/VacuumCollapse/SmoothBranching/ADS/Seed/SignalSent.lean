module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIFoam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIFerry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIFlotilla

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Telegraph
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanTransformPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Sending the odd signal

We finish the probe step (ADS). Apply the smooth odd signal lemma
to turn the beat estimates into an actual fluence marker.

For parity one must look away from the packet: the mirrored smooth
solutions agree with high precision there. This includes the tail
and tip. We use exactness throughout the recut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow
section
namespace Telegraph
open SmoothBranching.Extensions Ultra.Extensions
open scoped PolyFamily

open _root_.Set _root_.Filter _root_.Matrix Ultra CEFE Wave.WStable Years Probe Exit Exit.Signal Deck Deck.SetUp
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {D : Deck} {b : Pattern} {o : V 4}

/-! ## Parity in the recut -/

section
open Cartan

lemma diag4 : parityQ = diagonal sign4 := by
  ext i j
  simp [parityQ, eta_apply, diagonal_apply, sign4]; split_ifs <;> simp

lemma mirror4_eq (p) : mirror4 p = turn p := by
  ext i; simp [turn, diag4, mirror4, mulVec_diagonal]

lemma mirror6_eq (v) : parityH *ᵥ v = mirror6 v := by
  rw [parityH, parabolic_mulVec]
  simp only [bil_zero_left, smul_zero, add_zero, one_mul, inv_one, zero_div, zero_mul, sub_zero]
  funext i
  cases i using Fin.cases
  · simp [mirror6, sign6]
  rename_i i
  cases i using Fin.cases
  · rw [tx_succ]; simp [mirror6, sign6]
  rename_i i
  rw [tx_succ, tx_succ, diag4, mulVec_diagonal]
  cases i using Fin.cases
  · simp [mirror6, sign6, sign4, middle, sp_apply]
  · rename_i i
    simp [mirror6, sign6, sign4, middle, sp_apply, show ¬ i.val + 1 + 1 + 1 < 3 by omega]

lemma diag6 : parityH = diagonal sign6 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  ext j; rw [mirror6_eq, mulVec_diagonal]; rfl

lemma mat_gauge (a : TAlg) : (gaugeA parityH 0 a).mat = mirrorB a.mat := by
  have g := skew_changeGauge (x := 0) (A := fun _ _ => a.mat)
    (differentiableAt_const parityH) (.of_forall fun _ => parityGauge.ortho) 0 a.skew_mat
  rw [changeGauge, pd_const] at g
  rw [gaugeA, TAlg.mat_ofMat g, sub_zero]
  have k : parityH * parityH = 1 := by
    rw [diag6, diagonal_mul_diagonal]
    simpa using congrArg diagonal (show (fun i => sign6 i * sign6 i) = 1 by
      ext; simp [sign6]; split <;> simp)
  rw [inv_eq_right_inv k, diag6]
  ext i j
  simp [mirrorB]; ring

lemma conn_mirror (w : Raw) : (parityRaw w).conn = mirrorA w.conn := by
  funext i
  change (gaugeA parityH 0 (pull₁ parityQ w.A i)).mat =
    sign4 i • mirrorB (w.A i).mat
  have e : pull₁ parityQ w.A i = sign4 i • w.A i := by
    simp [pull₁, push, sum4_eq, diag4, diagonal_apply]
  rw [mat_gauge, e, TAlg.mat_smul]
  ext; simp [mirrorB]; ring

lemma I_mirror (w : Raw) : (parityRaw w).I.vec = mirror6 w.I.vec := by
  rw [parityRaw_I, gaugeI_vec, mirror6_eq]

lemma head_mirror [TransformAPI] (w : Raw) :
    head (parityRaw w) = mirrorF (head w) := by
  funext i j
  have e : (pull₂ parityQ w.r).get i j = (sign4 i * sign4 j) • w.r.get i j := by
    simp [pull₂_get, sum4_eq, diag4, diagonal_apply, mul_smul]
  have p : IsLinearMap ℝ (insertJ w.I) := by poly_fam
  change (insertJ (gaugeI parityH w.I) ((CEFE.map₂ (gaugeR parityH)
    (pull₂ parityQ w.r)).get i j)).mat = (sign4 i * sign4 j) •
    mirrorB (insertJ w.I (w.r.get i j)).mat
  rw [Cov.map₂_get (Cov.lin_gaugeR _), gauge_insertJ parityGauge, e,
    p.map_smul, mat_gauge, TAlg.mat_smul]
  ext; simp [mirrorB]; ring

end

lemma turn_uncut (D : Deck) (p) :
    D.uncut (turn p) = turn (D.uncut p) := by
  have e : D.shift (turn p) = turn (D.shift p) := by
    simp [Deck.shift, turn_tx, R_turn, sp_turn, turn_zero]
  simp only [Deck.uncut, e, Deck.unBase, turn_zero, R_turn, sp_turn, turn_tx]

lemma jac_turn (p) : jacmat turn p = parityQ := by
  apply Matrix.ext_of_mulVec_single; intro i
  have h : HasFDerivAt turn parityQ.mulVecLin.toContinuousLinearMap p :=
    parityQ.mulVecLin.toContinuousLinearMap.hasFDerivAt
  rw [jacmat_mulVec, h.fderiv]; rfl

lemma pull_turn (d : D.SetUp) (p) (w : Raw) :
    parityRaw (pullRawAt (jacmat D.uncut p) w) =
      pullRawAt (jacmat D.uncut (turn p)) (parityRaw w) := by
  have e : D.uncut ∘ turn = turn ∘ D.uncut := funext (turn_uncut D)
  have h := congrArg (fun f => jacmat f (turn p)) e
  rw [jacmat_comp (d.cd_uncut.differentiable (by simp) _)
    (cd_turn.differentiable (by simp) _), jacmat_comp (cd_turn.differentiable (by simp) _)
      (d.cd_uncut.differentiable (by simp) _), jac_turn, jac_turn, turn_turn] at h
  rw [parityRaw, parityRaw, pullRawAt_gaugeRawAt, (Cov.lin_pull₁ _).map_zero,
    ← pullRawAt_mul, ← pullRawAt_mul, h]

lemma slab_turn {p} (m : D.uncut p ∈ slab) : D.uncut (turn p) ∈ slab := by
  rwa [turn_uncut, turn_mem_slab]

lemma raw_mirror (d : D.SetUp) (p y) :
    parityRaw ((box D y).raw p) = (box D (twist y)).raw (turn p) := by
  change parityRaw (pullRaw ..) = pullRaw ..
  rw [pullRaw, pullRaw, pull_turn d, twist, turn_uncut, turn_turn]

def instant (a : Raw) := (a.conn, head a)

lemma instant_cd : ContDiff ℝ ∞ instant := by
  unfold instant head
  poly_fam

def soundAt (D : Deck) (p : V 4) (a : Raw) :=
  instant (pullRawAt (jacmat D.uncut p) a)

lemma sound_cd (d : D.SetUp) :
    ContDiff ℝ ∞ (fun v : V 4 × Raw => soundAt D v.1 v.2) := by
  rw [contDiff_iff_contDiffAt]; intro v
  refine pipe (cd_pullRawAt (pipe contDiffAt_fst
    (d.cd_uncut.contDiffAt.jacmat (by simp))) contDiffAt_snd)
    instant_cd.contDiffAt

lemma Fresh.hear {p y} (h : Fresh D y) (m : D.uncut p ∈ slab) :
    Signal.hear (box D y) p = soundAt D p (y (D.uncut p)) := by
  rw [Signal.hear, head_eq (h.solid m).toExact]; rfl

lemma Fresh.asym [TransformAPI] (d : D.SetUp) {p y} (h : Fresh D y)
    (m : D.uncut p ∈ slab) :
    Signal.asym (box D y) p =
      soundAt D (turn p) (twist y (D.uncut (turn p))) -
        soundAt D (turn p) (y (D.uncut (turn p))) := by
  rw [Signal.asym, mirror4_eq, h.hear (slab_turn m), head_eq (h.solid m).toExact]
  change (mirrorA ((box D y).raw p).conn, _) - _ = _
  rw [← conn_mirror, ← head_mirror, raw_mirror d]
  rfl

/-! ## Before, during, outside -/

lemma turn_dock (D : Deck) (z) : D.dock (turn z) = turn (D.dock z) := by
  have u y : D.unBase (turn y) = turn (D.unBase y) := by
    simp [Deck.unBase, turn_zero, R_turn, sp_turn, turn_tx]
  rw [Deck.dock, Deck.dock]
  simp only [turn_zero, v_turn, sp_turn, dir_neg, smul_neg, ← turn_tx, u]

lemma rim_factor (D : Deck) (x) :
    D.sleeve.factor (D.sleeve.rim (-x)) = D.sleeve.factor (D.sleeve.rim x) := by
  have g : D.sleeve.rim (-x) = turn (D.sleeve.rim x) := by
    simp [Sleeve.rim, plot, turn_tx, dir_neg]
  rw [g]
  simp only [Deck.sleeve, turn_dock, R_turn, Deck.factor_turn]

abbrev mount (D : Deck) (b : Pattern) (s : ℝ) (θ : V 3) :=
  (D.line b).pos (tx s θ)

namespace Tuned
open scoped RealLinear
variable (h : Tuned D b o) {p : V 4} {s : ℝ} {θ : V 3}
include h

lemma label_start : 0 < label (start b) := label_pos (by unfold start; rlinear [h.U_bound])

lemma safe_before {q} (a : Safe D q) : D.dock q ∈ D.sector (start b) :=
  ⟨sheltered_subset a.sheltered, by rlinear [a.phase, h.label_start]⟩

lemma rim_before (a : p ∈ (D.fleetModel b o).Rim) :
    D.uncut p ∈ D.sector (start b) := by
  have e := (h.setup.bottom_cases a.1).resolve_left (h.setup.edge_crossover a.1 a.2).ne'
  refine ⟨h.setup.bottom_slab a.1 a.2.le, ?_⟩
  unfold Deck.gate at e; rlinear [e, R_nonneg (D.uncut p), h.label_start]

lemma inside (hs : s ∈ Icc (low D b) (high D b)) : s ∈ Icc (0 : ℝ) 1 := by
  rlinear [hs, h.cuts]

lemma quiet (r : rad θ = 1) (hs : s ∈ Icc (low D b) (high D b)) :
    (D.line b).P (D.pilot b) (tx s θ) = 0 :=
  h.quietWindow (h.face_tx (nonzero r) (h.inside hs))
    (by rw [tx_zero]; rlinear [hs, h.cuts]) (h.now r (h.ret_window hs)).time

lemma mounted (r : rad θ = 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    D.uncut (mount D b s θ) ∈ sheltered :=
  (h.face_shelter (h.face_tx (nonzero r) hs)).1

lemma mounted_before (r : rad θ = 1) (hs : s ∈ Icc (high D b) 1) :
    D.uncut (mount D b s θ) ∈ D.sector (start b) := by
  have l : D.sleeve.ret s ∈ Icc D.sleeve.early (start b) := by
    have a := ret_anti D
    nth_rw 1 [← ret_one D, ← ret_tick D (start b)]
    exact ⟨a.antitoneOn (by rlinear [hs, h.cuts]) (by rlinear) hs.2,
      a.antitoneOn (by change 0 < high D b; rlinear [h.cuts]) (by rlinear [hs, h.cuts]) hs.1⟩
  have q := h.inlet_scri (tx_zed r (D.sleeve.ret s))
    (by rw [tx_zero]; rlinear [h.order, l, sleeve_bound D])
  have e := h.uncut (nonzero r) l.1 (by rlinear [l, h.order])
  rw [tick, tick_ret, unit_dir r] at e
  rw [mount, e]
  refine ⟨sheltered_subset q.sheltered, ?_⟩
  rw [h.setup.phase_dock (h.wide_harbor q), tx_zero]
  exact label_mono.monotoneOn (by rlinear [l, sleeve_bound D]) (by rlinear [l, sleeve_bound D]) l.2

lemma located {x} (r : rad θ = 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (ex : D.uncut (mount D b s θ) = x)
    (g : D.phase x ∈ Icc (label (5.3 * b.U)) (label (5.7 * b.U))) :
    sp x ≠ 0 ∧ dir (sp x) = θ ∧ s ∈ Ioo (low D b) (high D b) := by
  have u := h.U_bound
  have bnd : label (5.7 * b.U) < label (6 * b.U) :=
    label_mono (by rlinear [u]) (by rlinear [u]) (by rlinear [u])
  have m : x ∈ D.sector (6 * b.U) :=
    ⟨ex ▸ sheltered_subset (h.mounted r hs), g.2.trans bnd.le⟩
  have a := h.setup.early (x := x) ⟨m.1, m.2.trans (label_mono.monotoneOn
    (by rlinear [u]) (by rlinear [h.setup.delta])
    (by rlinear [h.basic.span.2, u]))⟩
  obtain ⟨l, e⟩ := h.setup.label_ret a.domain.2.1
  rw [← e] at g
  have p := (label_mono.le_iff_le (by rlinear [u]) l).mp g.1
  have q := (label_mono.le_iff_le l (by rlinear [u])).mp g.2
  have f := h.face_tx (nonzero r) hs
  have z : D.defining x = 0 := (ex ▸ show D.defining (D.uncut (mount D b s θ)) = 0 from
    (h.sector_Ω (ex.symm ▸ m)).eq_of_nhds.symm.trans
      (h.coast.margin f).self_of_nhds.scri)
  have t : D.omg x = 0 := (mul_eq_zero.mp z).resolve_left (h.setup.factor_pos x).ne'
  have loc : path D (dir (sp x)) (D.ret x) = x := by
    have k : D.dock (D.port x) = x := (h.setup.port a.domain).left.eq_of_nhds
    simpa [path, Deck.port, Deck.depth, t] using k
  have n : sp x ≠ 0 := by intro s; simpa [R, s] using a.domain.1
  have now := h.now (rad_dir n) (u := D.ret x) (by unfold window; rlinear [p, q, u])
  obtain ⟨st, ang⟩ := h.coast.unique now.call_face f now.pos
    (Function.LeftInverse.injective h.setup.recut_uncut
      (now.reach.trans (loc.trans ex.symm)))
  rw [call, sp_tx, sp_tx, unit_dir (rad_dir n), unit_dir r] at ang
  rw [call, tx_zero, tx_zero] at st
  refine ⟨n, ang, ?_⟩
  rw [← st]
  exact ⟨tick_anti D now.after.le (h.window_after h.last).le (by unfold stop; rlinear [q, u]),
    tick_anti D (h.window_after h.begin).le now.after.le (by unfold start; rlinear [p, u])⟩

lemma off {P : Hy (V 4)} {S : Hy ℝ} {Θ : Hy (V 3)} (r : Ev (rad Θ = 1))
    (m : Ev (S ∈ Icc (0 : ℝ) 1)) (k : ‖P - mount D b S Θ‖ ≺ 1) :
    Ev (D.uncut P ∈ slab) ∧
    (Ev (S ≤ low D b ∨ high D b ≤ S ∨ 1 / 2 ≤ |Θ 2|) →
      Ev (¬ Probe.gate D b.U (D.uncut P))) := by
  obtain ⟨s, hs, sn⟩ := isCompact_Icc.exists_near m
  obtain ⟨θ, (r₀ : rad _ = _), tn⟩ := (isCompact_rad_eq 1).exists_near r
  have n := (sn.prodMk tn).map_nhds (continuousAt_fst.tx continuousAt_snd)
  have p := near_more (n.map_nhds
    (h.face_cd (h.face_tx (nonzero r₀) hs)).continuousAt) k
  have x := p.map_nhds h.setup.cd_uncut.continuous.continuousAt
  refine ⟨(x.open sheltered_open (h.mounted r₀ hs)).mono (fun t => sheltered_subset t), fun c => ev_not.mpr fun g => ?_⟩
  have a := x.map_nhds h.setup.continuous_phase.continuousAt
  obtain ⟨ne, e, l⟩ := h.located r₀ hs rfl
    ⟨(Near.const _).le a g.left.left, a.le (.const _) g.left.right⟩
  rcases ev_or.mp c with j | j
  · exact l.1.not_ge (sn.le (.const _) j)
  rcases ev_or.mp j with j | j
  · exact l.2.not_ge ((Near.const _).le sn j)
  have d := (x.map_nhds continuous_sp.continuousAt).map_nhds
    (contDiffAt_dir (k := ∞) ne).continuousAt
  have m := (d.apply 2).norm.le (.const _) g.right
  rw [e] at m
  rlinear [m, (Near.const _).le (tn.apply 2).norm j]

end Tuned

/-- Real agreement, as needed for the smooth probe. -/
def First (D : Deck) (b : Pattern) (y : V 4 → Raw) : Prop :=
  ∀ x ∈ D.sector (start b), y x = b.W x

namespace First
variable {y : V 4 → Raw} (w : First D b y) (h : Tuned D b o)
include w h

lemma raw {p} (a : p ∈ (D.fleetModel b o).Rim) :
    (box D y).raw p = (D.pilot b).raw p :=
  congrArg (pullRawAt _) (w _ (h.rim_before a))

lemma mirror {p} (a : p ∈ (D.fleetModel b o).Rim) :
    parityRaw ((box D y).raw p) = (box D y).raw (turn p) := by
  have j : turn p ∈ (D.fleetModel b o).Rim :=
    ⟨(turn_zero p).trans a.1, (R_turn p).trans a.2⟩
  rw [w.raw h a, w.raw h j]
  change parityRaw ((box D b.W).raw p) = _
  rw [raw_mirror h.setup]
  exact congrArg (pullRawAt _) (h.basic.parity.self_of_nhdsSet (h.rim_before j).1)

lemma matched : Matched (D.fleetModel b o) (box D y) where
  factor x _ := rim_factor D x
  agrees _ a := ⟨congrArg Raw.conn (w.raw h a),
    congrArg (fun x : Raw => x.I.vec) (w.raw h a)⟩
  parity p a := by
    change mirrorA ((box D y).raw p).conn = _ ∧ mirror6 ((box D y).raw p).I.vec = _
    rw [mirror4_eq, ← conn_mirror, ← I_mirror, w.mirror h a]; exact ⟨rfl, rfl⟩

lemma sleeve [Align.EndAPI] {q} (m : Safe D q) :
    D.sleeve.Gauge (box D y) ∞ q ∧ D.sleeve.Still (box D y) q := by
  refine h.setup.safe_norm m ?_ ?_ _
  · rw [w _ (h.safe_before m)]
    exact (h.safe_value m).1
  · intro _ a
    rw [w _ (h.safe_before a)]
    exact (h.safe_value a).2

lemma pre (f : Fresh D y) {s θ} (r : rad θ = 1) (m : s ∈ Icc (high D b) 1) :
    hear (box D y) (mount D b s θ) = hear (box D b.W) (mount D b s θ) := by
  have j := h.mounted_before r m
  rw [f.hear j.1, h.weight_fresh.hear j.1, w _ j]

end First

/-! ## Transporting jet costs through the recut -/

def pullLin (J : Mat 4 4) : Raw →L[ℝ] Raw :=
  (IsLinearMap.mk' (pullRawAt J) (by poly_fam)).toContinuousLinearMap

lemma pullLin_cd : ContDiff ℝ ∞ pullLin :=
  contDiff_clm_apply_iff.mpr fun _ => contDiff_iff_contDiffAt.mpr
    fun _ => cd_pullRawAt contDiffAt_id contDiffAt_const

lemma pull_diff (f g : V 4 → Raw) (F) :
    pullRaw f F - pullRaw g F = pullRaw (f-g) F :=
  funext fun x => (map_sub (pullLin (jacmat F x)) _ _).symm

def cabin : Raw →L[ℝ] Cartan.Fiber :=
  (IsLinearMap.mk' Raw.conn (by poly_fam)).toContinuousLinearMap

lemma cabin_diff (f g : V 4 → Raw) :
    rawConn f - rawConn g = rawConn (f-g) :=
  funext fun _ => (map_sub cabin _ _).symm

def beacon : Raw →L[ℝ] V 6 :=
  (IsLinearMap.mk' (fun x : Raw => x.I.vec) (by poly_fam)).toContinuousLinearMap

section
variable {k : Budget} {A : Hy ℝ} {P : Hy (V 4)} {f : Hy (V 4 → Raw)}

lemma cabin_cost (g : AllJetAt k A f P) : AllJetAt k A (rawConn f) P :=
  g.map cabin

lemma recut_cost (d : D.SetUp) {p} (n : Near (𝓝 p) P)
    (g : AllJetAt k A f (D.uncut P)) :
    AllJetAt k A (pullRaw f D.uncut) P := by
  have c := pipe (d.cd_uncut.contDiffAt (x := p) |>.jacmat (by simp))
    pullLin_cd.contDiffAt
  have t := (AllJetAt.of_near c n).clm_apply
    ((AllJetAt.of_near d.cd_uncut.contDiffAt n).comp_left g)
  exact t.mono (by ugrow [])

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Hy E} {f g : Hy (E → F)} {M : Hy ℝ}

lemma close (s : M ≺ 1) (h : AllJetAt .base M (f - g) P) : CloseJet ∞ f g P :=
  fun n _ => (Budget.bound_base.mp (h n).bound).trans_strict s

lemma affords (z : Depth) (h : AllJetAt z.cheap 1 f P) (c : Ev (ContDiffAt ℝ ∞ f P)) :
    z.Affords ∞ f P :=
  ⟨c, fun n _ => (h n).bound⟩

lemma affords_base (z : Depth) (h : AllJetAt .base 1 f P) (c : Ev (ContDiffAt ℝ ∞ f P)) :
    z.Affords ∞ f P :=
  ⟨c, fun n _ => (h n).bound.mono (Budget.base_le _)⟩

end

lemma crossing_bound {k : Budget} {a b : ℝ} {M : Hy ℝ} {f : Hy (ℝ → ℝ)}
    (h : ∀ t : Hy ℝ, Ev (t ∈ uIcc a b) → f t ≲[k] M) :
    (∫ t in a..b, f t) ≲[k] M := by
  obtain ⟨C, c, -, u⟩ := k.uniform (· ∈ uIcc a b) f (fun _ => M) h
  have e : Ev (|∫ t in a..b, f t| ≤ C * |M| * |b-a|) := u.mono fun i => by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ ht => i _ (uIoc_subset_uIcc ht)
  ugrow [e, k.bound_one.mpr c]

/-! ## Relaying a fresh field -/

/-- Stability hypotheses for the clear probe on its own. -/
structure Relay (D : Deck) (b : Pattern) (o : V 4) (M : Hy ℝ) (y : Hy (V 4 → Raw)) :
    Prop extends Tuned D b o where
  weak : M ≺ 1
  solves : Ev (∀ᶠ x in 𝓝ˢ slab, TrueAt 0 y x)
  before : Ev (First D b y)
  cost (x : Hy (V 4)) : Ev (x ∈ slab) → AllJetAt .base M (y-b.W) x

namespace Relay

variable {M : Hy ℝ} {y : Hy (V 4 → Raw)}
    (h : Relay D b o M y) {P : Hy (V 4)}
include h

lemma matched : Ev (Matched (D.fleetModel b o) (box D y)) :=
  h.before.mono (fun f => f.matched h.toTuned)

variable [SlabAPI] (m : Ev (D.uncut P ∈ slab))
include m

lemma pilot_bound : AllJetAt .base 1 (D.pilot b).raw P :=
  .of_compact h.setup.compact_uncut (fun _ j => (h.here j).cd_raw) m

lemma raw_gap : AllJetAt .base M ((box D y).raw - (D.pilot b).raw) P := by
  obtain ⟨p, -, n⟩ := h.setup.compact_uncut.exists_near m
  change AllJetAt _ _ (pullRaw y D.uncut - pullRaw b.W D.uncut) P
  simp only [pull_diff]
  exact recut_cost h.setup n (h.cost _ m)

lemma B_gap : AllJetAt .base M ((box D y).B - (D.pilot b).B) P := by
  change AllJetAt _ _ (rawConn (box D y).raw - rawConn (D.pilot b).raw) P
  simp only [cabin_diff]
  exact cabin_cost (h.raw_gap m)

lemma I_gap : ‖(box D y).I P - (D.pilot b).I P‖ ≺ 1 := by
  change ‖beacon ((box D y).raw P) - beacon ((D.pilot b).raw P)‖ ≺ 1
  simp only [← map_sub]
  exact (Budget.bound_base.mp ((h.raw_gap m).map beacon).val).trans_strict h.weak

lemma raw_bound : AllJetAt .base 1 (box D y).raw P := by
  have t := (h.raw_gap m).mono (Budget.bound_base.mpr h.weak.bound)
  simpa only [Pi.sub_apply, sub_add_cancel] using t.add (h.pilot_bound m)

lemma B_bound : AllJetAt .base 1 (box D y).B P :=
  cabin_cost (h.raw_bound m)

lemma rate_bound : ‖fderiv ℝ (box D y).B P‖ + ‖(box D y).A P‖ ≲[Budget.base] 1 :=
  (h.B_bound m).fderiv.val.add (h.B_bound m).val

lemma sound : Ev (Sound ((box D y).g P)) := by
  obtain ⟨p, j, n⟩ := h.setup.compact_uncut.exists_near m
  have a := h.here j
  have g := near_more_of (n.map_nhds a.cd_raw.continuousAt) (h.raw_gap m).val h.weak
  have c : ContDiffAt ℝ ∞ Raw.metric ((D.pilot b).raw p) := cd_rawmetric contDiffAt_id
  exact ((g.map_nhds c.continuousAt).ev a.sound.nhd).mono fun r =>
    r ((isSymm_eta _).pull _)

variable [TransformAPI]

lemma through : Ev (∀ᶠ q in 𝓝 P, Solid (box D y) q) := by
  filter_upwards [m, h.solves, h.sound m] with i j a s
  exact h.setup.pitch_through (eventually_nhdsSet_iff_forall.mp a _ j) s

lemma defect (z : Depth) : (box D y).defect P ≺[z.large] 1 := by
  have k : Ev ((box D y).defect P = 0) := by
    filter_upwards [h.through m] with _ s
    have a := s.self_of_nhds.exact_
    rw [Rig.defect, a.eqn, a.normEq, norm_zero, abs_zero, add_zero]
  ugrow [k]

omit m

lemma exact : Ev (∀ P, D.uncut P ∈ slab → ∀ᶠ q in 𝓝 P, Solid (box D y) q) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun j => h.through j

lemma fresh : Ev (Fresh D y) := by
  filter_upwards [h.exact, h.solves] with i e s
  exact ⟨fun j => (s.self_of_nhdsSet _ j).cd, fun j => (e _ j).self_of_nhds⟩

lemma clearance [Align.EndAPI] {r : ℝ} (p : D.Pass b o r) (z : Depth) :
    Exit.Clear (D.fleetModel b o) r z (box D y) := by
  have lift {P : Hy (V 4)} (j : Ev (P ∈ (D.fleetModel b o).Room r)) :
      Ev (D.uncut P ∈ slab) := j.mono fun m => (p.room _ m).1
  refine ⟨rfl, ?_, ?_⟩
  · refine {
      valid := h.valid
      low := by decide
      pos := p.pos
      regular := fun _ j => (h.through (lift j)).mono fun e => e.mono fun _ s => s.toRegular
      defect := fun _ j => h.defect (lift j) z
      raw := fun _ j => affords_base z (h.raw_bound (lift j)) ((h.through (lift j)).mono
        fun e => e.self_of_nhds.cd_raw)
      B := fun _ j => affords_base z (h.B_bound (lift j)) ((h.through (lift j)).mono
        fun e => e.self_of_nhds.cd_B)
      near_B := fun _ j => (Budget.bound_base.mp (h.B_gap (lift j)).val).trans_strict h.weak
      near_I := fun _ j => h.I_gap (lift j)
      along := fun c x g => ?_
      sleeve := ?_
    }
    · apply Budget.bound_base.mp
      refine crossing_bound (f := fun t => ‖fderiv ℝ (box D y).B (x t)‖ +
        ‖(box D y).A (x t)‖) fun t s => ?_
      exact h.rate_bound (lift (g.2 t s).1.left)
    · filter_upwards [h.exact, h.before] with i e a q m
      have s := p.collar q m
      have j := a.sleeve h.toTuned s
      have u := e (D.sleeve.map q)
        (by rw [h.setup.uncut_map]; exact sheltered_subset s.sheltered)
      exact ⟨j.1, j.2, fun _ => u.mono fun _ k => k.toExact⟩
  · exact ⟨fun _ j => close h.weak (h.raw_gap (lift j)),
      fun _ j => close h.weak (h.B_gap (lift j))⟩

end Relay

/-! ## Parity estimates -/

lemma sound_compare (d : D.SetUp) {p} {P : Hy (V 4)} {v} {w u : Hy Raw}
    (j : Near (𝓝 p) P) (a : Near (𝓝 v) w) (b : Near (𝓝 v) u) :
    ‖soundAt D P w - soundAt D P u‖ ≲ ‖w-u‖ := by
  obtain ⟨C, s, m, l⟩ := ((sound_cd d).contDiffAt (x := (p, v)) |>.of_le (by decide : (1 : ℕ∞ω) ≤ ∞))
    |>.exists_lipschitzOnWith
  have k : Ev (‖soundAt D P w - soundAt D P u‖ ≤ C * ‖w-u‖) := by
    filter_upwards [(j.prodMk a) m, (j.prodMk b) m] with _ h g
    simpa [Prod.norm_def] using l.norm_sub_le h g
  ugrow [k]

lemma Relay.twist_gap [InitialAPI] {M : Hy ℝ} {y : Hy (V 4 → Raw)} (h : Relay D b o M y)
    {X : Hy (V 4)} (m : Ev (X ∈ slab)) :
    Size .base M (twist y X - b.W X) := by
  have e : Size .base M (y (turn X) - b.W (turn X)) :=
    (h.cost _ (m.mono fun j => (turn_mem_slab _).mpr j)).val
  refine (e.map ((linear_parityRaw.mk' parityRaw).toContinuousLinearMap)).congr ?_
  filter_upwards [m] with _ j
  change _ = parityRaw _
  rw [linear_parityRaw.map_sub]
  exact congrArg (twist y X - ·) (h.basic.parity.self_of_nhdsSet j).symm

namespace Relay

variable {M : Hy ℝ} {y : Hy (V 4 → Raw)} (h : Relay D b o M y) {P : Hy (V 4)}
include h

lemma near_baseline {p} (m : D.uncut p ∈ slab) (n : Near (𝓝 p) P) :
    Near (𝓝 (b.W (D.uncut p))) (b.W (D.uncut P)) :=
  (n.map_nhds h.setup.cd_uncut.continuous.continuousAt).map_nhds
    (h.weight_fresh.cd m).continuousAt

lemma pre [TransformAPI] [SlabAPI] {θ : Hy (V 3)} (r : Ev (rad θ = 1))
    {s : Hy ℝ} (m : Ev (s ∈ Icc (high D b) 1)) (A : Hy ℝ) :
    ‖hear (box D y) (mount D b s θ) - hear (box D b.W) (mount D b s θ)‖ ≲ A := by
  have t : Ev (‖hear (box D y) (mount D b s θ) - hear (box D b.W) (mount D b s θ)‖ = 0) := by
    filter_upwards [h.before, h.fresh, r, m] with _ a f r j
    rw [a.pre h.toTuned f r j, sub_self, norm_zero]
  ugrow [t]

variable [TransformAPI] [SlabAPI] (m : Ev (D.uncut P ∈ slab))
include m

lemma hears :
    ‖hear (box D y) P - hear (box D b.W) P‖ ≲ M := by
  obtain ⟨p, j, n⟩ := h.setup.compact_uncut.exists_near m
  have e := (h.cost _ m).val
  have w := h.near_baseline j n
  have a : Near (𝓝 (b.W (D.uncut p))) (y (D.uncut P)) := near_more_of w e h.weak
  refine Bound.trans (.of_ev_eq ?_)
    ((sound_compare h.setup n a w).trans (Budget.bound_base.mp e))
  filter_upwards [m, h.fresh] with _ j f
  rw [f.hear j, h.weight_fresh.hear j]

lemma asym_bound [InitialAPI] :
    ‖Signal.asym (box D y) P‖ ≲
      ‖twist y (D.uncut (turn P)) - y (D.uncut (turn P))‖ := by
  have u : Ev (D.uncut (turn P) ∈ slab) := m.mono fun j => slab_turn j
  obtain ⟨p, j, n⟩ := h.setup.compact_uncut.exists_near u
  have w := h.near_baseline j n
  have a : Near (𝓝 (b.W (D.uncut p))) (y (D.uncut (turn P))) :=
    near_more_of w (h.cost _ u).val h.weak
  refine Bound.trans (.of_ev_eq ?_) (sound_compare h.setup n
    (near_more_of w (h.twist_gap u) h.weak) a)
  filter_upwards [m, h.fresh] with _ j f
  rw [f.asym h.setup j]

lemma asym [InitialAPI] : ‖Signal.asym (box D y) P‖ ≲ M :=
  have u : Ev (D.uncut (turn P) ∈ slab) := m.mono fun j => slab_turn j
  (h.asym_bound m).trans (Budget.bound_base.mp
    ((h.twist_gap u).back (h.cost _ u).val))

end Relay

/-! ## The sending station -/

variable [Dial] [Request] [Design] [Scene] [Paint]
  {l a : Hy ℝ} {g : ℝ → ℝ} {w : Hy Probe.Packet} {y : Hy Probe.Family}

lemma Broadcast.relay (h : Broadcast D b l a g w y) (t : Tuned D b o) (p : Hy Param) :
    Relay D b o (rate₁ a) (y p) where
  toTuned := t
  weak := by
    unfold rate₁
    ugrow [h.good.pos, h.good.weak.strict]
  solves := h.scout.solves.mono fun m => m.mono fun _ e => e _
  before := h.scout.before.mono fun m _ j => m.self_of_nhdsSet _ j _
  cost := h.cost p

lemma Broadcast.station [TransformAPI] [SlabAPI]
    (h : Broadcast D b l a g w y) (t : Tuned D b o) : Station D b o l a g w y :=
  ⟨h, t, ev_forall.mpr fun p => (h.relay t p).fresh⟩

omit [Dial] [Request] [Design] [Scene] [Paint] in
lemma strict_trans {k : Budget} {x y z A : Hy ℝ}
    (h : x-y ≺[k] A) (g : y-z ≺[k] A) : x-z ≺[k] A := by
  have j : (x-y) + (y-z) ≺[k] A := by ugrow [h, g]
  simpa only [sub_add_sub_cancel] using j

namespace Station
variable (h : Station D b o l a g w y) (p : Hy Param) {z : Depth}
include h

lemma relayed : Relay D b o (rate₁ a) (y p) := h.relay h.tuning p

variable [TransformAPI] [SlabAPI]

lemma clearance [Align.EndAPI] {r : ℝ} (s : D.Pass b o r) (z : Depth) :
    Exit.Clear (D.fleetModel b o) r z (box D (y p)) :=
  (h.relayed p).clearance s z

lemma packet {θ : Hy (V 3)} (r : Ev (rad θ = 1)) :
    Signal.Packet (D.fleetModel b o) (box D (y p)) (low D b) (high D b)
      (mains a) (tolerance l a) (buzz l a) θ where
  pre _ m := (h.relayed p).pre r m _
  size s m :=
    have j : Ev (D.uncut (mount D b s θ) ∈ slab) := by
      filter_upwards [r, m] with _ r m
      exact sheltered_subset (h.tuning.mounted r (h.tuning.inside m))
    ((h.relayed p).hears j).trans h.rates.1
  prim _ m := h.primitive p r m
  beats _ m := h.beats p r m

variable [InitialAPI]

lemma sent (hz : @Depth.h z = (fun [UIdx] => ADS.h)) :
    Signal.Sent (D.fleetModel b o) z (box D (y p)) (low D b) (high D b)
      (mains a) (tolerance l a) (buzz l a) where
  cuts := h.tuning.cuts
  positive := h.positive
  small := h.mains_small
  sizes := h.sizes hz
  matched := (h.relayed p).matched
  quiet _ r _ m := h.tuning.quiet r m
  packet _ r := h.packet p r
  parity _ r _ s P n := by
    obtain ⟨m, v⟩ := h.tuning.off r s n
    refine ⟨((h.relayed p).asym m).trans h.rates.1, fun t => ?_⟩
    have u : Ev (¬ Probe.gate D b.U (D.uncut (turn P))) := by
      filter_upwards [v t] with _ j; rwa [turn_uncut, turn_gate]
    exact ((h.relayed p).asym_bound m).trans
      ((h.parity p _ (m.mono fun j => slab_turn j) u).trans h.rates.2)

lemma signal [Align.EndAPI] [SignalAPI]
    {r : ℝ} (s : D.Pass b o r) (hz : @Depth.h z = (fun [UIdx] => ADS.h))
    {θ : Hy (V 3)} (unit : Ev (rad θ = 1)) :
    fluor D.sleeve (box D (y p)) z.R θ -
        fluor D.sleeve (box D (y p)) z.R (-θ) -
        marker b g l a * Palette.mix palette p.val (θ 2 / belt)
      ≺[Budget.poly 0 d⁻¹] marker b g l a := by
  have a := SignalAPI.signal (h.clearance p s z) (h.sent p hz) θ unit
  simp only [← light_stop] at a
  change fluor D.sleeve _ _ _ - fluor D.sleeve _ _ _ - _ ≲ _ at a
  refine strict_trans ?_ (h.packet_light p unit)
  ugrow [a, h.noise]

end Station

end Telegraph
end

/-!
## Delivering the signal

To send the message through the rougher solutions we will owe a
stitching argument, including the precise comparison to this
smooth probe. Here's how to go the rest of the way. The probe
is not itself what has to be propagated to launch: we'll have
its impression at launch via the rough carrier, with bounded
fluence and a precise mark of asymmetry.

We also gather the requested outputs into `Expedition`.
-/

open Set Filter Ultra CEFE Wave.WStable Years Probe Exit Deck Launch Align Telegraph
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

class Expedition [Request] [Design] [Scene] [Dial] [Paint] [Arenas] where
  fleet : Flotilla
  soap : Soap
  base : @FlotillaBase _ _ _ _ _ fleet
  anchor : @FlotillaAnchor _ _ _ _ _ fleet
  foam : @Foam _ _ _ _ _ _ fleet soap

namespace Expedition
variable [Request] [Design] [Scene] [Dial] [Paint] [Arenas] [Expedition]

@[instance_reducible] def forFleet : Flotilla := fleet
@[instance_reducible] def forSoap : Soap := soap

theorem forBase : @FlotillaBase _ _ _ _ _ forFleet := base
theorem forAnchor : @FlotillaAnchor _ _ _ _ _ forFleet := anchor
theorem forFoam : @Foam _ _ _ _ _ _ forFleet forSoap := foam

end Expedition

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Seed.Expedition.forFleet SmoothBranching.ADS.Seed.Expedition.forSoap
  SmoothBranching.ADS.Seed.Expedition.forBase SmoothBranching.ADS.Seed.Expedition.forAnchor SmoothBranching.ADS.Seed.Expedition.forFoam

namespace Telegram

lemma back {x y : Hy ℝ} (p : x-y ≺ 1) (q : y ≲ 1) : x ≲ 1 := by
  simpa only [sub_add_cancel] using p.bound.add q

lemma receive {b c : Budget} {x y a : Hy ℝ}
    (p : x-y ≺[c] 1) (s : 1 ≲[c] a) (t : a ≺[b] 1) :
    x-y ≺[b] a := by
  have o : b ≤ c := ((Std.Total.total b c) : b ≤ c ∨ c ≤ b).resolve_right (fun k => t (s.mono k))
  ugrow [p, s, o]

lemma times_two {b : Budget} {x y u v a s : Hy ℝ}
    (p : x-u ≺[b] a) (q : y-v ≺[b] a)
    (r : u-v-a * s ≺[b] a) :
    (x-y) / 2-(a / 2) * s ≺[b] a / 2 := by
  have h : ((x-u)-(y-v) + (u-v-a * s)) / 2 ≺[b] a / 2 := by ugrow [p, q, r]
  convert h using 1
  funext; ring

variable [Dial]

/-- Clip parameter input to the ball. -/
def clip (p : Dial.V) : Param :=
  if h : ‖p‖ ≤ 1 then ⟨p, h⟩ else ⟨0, by simp⟩

lemma clip_val {p : Dial.V} (h : ‖p‖ ≤ 1) : (clip p).val = p := by
  simp [clip, h]

lemma clip_at {p : Dial.V} (h : ‖p‖ ≤ 1) :
    Tendsto clip (𝓝[Metric.closedBall 0 1] p) (𝓝[univ] (clip p)) := by
  rw [nhdsWithin_univ, tendsto_subtype_rng, clip_val h]
  refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q m
  exact (clip_val (by simpa [Metric.mem_closedBall] using m)).symm

@[instance_reducible] def clipFleet (Z : Hy (Param → Rep)) : Flotilla :=
  ⟨fun p => Z (clip p)⟩

variable [Request] [Design] [Scene] [Arenas]

lemma clip_ferry {Z : Hy (Param → Rep)} {M z} {f : Hy (Param → Rig)}
    (h : Ferry univ M z f Z) :
    @FlotillaBase _ _ _ _ _ (clipFleet Z) ∧
      @FlotillaAnchor _ _ _ _ _ (clipFleet Z) := by
  let := clipFleet Z
  refine ⟨⟨fun {p} _ => h.spark (clip p) (.of_forall (mem_univ _)), ?_⟩, ⟨?_⟩⟩
  · filter_upwards [h.tends] with _ t v hv x hx
    exact (t (clip v) (mem_univ _) x hx).reindex (clip_at hv)
  · exact h.arcs.mono fun t v _ => t (clip v) (mem_univ _)

/-- What remains to do after probing: obtain a second crew resembling
the probe. The room radius can be chosen afresh. -/
def Stitch (D : Deck) (b : Pattern) (o : V 4) (y : Hy Family) : Prop :=
  ∃ (σ : ℝ) (z : Depth) (f : Hy (Param → Rig)),
    Crew univ (D.fleetModel b o) D.bend σ z f ∧
    ∀ p : Hy Param, Resemble (D.fleetModel b o) σ z (box D (y p)) (f p)

abbrev fog := Budget.subpow 0 ADS.h⁻¹
abbrev gel := Budget.poly 0 d⁻¹

variable [Paint]

/-- The readable signal of a smooth comparison. -/
structure Reads (m : Model) (z : Depth) (A : Hy ℝ) (g : Hy (Param → Rig)) : Prop where
  shaped : @Depth.h z = (fun [UIdx] => ADS.h)
  pos : Ev (0 < A)
  weak : A ≺[gel] 1
  strength : 1 ≲[fog] A
  clear (p : Hy Param) : ∃ r : ℝ, Exit.Clear m r z (g p)
  signal (p : Hy Param) (θ : Hy (V 3)) : Ev (rad θ = 1) →
    fluor m.sl (g p) z.R θ - fluor m.sl (g p) z.R (-θ) -
      A * Palette.mix palette p.val (θ 2 / belt) ≺[gel] A

/-- Put it together. -/
structure Sends (m : Model) (z : Depth) (A : Hy ℝ)
    (g f : Hy (Param → Rig)) (Z : Hy (Param → Rep)) : Prop
    extends Reads m z A g, Ferry univ m z f Z where
  alike (p : Hy Param) : ∃ r : ℝ, Blend m ∞ r z (f p) ∧ Resemble m r z (g p) (f p)

namespace Sends

variable [FluorAPI]
  {m : Model} {z : Depth} {A : Hy ℝ} {g f : Hy (Param → Rig)} {Z : Hy (Param → Rep)}
  (h : Sends m z A g f Z)
include h

lemma error (p : Hy Param) {s : Hy ℝ} {θ : Hy (V 3)}
    (hs : Ev (|s-r0| ≤ r0 / 10)) (unit : Ev (rad θ = 1)) :
    launchDensity (Z p) arena.fill s θ - fluor m.sl (g p) z.R θ ≺[fog] 1 := by
  obtain ⟨_, c⟩ := h.clear p
  obtain ⟨_, b, v⟩ := h.alike p
  have a := FluorAPI.resemble c b v _ unit
  rw [Depth.haze, h.shaped] at a
  have l : fog ≤ bh := Budget.subpow_le_poly ..
  have e := h.density p s θ (Ev.and (.of_forall (mem_univ _)) (hs.and unit))
  refine strict_trans ?_ a
  exact fun k => e (k.mono l)

lemma bound (p : Hy Param) {s : Hy ℝ} {θ : Hy (V 3)}
    (hs : Ev (|s-r0| ≤ r0 / 10)) (unit : Ev (rad θ = 1)) :
    launchDensity (Z p) arena.fill s θ ≲ 1 :=
  back (h.error p hs unit).strict (FluorAPI.bounded (h.clear p).choose_spec _ unit)

lemma odd {p : Hy Dial.V} {s : Hy ℝ} {θ : Hy (V 3)}
    (hp : Ev (‖p‖ ≤ 1)) (hs : Ev (|s-r0| ≤ r0 / 10)) (unit : Ev (rad θ = 1)) :
    (launchDensity (Z (clip p)) arena.fill s θ -
        launchDensity (Z (clip p)) arena.fill s (-θ)) / 2 -
      (A / 2) * Palette.mix palette p (θ 2 / belt) ≺[gel] A / 2 := by
  have v : Ev (rad (-θ) = 1) := unit.mono fun r => (rad_neg _).trans r
  refine times_two (receive (h.error (clip p) hs unit) h.strength h.weak)
    (receive (h.error (clip p) hs v) h.strength h.weak) ?_
  refine fun k => h.signal (clip p) θ unit (k.trans (gel.of_bound (.of_ev_eq ?_)))
  filter_upwards [hp] with _ l
  rw [clip_val l]

lemma deliver : Nonempty Expedition := by
  let := clipFleet Z
  let : Soap := ⟨A / 2⟩
  obtain ⟨e, r⟩ := clip_ferry h.toFerry
  refine ⟨⟨inferInstance, inferInstance, e, r, ?_⟩⟩
  exact {
    pos := h.pos.mono fun a => half_pos a
    weak := by change A / 2 ≺[gel] 1; ugrow [h.weak]
    strength := by change 1 ≲[fog] A / 2; ugrow [h.strength]
    bound := fun {p} _ _ v => h.bound (clip p) v.right.left v.right.right
    signal := fun v => h.odd v.left v.right.left v.right.right
  }

end Sends

/-- Probe reduction. Given one real pattern that is ready to use,
it suffices to furnish a rough stitched crew for any smooth scout. -/
theorem dispatch [TransformAPI] [InitialAPI] [SlabAPI] [FillAPI] [OverlayAPI] [ProbeAPI]
    [HitsAPI] [FrameAPI] [PadAPI] [Align.EndAPI] [SignalAPI] [FluorAPI] [FerryAPI]
    {D : Deck} {b : Pattern} {o : V 4}
    (h : D.Ready b o) (bolt : Bolt b.W)
    (stitch : ∀ y : Hy Probe.Family, Scout D b y → Stitch D b o y) :
    Nonempty Expedition := by
  obtain ⟨l, a, g, w, y, t⟩ := broadcast h.setup.toGood h.basic h.wake bolt
  obtain ⟨σ, z, f, c, v⟩ := stitch y t.scout
  obtain ⟨Z, e⟩ := FerryAPI.ferry c
  have k := t.station (tune h)
  obtain ⟨r, s⟩ := h.pass.exists
  have m : Sends (D.fleetModel b o) z (marker b g l a) (fun p => box D (y p)) f Z := {
    toFerry := e
    alike := fun p => ⟨σ, c.blend p (.of_forall (mem_univ _)), v p⟩
    shaped := c.shape
    pos := k.marker_pos
    weak := k.marker_weak
    strength := k.marker_strength
    clear := fun p => ⟨r, k.clearance p s z⟩
    signal := fun p _ => k.signal p s c.shape
  }
  exact m.deliver

end Telegram

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
