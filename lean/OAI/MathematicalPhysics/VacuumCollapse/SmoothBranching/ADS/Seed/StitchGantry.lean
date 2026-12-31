module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.SignalSent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel.Package
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIEdit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APILoad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# The exit rig, recut

In preparation to join with the exterior and send the signal
(ADS). Lift the bottom across the bend by recutting the evolved
core fields. There are now three players:

* model (fixed);
* smooth probe family;
* actual rough family, through a full core, with adapted proxy connection.

Here we set up that rig and verify the proxy properties,
defects and regularity, and comparisons along calibration curves up
to the slightly extended margins required by Exit. In particular
the sparse crossings estimate gives *bounded* integrated
costs even in the rough case, and the mean-square comparison has
power accuracy.

As in the prior file, we work at polynomial scale to start,
including on the exterior seam. Then we widen to the actual chosen
exit depth, obtaining the input to the propagation-to-launch step.

Finally, at the bottom of the file, we take care of assembling
the whole seed pipeline.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction

section
namespace Peel.Package
open SmoothBranching.Extensions Ultra.Extensions

open _root_.Set _root_.Filter _root_.Matrix Ultra CEFE Exit Deck
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable [Request] [Design] [Scene] [Package]
variable {o : V 4}

/-- Working through plinth in recut coordinates. -/
def On (x : Hy (V 4)) : Prop := Here (D.uncut x)

/-- Actual exit rig. -/
def crane [UIdx] (p : P) := D.pitch (field p) (proxy p)

/-- Comparison probe rig. -/
def toy [UIdx] (p : P) := D.pitch (probe p) (probe p)

variable {x : Hy (V 4)} {p : Hy P}

/-! ## Proxy compatibility -/

section
variable [UIdx] (p : P) (x : V 4)
open Cartan (X)

theorem cranes (i) :
    (crane p).B x i *ᵥ X = (crane p).A x i *ᵥ X ∧
    (crane p).B x i *ᵥ (crane p).I x = (crane p).A x i *ᵥ (crane p).I x := by
  let s := S p (D.uncut x)
  suffices ∀ v : V 6, (∀ a, (insertJ s.I a).mat *ᵥ v = 0) →
    (crane p).B x i *ᵥ v = (crane p).A x i *ᵥ v from
    ⟨this _ (insertJ_mulVec_X _), this _ (insertJ_mulVec_i _)⟩
  intro v h
  change rawConn (pullRaw (proxy p) D.uncut) x i *ᵥ v =
   rawConn (pullRaw (field p) D.uncut) x i *ᵥ v
  rw [pullRaw_conn, pullRaw_conn, Cartan.pullback, Cartan.pullback, sum_mulVec, sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mulVec, smul_mulVec]
  apply congrArg
  change (s.U j).mat *ᵥ v = (s.U j + insertJ s.I (s.a j)).mat *ᵥ v
  rw [TAlg.mat_add, add_mulVec, h, add_zero]

end

lemma On.here (g : On x) : Here (D.uncut x) := g

variable [SlabAPI]

lemma gantry : D.SetUp := ⟨load.good, load.good.geometry⟩

open Telegraph (pullLin cabin beacon)

def boom (x : V 4) := pullLin (jacmat D.uncut x)

lemma jac_cd (x : V 4) : ContDiffAt ℝ ∞ (jacmat D.uncut) x :=
  gantry.cd_uncut.contDiffAt.jacmat (by simp)

lemma boom_cd (x : V 4) : ContDiffAt ℝ ∞ boom x :=
  Telegraph.pullLin_cd.contDiffAt.comp _ (jac_cd _)

lemma Around.recut {x} {f : P → V 4 → Raw} (h : Around (D.uncut x) f) :
    Around x (fun p => pullRaw (f p) D.uncut) :=
  (h.pre (.of_forall fun _ => gantry.cd_uncut.contDiffAt)).mono fun _ t p =>
    (boom_cd _).tendsCAt.clm_apply (t p)

lemma On.limit (g : On x) : ∃ y : V 4, D.uncut y ∈ slab ∧ Near (𝓝 y) x :=
  gantry.compact_uncut.exists_near g.here.slab

/-! ## Regularity and proxy bounds -/

variable [Tube.Continuation] [DivAPI]

lemma On.raw (g : On x) : Ev (Around x (fun p => (crane p).raw)) :=
  g.here.around_field.mono fun h => h.recut

lemma On.conn (g : On x) : Ev (Around x (fun p => (crane p).B)) :=
  g.here.around_proxy.mono fun h => h.recut.mono fun _ t p =>
   (t p).andThen cabin.contDiff.contDiffAt.tendsCAt

lemma On.afford_raw (g : On x) (p : Hy P) : AllJetAt poly 1 (crane p).raw x :=
  let ⟨_, _, n⟩ := g.limit
  Telegraph.recut_cost gantry n (g.here.field_jet p)

lemma On.afford_B (g : On x) (p : Hy P) : AllJetAt poly 1 (crane p).B x :=
  let ⟨_, _, n⟩ := g.limit
  (Telegraph.recut_cost gantry n (g.here.proxy_jet p)).map cabin

def held [UIdx] (p : P) := pullRaw (proxy p) D.uncut

lemma On.held (g : On x) {y} (n : Near (𝓝 y) x) (p : Hy P) :
    Near (𝓝 ((D.pilot b).raw y)) (held p x) :=
  (n.map_nhds (boom_cd _).continuousAt).clm_apply
   (g.here.proxy_near p (n.map_nhds gantry.cd_uncut.continuous.continuousAt))

omit [Request] [Design] [Scene] [Package] [SlabAPI] [Tube.Continuation] [DivAPI] in
private lemma close_of {E : Type} [NormedAddCommGroup E] {x y : Hy E} {a : E}
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) : ‖x - y‖ ≺ 1 :=
  tiny_iff.mpr <| by simpa using (hx.sub hy).norm

section
variable (j : D.Ready b o)
include j

lemma On.near_B (g : On x) (p : Hy P) : ‖(crane p).B x - (D.pilot b).B x‖ ≺ 1 :=
  let ⟨_, m, n⟩ := g.limit
  close_of ((g.held n p).map_nhds cabin.continuous.continuousAt)
   (n.map_nhds (j.here m).cd_B.continuousAt)

lemma On.near_I (g : On x) (p : Hy P) : ‖(crane p).I x - (D.pilot b).I x‖ ≺ 1 :=
  let ⟨_, m, n⟩ := g.limit
  let c := beacon.continuous
  close_of ((g.held n p).map_nhds c.continuousAt)
   ((n.map_nhds (j.here m).cd_raw.continuousAt).map_nhds c.continuousAt)

lemma On.sound (g : On x) (p : Hy P) : Ev (Sound ((crane p).g x)) := by
  obtain ⟨y, m, n⟩ := g.limit
  have c : ContinuousAt Raw.metric ((D.pilot b).raw y) :=
   (cd_rawmetric (k := ∞) contDiffAt_id).continuousAt
  have l : Near (𝓝 ((D.pilot b).g y)) ((crane p).g x) := by
   refine ((g.held n p).map_nhds c).congr (.of_forall ?_)
   intro
   change (pullRaw (proxy p) _ _).metric = (pullRaw (field p) _ _).metric
   rw [Raw.metric, Raw.metric, pullRaw_cof, pullRaw_cof, field_cof]
  exact (l.eventually (j.here m).sound.nhd).mono fun _ a => a ((isSymm_eta _).pull _)

lemma On.regular (g : On x) (p : Hy P) : Ev (∀ᶠ y in 𝓝 x, (crane p).Regular ∞ y) := by
  filter_upwards [g.raw, g.conn, g.sound j p] with _ r c s
  have k : ContinuousAt (crane p).g x :=
   (cd_rawmetric (r.cd p).self_of_nhds).continuousAt
  filter_upwards [r.cd p, c.cd p, k.eventually s.nhd] with y t v w
  exact ⟨t, v, (w ((isSymm_eta _).pull _)).toSliced, Raw.skew_conn _, fun i => (cranes _ _ i).1,
   fun i => (cranes _ _ i).2⟩

end

/-! ## Defect and vacuum -/

section
variable [TransformAPI]

omit [Request] [Design] [Scene] [Package] [SlabAPI] [Tube.Continuation] [DivAPI] in section

private def fetch (J : Mat 4 4) : Res →L[ℝ] Res :=
  (IsLinearMap.mk' _ (linear_pullRes J)).toContinuousLinearMap

private lemma fetch_cd : ContDiff ℝ ∞ fetch :=
  contDiff_clm_apply_iff.mpr fun _ => contDiff_iff_contDiffAt.mpr
   fun _ => cd_pullRes contDiffAt_id contDiffAt_const

end

lemma On.uns (g : On x) (p : Hy P) : ‖unsplitAt (crane p).raw x 0‖ ≺[poly] 1 := by
  have e : Ev (unsplitAt (crane p).raw x 0 =
      fetch (jacmat D.uncut x) (unsplitAt (field p) (D.uncut x) 0)) := by
   filter_upwards [g.here.fine p] with _ v
   have e := unsplit_pullRaw (v.cd.differentiableAt (by simp)) (gantry.cd_uncut.contDiffAt.of_le (by decide)) 0
   rw [pull₃_zero_current] at e; exact e
  obtain ⟨y, -, n⟩ := g.limit
  obtain ⟨_, _, a⟩ := ((n.map_nhds (jac_cd _).continuousAt).map_nhds fetch_cd.continuous.continuousAt).bounded
  have b : Ev (‖unsplitAt (crane p).raw x 0‖ ≤
      ‖fetch (jacmat D.uncut x)‖ * ‖unsplitAt (field p) (D.uncut x) 0‖) := by
   filter_upwards [e] with _ v
   rw [v]; exact ContinuousLinearMap.le_opNorm _ _
  aprice [a, b, g.here.uns_tiny p]

lemma On.defect [Sparse] (g : On x) (p : Hy P) : (crane p).defect x ≺[poly] 1 := by
  change ‖unsplitAt (crane p).raw x 0‖ + |bar (field p) (D.uncut x)| ≺[poly] 1
  aprice [g.uns p, g.here.bar_tiny p]

omit [Tube.Continuation] [DivAPI] in
lemma crane_exact [UIdx] {x κ} {p : P}
    (u : ∀ᶠ y in 𝓝 (D.uncut x), TrueAt κ (field p) y) :
    ∀ᶠ y in 𝓝 x, Exact (crane p).raw κ y 0 :=
  (gantry.cd_uncut.continuous.continuousAt.eventually u).mono fun _ t =>
   t.exact.coordinate_vac (t.cd.differentiableAt (by simp))
     (gantry.cd_uncut.contDiffAt.of_le (by decide)) (gantry.det_uncut _)

lemma On.vac [BridgeAPI] (g : On x) (d : Day ((crane p).Ω x)) :
    Ev ((crane p).Vac m x) := by
  filter_upwards [g.raw, d.1, g.here.vacuum (p := p) d] with _ v w e
  have k : ContinuousAt (crane p).Ω x :=
   (cd_rawIΩ (v.cd p).self_of_nhds).continuousAt
  filter_upwards [v.cd p, k.eventually_ne w.ne', (crane_exact e).eventually_nhds] with y c n t
  exact (recover_vac (c.of_le (by decide)) t n).2

end

/-! ## Testing along a shadow

Prices in the unit-cost model, and with the loss budget.
For coarse estimates the full evolution costs a loss
to order zero in the unsplit connection, to order one in the
proxy connection. At a late point away from hard tubes
we have a finer comparison to order two.
-/

omit [Tube.Continuation] [DivAPI] in section
open scoped PolyFamily

lemma On.probeJet (g : On x) (p : Hy P) : AllJetAt .base 1 (probe p) (D.uncut x) := by
  obtain ⟨y, v, n⟩ := g.limit
  have j := AllJetAt.of_near (b := Budget.base) (W_true v).cd
    (n.map_nhds gantry.cd_uncut.continuous.continuousAt)
  have i : AllJetAt .base 1 (probe p - b.W) (D.uncut x) := fun k => {
   cd := by
    filter_upwards [scout.solves, g.here.slab, (j k).cd] with _ a b c
    exact (((((a.filter_mono (nhds_le_nhdsSet b)).self_of_nhds) p).cd).of_le (WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞))))).sub c
   bound := Budget.bound_base.mpr (scout.close _ _ _ g.here.slab).bound }
  exact (i.add j).congr (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))

lemma On.toyJet (g : On x) (p : Hy P) : AllJetAt .base 1 (toy p).B x :=
  let ⟨_, _, n⟩ := g.limit
  (Telegraph.recut_cost gantry n (g.probeJet p)).map cabin

variable {k : ℕ} {a : Hy ℝ}

lemma On.jet_pull (g : On x) {u : Fx Raw}
    (j : JetAt loss k a u (D.uncut x)) :
    JetAt loss k a (pullRaw u D.uncut) x := by
  obtain ⟨_, _, n⟩ := g.limit
  have t := (AllJetAt.of_near (boom_cd _) n k).clm_apply
     ((AllJetAt.of_near gantry.cd_uncut.contDiffAt n k).comp_left j (.const _)) (.const _)
  exact t.mono (by aprice [])

private def stuffC : Frm TAlg →L[ℝ] Raw :=
  (IsLinearMap.mk' (fun u => (0, u, 0)) (by poly_fam)).toContinuousLinearMap

lemma On.jet_conn (g : On x) {u v : Fx Raw}
    (j : JetAt loss k a (fun y => (u y - v y).A) (D.uncut x)) :
    JetAt loss k a
     (rawConn (pullRaw u D.uncut) - rawConn (pullRaw v D.uncut)) x := by
  simp only [Telegraph.cabin_diff, Telegraph.pull_diff]
  exact (g.jet_pull (j.map stuffC)).map cabin

lemma On.jet_B (g : On x)
    (j : JetAt loss k a (Split.U ∘ shuffle p) (D.uncut x)) :
    JetAt loss k a ((crane p).B - (toy p).B) x :=
  g.jet_conn (u := proxy p) (v := probe p) j

lemma On.jet_I (g : On x)
    (j : JetAt loss k a (shuffle p) (D.uncut x)) :
    JetAt loss k a ((crane p).I - (toy p).I) x := by
  have h : JetAt loss k a (proxy p - probe p) (D.uncut x) :=
   j.map (IsLinearMap.mk' _ shade_lin).toContinuousLinearMap
  refine ((g.jet_pull h).map beacon).congr (.of_forall (.of_forall fun _ => ?_))
  rw [← Telegraph.pull_diff]; simp only [Pi.sub_apply, map_sub]; rfl

private def knead : Split →L[ℝ] Split →L[ℝ] Frm TAlg :=
  (show IsBilinearMap ℝ (fun x y : Split => insertJ₁ x.I y.a) by poly_fam).toContinuousBilinearMap

lemma On.jet_S (g : On x) (j : JetAt loss k 1 (shuffle p) (D.uncut x)) :
    JetAt loss k 1 (S p) (D.uncut x) :=
  (j.add ((((g.probeJet p).mono_budget (Budget.base_le loss)) k).map
    (IsLinearMap.mk' _ promote_lin).toContinuousLinearMap)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))

lemma On.jet_A (g : On x)
    (j : JetAt loss k a (shuffle p) (D.uncut x)) (l : a ≲[loss] 1) :
    JetAt loss k a ((crane p).A - (toy p).A) x := by
  refine g.jet_conn (u := field p) (v := probe p) ?_
  have h := (g.jet_S (j.mono l)).bilinear knead j (.const _)
  simp only [one_mul] at h
  refine ((j.map (IsLinearMap.mk' _ lin_U).toContinuousLinearMap).add h).congr
   (.of_forall (.of_forall fun y => ?_))
  let s := S p y
  change s.U + insertJ₁ s.I s.a - (probe p y).A =
   s.U - (probe p y).A + insertJ₁ s.I (s.a - 0)
  rw [sub_zero]; abel

end

def fare (r : Rig) (x : V 4) := ‖fderiv ℝ r.B x‖ + ‖r.A x‖

omit [Tube.Continuation] [DivAPI] in
lemma On.toll {c : Budget} (g : On x)
    (b : JetAt c 1 1 ((crane p).B - (toy p).B) x)
    (a : JetAt c 0 1 ((crane p).A - (toy p).A) x) :
    fare (crane p) x ≲[c] 1 := by
  have t := (g.toyJet p).mono_budget (Budget.base_le c)
  have b' : JetAt c 1 1 (crane p).B x :=
   (b.add (t 1)).congr (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))
  have a' : JetAt c 0 1 (crane p).A x :=
   (a.add (t 0)).congr (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))
  exact (b'.fderiv (k := 0)).val.add a'.val

lemma On.coarse_A (g : On x) (p : Hy P) :
    JetAt loss 0 1 ((crane p).A - (toy p).A) x :=
  g.jet_A (g.here.coarse p) (by aprice [])

lemma On.coarse (g : On x) (w : Warp (D.uncut x)) (p : Hy P) :
    fare (crane p) x ≲[loss] 1 :=
  g.toll (g.jet_B (g.here.coarse_U w p)) (g.coarse_A p)

lemma On.precise_A (g : On x) (w : Warp (D.uncut x)) (m : Ev (Miss p (D.uncut x))) :
    JetAt loss 2 win ((crane p).A - (toy p).A) x :=
  g.jet_A (g.here.precise w m) (by aprice [profit])

omit [Package] [Tube.Continuation] [DivAPI] [SlabAPI] in
private lemma win_base {u : Fx Cartan.Fiber} {k : Hy ℕ}
    (j : JetAt loss k win u x) : JetAt .base k 1 u x :=
  ⟨j.cd, by aprice [profit, j.bound]⟩

lemma On.precise (g : On x) (w : Warp (D.uncut x)) (m : Ev (Miss p (D.uncut x))) :
    fare (crane p) x ≲ 1 := by
  have j := g.jet_B ((g.here.precise w m).map (IsLinearMap.mk' _ lin_U).toContinuousLinearMap)
  exact Budget.bound_base.mp (g.toll ((win_base j).of_le (.of_forall (by intro; decide)))
    ((win_base (g.precise_A w m)).of_le (.of_forall (by intro; decide))))

/-! ## Room, extended arcs, and crossings -/

variable {r : ℝ} {c : V 4} {q : Hy Path} {s : ℝ} {t : Hy ℝ}

omit [Tube.Continuation] [DivAPI] in section

omit [SlabAPI] in
lemma room (v : D.Pass b o r)
    (m : Ev (x ∈ (D.fleetModel b o).Room r)) : On x := by
  apply m.mono; intro _ hx
  obtain ⟨i, s, h⟩ := v.room _ hx
  exact ⟨⟨i.1.1, s⟩, (R_uncut _ _).trans_lt (h.trans (by norm_num))⟩

lemma warp_of {x : Hy (V 4)} (v : Ev (0.05 ≤ x 0)) : Warp x := by
  have s : D.star ≤ 0.05 := gantry.peel.star.2.le
  exact v.mono fun t => (sub_le_self _ (mul_nonneg (by norm_num) tick_pos.le)).trans (s.trans t)

omit [SlabAPI] in
lemma grad_cont {y} (t : y ∈ slab) :
    ContinuousAt (Coord.gradUp (CEFE.cap b.W).g (CEFE.cap b.W).Ω) y :=
  (((cd_rawmetric (W_true t).cd).matrix_inv
    (Raw.det_metric (W_true t).exact.det)).matrix_mulVec
    (contDiffAt_pi.mpr fun i => (cd_rawIΩ (W_true t).cd).pd i (by simp))).continuousAt

variable (j : D.Ready b o) (v : D.Pass b o r) (l : Shadow (D.fleetModel b o) r c q)
include j v l

omit [SlabAPI] in
lemma shadow_limit (hs : s ∈ uIcc (c 0) 1) (m : Ev (t ∈ uIcc (c 0) 1)) (n : Near (𝓝 s) t) :
    Near (𝓝 ((D.line b).pos (tx s (sp c)))) (q t) ∧
    Near (𝓝 (pd 0 (D.line b).pos (tx s (sp c)))) (deriv q t) := by
  have a : ContDiffAt ℝ ∞ (D.line b).pos (tx s (sp c)) :=
    (v.margin _ (j.arc_tx v l.1 hs)).cd.fst
  have i := n.map_nhds (continuousAt_id.tx (continuousAt_const (y := sp c)))
  exact ⟨near_more (i.map_nhds a.continuousAt) (l.2 t m).2.1,
   near_more (i.map_nhds (a.pd (m := ∞) 0 (by simp)).continuousAt) (l.2 t m).2.2⟩

lemma shadow_zone (m : Ev (t ∈ uIcc (c 0) 1)) :
    On (q t) ∧ Warp (D.uncut (q t)) := by
  obtain ⟨s, a, n⟩ := isCompact_uIcc.exists_near m
  have b := (shadow_limit j v l a m n).1.map_nhds gantry.cd_uncut.continuous.continuousAt
  exact ⟨room v (l.2 t m).1.left, warp_of
    ((b.apply 0).mem (le_mem_nhds (v.stays _ (j.arc_tx v l.1 a)).2))⟩

theorem shadow_tracks : Tracks (uIcc (c 0) 1) (D.uncut ∘ q) := by
  intro s a
  let ct := tx s (sp c)
  let z := (D.line b).pos ct
  have h := j.arc_tx v l.1 a
  have u := sheltered_subset (v.stays _ h).1
  have ⟨zero, k⟩ := j.grad_margin v h
  refine ⟨jacmat D.uncut z *ᵥ pd 0 (D.line b).pos ct, -(ct 0) * (D.line b).lam ct,
    fun t m n => ?_⟩
  have ⟨p, g⟩ := shadow_limit j v l a m n
  have r := p.map_nhds gantry.cd_uncut.continuous.continuousAt
  have c := gantry.cd_uncut.differentiable (by simp)
  have d := (l.2 t m).1.right
  refine ⟨d.mono fun e => (c _).comp _ (e.differentiableAt (by decide)), ?_, ?_, ?_⟩
  · rw [jacmat_mulVec]
    refine ((p.map_nhds (gantry.cd_uncut.contDiffAt.continuousAt_fderiv (by simp))).clm_apply g).congr
     (d.mono fun e => ?_)
    exact ((c _).hasFDerivAt.comp_hasDerivAt _
      (e.differentiableAt (by decide)).hasDerivAt).deriv.symm
  · apply tiny_iff.mpr
    rw [← zero]
    exact r.map_nhds (cd_rawIΩ (W_true u).cd).continuousAt
  · exact k ▸ r.map_nhds (grad_cont u)

end

section
variable (j : D.Ready b o) (v : D.Pass b o r) (l : Shadow (D.fleetModel b o) r c q)
include j v l

omit [Tube.Continuation] [DivAPI] in
lemma shadow_sparse (p : Hy P) :
    SparseSet {t ∈ uIcc (c 0) 1 | ¬Miss p (D.uncut (q t))} :=
  (shadow_tracks j v l).sparse (convex_Icc ..) isCompact_uIcc p

theorem along (p : Hy P) : (∫ t in (c 0)..1, fare (crane p) (q t)) ≲ 1 := by
  refine (shadow_sparse j v l p).bounded_integral ?_ ?_
  · intro t m
    obtain ⟨g, w⟩ := shadow_zone j v l m
    exact g.coarse w _
  · intro t m h
    obtain ⟨g, w⟩ := shadow_zone j v l m
    exact g.precise w h

theorem along_error (p : Hy P) :
    (∫ t in (c 0)..1, ‖(crane p).A (q t) - (toy p).A (q t)‖^2) ≺[loss] 1 := by
  refine (shadow_sparse j v l p).tiny_integral ?_ ?_
  · intro t m
    have a : ‖(crane p).A (q t) - (toy p).A (q t)‖ ≲[loss] 1 :=
     ((shadow_zone j v l m).1.coarse_A p).val
    aprice [a]
  · intro t m h
    obtain ⟨g, w⟩ := shadow_zone j v l m
    have a : ‖(crane p).A (q t) - (toy p).A (q t)‖ ≲[loss] win :=
     (g.precise_A w h).val
    aprice [a, profit]

end

/-! ## Known edge

Agreement of the core with the exterior, in preparation to
select exit depth. The heart of this is two facts:
the rough continuation returned the *exact* field at a carefully
placed ledge; and here a defining function is explicit and the
polynomial-radius overlaps are given by the lifting.
-/

/-- Known, uncut. -/
structure Ledge (x : Hy (V 4)) : Prop where
  here : Here x
  fore : Ev (x ∈ D.fore b)
  field_eq (p : Hy P) : Ev (field p =ᶠ[𝓝 x] A)

omit [Tube.Continuation] [DivAPI] in
lemma Hem.ledge (a : Hem x) (g : Here x) (l : Low x) : Ledge x :=
  ⟨g, l.fore, fun p => ((a.recovers g p).and (l.H p)).mono fun h => h.1.trans h.2⟩

lemma Here.ledge (g : Here x) (side : Ev (D.side x < 0)) : Ledge x := by
  have s := g.slab.and (side.mono fun e => e.le.trans (show (0 : ℝ) ≤ 6 by norm_num))
  have l := low_side s
  refine ⟨g, l.fore, fun p => ?_⟩
  have a := recover (s.mono fun e => Or.inr e)
    (g.side_eq (side.mono fun e => e.trans zero_lt_one) p)
  exact (a.and (l.H p)).mono fun h => h.1.trans h.2

omit [Tube.Continuation] [DivAPI] in section

omit [SlabAPI] in
lemma Ledge.scale (g : Ledge x) (p : Hy P) :
    Ev (∀ᶠ y in 𝓝 x, (field p y).I.Ω = D.defining y) := by
  filter_upwards [load.fine, g.fore, g.field_eq p] with _ j m e
  filter_upwards [j.filter_mono (nhds_le_nhdsSet m), e] with y t i
  rw [i]; exact t.2

lemma meets [UIdx] {p : P} {x : V 4}
    (pos : 0 < D.omg (D.uncut x))
    (w : (field p (D.uncut x)).I.Ω = D.defining (D.uncut x))
    (v : (field p (D.uncut x)).metric = D.fromNative actual (D.uncut x)) :
    D.bend.Meets (crane p) actual x := by
  have a : 0 < D.defining (D.uncut x) := mul_pos (gantry.factor_pos _) pos
  refine ⟨show 0 < (field p (D.uncut x)).I.Ω from a.trans_eq w.symm, ?_⟩
  change _⁻¹ ^ 2 • (D.pitch (field p) (proxy p)).g x = Coord.pullback (D.native ∘ D.uncut) actual x
  rw [pitch_g, v]
  change (field p (D.uncut x)).I.Ω⁻¹ ^ 2 • _ = _
  rw [w, fromNative, smul_pull, inv_pow, inv_smul_smul₀ (pow_pos a 2).ne',
     Coord.pullback, Coord.pullback, ← pull_mul,
     jacmat_comp ((gantry.native pos.ne').cd.differentiableAt (by simp))
       (gantry.cd_uncut.differentiable (by simp) x)]
  rfl

lemma ledge_meets (g : Ledge (D.uncut x)) (d : Day (D.omg (D.uncut x))) (p : Hy P) :
    Ev (∀ᶠ y in 𝓝 x, D.bend.Meets (crane p) actual y) := by
  filter_upwards [d.1, load.physical _ (g.fore.and d.1) d.2, g.field_eq p, g.scale p] with _ s t e w
  have h := gantry.cd_omg.continuous.continuousAt.eventually (lt_mem_nhds s)
  filter_upwards [gantry.cd_uncut.continuous.continuousAt.eventually (((h.and t).and e).and w)]
    with y ⟨⟨⟨a, b⟩, c⟩, v⟩
  refine meets a v ?_
  rw [c]; exact b.2

end

open Deck.SetUp

/-! ## Bent bottom seam

On the portion still horizontal the ledge property is
automatic (the solution has not been altered in the outer region of
the initial slice); on the raised portion the side protection
of the tube came into play.
-/

variable {y : Hy (V 3)}

omit [Tube.Continuation] [DivAPI] in
lemma seat_weight (m : Ev (D.bend.anchor ≤ rad y)) (t : rad y ≲[poly] 1) :
    Day (D.omg (D.uncut (D.bend.seat y))) := by
  have p : Ev (0 < D.omg (D.uncut (D.bend.seat y))) := .of_forall (gantry.seat_physical y).2
  refine ⟨p, ?_⟩
  have w := (gantry.notch_pos gantry.anchor_pos).1
  have e : Ev (D.notch D.bend.anchor ≤ rad y * D.omg (D.uncut (D.bend.seat y))) := by
   filter_upwards [p, m] with _ s h
   rw [gantry.omg_bottom (by rfl), gantry.seat_R] at s ⊢
   refine (gantry.notch_mono.monotoneOn gantry.anchor_pos.le (rad_nonneg _) h).trans ?_
   exact (div_le_iff₀ s).mp (gantry.notch_spec (rad_nonneg _)).2.le
  aprice [w, e, t]

omit [Tube.Continuation] [DivAPI] in
lemma seat_on (j : D.Ready b o) (m : Ev (D.bend.anchor ≤ rad y)) :
    On (D.bend.seat y) := by
  apply m.mono
  intro _ e
  have u := j.clear ((j.bend_ok o).seat_bottom e).1
  exact ⟨⟨(gantry.seat_slab y).1.1, u.1⟩, (R_uncut ..).trans_lt (u.2.trans (by norm_num))⟩

lemma seam_ledge (j : D.Ready b o) (m : Ev (D.bend.anchor ≤ rad y)) :
    Ledge (D.uncut (D.bend.seat y)) := by
  have g := (seat_on j m).here
  rcases ev_or.mp (Ev.of_forall (gantry.bottom_cases (p := D.bend.seat y) rfl)) with h | h
  · refine Hem.ledge ?_ g ?_
    · have e : Ev (0 < switch) := by
       unfold switch
       apply Ev.mono (show Ev (1.8 * nick < 0.04) by aprice [small])
       exact fun k => sub_pos.mpr (k.trans gantry.peel.star.1)
      exact (h.and e).mono fun k => k.1.trans_lt k.2
    · have a : Ev (label (-D.δ / 2) ≤ -2.6 * nib) := by aprice [gantry.anchor_label.2, small]
      exact g.slab.and ((m.and a).mono fun k => (gantry.seam_phase k.1).trans k.2)
  · exact g.ledge (h.mono fun k => (gantry.side_lt (c := 0) (by norm_num) _).mpr
      (k.trans_lt (by norm_num)))

lemma seam_meets (j : D.Ready b o) (m : Ev (D.bend.anchor ≤ rad y)) (t : rad y ≲[poly] 1) (p : Hy P) :
    Ev (∀ᶠ x in 𝓝 (D.bend.seat y), D.bend.Meets (crane p) actual x) :=
  ledge_meets (seam_ledge j m) (seat_weight m t) p

/-! ## At the sleeve -/

variable {q : Hy (V 4)}

def Cove (q : Hy (V 4)) : Prop := Ev (Safe D q)

namespace Cove

omit [Tube.Continuation] [DivAPI] in section

lemma on (u : Cove q) : On (D.sleeve.map q) := by
  apply u.mono
  intro _ s
  change D.uncut (D.sleeve.map q) ∈ plinth
  rw [gantry.uncut_map]
  exact ⟨⟨s.sheltered.1.1.le, s.sheltered.1.2⟩, s.sheltered.2.trans (by norm_num)⟩

lemma side (u : Cove q) : Ev (D.side (D.dock q) < 0) :=
  u.mono fun s => gantry.safe_side s

lemma dock_R (u : Cove q) : Ev (0.1 < R (D.dock q)) := by
  apply u.mono; intro _ s
  by_contra! h
  have a := (gantry.side_lt (c := 0) (by norm_num) _).mp (gantry.safe_side s)
  exact (show ¬ (0.03 : ℝ) < _ by norm_num)
    ((gantry.inner (sheltered_subset s.sheltered) h _ (by norm_num)).trans a)

lemma day (u : Cove q) (d : Day (zed q)) :
    Day (D.omg (D.dock q)) := by
  refine Day.mono (x := zed q * 0.1) ⟨?_, ?_⟩ ?_
  · aprice [d.1]
  · aprice [d.2]
  · filter_upwards [u, d.1, u.dock_R] with _ s h b
    rw [gantry.omg_dock s.harbor]
    exact (mul_le_mul_of_nonneg_left b.le h.le)

end

lemma ledge (u : Cove q) : Ledge (D.dock q) := by
  have i : Here (D.dock q) := by simpa only [gantry.uncut_map] using u.on.here
  exact i.ledge u.side

lemma meets (u : Cove q) (d : Day (zed q)) (p : Hy P) :
    Ev (D.bend.Meets (crane p) actual (D.sleeve.map q)) := by
  refine (ledge_meets (x := D.sleeve.map q) ?_ ?_ p).mono fun e => e.self_of_nhds
  · simpa only [gantry.uncut_map] using u.ledge
  · simpa only [gantry.uncut_map] using u.day d

lemma station_eq (u : Cove q) (z : Ev (zed q = 0)) (p : Hy P) :
    Ev (∀ᶠ y in 𝓝 (D.dock q), TrueAt 0 (field p) y ∧
      (field p y).metric = D.fromEnd station y) := by
  filter_upwards [load.studio, u.ledge.field_eq p, u.ledge.fore, u, z] with _ st e m s h
  have w : D.omg (D.dock q) = 0 := by rw [gantry.omg_dock s.harbor, h, zero_mul]
  filter_upwards [st _ m w, e.eventuallyEq_nhds] with y k v
  exact ⟨k.1.congr v, by rw [v.eq_of_nhds, k.2]⟩

lemma exact [TransformAPI] (u : Cove q) (j : D.Ready b o) (p : Hy P) :
    Ev (zed q = 0 → ∀ᶠ x in 𝓝 (D.sleeve.map q), (crane p).Exact ∞ x) := by
  apply ev_imp.mpr
  intro z
  filter_upwards [u.on.regular j p, u.station_eq z p] with _ r e
  have t : ∀ᶠ y in 𝓝 (D.uncut (D.sleeve.map q)), TrueAt 0 (field p) y := by
    rw [gantry.uncut_map]; exact e.mono fun _ h => h.1
  exact (r.and (crane_exact t)).mono fun _ h => ⟨h.1, h.2⟩

end Cove

/-- Extra normalization required of the loaded station. -/
def Calibrates (f : Hy Chamber.Field) : Prop :=
  ∀ q : Hy (V 4), Ev (q ∈ harbor 2 ∧ zed q = 0) → Ev (Align.EndNormalized f q)

omit [Package] [Tube.Continuation] [DivAPI] [SlabAPI] in
lemma calibrates {ρ : ℝ} {k : Hy Chamber.KCore} {f : Hy Chamber.Field} {W : Hy (V 4 → T4 4)}
    (pos : 0 < ρ) (s : Chamber.StationGood ρ k f W) : Calibrates f := by
  intro q u
  refine ((s.compact q ?_).and u.right).mono fun e => e.1.normalized e.2
  exact u.mono fun v => ⟨by
   change |zed q| < ρ; rw [v.2, abs_zero]; exact pos, abs_lt.mpr v.1.1⟩

lemma Cove.gauge (u : Cove q) (cal : Calibrates station) (p : Hy P) :
    Ev (D.sleeve.Gauge (crane p) ∞ q ∧ D.sleeve.Still (crane p) q) := by
  rcases ev_or.mp (Ev.of_forall (eq_or_ne (zed q) 0)) with z|z
  · have n := cal q ((u.mono fun s => s.harbor).and z)
    filter_upwards [u, u.ledge.scale p, u.station_eq z p, n] with _ s w t n
    have c := gantry.cd_dock s.harbor
    exact gantry.normalization s.harbor w.self_of_nhds
     (c.continuousAt.eventually (t.mono fun _ h => h.2)) (fun _ => n) _
  · filter_upwards [u, z, u.ledge.scale p] with _ s h w
    exact ⟨⟨gantry.regular s.harbor, gantry.sleeve_scale s.harbor w.self_of_nhds _, fun e => (h e).elim⟩,
      fun e => (h e).elim⟩

/-! ## Rim prices

Not just along approximate characteristics.
The launched strain at the sleeve origin will also depend on
field jets. Here the rim is safely out on the protected side.
-/

omit [Tube.Continuation] [DivAPI] in
lemma rim_point (j : D.Ready b o) {x : V 4} (h : x ∈ (D.fleetModel b o).Rim) :
    D.uncut x ∈ plinth ∧ 0.05 < D.uncut x 0 ∧ D.side (D.uncut x) < 0 := by
  obtain ⟨s, v⟩ := (j.rim_iff h.1).mpr h.2
  obtain ⟨g, t⟩ := j.core_scri s v
  have k := (gantry.bottom_cases h.1).resolve_left (lt_trans (by norm_num) t).ne'
  exact ⟨⟨⟨g.1.1.le, g.1.2⟩, g.2.trans (by norm_num)⟩, t,
    (gantry.side_lt (c := 0) (by norm_num) _).mpr (k.trans_lt (by norm_num))⟩

lemma rim_jets (j : D.Ready b o) (s : Ev (x ∈ (D.fleetModel b o).Rim)) (p : Hy P) :
    jnorm 1 ((crane p).A - (toy p).A) x ≺[loss] 1 ∧
    jnorm 2 ((crane p).I - (toy p).I) x ≺[loss] 1 := by
  have v := s.mono fun h => rim_point j h
  have g : On x := v.left
  have w := warp_of (v.mono fun h => h.2.1.le)
  have m := side_miss (v.mono fun h => h.2.2.trans (by norm_num)) p
  aprice [((g.precise_A w m).of_le (j := 1) (.of_forall (by intro; decide))).bound,
    (g.jet_I (g.here.precise w m)).bound, profit]

/-! ## Selecting an exit depth

The fields have only negligible defects on the polynomial
scale, and robust positivity on that scale implies exact
vacuum. We've also seen agreement near the bent seam on this scale.
So by saturation we can pass to a slow super-polynomial depth z.
-/

structure Tested [UIdx] (o : V 4) (r R a : ℝ) : Prop where
  small : |r0| ≤ a
  defect : ∀ p x, x ∈ (D.fleetModel b o).Room r → |(crane p).defect x| ≤ a
  retain : ∀ p x, x ∈ (D.fleetModel b o).Room r → a ≤ (crane p).Ω x → (crane p).Vac m x
  agree : ∀ p, D.bend.Agree D.sleeve r R (crane p) actual

omit [Package] [Tube.Continuation] [DivAPI] [SlabAPI] in section

omit [Request] [Design] [Scene] in
lemma gap_pow {T : Hy ℝ} {K : Hy ℕ} (u : Huge 0 T) (l : Near atTop K) :
    1 ≺[Budget.poly 0 T] T ^ K := by
  apply u.strict_poly_iff.mpr
  intro c i
  obtain ⟨c', e⟩ := std_zero_iff.mp i
  obtain ⟨n, k⟩ := exists_nat_gt c'
  filter_upwards [e, u.one_lt, l.mem (eventually_ge_atTop n)] with _ e p v
  rw [e, abs_one, mul_one, abs_of_pos (pow_pos (zero_lt_one.trans p) _), ← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt p (k.trans_le (Nat.cast_le.mpr v))

lemma h_huge : Huge 0 h⁻¹ := by
  intro c i
  obtain ⟨c', e⟩ := std_zero_iff.mp i
  price [e]

lemma poly_hint : h⁻¹ ≐[poly] 1 := h_huge.same_poly

end

section
variable (j : D.Ready b o) (v : D.Pass b o r)
include j v

lemma agreement {u : Hy ℝ} (b : u ≲[poly] 1) (p : Hy P) :
    Ev (D.bend.Agree D.sleeve r u (crane p) actual) := by
  have s : Ev (∀ y, rad y ∈ Icc D.bend.anchor (3 * u) →
     ∀ᶠ x in 𝓝 (D.bend.seat y), D.bend.Meets (crane p) actual x) := by
   refine ev_forall.mpr fun y => ev_imp.mpr fun h =>
    seam_meets j (h.mono fun i => i.1) ?_ p
   have e : Ev (0 ≤ rad y ∧ rad y ≤ 3 * u) := h.mono fun i => ⟨rad_nonneg _, i.2⟩
   aprice [e, b]
  have t : Ev (∀ q ∈ D.sleeve.Collar r, 0 < zed q → (zed q)⁻¹ ≤ 5 * u →
        D.bend.Meets (crane p) actual (D.sleeve.map q)) := by
   refine ev_forall.mpr fun q => ev_imp.mpr fun h => ev_imp.mpr fun z => ev_imp.mpr fun m => ?_
   have u : Cove q := h.mono fun i => v.collar _ i
   exact u.meets ⟨z, by aprice [z, m, b]⟩ p
  exact (s.and t).mono fun i => ⟨i.1, fun _ a b c => i.2 _ a b c.2⟩

variable [TransformAPI] [Sparse] [BridgeAPI]

lemma test {u a : Hy ℝ} (c : u ≲[poly] 1) (l : Day a) (s : Ev (|r0| ≤ a)) :
    Ev (Tested o r u a) := by
  have d : Ev (∀ p x, x ∈ (D.fleetModel b o).Room r → |(crane p).defect x| ≤ a) := by
   refine ev_forall.mpr fun p => ev_forall.mpr fun x => ev_imp.mpr fun m => ?_
   aprice [(room v m).defect p, l.1, l.2]
  have t : Ev (∀ p x, x ∈ (D.fleetModel b o).Room r → a ≤ (crane p).Ω x → (crane p).Vac m x) :=
   ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun m => ev_imp.mpr fun k =>
    (room v m).vac (l.mono k)
  have a : Ev (∀ p, D.bend.Agree D.sleeve r u (crane p) actual) := ev_forall.mpr (agreement j v c)
  filter_upwards [s, d, t, a] with _ g h i j
  exact ⟨g, h, i, j⟩

lemma test_power (k : ℕ) :
    Ev (Tested o r (h⁻¹ ^ k) ((h⁻¹ ^ k) ^ k)⁻¹) := by
  have b' : h⁻¹ ^ k ≐[poly] 1 := by aprice [poly_hint]
  refine test j v b'.1 ⟨.of_forall (inv_pos.mpr (pow_pos (pow_pos (inv_pos.mpr h_pos) _) _)), ?_⟩ ?_
  · aprice [b']
  · simp only [← pow_mul, inv_pow, inv_inv]
    generalize k * k = n; unfold r0; price []

lemma depth : ∃ (z : Depth) (a : Hy ℝ),
    @Depth.h z = (fun [UIdx] => h) ∧ GoodR z.R ∧ Ev (0 < a) ∧ a ≺[z.large]1 ∧ Ev (Tested o r z.R a) := by
  obtain ⟨K, l, t⟩ := overspill (fun k => Tested o r (h⁻¹ ^ k) ((h⁻¹ ^ k) ^ k)⁻¹) (test_power j v)
  let u : Hy ℝ := h⁻¹ ^ K
  let a : Hy ℝ := (u ^ K)⁻¹
  have g : 1 ≺[poly] u := gap_pow h_huge l
  have w : Huge 0 u := by
   refine h_huge.mono ?_
   change Ev (h⁻¹ ≤ h⁻¹ ^ K)
   filter_upwards [h_huge.one_lt, l.mem (eventually_ge_atTop 1)] with _ p m
   exact (pow_one _).symm.trans_le (pow_le_pow_right₀ p.le m)
  have e : a ≺[Budget.poly 0 u]1 := by
   change (u ^ K)⁻¹ ≺[Budget.poly 0 u]1
   aprice [gap_pow w l]
  have v : Ev (|r0| ≤ a) := t.mono fun k => k.small
  refine ⟨⟨h, u, .of_forall h_pos, by price [], w.pos, g⟩, a, rfl,
    show GoodR u from ⟨w.pos, g, by aprice [v, e]⟩,
    w.pos.mono (fun k => inv_pos.mpr (pow_pos k _)), e, t⟩
end

/-! ## Ready to exit -/

section
variable (j : D.Ready b o) (v : D.Pass b o r) {z : Depth}
  (zh : @Depth.h z = (fun [UIdx] => h))

include j v zh in
lemma resembles (p : Hy P) :
    Resemble (D.fleetModel b o) r z (toy p) (crane p) where
  rim_A _ e := by rw [Depth.haze, zh]; exact (rim_jets j e p).1
  rim_I _ e := by rw [Depth.haze, zh]; exact (rim_jets j e p).2
  along _ _ t := by rw [Depth.haze, zh]; exact along_error j v t p

include v in
lemma varies : Ev (∀ p ∈ univ, Varies (D.fleetModel b o) r (𝓝[univ] p) crane (crane p)) := by
  have i : Ev (∀ x ∈ (D.fleetModel b o).Room r, Around x (fun p => (crane p).raw) ∧
      Around x (fun p => (crane p).B)) :=
   ev_forall.mpr fun _ => ev_imp.mpr fun m => (room v m).raw.and (room v m).conn
  filter_upwards [i] with _ g p _ x m
  rw [nhdsWithin_univ]
  exact ⟨(g x m).1.self_of_nhds p, (g x m).2.self_of_nhds p⟩

variable {a : Hy ℝ}
  (ta : a ≺[z.large] 1)
  (tested : Ev (Tested o r z.R a))
include tested ta

omit [SlabAPI] [Tube.Continuation] [DivAPI] in
lemma retain (pa : Ev (0 < a)) (p : Hy P) :
    Retain (D.fleetModel b o) r z (crane p) m :=
  ⟨a, ta, (pa.and tested).mono fun i => ⟨m_pos, i.1, fun _ _ j _ x hx => i.2.retain p x (j x hx).1 (j x hx).2.2⟩⟩

include j v zh

lemma blend [TransformAPI] (cal : Calibrates station) (p : Hy P) :
    Blend (D.fleetModel b o) ∞ r z (crane p) where
  valid := j.valid
  low := by decide
  pos := v.pos
  regular _ s := (room v s).regular j p
  defect x s := by
   have e : Ev (|(crane p).defect x| ≤ a) := (tested.and s).mono fun i => i.1.defect p x i.2
   aprice [e, ta]
  raw _ s := by
   have g := room v s
   refine Telegraph.affords z ?_ (g.raw.mono fun h => (h.cd p).self_of_nhds)
   rw [Depth.cheap, zh]; exact g.afford_raw p
  B _ s := by
   have g := room v s
   refine Telegraph.affords z ?_ (g.conn.mono fun h => (h.cd p).self_of_nhds)
   rw [Depth.cheap, zh]; exact g.afford_B p
  near_B _ s := (room v s).near_B j p
  near_I _ s := (room v s).near_I j p
  along _ _ l := along j v l p
  sleeve := by
   refine ev_forall.mpr fun q => ev_imp.mpr fun s => ?_
   have u : Cove q := s.mono fun h => v.collar _ h
   exact ((u.gauge cal p).and (u.exact j p)).mono fun i => ⟨i.1.1, i.1.2, i.2⟩
end

open Align

/-- Given a package of prepared exterior and ray inputs and a ready real
pattern model, carry the compact-core family through a rough evolution
and prepare to join up with the exterior. -/
theorem dispatch [Arenas] [Sparse] [BridgeAPI] [TransformAPI] [PadAPI]
    (j : D.Ready b o) (cal : Calibrates station)
    (δ : D.δ = Arenas.δ)
    (e : Ev (actual = arena.corePhy .cap)) :
    ∃ (r : ℝ) (z : Depth) (f : Hy (P → Rig)),
      Crew univ (D.fleetModel b o) D.bend r z f ∧
      ∀ p : Hy P, Resemble (D.fleetModel b o) r z (toy p) (f p) := by
  obtain ⟨r, v⟩ := j.pass.exists
  obtain ⟨z, a, zh, g, pos, ta, t⟩ := depth j v
  refine ⟨r, z, crane, ?_, resembles j v zh⟩
  exact {
   nonempty := univ_nonempty
   quiet := rfl
   ok := j.bend_ok o
   anchor := by rw [← δ]; rfl
   origin := by rw [← δ]; rfl
   radius := g
   shape := zh
   blend := fun p _ => blend j v zh ta t cal p
   retain := fun p _ => retain ta t pos p
   agree := fun p _ => (t.and e).mono fun i => by rw [← i.2]; exact i.1.agree p
   cont := varies v }

end Peel.Package
end

/-!
## Seed assembly

Choose the real pattern (`rocket`): forge an infinitesimal test rig,
including optical and exit nondegeneracy tests, and select. Use this
pattern for both the probe argument and the peeling/stitching argument:
we run the latter for the required family, preparing the input package
by loading the exterior and making edits (`Rocket.stitch`).
-/

open Set Filter Matrix Ultra CEFE Exit Peel Align Deck
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {D : Deck}

lemma Shroud.congr {b c : Hy Pattern} (s : Shroud D b) (e : Ev (c = b)) :
    Shroud D c where
  basic := by
    filter_upwards [s.basic, e] with _ g eq
    rwa [eq]
  late := by
    intro x n
    have j : Ev (x ∈ D.late (5.5 * b.U)) := by
      filter_upwards [n, e] with _ g eq
      rwa [← eq]
    refine ((s.late j).mono ?_).congr (e.mono fun eq => by rw [eq])
    have a : Ev (b.eps ^ (2.08 : ℝ) = c.eps ^ (2.08 : ℝ)) := e.mono fun eq => by rw [eq]
    aprice [a]

variable [Request] [Design] [Scene]

/-- Selection criteria for the real pattern. -/
structure Rocket (D : Deck) (b : Pattern) (o : V 4) : Prop where
  ready : D.Ready b o
  bolt : Bolt b.W
  boosted : Primed b.U b.rect
  optics : Litmus D b

lemma rocket [RigAPI] [Cartan.GeometryAPI] [EndAPI] [SlabAPI] [TransformAPI] [CoastAPI]
    [FillAPI] [CassetteAPI] [RayAPI]
    (d : D.Good) :
    ∃ b o, Rocket D b o := by
  have small : ∀ᶠ U in 𝓝[>] (0 : ℝ), D.Span U :=
    Ioo_mem_nhdsGT (div_pos d.delta.1 (by norm_num))
  obtain ⟨U, span, pulse, beacon⟩ := (small.and (CassetteAPI.pulse.and (RayAPI.beacon d))).exists
  obtain ⟨g, drum, motion, primed⟩ := pulse h (.of_forall h_pos) (by price [])
  obtain ⟨p, c, s, e⟩ := FillAPI.forge (RigAPI.rig d span drum)
  -- Set representative to get definitional equality for the motion hypothesis.
  let b : Hy Pattern := fun [i : UIdx] => { @c i with U := U, eps := h, rect := g p }
  have shroud : Shroud D b := s.congr (by
    filter_upwards [e] with _ ht
    dsimp only [b]; rw [← ht.1, ← ht.2.1, ← ht.2.2.2.1])
  have t := stockTest d span drum shroud (.of_forall ⟨rfl, rfl, p, rfl⟩)
  have j := beacon shroud t.tiny (t.size.and t.wake) (motion p)
  obtain ⟨i, ⟨o, v⟩, a, k, r⟩ := (t.ready.and (e.and (primed.and j))).exists
  exact ⟨_, o, v, a.2.2.2.2, k _, r⟩

variable [Years.Dial] [Arenas] [SlabAPI] [TransformAPI] [BridgeAPI] [DivAPI] [InitialAPI]
  [Sparse] [Tube.Continuation] [PadAPI] [EditAPI] [LadingAPI]

open Probe
attribute [local instance] compact_param nonempty_param

lemma Rocket.stitch {b o} (s : Rocket D b o)
    {ρ : ℝ} (δ : D.δ = Arenas.δ) (eps : D.ε ≤ ρ / 1000)
    (chamber : Chamber.Ready D.δ ρ (arena.corePhy .cap))
    (y : Hy Probe.Family) (scout : Scout D b y) :
    Telegram.Stitch D b o y := by
  have d := s.ready.setup.toGood
  have base := s.ready.basic
  -- Load the comparison and the physical exterior. Pay for the ring.
  obtain ⟨k, station, W, likeK, ok, limited, ring, long⟩ := chamber.comparisons
  obtain ⟨r, bands⟩ := onRing ring
  obtain ⟨K, A, laden⟩ := LadingAPI.load d base s.ready.wake chamber.extent eps
    chamber.exact_metric likeK ok long limited (bands.mild limited)
  have freight : Freight D b k (arena.corePhy .cap) station K A r := ⟨laden, bands, d, base⟩
  have paid : Paid D b K A r := freight.tapes
  -- Make the edits. Evaluate the optics on the comparison field.
  obtain ⟨boost, wind⟩ := s.boosted h (.of_forall h_pos) (by price [])
    peelPower (by constructor <;> norm_num [peelPower])
  have warm := LadingAPI.warm d base s.ready.wake wind
  obtain ⟨f, w, sortie⟩ := EditAPI.edit d base s.bolt warm laden.toStock (freight.purlin paid) scout
  obtain ⟨radius, F, rays⟩ := s.optics likeK bands.speeds wind sortie.raft
  -- Peel and stitch.
  let pack : Package :=
    .mk Param D b k (arena.corePhy .cap) station boost K A r y f w radius F freight paid scout sortie rays
  exact Package.dispatch s.ready (Package.calibrates chamber.extent ok) δ (.of_forall rfl)

variable [Wave.WStable.Paint] [RigAPI] [Cartan.GeometryAPI] [EndAPI] [CoastAPI]
    [FillAPI] [CassetteAPI] [RayAPI] [OverlayAPI] [ProbeAPI] [HitsAPI] [FrameAPI]
    [SignalAPI] [FluorAPI] [FerryAPI] [ArenaChamberAPI]

theorem assembled : Nonempty Expedition := by
  have c := ArenaChamberAPI.ready
  let D : Deck := ⟨Arenas.δ, min 1e-8 (Arenas.ρ / 1000)⟩
  have d : D.Good :=
    ⟨c.delta, lt_min (by norm_num) (div_pos c.extent (by norm_num)), min_le_left ..⟩
  obtain ⟨b, o, s⟩ := rocket d
  exact Telegram.dispatch s.ready s.bolt (s.stitch rfl (min_le_right ..) c)

@[instance_reducible] def makeExpedition : Expedition := assembled.some

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
