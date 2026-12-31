module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlHigh
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.LinearBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Primitive
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial

/-!
# Controller construction

Implements `Ctrl`, `CtrlLow`, `CtrlExact` and `CtrlHigh` from the
anchor, stationary solution and Cartan contracts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
section
namespace Kerr.Gauge.Construction
open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.PolyFamily

open _root_.Set _root_.Filter SmoothBranching.CEFE Kerr.Thread SmoothBranching.CEFE.Thread Primitive
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Parallel transport along threads -/

namespace Carry

open Primitive.Fundamental

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (B : V 3 → E →L[ℝ] E)

/-- Parameterize threads by polar coordinates of their origin.
Use the radial-flow formula for all times, without needing to
assert the entire trajectory stays in the polar chart. -/
def coeff (p : ℝ × ℝ × V 3) : E →L[ℝ] E :=
  B ((2 - shift p.1 p.2.1) • p.2.2)

def origin (s : ℝ) (z : V 4) := (shift (-s) (x z), ang z)

def carry (s : ℝ) (y : V 3) : E →L[ℝ] E :=
  fund (coeff B) (s, origin s (tx 0 y))

lemma carry_zero (y : V 3) : carry B 0 y = .id ℝ E :=
  fund_zero _ _

variable {B} (hB : ContDiff ℝ ∞ B)
include hB

lemma smooth_coeff : ContDiff ℝ ∞ (coeff B) :=
  hB.comp (contDiff_iff_contDiffAt.mpr fun _ =>
    (contDiffAt_const.sub (contDiffAt_shift contDiffAt_id.fst contDiffAt_id.snd.fst)).smul
      contDiffAt_id.snd.snd)

variable [CompleteSpace E]

lemma smooth (s : ℝ) {y : V 3} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × V 3 => carry B q.1 q.2) (s,y) := by
  have hx : x (tx 0 y) < 2 := by rwa [x_lt_iff, sp_tx]
  have hp : ContDiffAt ℝ ∞ (fun q : ℝ × V 3 => tx 0 q.2) (s,y) :=
    contDiffAt_const.tx contDiffAt_id.snd
  have ho : ContDiffAt ℝ ∞ (fun q : ℝ × V 3 => origin q.1 (tx 0 q.2)) (s,y) :=
    (contDiffAt_shift contDiffAt_id.fst.neg ((contDiffAt_x hx).comp (s,y) hp)).prodMk
      ((contDiffAt_ang hx).comp (s,y) hp)
  exact (smooth_fund (smooth_coeff hB)).contDiffAt.comp _ (contDiffAt_id.fst.prodMk ho)

lemma parallel {z : V 4} (hx : x z < 2) {r : ℝ} (hr : shift r (x z) < 2)
    (s : ℝ) (v : E) :
    HasDerivAt (fun t => carry B (s+t) (sp (flow t z)) v)
      (B (sp (flow r z)) (carry B (s+r) (sp (flow r z)) v)) r := by
  have e {t} (ht : shift t (x z) < 2) :
      carry B (s+t) (sp (flow t z)) = fund (coeff B) (s+t,origin s z) := by
    have a : origin (s+t) (tx 0 (sp (flow t z))) = origin (s+t) (flow t z) := by
      simp only [origin, x, ang, sp_tx]
    rw [carry, a, origin, x_flow hx ht, ang_flow hx ht, shift_shift, neg_add, add_assoc,
      neg_add_cancel, add_zero, ← origin]
  have b : B (sp (flow r z)) = coeff B (s+r,origin s z) := by
    simp only [flow, sp_polar, coeff, origin, shift_shift, show s+r + -s = r by abel]
  rw [e hr, b]
  have d := (hasDerivAt_fund_apply (smooth_coeff hB) (origin s z) (s+r) v).scomp r
    ((hasDerivAt_id' r).const_add s)
  rw [one_smul] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [(hasDerivAt_shift r (x z)).continuousAt.eventually (gt_mem_nhds hr)]
    with t ht
  exact congrArg (fun f : E →L[ℝ] E => f v) (e ht)

lemma at_zero {z : V 4} (hx : x z < 2) (s : ℝ) (v : E) :
    HasDerivAt (fun t => carry B (s+t) (sp (flow t z)) v) (B (sp z) (carry B s (sp z) v)) 0 := by
  have h := parallel hB hx (shift_lt hx le_rfl) s v
  rwa [flow_zero, add_zero] at h

end Carry

/-! ## Smooth extensions -/

structure Cut (s t : Set (V 3)) where
  χ : V 3 → ℝ
  smooth : ContDiff ℝ ∞ χ
  one {y} : y ∈ s → ∀ᶠ z in 𝓝 y, χ z = 1
  zero {y} : y ∉ t → ∀ᶠ z in 𝓝 y, χ z = 0

namespace Cut

variable {s t : Set (V 3)}

def get (hs : IsClosed s) (h : ∀ y ∈ s, t ∈ 𝓝 y) : Cut s t :=
  Classical.choice (by
    have hd : Disjoint s (interior t)ᶜ :=
      disjoint_compl_right_iff_subset.mpr (fun y hy => mem_interior_iff_mem_nhds.mpr (h y hy))
    obtain ⟨χ, d, -, e, g⟩ := PDE.exists_contDiff_cutoff_of_isClosed hs
      isOpen_interior.isClosed_compl hd
    exact ⟨⟨χ, d, fun hy => e.filter_mono (nhds_le_nhdsSet hy),
      fun hy => g.filter_mono (nhds_le_nhdsSet (compl_subset_compl.mpr interior_subset hy))⟩⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : Cut s t) (f : V 3 → E)

def extend (y : V 3) := c.χ y • f y

variable {y : V 3}

lemma eq (hy : y ∈ s) : c.extend f =ᶠ[𝓝 y] f :=
  (c.one hy).mono fun _ h => by rw [extend, h, one_smul]

lemma off (hy : y ∉ t) : c.extend f =ᶠ[𝓝 y] fun _ => 0 :=
  (c.zero hy).mono fun _ h => by rw [extend, h, zero_smul]

variable {f}

lemma smooth_extend {k : ℕ∞ω} (hk : k ≤ ∞)
    (h : ∀ y ∈ t, ContDiffAt ℝ k f y) : ContDiff ℝ k (c.extend f) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ t
  · exact (c.smooth.of_le hk).contDiffAt.smul (h y hy)
  · exact contDiffAt_const.congr_of_eventuallyEq (c.off f hy)

lemma congr {g : V 3 → E} (he : EqOn f g t) : c.extend f = c.extend g := by
  funext y
  by_cases h : y ∈ t
  · rw [extend, extend, he h]
  · rw [(c.off f h).eq_of_nhds, (c.off g h).eq_of_nhds]

end Cut

def z0 (y : V 3) := tx 0 y

lemma cd_z0 {y} : ContDiffAt ℝ ∞ z0 y := contDiffAt_const.tx contDiffAt_id

/-!
## Parallel transport for the Schwarzschild Killing connection

Extend its X-coefficient smoothly off the region of interest. In
that region, the tractor I intertwines Killing transport with tractor
transport. Thus stabilizer-valued inputs remain in the stabilizer.
-/

abbrev R : Set ℝ := Icc (-0.05) 0.8

lemma R_sub : R ⊆ Model.band := Icc_subset_Ioo (by norm_num) (by norm_num)

def negK (z : V 4) := -(∑ i, X z i • Model.K z i)

def far : Cut ((x ∘ z0) ⁻¹' R) ((x ∘ z0) ⁻¹' Model.band) :=
  have c : Continuous (x ∘ z0) :=
    continuous_iff_continuousAt.mpr fun _ =>
      continuous_x.continuousAt.comp cd_z0.continuousAt
  Cut.get (isClosed_Icc.preimage c)
    (fun _ h => (Model.isOpen_band.preimage c).mem_nhds (R_sub h))

def B := far.extend (negK ∘ z0)

variable {z : V 4}

lemma B_eq (hz : x z ∈ R) : B (sp z) = negK z := by
  have hsp : sp (z0 (sp z)) = sp z := sp_tx ..
  have hy : x (z0 (sp z)) ∈ R := by rw [x, hsp]; exact hz
  refine ((far.eq _ hy).eq_of_nhds).trans ?_
  simp only [Function.comp_apply, negK, X_stationary hsp, Model.K_eq_of_sp_eq hsp]

lemma contraction (hz : x z ∈ R) (a : TAlg) :
    B (sp z) a = -(∑ i, X z i • Model.K z i a) := by
  simp only [B_eq hz, negK, neg_apply, sum_apply, smul_apply]

lemma smooth_B : ContDiff ℝ ∞ B := by
  refine far.smooth_extend le_rfl fun y hy => ContDiffAt.comp y ?_ cd_z0
  have cd := contDiffAt_pi.mp (Model.contDiffAt_K (z := z0 y) hy)
  exact (ContDiffAt.sum fun i _ =>
    (contDiffAt_pi.mp (contDiffAt_X (Model.band_lt hy)) i).smul (cd i)).neg

def act : TAlg →L[ℝ] Tcr →L[ℝ] Tcr :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => ((Lin.tAct₂ a).mk' _).toContinuousLinearMap
    map_add' := fun a b => ContinuousLinearMap.ext fun i => Lin.tAct₁_add i a b
    map_smul' := fun r a => ContinuousLinearMap.ext fun i => Lin.tAct₁_smul i r a }

def negA (z : V 4) := -(∑ i, X z i • act ((Model.raw 0 z).A i))

lemma cd_negA (hz : x z ∈ Model.band) : ContDiffAt ℝ ∞ negA z :=
  have cd : ContDiffAt ℝ ∞ (fun z => (Model.raw 0 z).A) z :=
    (Model.contDiffAt_raw_A_joint Model.small_zero hz).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  (ContDiffAt.sum fun i _ =>
    (contDiffAt_pi.mp (contDiffAt_X (Model.band_lt hz)) i).smul
      (act.contDiff.contDiffAt.comp z (contDiffAt_pi.mp cd i))).neg

section
variable [Model.Solution] [CartanAPI]

lemma intertwine (hz : x z ∈ Model.band) (a : TAlg) :
    act (negK z a) (Model.I z) + act a (fderiv ℝ Model.I z (X z)) =
    negA z (act a (Model.I z)) := by
  rw [fderiv_apply_eq_sum_pd, negK, negA]
  simp only [neg_apply, sum_apply, smul_apply, map_sum, map_neg, map_smul,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : act (Model.K z i a) (Model.I z) =
      act ((Model.raw 0 z).A i) (act a (Model.I z)) + act a (pd i Model.I z) :=
    Model.K_act hz i a
  rw [e, smul_add]
  abel

lemma carry_act {s : ℝ} (hs : 0 ≤ s) (hz : x z ∈ R) {a : TAlg}
    (ha : a.act (Model.I (flow (-s) z)) = 0) :
    (Carry.carry B s (sp z) a).act (Model.I z) = 0 := by
  let w (r : ℝ) :=
    act (Carry.carry B (s+r) (sp (flow r z)) a) (Model.I (flow r z))
  have init : w (-s) = 0 := by
    unfold w
    rw [add_neg_cancel, Carry.carry_zero]
    exact ha
  have hx := Model.band_lt (R_sub hz)
  have mem {r} (hr : r ≤ 0) : x (flow r z) ∈ R :=
    x_flow_mem (convex_Icc ..) ⟨by norm_num, by norm_num⟩ hx hz hr
  have df {r} (hr : r ≤ 0) := hasDerivAt_flow hx (shift_lt hx hr)
  suffices w 0 = 0 by
    simp only [w, flow_zero, add_zero] at this
    exact this
  refine unique_homogeneous_ode (A := fun r => negA (flow r z))
    (γ := w) (δ := fun _ => 0) isPreconnected_Iic ?_ ?_ ?_
    (neg_nonpos.mpr hs) init self_mem_Iic
  · intro r hr
    exact ((cd_negA (R_sub (mem hr))).continuousAt.comp
      (f := fun r => flow r z) (df hr).continuousAt).continuousWithinAt
  · intro r hr
    have d := Carry.parallel smooth_B hx (shift_lt hx hr) s a
    rw [B_eq (mem hr)] at d
    have e := ((Model.contDiffAt_I (Model.band_lt (R_sub (mem hr)))).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt r (df hr)
    have h := (act.hasFDerivAt.comp_hasDerivAt r d).clm_apply e
    simp only [Function.comp_apply] at h
    rw [intertwine (R_sub (mem hr))] at h
    exact h.hasDerivWithinAt
  · intro r _
    rw [map_zero]
    exact (hasDerivAt_const ..).hasDerivWithinAt

end

/-!
## Localization to the measurement belt

Take nested compact sets T, D, S. Inputs on S; outputs on T.
D is for the patched parametrix and its estimate. Extend both
the connection and the snapshot from near D by cutoff in S.
-/

abbrev S := belt 0.01
abbrev D := belt 0.009
abbrev T := belt 0.008

variable {y : V 3}

lemma TD : T ⊆ D := belt_mono (by norm_num)
lemma DS : D ⊆ S := belt_mono (by norm_num)

lemma nhd {r s : ℝ} (h : r < s) (hy : y ∈ belt r) : belt s ∈ 𝓝 y :=
  have c : Continuous (fun y : V 3 => |2 - rad y - 1/4|) :=
    ((continuous_const.sub continuous_rad).sub continuous_const).abs
  c.continuousAt (ge_mem_nhds (lt_of_le_of_lt hy h))

lemma nhdS (hy : y ∈ D) : S ∈ 𝓝 y := nhd (by norm_num) hy
lemma nhdD (hy : y ∈ T) : D ∈ 𝓝 y := nhd (by norm_num) hy

def outer : Cut D S := Cut.get (isCompact_belt _).isClosed (fun _ => nhdS)
def inner : Cut T D := Cut.get (isCompact_belt _).isClosed (fun _ => nhdD)

lemma base : Anchor.y0 ∈ T := by
  change |2 - rad Anchor.y0 - 1/4| ≤ _
  rw [← x_tx 0, Anchor.x_y0]
  norm_num

lemma loc (hy : y ∈ S) : 0 < x (z0 y) ∧ x (z0 y) ∈ Model.band := by
  rw [z0, x_tx]
  change |2 - rad y - 1/4| ≤ 0.01 at hy
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add] at hy
  exact ⟨lt_of_lt_of_le (by norm_num) hy.1, lt_of_lt_of_le (by norm_num) hy.1,
    lt_of_le_of_lt hy.2 (by norm_num)⟩

def K := outer.extend spK

lemma smooth_K : ContDiff ℝ ∞ K :=
  outer.smooth_extend le_rfl fun _ hy =>
    contDiffAt_pi.mpr fun i =>
      contDiffAt_pi.mp ((Model.contDiffAt_K (loc hy).2).comp _ cd_z0) i.succ

lemma have_piece : ∃ p : Piece K D Anchor.y0, ∀ y ∈ T, p.wt =ᶠ[𝓝 y] 1 := by
  refine exists_piece smooth_K ?_ (fun _ => nhdD) base (isCompact_belt _) Subset.rfl
  have h : T = rad ⁻¹' Metric.closedBall (2 - 1/4) 0.008 := by
    ext y
    change |2 - rad y - 1/4| ≤ 0.008 ↔ dist (rad y) (2 - 1/4) ≤ 0.008
    rw [sub_right_comm, dist_comm, Real.dist_eq]
  rw [h]
  exact (convex_closedBall ..).isPreconnected.preimage_rad (by decide)

def piece := have_piece.choose

/-! ## Projection to stabilizer -/

def I (y : V 3) := Model.I (z0 y)

lemma Ω (hy : y ∈ S) : (I y).Ω ≠ 0 := (loc hy).1.ne'

def proj (y : V 3) : TAlg →L[ℝ] TAlg :=
  (((Lin.plift₂ (I y)).mk' _).comp ((Lin.pproj₂ (I y)).mk' _)).toContinuousLinearMap

def Q := inner.extend proj

lemma smooth_Q : ContDiff ℝ ∞ Q := by
  have h : ContDiffOn ℝ ∞ proj S := by
    refine contDiffOn_clm_apply.mpr fun a y hy => ?_
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ ∞ (fun y => plift (I y) (pproj (I y) a)) y
    have c : ContDiffAt ℝ ∞ I y :=
      (Model.contDiffAt_I (Model.band_lt (loc hy).2)).comp y cd_z0
    poly_fam [I] <;> first | exact c | exact Ω hy
  exact inner.smooth_extend le_rfl fun _ hy => h.contDiffAt (nhdS hy)

lemma Q_act (z : V 4) (a : TAlg) : (Q (sp z) a).act (Model.I z) = 0 := by
  rw [Q]
  by_cases h : sp z ∈ D
  · have e : Model.I z = I (sp z) := Model.I_eq_of_sp_eq (sp_tx ..).symm
    have hz : (proj (sp z) a).act (I (sp z)) = 0 := plift_act (Ω (DS h)) _
    rw [e, Cut.extend, smul_apply, Lin.tAct₁_smul, hz, smul_zero]
  · rw [(inner.off _ h).eq_of_nhds, zero_apply, Lin.tAct₁_zero]

lemma local_eq (hy : y ∈ T) : ∀ᶠ z in 𝓝 y,
    z ∈ S ∧ piece.wt z = 1 ∧ ∀ a : TAlg, a.act (I z) = 0 → Q z a = a := by
  filter_upwards [nhdS (TD hy), have_piece.choose_spec y hy, inner.eq proj hy]
    with z hz he hq
  refine ⟨hz, he, fun a ha => ?_⟩
  rw [Q, hq]
  exact plift_pproj (Ω hz) ha

/-! ## Controller data -/

def ext : Snapshot →ₗ[ℝ] Snapshot := cut outer.χ

lemma ext_eq (hy : y ∈ D) (a : Snapshot) : ext a =ᶠ[𝓝 y] a :=
  outer.eq a hy

lemma K_eq (hy : y ∈ D) : K =ᶠ[𝓝 y] spK :=
  outer.eq spK hy

variable [Anchor.API]

def read := Anchor.API.read
def M := (LinearMap.fst ℝ _ _).comp read
def start := (LinearMap.snd ℝ _ _).comp read
def Z := (liftMap Q).comp (piece.op.comp (ext.prod start))

/-- Measure parameters at the anchor. The primitive is the patched
one with anchor datum from the same reading, then localized and
projected so its values annihilate I (even on arbitrary inputs). -/
@[instance_reducible] public def ctrl : Ctrl := ⟨M, Z, Carry.carry B⟩

lemma Z_eq (a : Snapshot) (y : V 3) : Z a y = Q y (piece.op (ext a, start a) y) := rfl

lemma smooth_Z {a : Snapshot} (ha : ∀ y ∈ S, ContDiffAt ℝ ∞ a y) :
    ContDiff ℝ ∞ (Z a) :=
  smooth_Q.clm_apply (piece.smooth (outer.smooth_extend le_rfl ha))

lemma agree {a b : Snapshot} (h : EqOn a b S) : M a = M b ∧ Z a = Z b := by
  have e : read a = read b :=
    Anchor.API.congr (h.eventuallyEq_of_mem (nhdS (TD base)))
  have es : start a = start b := congrArg Prod.snd e
  have ex : ext a = ext b := outer.congr h
  refine ⟨congrArg Prod.fst e, ?_⟩
  funext y
  rw [Z_eq, Z_eq, es, ex]

/-!
## Exact recovery

For linearized pure gauges, subtract the Killing field from the
anchor recovery so that exactness of the primitive applies.
-/

section
variable (a : Snapshot) (v : V 3 → TAlg)

lemma recover (p : V 4)
    (ha : ∀ y ∈ S, ContDiffAt ℝ 2 a y)
    (hv : ∀ y ∈ S, ContDiffAt ℝ 2 v y)
    (hI : ∀ y ∈ S, (v y).act (I y) = 0)
    (he : ∀ y ∈ S, ∀ i, a y i = connPd spK i v y + Model.derA (z0 y) p i.succ) :
    M a = p ∧ ∃ k, Anchor.Killing k ∧ start a = v Anchor.y0 - k (z0 Anchor.y0) := by
  have h := DS (TD base)
  have mode : Anchor.Mode a p v :=
    ⟨ha _ h, hv _ h, eventually_of_mem (nhdS (TD base)) (fun _ => hI _),
      eventually_of_mem (nhdS (TD base)) (fun _ => he _)⟩
  obtain ⟨k, hk, e⟩ := Anchor.API.recover mode
  exact ⟨congrArg Prod.fst e, k, hk, congrArg Prod.snd e⟩

lemma prim_eq
    (ha : ∀ y ∈ S, ContDiffAt ℝ 2 a y)
    (hv : ∀ y ∈ S, ContDiffAt ℝ 2 v y)
    (hI : ∀ y ∈ S, (v y).act (I y) = 0)
    (he : ∀ y ∈ S, ∀ i, a y i = connPd spK i v y) :
    ∃ k, Anchor.Killing k ∧ ∀ y ∈ T, Z a y = v y - k (z0 y) := by
  obtain ⟨-, k, hk, init⟩ := recover a v 0 ha hv hI fun y hy i => by
    rw [map_zero, Pi.zero_apply, add_zero, he y hy]
  let u y := v y - k (z0 y)
  have dv y (hy : y ∈ S) := (hv y hy).differentiableAt (by decide)
  have dk y (hy : y ∈ S) :=
    (hk.cd (loc hy).1 (loc hy).2).differentiableAt (by decide)
  have dd y (hy : y ∈ S) : DifferentiableAt ℝ (fun y => k (z0 y)) y :=
    (dk y hy).comp y (cd_z0.differentiableAt (by decide))
  have du y (hy : y ∈ D) : DifferentiableAt ℝ u y :=
    (dv y (DS hy)).sub (dd y (DS hy))
  have eqn y (hy : y ∈ D) (i) : connPd K i u y = ext a y i := by
    have l := loc (DS hy)
    have pk : connPd spK i (fun y => k (z0 y)) y = 0 := by
      have e : pd i (fun y => k (z0 y)) y = pd i.succ k (z0 y) :=
        pd_tx_right (dk y (DS hy)) _
      rewrite [connPd, e, spK, z0, ← connPd]
      exact hk.par l.1 l.2 i.succ
    rw [connPd, (K_eq hy).eq_of_nhds, ← connPd, (ext_eq hy a).eq_of_nhds, he y (DS hy)]
    unfold u
    rw [connPd_sub (dv y (DS hy)) (dd y (DS hy)), pk, sub_zero]
  have c : Continuous (ext a) := (outer.smooth_extend (by decide) ha).continuous
  change start a = u Anchor.y0 at init
  refine ⟨k, hk, fun y hy => ?_⟩
  obtain ⟨ys,b,q⟩ := (local_eq hy).self_of_nhds
  rw [Z_eq, init, piece.recovers c du eqn y (TD hy), b, one_smul]
  refine q _ ?_
  have e : (k (z0 y)).act (I y) = 0 := hk.stab (loc ys).1 (loc ys).2
  rw [Lin.tAct₁_sub, hI y ys, e, sub_zero]

end

attribute [local instance] ctrl

public theorem exact_provider : @CtrlExact ctrl where
  measure_eq a v p ha hv hI he := (recover a v p ha hv hI he).1
  prim_eq := prim_eq
  carry_deriv s z hz v := by
    have hx := Model.band_lt (R_sub hz)
    rewrite [← contraction hz]
    exact Carry.at_zero smooth_B hx s v

/-!
## Estimates

Apply the parametrix estimate with an arbitrary scale w.
A low C² hypothesis controls the anchor, and at order zero
already gives the desired bounds. With high-order hypotheses we
also conclude the high-order error bound, because on T the projected
target is the original one-form.
-/

open SmoothBranching.Ultra SmoothBranching.Gauge MeasureTheory

variable {w : Hy ℝ} {m : ℕ} {a : Hy Snapshot}

omit [Anchor.API] in
lemma compactD : IsCompact D := isCompact_belt _

omit [Anchor.API] in
lemma column (h : Tiny D w m a) (i : Fin 3) : Tiny D w m (fun y => a y i) :=
  h.clm (contDiff_const (c := ContinuousLinearMap.proj i))

structure Low (a : Hy Snapshot) (w : Hy ℝ) : Prop where
  cd : Ev (∀ y ∈ S, ContDiffAt ℝ 2 a y)
  low (y : Hy (V 3)) : Ev (y ∈ S) → jnorm 2 a y ≺₀ w

namespace Low

variable (h : Low a w)
include h

lemma anchor : ‖M a‖ ≺₀ w ∧ ‖start a‖ ≺₀ w := by
  have h0 := DS (TD base)
  have t : ‖read a‖ ≺₀ w := by
    obtain ⟨C, hb⟩ := Anchor.API.bound
    refine (Bound.of_at C ?_).trans_little (h.low Anchor.y0 (.of_forall h0))
    filter_upwards [h.cd] with n hd
    rw [abs_norm, abs_of_nonneg (jnorm_nonneg ..)]
    exact hb _ (hd _ h0)
  exact ⟨(Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_fst_le (read a)))).trans_little t,
    (Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_snd_le (read a)))).trans_little t⟩

omit [Anchor.API]

lemma cd_ext : Ev (ContDiff ℝ 2 (ext a)) :=
  h.cd.mono fun hd => outer.smooth_extend (by decide) hd

lemma low_ext (y : Hy (V 3)) (hy : Ev (y ∈ D)) : jnorm 2 (ext a) y ≺₀ w :=
  (Bound.of_ev_eq (hy.mono fun hy => jnorm_congr (ext_eq hy a))).trans_little
    (h.low y (hy.mono fun hy => DS hy))

lemma tiny : Tiny D w 0 (ext a) :=
  Tiny.base compactD (h.cd_ext.mono fun d => d.continuous) fun y hy =>
    (Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_jnorm ..))).trans_little (h.low_ext y hy)

lemma tiny_pd (i) : Tiny D w 0 (pd i (ext a)) :=
  Tiny.base compactD
    (h.cd_ext.mono fun d => (d.pd i (show 1+1 ≤ (2 : ℕ∞ω) from le_rfl)).continuous)
    fun y hy => by
      refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans_little (h.low_ext y hy)
      exact .of_forall ((norm_pd_le ..).trans (fderiv_le_jnorm (by decide)))

lemma source : Source K D w 0 (ext a) := by
  have p (i j) : Tiny D w 0 (connPd K i (fun y => ext a y j)) := by
    unfold connPd
    refine Tiny.add ?_ ((column h.tiny j).clm (contDiff_pi.mp smooth_K i))
    apply (column (h.tiny_pd i) j).congr
    filter_upwards [h.cd_ext] with n d
    funext y
    rw [pd_apply (d.differentiable (by decide) y)]
  exact ⟨h.cd_ext, column h.tiny, fun i j => (p i j).sub (p j i)⟩

end Low

lemma gain (h : Low a w) (s : Source K D w m (ext a)) :
    Gain K D w m (fun y i => Q y (piece.wt y • ext a y i)) (Z a) :=
  (piece.gain s h.anchor.2).clm smooth_K smooth_Q

lemma Low.prim (h : Low a w) (y : Hy (V 3)) : ‖Z a y‖ ≺₀ w := by
  by_cases hy : Ev (y ∈ D)
  · exact (gain h h.source).tiny.low y hy
  refine (Bound.of_ev_eq ?_).trans_little Little.zero
  filter_upwards [ev_not.mpr hy] with n hy
  rw [Z_eq, Q, (inner.off proj hy).eq_of_nhds, zero_apply, norm_zero]

lemma bound : ∃ C : ℝ, 0 < C ∧ ∀ (a : Snapshot) (b : ℝ),
    (∀ y ∈ S, ContDiffAt ℝ 2 a y) →
    (∀ y ∈ S, jnorm 2 a y ≤ b) →
    ‖M a‖ ≤ C*b ∧ ∀ y, ‖Z a y‖ ≤ C*b := by
  let C : Hy ℝ := (UIdx.index : ℝ) + 1
  have pos : Ev (0 < C) := .of_forall (by intro i; unfold C; positivity)
  have large : 1 ≺₀ C := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1/ε)
    filter_upwards [ev_index n] with i hi
    rw [abs_one, mul_comm]
    apply (div_le_iff₀ hε).mp
    exact hn.le.trans ((Nat.cast_le.mpr hi).trans ((le_add_of_nonneg_right zero_le_one).trans
      (le_abs_self _)))
  -- Verify the desired bound internally with C, hence get a standard witness.
  apply ev_const.mp
  refine ev_exists.mpr ⟨C, pos.and (ev_forall.mpr fun a => ev_forall.mpr fun b =>
    ev_imp.mpr fun hd => ev_imp.mpr fun h => ?_)⟩
  have s : Low a (C*b) := by
    refine ⟨hd, fun y hy => ?_⟩
    have t : jnorm 2 a y ≲ b := by
      refine Bound.of_le (.of_forall (jnorm_nonneg ..)) ?_
      filter_upwards [h, hy] with i h hy using h y hy
    simpa only [one_mul] using large.mul_bound t
  have le {v : Hy ℝ} (t : v ≺₀ C*b) : Ev (v ≤ C*b) := by
    filter_upwards [t one_pos, pos, h] with i ht hp h
    have hb := (jnorm_nonneg ..).trans (h _ (DS (TD base)))
    rw [one_mul, abs_of_nonneg (mul_nonneg hp.le hb)] at ht
    exact (le_abs_self _).trans ht
  exact (le s.anchor.1).and (ev_forall.mpr fun y => le (s.prim y))

public theorem low_provider [CartanAPI] [Model.Solution] : @CtrlLow ctrl where
  bound := bound
  congr := agree
  smooth_prim := smooth_Z
  prim_act _ z := Q_act z _
  smooth_carry := Carry.smooth smooth_B
  carry_zero y v := by
    change Carry.carry B 0 y v = v
    rw [Carry.carry_zero]
    rfl
  carry_act hs _ hz := carry_act hs hz

omit [Anchor.API] in
lemma curl_eq (hy : y ∈ D) (a : Snapshot) (i j) :
    connCurl spK i j a =ᶠ[𝓝 y] connCurl K i j (ext a) := by
  filter_upwards [K_eq hy, (ext_eq hy a).eventuallyEq_nhds] with z hz e
  rw [connCurl_congr e]
  simp only [connCurl, connPd, hz]

omit [Anchor.API] in
lemma highSource
    (h : Low a w)
    (ha : Ev (∀ y ∈ S, ContDiffAt ℝ ∞ a y))
    (ha' : jnorm (m-1) a ≺₀g[L2 (volume.restrict S)] w)
    (hc : ∀ i j, jnorm m (connCurl spK i j a) ≺₀g[L2 (volume.restrict S)] w) :
    Source K D w m (ext a) := by
  have d : Ev (ContDiff ℝ ∞ (ext a)) :=
    ha.mono fun d => outer.smooth_extend le_rfl d
  have t : Tiny D w (m-1) (ext a) :=
    ⟨compactD, d.mono fun d => d.of_le (nat_le_inf _), h.tiny.low,
      high_local compactD (ha'.lsubset (.of_forall fun hy => DS hy))
        (.of_forall fun _ hy => (ext_eq hy a).symm)⟩
  exact ⟨h.cd_ext, column t, fun i j =>
    ⟨compactD,
      d.mono fun d => (contDiff_connCurl smooth_K d i j (by simp)).of_le (nat_le_inf _),
      (h.source.curl i j).low,
      high_local compactD ((hc i j).lsubset (.of_forall fun hy => DS hy))
        (.of_forall fun _ hy => curl_eq hy a i j)⟩⟩

lemma error_eq (hy : y ∈ T) (a : Snapshot)
    (hI : ∀ y ∈ S, ∀ i, (a y i).act (I y) = 0) (i) :
    (fun z => connPd K i (Z a) z - Q z (piece.wt z • ext a z i)) =ᶠ[𝓝 y]
      fun z => connPd spK i (Z a) z - a z i := by
  filter_upwards [local_eq hy, ext_eq (TD hy) a, K_eq (TD hy)] with z l e k
  rw [connPd, k, ← connPd, e, l.2.1, one_smul, l.2.2 _ (hI _ l.1 _)]

public theorem high_provider : @CtrlHigh ctrl where
  prim_est a w m ha hI hlo ha' hc := by
    have h : Low a w := ⟨ha.mono fun d y hy => (d y hy).of_le (by decide), hlo⟩
    rewrite [show Ctrl.prim = Z from rfl]
    have g := gain h (highSource h ha ha' hc)
    exact ⟨g.tiny.high.lsubset (.of_forall fun hy => TD hy),
      fun i => high_local (isCompact_belt _) ((g.err i).high.lsubset (.of_forall fun hy => TD hy))
        (hI.mono fun hI _ hy => error_eq hy a hI i)⟩

end Kerr.Gauge.Construction
end

public section
namespace Assembly.Main
open Kerr.Gauge.Construction
attribute [scoped instance] ctrl low_provider exact_provider high_provider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
