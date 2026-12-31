module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.CutOptic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.BoxProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light.Winner
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light.Ray
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Short legs

Two local charts on ray space:

* calibration — via the slope adjusted by a quadratic cost gradient,
  together with spacetime position. Full rank even on the face.
* arrival — via target angle, together with spacetime position. Full
  rank near but off the face.

Both coordinate systems give potentials by virtue of the contact
identity. The arrival chart provides quadratic supports of the cut;
we don't need to show its local ray minimizes time between its source
and the angle, just the upper bound for earliest arrival.

Concludes the proof of `OpticAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

section
namespace Joint.Cut.Box.Light
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter Topology
open scoped _root_.Matrix Matrix.Norms.Elementwise unitInterval
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open Optic

lemma invert {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {x} (cf : ContDiffAt ℝ 1 f x)
    (dim : Module.finrank ℝ E = Module.finrank ℝ F)
    (ker : ∀ d, fderiv ℝ f x d = 0 → d = 0) :
    ∃ g, ContDiffAt ℝ 1 g (f x) ∧
      (∀ᶠ z in 𝓝 x, g (f z) = z) ∧
      ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  obtain ⟨L, e⟩ := invertible dim ker
  have d : HasFDerivAt f L.toContinuousLinearMap x := by
    rw [e]; exact (cf.differentiableAt one_ne_zero).hasFDerivAt
  have a := cf.hasStrictFDerivAt' d one_ne_zero
  exact ⟨_, cf.to_localInverse d one_ne_zero, a.eventually_left_inverse, a.eventually_right_inverse⟩

variable {B : Box} {b : Bool} {q : Face} {s : V 2} {z d : Param}

lemma Live.expand (h : Live B b z) (d) :
    fderiv ℝ (model B b).F z d =
      fderiv ℝ (B.pos b) z.2.1 d.2.1 +
        (d.1 • (model B b).vel z + z.1 • fderiv ℝ (model B b).vel z d) := by
  have i := HasTan.id z d
  exact ((i.snd.fst.comp (h.start.tan _)).add
    (i.fst.smul (HasTan.of_diff (h.cd_vel.differentiableAt one_ne_zero)))).eq

/-! ## Decoding slopes -/

abbrev Data := ℝ × Face × V 4

def code (B : Box) (b : Bool) (z : Param) : Data := (z.1, z.2.1, (model B b).vel z)

lemma Live.codec (h : Live B b z) (d) :
    HasTan z d (code B b) (d.1, d.2.1, fderiv ℝ (model B b).vel z d) :=
  let i := HasTan.id z d
  i.fst.prod (i.snd.fst.prod (HasTan.of_diff (h.cd_vel.differentiableAt one_ne_zero)))

/-- With position desingularized (velocity), all ray parameters are
recoverable locally near a tip. -/
lemma decode (h : Start B b q) (s) :
    ∃ g, ContDiffAt ℝ 1 g (code B b (0, q, s)) ∧
      ∀ᶠ z in 𝓝 (0, q, s), g (code B b z) = z := by
  let x := ((0 : ℝ), q, s)
  let L (d : Data) : Param :=
    (d.1, d.2.1, grade B b q (B.g.mat (B.pos b q) *ᵥ d.2.2))
  have l : ContDiffAt ℝ 1 L (code B b x) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
      (cd_comp (contDiffAt_const.prodMk (contDiffAt_const.matrix_mulVec contDiffAt_snd.snd))
        (h.cd_grade (read_vel h s).1) rfl))
  let f := L ∘ code B b
  have cf : ContDiffAt ℝ 1 f x := l.comp x
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (h.live s).cd_vel))
  have ker d (e : fderiv ℝ f x d = 0) : d = 0 := by
    have a : HasTan x d f 0 := ⟨cf.differentiableAt one_ne_zero, e⟩
    have i := HasTan.id x d
    have dy : d.1 = 0 := tangent_eq i.fst a.fst (EventuallyEq.refl ..)
    have dq : d.2.1 = 0 := tangent_eq i.snd.fst a.snd.fst (EventuallyEq.refl ..)
    -- f fixes the slice where only slope varies.
    have j : HasTan s d.2.2 (fun t => ((0 : ℝ), q, t)) d := by
      conv => arg 4; rw [show d = (_, _, d.2.2) from Prod.ext dy (Prod.ext dq rfl)]
      exact (HasTan.const s d.2.2 (0 : ℝ)).prod ((HasTan.const _ _ q).prod (HasTan.id ..))
    exact tangent_eq j (j.comp a) (Eventually.of_forall fun t =>
      Prod.ext rfl (Prod.ext rfl (read_vel h t).2.symm))
  obtain ⟨g, c, k, -⟩ := invert cf rfl ker
  exact ⟨_, cd_comp l c rfl, k⟩

lemma slope_inj (h : Start B b q) (s) :
    ∀ᶠ z in 𝓝 (((0 : ℝ), q, s), s),
      z.1.1 ≠ 0 → (model B b).F z.1 = (model B b).F (z.1.1, z.1.2.1, z.2) → z.1.2.2 = z.2 := by
  obtain ⟨g, -, e⟩ := decode h s
  have c : ContinuousAt (fun z => (z.1.1, z.1.2.1, z.2)) (((0 : ℝ), q, s), s) :=
    continuousAt_fst.fst.prodMk (continuousAt_fst.snd.fst.prodMk continuousAt_snd)
  filter_upwards [continuousAt_fst.eventually e, c.eventually e] with z a b' n k
  rw [F, F, add_right_inj] at k
  have u : code B b z.1 = code B b (z.1.1, z.1.2.1, z.2) :=
    Prod.ext rfl (Prod.ext rfl (smul_right_injective _ n k))
  exact congrArg (·.2.2) (a.symm.trans ((congrArg g u).trans b'))

/-! ## Charts -/

abbrev Point := V 2 × V 4
abbrev Selector := Param →L[ℝ] V 2

/-- The chart assigns a parameter `Z p` to each (label, position)
pair `p`; label as read by the selector `L`. -/
structure Branch (B b) (L : Selector) (Z : Point → Param) (p : Point) : Prop where
  live : Live B b (Z p)
  label : L (Z p) = p.1
  position : (model B b).F (Z p) = p.2
  cd : ContDiffAt ℝ 1 Z p
  d_label : ∀ v, L (fderiv ℝ Z p v) = v.1
  d_position : ∀ v, fderiv ℝ (model B b).F (Z p) (fderiv ℝ Z p v) = v.2

def regularFor (B : Box) (b : Bool) (L : Selector) (z : Param) : Prop :=
  Live B b z ∧ ∀ d, L d = 0 → fderiv ℝ (model B b).F z d = 0 → d = 0

lemma chart {L} (k : regularFor B b L z) :
    ∃ Z, (∀ᶠ z' in 𝓝 z, Z (L z', (model B b).F z') = z') ∧
      ∀ᶠ p in 𝓝 (L z, (model B b).F z), Branch B b L Z p := by
  let f : Param → Point := fun z => (L z, (model B b).F z)
  have ker d (e : fderiv ℝ f z d = 0) : d = 0 := by
    rw [show fderiv ℝ f z d = _ from
      (((HasTan.id z d).clm L).prod (k.1.tan d)).eq] at e
    exact k.2 _ (congrArg Prod.fst e) (congrArg Prod.snd e)
  have dim : Module.finrank ℝ Param = Module.finrank ℝ Point := by
    simp [Param, Point, Face, V]
  have c : ContDiffAt ℝ 1 f z := L.contDiff.contDiffAt.prodMk k.1.cd
  obtain ⟨Z, cd, left, right⟩ := invert c dim ker
  have t : Tendsto Z (𝓝 (f z)) (𝓝 z) := by
    simpa only [left.self_of_nhds] using cd.continuousAt.tendsto
  refine ⟨Z, left, ?_⟩
  filter_upwards [cd.eventually (by simp), t.eventually k.1.eventually, eventually_eventually_nhds.mpr right]
    with p cp h e
  have d v : (L (fderiv ℝ Z p v), fderiv ℝ (model B b).F (Z p) (fderiv ℝ Z p v)) = v := by
    have a : HasTan p v Z _ := HasTan.of_diff (cp.differentiableAt one_ne_zero)
    exact tangent_eq ((a.clm L).prod (a.comp (h.tan _))) (HasTan.id p v) e
  exact ⟨h, congrArg Prod.fst e.self_of_nhds, congrArg Prod.snd e.self_of_nhds, cp,
    fun v => congrArg Prod.fst (d v), fun v => congrArg Prod.snd (d v)⟩

def angle : Selector :=
  .snd .. ∘L .fst .. ∘L .snd ..

def adjust (C : ℝ) : Selector :=
  .snd .. ∘L .snd .. - (2 * C) • angle

lemma calibrate_regular (h : Start B b q) (s C) : regularFor B b (adjust C) (0, q, s) := by
  have l := h.live s
  refine ⟨l, fun d a f => ?_⟩
  have y : d.1 = 0 := by rw [← l.tangent_depth, f]; rfl
  have u : d.2.1 = 0 := by
    rw [l.expand, y, zero_smul, zero_smul, add_zero, add_zero] at f
    exact h.reg.pos_rank b q h.lt.le (f.trans (map_zero _).symm)
  change d.2.2 - (2 * C) • d.2.1.2 = 0 at a
  rw [u, Prod.snd_zero, smul_zero, sub_zero] at a
  exact Prod.ext y (Prod.ext u a)

variable [BoxTheory]

lemma Live.stationary (h : Live B b z) (f : fderiv ℝ (model B b).F z d = 0) :
    d.2.1.1 = z.2.2 ⬝ᵥ d.2.1.2 := by
  obtain ⟨k, kp, c⟩ := h.leg.contact
  have e := (c d).symm
  rwa [f, bil_zero_right, mul_eq_zero, or_iff_right kp.ne', sub_eq_zero] at e

lemma arrival_regular (h : Start B b q) (s) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), q, s), z.1 ≠ 0 → regularFor B b angle z := by
  obtain ⟨g, c, e⟩ := decode h s
  have l := h.live s
  filter_upwards [l.eventually, (l.codec 0).diff.continuousAt.eventually (c.eventually (by simp)),
    eventually_eventually_nhds.mpr e] with z r cz ez nz
  refine ⟨r, fun d a f => ?_⟩
  -- A degeneracy must come from varying slope only.
  change d.2.1.2 = 0 at a
  have y : d.1 = 0 := by rw [← r.tangent_depth, f]; rfl
  have t := r.stationary f
  rw [a, dotProduct_zero] at t
  have u : d.2.1 = 0 := Prod.ext t a
  -- But slope variation is detected by velocity.
  rw [r.expand, y, u, map_zero, zero_smul, zero_add, zero_add,
    smul_eq_zero, or_iff_right nz] at f
  have k := tangent_eq ((r.codec d).comp (HasTan.of_diff (cz.differentiableAt one_ne_zero))) (HasTan.id z d) ez
  rw [y, u, f, Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero] at k
  exact k.symm

/-! ## Optical potential for a family of parabolas -/

def optical (C : ℝ) (Z : Point → Param) (u : V 2) (x : V 4) :=
  let q := (Z (u, x)).2.1
  q.1 - (u ⬝ᵥ q.2 + C * (q.2 ⬝ᵥ q.2))

lemma Branch.optical {C Z p} (h : Branch B b (adjust C) Z p) :
    ContDiffAt ℝ 1 (Function.uncurry (Light.optical C Z)) p ∧
      B.g.WTimeAt (Light.optical C Z p.1) p.2 := by
  have q := h.cd.snd.fst
  have c : ContDiffAt ℝ 1 (Function.uncurry (Light.optical C Z)) p :=
    q.fst.sub ((contDiffAt_fst.dotProduct q.snd).add
      (contDiffAt_const.mul (q.snd.dotProduct q.snd)))
  refine ⟨c, (cdAt_iff_contDiffAt (flat 4) line).mpr
    (cd_comp (contDiffAt_const.prodMk contDiffAt_id) c rfl), fun v hv => ?_⟩
  let d := fderiv ℝ Z p (0, v)
  -- Tangent to the parabolic term.
  have u := HasTan.const p.2 v p.1
  have i := u.prod (HasTan.id p.2 v)
  have k := (i.comp (HasTan.of_diff (h.cd.differentiableAt one_ne_zero))).snd.fst
  have a := k.snd
  have slope : (Z p).2.2 = p.1 + (2*C) • (Z p).2.1.2 := sub_eq_iff_eq_add.mp h.label
  have tan : HasTan p.2 v (Light.optical C Z p.1) (d.2.1.1 - (Z p).2.2 ⬝ᵥ d.2.1.2) := by
    have t := k.fst.sub ((u.dot a).add ((HasTan.const p.2 v C).mul (a.dot a)))
    rw [zero_dotProduct, zero_mul, zero_add, zero_add, dotProduct_comm d.2.1.2] at t
    rw [slope, add_dotProduct, smul_dotProduct, smul_eq_mul, mul_comm 2, mul_assoc, two_mul]
    exact t
  -- Sign by contact.
  rw [jac_mulVec]
  change 0 ≤ fderiv ℝ _ p.2 v
  obtain ⟨r, rp, eq⟩ := h.live.leg.contact
  rw [tan.eq, ← mul_nonneg_iff_of_pos_left rp, ← eq d, h.d_position]
  have g := h.live.start.reg.domain_reg.good _ h.live.dom
  rw [← h.position] at hv
  have k := g.bil_causal h.live.leg.causal hv
  rw [bil_neg_left, neg_nonpos] at k
  exact k

lemma calibration (h : Start B b q) (u : V 2) (C : ℝ) :
    ∃ f : V 2 → V 4 → ℝ,
      ContDiffAt ℝ 1 (Function.uncurry f) (u, B.pos b q) ∧
      (∀ᶠ z in 𝓝 (u, B.pos b q), B.g.WTimeAt (f z.1) z.2) ∧
      ∀ᶠ z in 𝓝 (u, (0 : ℝ), q),
        f z.1 ((model B b).F (z.2.1, z.2.2, z.1 + (2 * C) • z.2.2.2)) =
        z.2.2.1 - (z.1 ⬝ᵥ z.2.2.2 + C * (z.2.2.2 ⬝ᵥ z.2.2.2)) := by
  have a t (q : Face) v : adjust C (t, q, v + (2*C) • q.2) = v := add_sub_cancel_right ..
  obtain ⟨Z, e, k⟩ := chart (calibrate_regular h (u + (2*C) • q.2) C)
  rw [a, tip] at k
  refine ⟨optical C Z, k.self_of_nhds.optical.1, k.mono (fun _ h => h.optical.2), ?_⟩
  have c : ContinuousAt (fun z => (z.2.1, z.2.2, z.1 + (2*C) • z.2.2.2)) (u, (0 : ℝ), q) :=
    by fun_prop
  filter_upwards [c.eventually e] with z hz
  rw [a] at hz
  rw [optical, hz]

/-! ## Arrival cost -/

def cost (Z : Point → Param) (p : Point) : ℝ := (Z p).2.1.1

def slopeForm (Z : Point → Param) (p : Point) := dotProductB (Z p).2.2

variable {Z : Point → Param} {p : Point}

lemma Branch.deriv (h : Branch B b angle Z p) {f : ℝ → Point} {t} {w : V 2}
    (e : p = f t) (d : HasDerivAt f (w, 0) t) :
    HasDerivAt (cost Z ∘ f) (slopeForm Z p w) t := by
  have c := h.live.stationary (h.d_position (w, 0))
  change HasDerivAt _ (_ ⬝ᵥ w) t
  rw [show (fderiv ℝ Z p (w, 0)).2.1.2 = w from h.d_label _] at c
  rw [← c]
  exact ((h.cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t d e).snd.fst.fst

/-- Quadratic Taylor bound in angle on a ball covering a family of
sources. -/
lemma estimate (k : ∀ᶠ y in 𝓝 p, Branch B b angle Z y) :
    ∃ W ∈ 𝓝 p, ∃ C : ℝ, ∀ x v w, (v, x) ∈ W → (w, x) ∈ W →
      cost Z (w, x) - cost Z (v, x) ≤ slopeForm Z (v, x) (w-v) + C * ‖w-v‖^2 := by
  have c : ContDiffAt ℝ 1 (slopeForm Z) p :=
    (ContinuousLinearMap.contDiff (dotProductB (n := Fin 2))).comp_contDiffAt p k.self_of_nhds.cd.snd.snd
  obtain ⟨C, V, n, lip⟩ := c.exists_lipschitzOnWith
  obtain ⟨r, rp, m⟩ := Metric.mem_nhds_iff.mp (inter_mem n k)
  refine ⟨_, Metric.ball_mem_nhds _ rp, C, fun x v w a b => ?_⟩
  let f := fun t : ℝ => AffineMap.lineMap (v, x) (w, x) t
  have h {t} (ht : t ∈ I) := m ((convex_ball p r).lineMap_mem a b ht)
  have e : ((w, x) : Point) - (v, x) = (w-v, 0) := Prod.ext rfl (sub_self _)
  have d {t} (ht : t ∈ I) := (h ht).2.deriv (f := f) rfl
    (e ▸ AffineMap.hasDerivAt_lineMap (a := (v, x)) (b := (w, x)))
  obtain ⟨t, ht, k⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun _ h => (d h).continuousAt.continuousWithinAt)
    (fun _ h => d (Ioo_subset_Icc_self h))
  simp only [Function.comp_apply, f, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_zero, div_one] at k
  rw [← k, ← sub_le_iff_le_add', ← sub_apply, sq, ← mul_assoc]
  have l := lip.dist_le_mul _ (h (Ioo_subset_Icc_self ht)).1 _ (m a).1
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  refine mul_le_mul_of_nonneg_right (le_trans ((dist_eq_norm _ _).ge.trans l)
    (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)) (norm_nonneg _)
  rw [dist_eq_norm, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, e, norm_smul, Real.norm_of_nonneg ht.1.le]
  simpa using mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg (w-v))

variable [Lor.PathTheory] (h : B.Good)
include h

lemma Branch.bound (k : Branch B b angle Z p) (m : p.2 ∈ B.painted) :
    B.phi b p.1 ≤ cost Z p := by
  rw [← k.position] at m
  have d := (mem_core_of_painted m).2.1
  rw [k.live.depth] at d
  rw [← k.label]
  exact (h.painted_face k.live.start.lt.le _).mp (painted_of_causal m (k.live.reach d).2)

variable [CurvatureAPI] [Lor.PushAPI]

/-- Each active label supplies a test cost, by stopping its
segment at some short depth y and using varying target angles
from there. Locally use a common chart of costs and a common
depth for a uniform remainder estimate. -/
lemma local_cost {ι : Type} {l : Filter ι} {v w p : ι → V 2} {a}
    (tv : Tendsto v l (𝓝 a)) (tw : Tendsto w l (𝓝 a)) (tp : Tendsto p l (𝓝 s))
    (ev : ∀ᶠ i in l, p i ∈ (model B b).active (v i)) :
    ∃ C : ℝ, ∀ᶠ i in l, B.phi b (w i) - B.phi b (v i) ≤
      p i ⬝ᵥ (w i - v i) + C * ‖w i - v i‖^2 := by
  obtain ⟨y, my, reg⟩ : ∃ y ∈ Icc 0 B.G, regularFor B b angle (y, edge B b a, s) := by
    have t : Tendsto (fun y => y) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    obtain ⟨y, r, p⟩ := (((t.prodMk_nhds tendsto_const_nhds).eventually
      (arrival_regular (cut_start h b a) s)).and (Ioo_mem_nhdsGT h.G_pos)).exists
    exact ⟨y, Ioo_subset_Icc_self p, r p.1.ne'⟩
  obtain ⟨Z, e, k⟩ := chart reg
  obtain ⟨W, n, C, c⟩ := estimate k
  refine ⟨C, ?_⟩
  let x i := (model B b).F (y, edge B b (v i), p i)
  have t := (tendsto_const_nhds (x := y)).prodMk_nhds
    ((((edge_continuous h b).tendsto a).comp tv).prodMk_nhds tp)
  have tx : Tendsto x l _ := reg.1.cd.continuousAt.tendsto.comp t
  have u := tw.prodMk_nhds tx
  filter_upwards [ev, t.eventually e, u.eventually k, tv.prodMk_nhds tx n, u n] with i m eq b' n₁ n₂
  have bound := b'.bound h (active_painted h m my)
  have c := c (x i) (v i) (w i) n₁ n₂
  change Z (v i, x i) = (y, edge B b (v i), p i) at eq
  rw [cost, cost, slopeForm, eq] at c
  exact (sub_le_sub_right bound _).trans c

lemma support (b a) :
    ∃ U ∈ 𝓝 a, ∃ C : ℝ, 0 ≤ C ∧
      ∀ v ∈ U, ∀ p ∈ (model B b).active v, ∀ w ∈ U,
        B.phi b w - B.phi b v ≤ p ⬝ᵥ (w-v) + C * ‖w-v‖^2 := by
  suffices ev : ∀ᶠ z in 𝓝 (a, a) ×ˢ (atTop : Filter ℝ),
      ¬ ∃ p ∈ (model B b).active z.1.1, p ⬝ᵥ (z.1.2-z.1.1) + z.2 * ‖z.1.2-z.1.1‖^2 <
        B.phi b z.1.2 - B.phi b z.1.1 by
    obtain ⟨_, n, _, m, k⟩ := mem_prod_iff.mp ev
    obtain ⟨_, nv, _, nw, g⟩ := mem_nhds_prod_iff.mp n
    obtain ⟨C, c, nn⟩ := Filter.nonempty_of_mem (inter_mem m (eventually_ge_atTop 0))
    exact ⟨_, inter_mem nv nw, C, nn, fun v hv p hp w hw => le_of_not_gt fun l =>
      k (a := ((v, w), C)) ⟨g ⟨hv.1, hw.2⟩, c⟩ ⟨p, hp, l⟩⟩
  -- If no uniform constant worked, take bad examples along an
  -- ultrafilter, so the slopes converge by properness.
  refine via_ultra fun U le ev => ?_
  obtain ⟨p, e⟩ := ev.choice
  have t := tendsto_fst.mono_left le
  have v := t.fst_nhds
  obtain ⟨K, k, n⟩ := exists_compact_mem_nhds a
  obtain ⟨s, tp⟩ : ∃ s, Tendsto p U (𝓝 s) := by
    obtain ⟨s, -, l⟩ := ((proper h b K k).image continuous_snd).ultrafilter_le_nhds'
      (U.map p) ((e.and (v.eventually (eventually_mem_set.mpr n))).mono
        fun z m => ⟨(z.1.1, p z), ⟨m.2, m.1.1⟩, rfl⟩)
    exact ⟨s, l⟩
  obtain ⟨C, c⟩ := local_cost h v t.snd_nhds tp (e.mono fun _ m => m.1)
  obtain ⟨z, m, l, g⟩ := (e.and (c.and ((tendsto_snd.mono_left le).eventually
    (eventually_ge_atTop C)))).exists
  exact m.2.not_ge (l.trans (add_le_add_right (mul_le_mul_of_nonneg_right g (sq_nonneg _)) _))

/-! ## Assembly -/

variable [Lor.GeoAPI] [Lor.NormalAPI]

lemma model_ok (b) : (model B b).Ok where
  cd _ l s := (Start.live ⟨h.toRegular, l⟩ s).cd_vel
  leg q l s :=
    let a : Start B b q := ⟨h.toRegular, l⟩
    (a.live s).eventually.mono fun _ k => k.leg
  reach q l s :=
    let a : Start B b q := ⟨h.toRegular, l⟩
    ((a.live s).eventually.and (continuousAt_fst.eventually (eventually_lt_nhds h.G_pos))).mono
      fun _ k p => k.1.reach ⟨p, k.2.le⟩
  slope_inj _ l := slope_inj ⟨h.toRegular, l⟩
  calibration _ l := calibration ⟨h.toRegular, l⟩
  proper := proper h b
  foot_cts _ _ := foot_cts h
  feet := feet_image h b
  support := support h b
  clear := clearance h b

omit h in
public theorem opticAPI : OpticAPI where
  exists_optic good b := ⟨_, model_ok good b⟩

end Joint.Cut.Box.Light
end

namespace Assembly.Joint

attribute [scoped instance] BlackHoleFormation.Joint.Cut.Box.Light.opticAPI

end Assembly.Joint

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
