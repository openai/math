module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Lanes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Strike
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Coast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Aiming ruling lanes

The Strike has solved aiming at **outer** crossings, with prototype
ruling shots launched from the mark. We open this up to periodic ruling
cones with some (uniform) margin, launching near the mark, allowing
soft perturbations.

Main new issue: the sheet test at **inner** crossings (`Glint.inner`).
These crossings are shortly after launch. Let K be the knot there
(generator minus ruling velocity), C the spatial variation fed into the
test (guide minus ruling velocity at launch, the cable). Need spatial
response at the root not parallel to K, even though C and K are almost
equal!

Divide by angular miss (of guide from marked direction). Require this
to dominate soft error and launch offset. Then:

* elapsed vanishes at this scale by transversality to the horizon;
* root generator momentum and marked momentum at launch also match
  at this scale (on the sphere);
* hence C − K detects exactly a nonzero sky variation, along a limit
  plane orthogonal to marked momentum, transverse to the knot;
* spatial response agrees with C at this scale.

We don't need uniform bounds on second derivatives of the perturbed
horizon: use secants also for the conormal, but of the fixed horizon,
as we control C¹ soft error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open Set

namespace Passage
open Cyl Ray Wedge Lanes Filter Topology

variable {c : Source.Config} {S : Station c} {T : ℋ (Station c)} {B : ℋ ℝ}

/-! ### Some small-scale estimates -/

abbrev sea (S : Station c) := gap (S.H .inner)

abbrev conormal (S : Station c) := normal .inner (S.H .inner)

lemma height_error {T : Station c} (h : Calm S) (k : Calm T) {ε : ℝ}
    (hs : Station.soft ε S T) (x : X 4) (hx : rad x ∈ Icc 0.1 1) :
    dist (sea S x) (sea T x) ≤ ε ∧ dist (conormal S x) (conormal T x) ≤ ε := by
  have n : 0 < rad x := (by norm_num : (0 : ℝ) < 0.1).trans_le hx.1
  have A := h.world.hor2 .inner
  have B := k.world.hor2 .inner
  have m := hs.horizon .inner x hx
  rw [dist_comm] at m
  have e : (fun x => sea S x - sea T x) = (fun x => T.H .inner x - S.H .inner x) := by
    funext; unfold sea gap; abel
  constructor
  · rw [dist_eq_norm]
    rw [show _ = _ from congrFun e x, ← dist_eq_norm]
    exact (dist_le_pi_dist _ _ ⟨[], by decide⟩).trans m
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hs.nonneg]
  intro i
  simp only [conormal, normal, Side.sign, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← mul_sub, neg_one_mul, norm_neg]
  rw [← pd_sub i ((A.reg_gap (mem_univ _) n).diff (by decide))
    ((B.reg_gap (mem_univ _) n).diff (by decide))]
  unfold sea at e
  rw [e, pd_sub i ((B.reg _ (mem_univ _) n).diff (by decide))
    ((A.reg _ (mem_univ _) n).diff (by decide)), ← dist_eq_norm]
  exact (dist_le_pi_dist _ _ ⟨[i], le_rfl⟩).trans m

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma tiny_sub {x y : ℋ E} {b ε : ℋ ℝ}
    (hε : Cv (b * ε) 0) (h : Ev (dist x y ≤ ε)) :
    Cv (b • (x - y)) 0 := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have k := hε.absC
  rw [abs_zero] at k
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' cv_const k (Ev.all (norm_nonneg _))
  evt [h] with h
  rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (abs_nonneg _)

section
variable {x y z : ℋ E} {b : ℋ ℝ} {v : E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cv.flip_scale (h : Cv (b • (x - y)) 0) :
    Cv (b • (y - x)) 0 := by
  simpa only [neg_zero, ← smul_neg, neg_sub] using h.negC

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cv.viaR (h : Cv (b • (x - y)) v) (k : Cv (b • (y - z)) 0) :
    Cv (b • (x - z)) v := by
  simpa only [← smul_add, sub_add_sub_cancel, add_zero] using h.addC k

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cv.viaL (h : Cv (b • (x - y)) 0) (k : Cv (b • (y - z)) v) :
    Cv (b • (x - z)) v := by
  simpa only [← smul_add, sub_add_sub_cancel, zero_add] using h.addC k

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cv.unswell {m : ℋ ℝ} (cm : Cv m 0) (hm : Ev (m ≠ 0))
    (h : Cv (m⁻¹ • (x - y)) v) : Cv (x - y) 0 := by
  have k := cm.smulC h
  rw [zero_smul] at k
  exact k.congr_ev (hm.mono fun n => smul_inv_smul₀ n _)

end

/-! ### Tiny-time velocity estimates, and auxiliary calculations -/

lemma drift_o {u t : ℋ ℝ} {u₀ : ℝ} {b : ℋ ℝ}
    (cu : Cv (u - B) u₀) (ct : Cv (t - B) u₀)
    (cb : Cv (b * (t - u)) 0)
    {f : ℋ (ℝ → E)} (f₀ : ℝ → E)
    (hf : ∀ r : ℋ ℝ, Cv (r - B) u₀ → CvD f r f₀ u₀) :
    Cv (b • (f t - f u)) 0 := by
  rw [← zero_smul ℝ (fderiv ℝ f₀ u₀ 1)]
  exact cv_mvt cu ct cb fun r cr =>
    ⟨_, (hf r cr).diff.mono (fun h => h.hasFDerivAt.hasDerivAt),
      (hf r cr).apply cv_const⟩

namespace Drifts
variable (d : Drifts S T B)
  {u t : ℋ ℝ} {u₀ : ℝ} {b : ℋ ℝ}
  (cu : Cv (u - B) u₀) (ct : Cv (t - B) u₀) (cb : Cv (b * (t - u)) 0)
  {z : ℋ (Phase 3)} {z₀ : Phase 3} (cz : Cv z z₀)
  (hx : len z₀.1 < 1) (hn : z₀.2 ≠ 0)
include d cu ct cb cz hx hn

/-- Compare velocities on two slices, with elapsed negligible
at the scale in question. -/
lemma heading_pair
    {y : ℋ (Phase 3)} {v : Phase 3} (cy : Cv y z₀) (cv : Cv (b • (z - y)) v) :
    Cv (b • (heading (T.G .inner) u z - heading (T.G .inner) t y))
      (fderiv ℝ (heading (S.G .inner) u₀) z₀ v) := by
  have m r cr := (d.velocity .inner (u := r) (u₀ := u₀) cr cy
    ((cy.fstC.lenC.lt_constC hx).mono fun h => h.le) hn).toCvD.left
  have k := drift_o cu ct cb _ m
  have s := CvD.secant (fun p cp => (d.velocity .inner cu cp
    ((cp.fstC.lenC.lt_constC hx).mono fun h => h.le) hn).toCvD.right) cy cz cv
  exact s.viaR k.flip_scale

lemma runner :
    Cv (b • (heading (T.G .inner) u z - heading (T.G .inner) t (glide T u t z))) 0 := by
  have k := drift_o cu ct cb _ fun r cr =>
    (d.flow_jet .inner cu cz cr hn (d.local_seg cu cr cz hx hn)).toCvD.right.left
  rw [← ContinuousLinearMap.map_zero (fderiv ℝ (heading (S.G .inner) u₀) z₀)]
  apply d.heading_pair cu ct cb cz hx hn (d.local_flow cu ct cz hx hn).val
  simpa only [flow_self] using k.flip_scale

end Drifts

/-- Nonparallel if discrepancy leads in a nonzero direction
parallel to a plane which y is transverse to in the limit. -/
lemma skew {x y : ℋ (X 3)} {b : ℋ ℝ} {y₀ v p : X 3}
    (cy : Cv y y₀) (cv : Cv (b • (x - y)) v)
    (hy : p ⬝ᵥ y₀ ≠ 0) (hv : p ⬝ᵥ v = 0) (hn : v ≠ 0) :
    Ev (¬ Parallel x y) := by
  refine Ev.not_iff.mpr fun h => hn (Parallel.zero ?_ hv hy)
  refine Parallel.limit ?_ cv cy (fun e => hy (by rw [e, dotProduct_zero]))
  evt [h] with h
  apply Parallel.smul
  obtain ⟨a, e⟩ := h
  exact ⟨a - 1, by rw [sub_smul, one_smul, e]⟩

lemma Tour.rise {u : ℝ} {z : Phase 3} (q : Tour S.G S.H u z)
    (h : Calm S) (hb : z.1 = (pole S u).1) :
    fderiv ℝ (sea S) (S.mark.x u) (X.cons 1 (heading (S.G .inner) u z)) ≠ 0 := by
  have e : event u z = S.mark.x u := by unfold event; rw [hb]; rfl
  rw [← e]
  have H : IsHorizon 1 .inner _ _ _ := (q.world.hor .inner).of_le (by decide)
  have n := H.barrier_transverse ((q.world.side _).of_le (by decide)) q.ne trivial
    (e.symm ▸ h.zero _) (fun m => q.initial ⟨q.world, m⟩)
  exact right_ne_zero_of_mul n.ne

/-! ### Near the prototype shot -/

/-- Soft perturbation around a prototype `Shot` at the mark, now
launching inside (negative gap). As in `Drifts`, B anchors time:
we compare the windows around B and around zero. -/
structure Glint (S : Station c) (T : ℋ (Station c)) (B : ℋ ℝ)
    (u₀ : ℝ) (z₀ : Phase 3) (a₀ e₀ : ℝ) (u : ℋ ℝ) (z : ℋ (Phase 3)) : Prop where
  drifts : Drifts S T B
  shot : Shot S u₀ z₀ a₀ e₀
  time : Cv (u - B) u₀
  phase : Cv z (dir z₀)
  unit : Ev (freq z = 1)
  inside : Ev (tide T u z < 0)

namespace Glint

variable {u₀ : ℝ} {z₀ : Phase 3} {a₀ e₀ : ℝ}
  {u : ℋ ℝ} {z : ℋ (Phase 3)} (g : Glint S T B u₀ z₀ a₀ e₀ u z)
include g

lemma scope : Scope S T B u₀ z₀ u z :=
  .mk' g.drifts g.shot.bow.exits (g.shot.bow.proj g.shot.later.le) g.time
    (g.phase.congr_ev (g.unit.mono fun h => (dir_of_freq h).symm))
    (g.unit.mono fun h => freq_pos.mp (h.symm ▸ one_pos))

lemma ref : Tour S.G S.H u₀ z₀ := g.scope.shadow.ref

lemma refdir : Tour S.G S.H u₀ (dir z₀) := g.ref.to_dir

lemma calm : Calm S := g.drifts.base

lemma marker : Cv (markP S u) (markP S u₀) := (g.drifts.pole_base g.time).sndC

/-- Inner crossings only at infinitesimal elapsed time. -/
lemma soon {t : ℋ ℝ} (hw : Ev (Window T.G .inner u t z))
    (r : Ev (Rooted T.G T.H .inner u t z)) :
    Cv (t - B) u₀ := by
  have k := g.scope
  have h : Ev (u ≤ t) := by
    evt [k.shadow.tour, k.drifts.calm, g.inside, hw, r] with q d h hw r
    exact le_of_not_gt fun htu => (d.tide_backward (q.seg hw) htu.le h).ne r
  obtain ⟨t₀, ht₀, ct⟩ := g.time.betweenC k.shadow.cv_end (Ev.and_iff.mpr ⟨h, hw⟩)
  have r₀ := k.root .inner ct hw r
  have ha := g.calm.tide_pole g.shot.base
  have e : u₀ = t₀ := by
    by_contra hn
    exact g.ref.initial (g.calm.tide_crew (g.ref.seg ht₀.2) hn ha r₀)
  exact e.symm ▸ ct

section
variable {ε t : ℋ ℝ} (hs : Ev (Station.soft ε S T))
  (ct : Cv (t - B) u₀) (r : Ev (Rooted T.G T.H .inner u t z))
include hs ct r

/-- Compare gap and conormal at inner root to those at the marked
launch in S. At any scale dominating soft error and position offset,
if scaled elapsed time has a limit, it must be zero; then there is
also zero conormal discrepancy at this scale. -/
lemma scale {b : ℋ ℝ} {τ : ℝ} (cb : Cv (b * (t - u)) τ)
    (ce : Cv (b * ε) 0) (cx : Cv (b * offset S u z.1) 0) :
    τ = 0 ∧
    Cv (conormal S (S.mark.x u)) (conormal S (S.mark.x u₀)) ∧
    Cv (b • (conormal T (event t (glide T u t z)) - conormal S (S.mark.x u))) 0 := by
  let w : ℋ (Phase 3) := glide T u t z
  have d := g.drifts
  have k := g.refdir
  have pole₀ := g.calm.genPole u₀
  have hx : (dir z₀).1 = (pole S u₀).1 := g.shot.base
  have cm := (d.pole_base g.time).fstC
  have cw := (d.local_flow g.time ct g.phase k.inside k.ne).val.fstC
  rw [id_eq, hx] at cw
  -- So at this scale, event difference amounts to walking along
  -- the ruling velocity for the limiting elapsed amount.
  have step := (d.step g.time ct g.phase k.inside k.ne cb).viaR
    (tiny_sub cx (Ev.all (le_refl (dist z.1 (pole S u).1))))
  have err : Ev (dist (sea S (event t w)) (sea T (event t w)) ≤ ε ∧
      dist (conormal S (event t w)) (conormal T (event t w)) ≤ ε) := by
    evt [hs, d.calm, r] with hs h r
    have y := (h.world.hor2 .inner).rad_mem (mem_univ _) r
    exact height_error g.calm h hs _
      ⟨le_trans (by norm_num) y.1.le, y.2.le.trans (by norm_num)⟩
  -- First apply to gap: forces zero elapsed at this scale.
  have gap := d.gap_step g.time ct cm cw pole₀.fst cb step
  let v := heading (S.G .inner) u₀ (dir z₀)
  have f : fderiv ℝ (sea S) (S.mark.x u₀) (X.cons τ (τ • v)) = 0 := by
    refine gap.eqC (tiny_sub ce (Ev.and_iff.mp err).1) ?_
    evt [r] with r
    change b * (sea S (event t w) - sea S (S.mark.x u)) = b * _
    rw [show sea S (S.mark.x u) = _ from g.calm.zero _, show sea T (event t w) = 0 from r]
  rw [show X.cons τ (τ • v) = τ • X.cons 1 v by rw [← X.cons_smul, mul_one],
    ContinuousLinearMap.map_smul, smul_eq_mul] at f
  have hm := (mul_eq_zero.mp f).resolve_right (k.rise g.calm hx)
  -- Now the reference conormal has zero change at this scale too.
  obtain ⟨cn, gn⟩ := d.echo_step g.time ct cm cw cb step
    ((k.world.hor2 _).reg_normal (mem_univ _) pole₀.pos (by decide))
    ((g.calm.opt.horPeriodic _).normals _)
  rw [hm, zero_smul, X.cons_zero_zero, ContinuousLinearMap.map_zero] at gn
  exact ⟨hm, cn, (tiny_sub ce (Ev.and_iff.mp err).2).flip_scale.viaL gn⟩

lemma elapsed {b : ℋ ℝ} (ce : Cv (b * ε) 0) (cx : Cv (b * offset S u z.1) 0) :
    Cv (b * (t - u)) 0 := by
  apply cv_projective
  intro q p τ cq cm
  have prod {a : ℋ ℝ} (ca : Cv (b * a) 0) : Cv ((q * b) * a) 0 := by
    have k := cq.mulC ca
    rw [mul_zero] at k
    exact k.congr_ev (Ev.all (mul_assoc ..).symm)
  rw [smul_zero]
  exact (g.scale hs ct r (cm.congr_ev (Ev.all (mul_assoc ..).symm)) (prod ce) (prod cx)).1

variable {m : ℋ ℝ} (cm : Cv m 0) (hm : Ev (m ≠ 0))
  (ce : Cv (m⁻¹ * ε) 0) (cx : Cv (m⁻¹ * offset S u z.1) 0)
include cm hm ce cx

lemma horizon_direction :
    let N : ℋ (X 3) := (conormal T (event t (glide T u t z))).tail
    Cv (ang N) (markP S u₀) ∧ Cv (m⁻¹ • (ang N - markP S u)) 0 := by
  intro N
  let n (t : ℝ) := (conormal S (S.mark.x t)).tail
  have h := g.calm
  have eq t : ang (n t) = markP S t := (h.gen t).ang_normal
  have hn : n u₀ ≠ 0 := (h.world.gen_gap (h.gen u₀).zero).snd
  have b := g.elapsed hs ct r ce cx
  obtain ⟨_, cn, s⟩ := g.scale hs ct r b ce cx
  have cn : Cv (n u) (n u₀) := cn.tailC
  have s : Cv (m⁻¹ • (N - n u)) 0 := s.tailC
  have cn' := cn.nearC (cm.unswell hm s)
  have v := CvJet.secant (fun _ h => CvJet.fixed (contDiffAt_ang hn) h) cn cn' s
  rw [ContinuousLinearMap.map_zero] at v
  rw [← eq]
  exact ⟨cn'.angC hn, v.congr_ev (Ev.all (by intro; rw [eq]))⟩

/-- Scaled cable minus knot detects the heading variation due
to the guide direction. Indeed the ruler hardly moves or turns. -/
lemma discrepancy {p : ℋ (X 3)} {v : X 3}
    (cp : Cv p (markP S u₀)) (cv : Cv (m⁻¹ • (p - markP S u)) v) :
    Cv (m⁻¹ • (cable (T.G .inner) u z p - knot T.G T.H .inner u t z))
      (fderiv ℝ (heading (S.G .inner) u₀) (z₀.1, markP S u₀) (0, v)) := by
  let w : ℋ (Phase 3) := glide T u t z
  let N : ℋ (X 3) := (conormal T (event t w)).tail
  have d := g.drifts
  have k := g.refdir
  have cb := g.elapsed hs ct r ce cx
  obtain ⟨cn, s⟩ := g.horizon_direction hs ct r cm hm ce cx
  have cw := (d.local_flow g.time ct g.phase k.inside k.ne).val
  have y := d.step g.time ct g.phase k.inside k.ne cb
  rw [zero_smul] at y
  have diff : Cv (m⁻¹ • ((z.1, p) - (w.1, ang N))) (0, v) :=
    y.flip_scale.pairC (cv.viaR s.flip_scale)
  have a := d.heading_pair g.time ct cb (g.phase.fstC.pairC cp) k.inside
    (g.calm.genPole u₀).snd (cw.fstC.pairC cn) diff
  have e := a.subC (d.runner g.time ct cb g.phase k.inside k.ne)
  rw [sub_zero] at e
  apply e.congr_ev
  evt [d.worlds, r] with h r
  have hdir : heading (T.G .inner) t (w.1, ang N) = heading (T.G .inner) t (w.1, N) :=
    heading_dir (h.gen_gap r).snd
  rw [← smul_sub, hdir, sub_sub_sub_comm]
  rfl

end

lemma inner {ε : ℋ ℝ} (hs : Ev (Station.soft ε S T))
    {p : ℋ (X 3)} (hp : Ev (len p = 1)) (cp : Cv p (markP S u₀))
    (hm : Ev (miss S u p ≠ 0))
    (ce : Cv ((miss S u p)⁻¹ * ε) 0) (cx : Cv ((miss S u p)⁻¹ * offset S u z.1) 0) :
    Ev (InnerCheck T.G T.H u z p) := by
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun hw => Ev.imp_iff.mpr fun r => ?_
  have ct := g.soon hw r
  let K : ℋ (X 3) := knot T.G T.H .inner u t z
  let M := markP S u₀
  let m : ℋ ℝ := miss S u p
  -- Scale by guide miss; see a nontrivial angular step.
  obtain ⟨q, hq, hd, cq⟩ := exists_cv_sky cp g.marker hp (Ev.all (g.calm.freq_pole u))
    (hm.mono fun h => dist_ne_zero.mp h)
  have cm := cp.distC g.marker
  rw [dist_self] at cm
  change Cv m 0 at cm
  let Y := fderiv ℝ (heading (S.G .inner) u₀) (z₀.1, M) (0, q)
  have cY := g.discrepancy hs ct r cm hm ce cx cp cq
  have n := (g.calm.genPole u₀).snd
  have c := g.scope.cv_cable cp n
  have cK : Cv K (cable (S.G .inner) u₀ z₀ M) := by
    apply c.nearC
    simpa only [neg_zero, neg_sub] using (cm.unswell hm cY).negC
  -- Evolve this input C (the cable; limit in c) to the crossing.
  -- Use a controlled lift: at the ruling launch, hoist C into
  -- the fast space. This suffices even though the sheet test
  -- doesn't restrict the size of the lift.
  have step := g.drifts.step_var g.time ct g.phase g.refdir.inside g.refdir.ne
    (g.elapsed hs ct r ce cx) (g.scope.cv_hoist g.unit c)
  rw [zero_smul] at step
  refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => Ev.imp_iff.mpr fun ex => ?_
  have out : Cv (m⁻¹ • ((relayD T.G .inner u t z v).1 - K)) Y := by
    refine Cv.viaL ?_ cY
    apply step.congr_ev
    evt [g.scope.shadow.tour, hw, g.scope.helm, hv, ex] with j hw h hv ex
    rw [j.relayD_hoist (s := .inner) hw h hv, ex, (h.hoist_spec _).1]
    rfl
  have x := (g.calm.world.side2 .inner).good (X.cons u₀ z₀.1)
    (by simpa [tube, rad] using g.ref.inside.le)
  exact skew cK out (g.ref.signs g.calm g.shot.base).2.1.ne'
    (steer_tangent x n q) (steer_ne x n hd hq)

end Glint

/-! ### Launch with small lane margin -/

/-- Conditions for the `Works` test with margin r (apart from lane
and unit momentum conditions). -/
structure Sending (S : Station c) (r u : ℝ) (z : Phase 3) (T : Station c)
    (ε : ℝ) (d : Design) : Prop where
  winds : T.Winds
  small : ε ≤ r
  soft : Station.soft ε S T
  short : d.τ ≤ r
  buffer : d.δ ≤ r
  large : r⁻¹ ≤ d.B
  near : offset S u z.1 ≤ r
  inside : tide T u z < 0
  guide : ∀ p, len p = 1 → d.Guide (event u z) p →
    miss S u p ≤ r ∧ ε + offset S u z.1 < r * miss S u p

lemma tendsto_le_zero {x y : ℋ ℝ} (hy : Cv y 0) (hx : Ev (0 ≤ x ∧ x ≤ y)) :
    Cv x 0 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' cv_const hy
    (Ev.and_iff.mp hx).1 (Ev.and_iff.mp hx).2

namespace Glint
variable {u₀ : ℝ} {z₀ : Phase 3} {a₀ e₀ : ℝ}
  {u : ℋ ℝ} {z : ℋ (Phase 3)} (g : Glint S T B u₀ z₀ a₀ e₀ u z)
  {r ε : ℋ ℝ} {d : ℋ Design}
  (cr : Cv r 0) (hr : Ev (0 < r)) (s : Ev (Sending S r u z T ε d))
include g cr hr s

lemma guides {e : ℋ ℝ} (ce : Cv (e - center .outer B) e₀) :
    Ev (∀ p, len p = 1 → d.Guide (event u z) p →
      InnerCheck T.G T.H u z p ∧ OuterCheck T.G T.H u z e p) := by
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => Ev.imp_iff.mpr fun hg => ?_
  have h : Ev (miss S u p ∈ Ioc 0 r ∧
      (miss S u p)⁻¹ * ε ∈ Icc 0 r ∧
      (miss S u p)⁻¹ * offset S u z.1 ∈ Icc 0 r) := by
    evt [s, hp, hg, hr] with s hp hg hr
    obtain ⟨m, v⟩ := s.guide p hp hg
    have x : 0 ≤ offset S u z.1 := dist_nonneg
    have n := s.soft.nonneg
    rw [mul_comm] at v
    have pm := pos_of_mul_pos_left ((add_nonneg n x).trans_lt v) hr.le
    have i := inv_nonneg.mpr pm.le
    exact ⟨⟨pm, m⟩,
      ⟨mul_nonneg i n, (inv_mul_le_iff₀ pm).mpr ((le_add_of_nonneg_right x).trans v.le)⟩,
      mul_nonneg i x, (inv_mul_le_iff₀ pm).mpr ((le_add_of_nonneg_left n).trans v.le)⟩
  have cm : Cv (miss S u p) 0 := tendsto_le_zero cr (h.mono fun h => ⟨h.1.1.le, h.1.2⟩)
  have cp : Cv p (markP S u₀) := g.marker.dist_zeroC cm
  refine Ev.and_iff.mpr ⟨?_, g.scope.outer ce cp (g.calm.genPole u₀).snd g.shot.outer⟩
  exact g.inner (s.mono fun h => h.soft) hp cp (h.mono fun h => h.1.1.ne')
    (tendsto_le_zero cr (h.mono fun h => h.2.1))
    (tendsto_le_zero cr (h.mono fun h => h.2.2))

/-- Put it together with echo translation of the endpoints and
stability of the travel and outer crossing tests. -/
lemma launch :
    Ev (∃ stop, Aimed c.count T.G T.H T.zoom d u z stop) := by
  let e : ℋ ℝ := e₀ + center .outer B
  have ce : Cv (e - center .outer B) e₀ := cv_restore ..
  let a : ℋ ℝ := a₀ + B
  have ca : Cv (a - B) a₀ := cv_restore ..
  have q := g.scope.shadow
  have m : Ev (∀ t ∈ Icc (birth T.G u z) e, |t + u| ≤ r⁻¹) := by
    apply ev_Icc q.cv_birth ce
    intro t _ t₀ _ ct
    have w := cr.mulC (ct.addC g.time).absC
    rw [zero_mul] at w
    evt [hr, w.lt_constC one_pos] with hr hw
    rw [show t - center .outer B + (u - B) = t + u by change t - -B + _ = _; abel] at hw
    rw [← one_div, le_div_iff₀' hr]
    exact hw.le
  have basin := g.drifts.basin g.time g.phase g.refdir.inside g.shot.basin.dir
  have na := cr.ltC (ca.sub_centerC g.time) (sub_pos.mpr g.shot.later)
  have c := cr.negC
  rw [neg_zero] at c
  evt [s, q.travels ca ce q.lifts_vertical g.shot.bow, q.stop ce g.shot.bow c, na,
    g.drifts.calm, basin, m, g.guides cr hr s ce, hr] with s b stop na h ba m guides hr
  have later := sub_pos.mp (hr.trans na)
  exact ⟨_, b.aimed later.le h ba (stop.trans_le (neg_le_neg s.buffer)) (s.short.trans na.le)
    (fun _ ht => (m _ ht).trans s.large) guides⟩

end Glint

/-! ### Opening the lanes -/

lemma Drifts.add_period (d : Drifts S T @B) (n : ℋ ℤ) : Drifts S T (B + n * S.L) := by
  obtain ⟨k, rfl⟩ := d.shift
  exact ⟨d.toSoftLimit, k + n, by simp only [Int.cast_add, add_mul]⟩

/-- A momentum at time u would work for the lane with aperture a
and margin r. -/
def Spot (S : Station c) (a r u : ℝ) (p : X 3) : Prop :=
  miss S u p ∈ Ioo r a ∧
  ∀ x T ε d, Sending S r u (x, p) T ε d →
    ∃ stop, Aimed c.count T.G T.H T.zoom d u (x, p) stop

/-- A unit ruling momentum with room to spare; its echo-periodic
2r-neighborhood in time and unit momentum is entirely good. -/
def Hub (S : Station c) (A r v : ℝ) (p : X 3) : Prop :=
  len p = 1 ∧ ∀ n : ℤ, ∀ u q, len q = 1 →
    dist (u, q) (v + n * S.L, p) < 2 * r → Spot S A r u q

namespace Shot
variable {v : ℝ} {z : Phase 3} {a e A : ℝ} {r : ℋ ℝ}
  (j : Shot S v z a e) (d : Drifts S S B) (hi : miss S v (dir z).2 < A)
  (cr : Cv r 0) (hr : Ev (0 < r))
include j d hi cr hr

lemma spot {u : ℋ ℝ} {p : ℋ (X 3)}
    (cu : Cv (u - B) v) (cp : Cv p (dir z).2) (hp : Ev (len p = 1)) :
    Ev (Spot S A r u p) := by
  have m := d.miss cu cp
  have lo : 0 < miss S v (dir z).2 :=
    dist_pos.mpr (((j.bow.tour d.base.world).signs d.base j.base).1)
  refine Ev.and_iff.mpr ⟨Ev.and_iff.mpr ⟨cr.ltC m lo, m.lt_constC hi⟩,
    Ev.forall_iff.mpr fun x => Ev.forall_iff.mpr fun T =>
    Ev.forall_iff.mpr fun ε => Ev.forall_iff.mpr fun b => Ev.imp_iff.mpr fun s => ?_⟩
  have ce := tendsto_le_zero cr (s.mono fun h => ⟨h.soft.nonneg, h.small⟩)
  have f : Drifts S T B :=
    ⟨.of_soft ce d.base (s.mono fun h => h.winds) (s.mono fun h => h.soft), d.shift⟩
  have cx : Cv x (dir z).1 := by
    change Cv x z.1
    rw [j.base]
    exact (d.pole_base cu).fstC.dist_zeroC
      (tendsto_le_zero cr (s.mono fun h => ⟨dist_nonneg, h.near⟩))
  have g : Glint S T B v z a e u (x, p) :=
    ⟨f, j, cu, cx.pairC cp, hp, s.mono fun h => h.inside⟩
  exact g.launch cr hr s

lemma hub {t : ℋ ℝ} (ct : Cv (t - B) v) :
    Ev (∃ p, Hub S A r t p) := by
  have hz := (j.bow.tour d.base.world).ne
  refine Ev.exists_iff.mpr ⟨(dir z).2, Ev.and_iff.mpr ⟨Ev.all (len_ang hz),
    Ev.forall_iff.mpr fun n => Ev.forall_iff.mpr fun u => Ev.forall_iff.mpr fun q =>
    Ev.imp_iff.mpr fun hq => Ev.imp_iff.mpr fun h => ?_⟩⟩
  have m := (Cv.constC 2).mulC cr
  rw [mul_zero] at m
  have cp : Cv (u - (B + n * S.L), q) (v, (dir z).2) := by
    apply (ct.pairC cv_const).dist_zeroC (tendsto_le_zero m ?_)
    evt [h] with h
    refine ⟨dist_nonneg, ?_⟩
    rw [show t - B = t + n * S.L - (B + n * S.L) by abel, Prod.dist_eq, dist_sub_right]
    exact h.le
  exact j.spot (d.add_period n) hi cr hr cp.fstC cp.sndC hq

end Shot

/-- Uniformization: even to cover hyperreal t with an infinitesimal
margin, one finds a standard early shot by translating, hence a hub. -/
lemma hubs (h : Calm S) (esc : Escape c.count S.G S.H S.mark.ray) {A : ℝ} (hA : 0 < A) :
    ∃ r > 0, ∀ t, ∃ p, Hub S A r t p := by
  refine exists_small fun r cr hr => Ev.forall_iff.mpr fun t => ?_
  obtain ⟨B, v₀, d, ct⟩ := h.soft.anchor t
  obtain ⟨T, hT⟩ := eventually_atBot.1 (h.strike esc hA)
  obtain ⟨n, hn⟩ := exists_int_gt ((v₀ - T) / S.L)
  have le : v₀ - n * S.L ≤ T := by
    rw [div_lt_iff₀ h.pos] at hn
    exact (sub_le_comm).mpr hn.le
  obtain ⟨z, a, e, j, i⟩ := hT _ le
  apply j.hub (d.add_period n) i cr hr
  simpa only [sub_add_eq_sub_sub] using ct.subC (Cv.constC (n * S.L))

/-- Open up with radius r, for the closure condition. -/
def flotilla (S : Station c) (A r : ℝ) : Lanes :=
  ⟨fun u => {q | q ≠ 0 ∧ ∃ v p, Hub S A r v p ∧
    ∃ n : ℤ, dist (u, ang q) (v + n * S.L, p) < r}, r⟩

variable {A r : ℝ}

lemma ca {x : ℝ × X 3} (hx : x.2 ≠ 0) :
    ContinuousAt (fun y => (y.1, ang y.2)) x :=
  continuousAt_fst.prodMk ((continuousAt_ang hx).comp continuousAt_snd)

lemma flotilla_open : IsOpen (flotilla S A r).Openings := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, v, p, h, n, hn⟩
  have e := (ca hx).eventually (Metric.isOpen_ball.mem_nhds hn)
  exact (e.and (continuousAt_snd.eventually_ne hx)).mono
    fun _ h' => ⟨h'.2, v, p, h, n, h'.1⟩

lemma flotilla_shift (u : ℝ) (k : ℤ) :
    (flotilla S A r).lane u ⊆ (flotilla S A r).lane (u + k * S.L) := by
  rintro q ⟨hx, v, p, h, n, hn⟩
  refine ⟨hx, v, p, h, n + k, ?_⟩
  rw [Int.cast_add, add_mul, ← add_assoc, Prod.dist_eq, dist_add_right]
  exact hn

lemma flotilla_spot (hr : 0 < r)
    {u : ℝ} {q : X 3} (hx : (u, q) ∈ closure (flotilla S A r).Openings)
    (hq : len q = 1) : Spot S A r u q := by
  have h : q ≠ 0 := len_pos.mp (hq.symm ▸ one_pos)
  have e : (u, ang q) ∈ Metric.ball (u, q) r := by rw [ang_of_mem hq]; exact Metric.mem_ball_self hr
  have m := ca (x := (u, q)) h (Metric.isOpen_ball.mem_nhds e)
  obtain ⟨y, hy, _, v, p, b, n, hn⟩ := mem_closure_iff_nhds.mp hx _ m
  apply b.2 n u q hq
  rw [two_mul]
  exact (dist_triangle ..).trans_lt (add_lt_add (Metric.mem_ball'.mp hy) hn)

lemma flotilla_works (hr : 0 < r) : (flotilla S A r).Works S :=
  ⟨fun {_} hw {_} he hs {_} ht hd hb {_ _} hz hx hl hi hg =>
    (flotilla_spot hr hl hz).2 _ _ _ _ ⟨hw, he, hs, ht, hd, hb, hx, hi, hg⟩⟩

lemma flotilla_band (hr : 0 < r) (h : ∀ t, ∃ p, Hub S A r t p) :
    (flotilla S A r).Band S A where
  pos := hr
  periodic t := by
    apply Subset.antisymm
    · simpa using flotilla_shift (S := S) (A := A) (r := r) (t + S.L) (-1)
    · simpa using flotilla_shift (S := S) (A := A) (r := r) t 1
  isOpen := flotilla_open
  nonempty t := by
    obtain ⟨p, hp⟩ := h t
    refine ⟨p, len_pos.mp (hp.1.symm ▸ one_pos), t, p, hp, 0, ?_⟩
    simpa only [ang_of_mem hp.1, Int.cast_zero, zero_mul, add_zero, dist_self]
  ne _ hx := hx.1 rfl
  cone _ _ _ hx hs := by
    obtain ⟨hn, v, p, b, n, d⟩ := hx
    exact ⟨smul_ne_zero hs.ne' hn, v, p, b, n, by rwa [ang_smul hs]⟩
  bound _ _ hx hq := (flotilla_spot hr hx hq).1

public theorem has_lanes {c : Source.Config}
    (tiny : c.α < 1 / (10 ^ 9 * c.M)) {S : Station c}
    (hs : S.Winds) (esc : Escape c.count S.G S.H S.mark.ray) :
    HasLanes S := by
  intro A hA
  obtain ⟨r, hr, h⟩ := hubs ⟨tiny, hs⟩ esc hA
  exact ⟨_, flotilla_band hr h, flotilla_works hr⟩

end Passage

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
