module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Continue.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveNormal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveBoxProtection
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveResidual
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing.Grow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSubsidiary

/-!
# Outflow cones

For local uniqueness use cones backward from a query point. With
`ξ = x / exp(t/8)`, take upper bounds on t and ξ in the past
(lower bounds in the future), stopping at an earlier x and at
the left edge. The t and ξ exit walls are outflow by the speed
bound. In log coordinates one sees slope 8; thus the cones fit
inside boxes also in the future, where the right wall has slope
10. This one shape also suffices for past boxes reaching x=0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Continue

set_option autoImplicit false

noncomputable section

open Set Filter
open AP hiding Pt Box
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {w : Wing} {A : ℝ} {b : Box} {a : ℝ} {p q : Pt}

def ξ (p : Pt) := p.x / Real.exp (p.t/8)

/-- The cone back to x=a with tip p. -/
structure Cone (w : Wing) (b : Box) (a : ℝ) (p q : Pt) : Prop where
  base : sign w * a ≤ sign w * q.x
  left : w = .past → b.lo ≤ q.t
  time : sign w * q.t ≤ sign w * p.t
  ray : sign w * ξ q ≤ sign w * ξ p
  ne : q.q ≠ 0

def foot (w : Wing) (b : Box) (a : ℝ) (q : Pt) :=
  q.x = a ∨ (w = .past ∧ q.t = b.lo)

structure Target (w : Wing) (b : Box) (a : ℝ) (p : Pt) : Prop where
  ok : b.Ok w
  tip : b.Within w p
  mem : a ∈ b.depths w
  base : sign w * a ≤ sign w * p.x

lemma depth_of {r s : Pt} (t : r.t ≤ s.t) (nn : 0 ≤ r.x ∨ 0 ≤ s.x)
    (ray : ξ r ≤ ξ s) : r.x ≤ s.x := by
  rw [ξ, ξ, div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)] at ray
  have e : Real.exp (r.t/8) ≤ Real.exp (s.t/8) := by gcongr
  rcases nn with h|h
  · exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left e h).trans ray) (Real.exp_pos _)
  · exact le_of_mul_le_mul_right (ray.trans (mul_le_mul_of_nonneg_left e h)) (Real.exp_pos _)

namespace Target

variable (h : Target w b a p) (k : Cone w b a p q)
include h

lemma self : Cone w b a p p :=
  ⟨h.base, fun _ => h.tip.2.1.1, le_rfl, le_rfl, h.tip.2.2⟩

include k

lemma depth : sign w * q.x ≤ sign w * p.x := by
  have t := k.time
  have ray := k.ray
  have nn := (h.ok.depth_mem h.tip.1).1
  cases w <;> simp [sign] at t ray ⊢
  · exact depth_of t (.inr nn) ray
  · exact depth_of t (.inl nn) ray

lemma within : b.Within w q := by
  rw [Box.Within, depth_iff h.ok]
  have d := h.depth k
  refine ⟨⟨((depth_iff h.ok).mp h.mem).1.trans k.base,
    d.trans ((depth_iff h.ok).mp h.tip.1).2⟩, ?_, k.ne⟩
  have tp := h.tip.2.1
  have t := k.time
  have ray := k.ray
  cases w <;> simp [sign] at d t ray
  · exact ⟨k.left rfl, t.trans tp.2⟩
  refine ⟨tp.1.trans t, ?_⟩
  have pp := h.ok.future_pos h.tip.1
  have qp := pp.trans_le d
  have log := Real.log_le_log (div_pos pp (Real.exp_pos _)) ray
  unfold ξ at log
  rw [Real.log_div pp.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_div qp.ne' (Real.exp_ne_zero _), Real.log_exp] at log
  simp only [Box.right, Wing.offset] at tp ⊢
  linarith only [log, t, tp.2]

lemma pos (off : ¬foot w b a q) : 0 < q.x := by
  cases w
  · have ht : a ≤ q.x := by simpa [sign] using k.base
    exact (h.ok.depth_mem h.mem).1.trans_lt (ht.lt_of_ne' (fun e => off (.inl e)))
  · exact h.ok.future_pos (h.within k).1

omit k

lemma ringCompact : RingCompact (imageD (Cone w b a p)) := by
  let K := {z : ℝ × ℝ | sign w * a ≤ sign w * z.2 ∧ (w = .past → b.lo ≤ z.1) ∧
    sign w * z.1 ≤ sign w * p.t ∧ sign w * (z.2 / Real.exp (z.1/8)) ≤ sign w * ξ p}
  have eq : {q | Cone w b a p q} = K ×ˢ {u | u ≠ 0} :=
    Set.ext fun _ => ⟨fun k => ⟨⟨k.base, k.left, k.time, k.ray⟩, k.ne⟩,
    fun k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2, k.2⟩⟩
  have left : IsClosed {z : ℝ × ℝ | w = .past → b.lo ≤ z.1} := by
    by_cases e : w = .past
    · simpa only [e, true_implies] using (isClosed_le (continuous_const (y := b.lo))
        (continuous_fst (Y := ℝ)))
    · simp [e]
  have closed : IsClosed K :=
    (isClosed_le continuous_const (continuous_const.mul continuous_snd)).inter
      (left.inter ((isClosed_le (continuous_const.mul continuous_fst) continuous_const).inter
      (isClosed_le (continuous_const.mul (continuous_snd.div
        (Real.continuous_exp.comp (continuous_fst.div_const _))
        (fun _ => Real.exp_ne_zero _))) continuous_const)))
  obtain ⟨M, hM⟩ := isCompact_uIcc.bddAbove_image (fun x hx =>
    (h.ok.right_cd (n := 0) hx).continuousAt.continuousWithinAt)
  have cmp : IsCompact K := by
    refine ((isCompact_Icc (a := b.lo) (b := M)).prod
      (show IsCompact (b.depths w) from isCompact_uIcc)).of_isClosed_subset closed ?_
    intro z hz
    have ht := h.within (q := (z, p.q))
      (show (z, p.q) ∈ {q | Cone w b a p q} from eq.symm ▸ ⟨hz, h.tip.2.2⟩)
    exact ⟨⟨ht.2.1.1, ht.2.1.2.trans (hM ⟨_, ht.1, rfl⟩)⟩, ht.1⟩

  let coord (z : ℝ × ℝ) := (Real.exp z.1, z.2 * Real.exp (-z.1))
  have cc : Continuous coord := by unfold coord; fun_prop
  rw [imageD, eq, show Pt.ap = Prod.map coord id from rfl, prodMap_image_prod, image_id]
  exact .prod (cmp.image cc)

end Target

/-!
## Protection by t and ξ walls
-/

variable {s : Raw}

/-- Planar wall with positive v derivative before applying the sign. -/
lemma wall {f : Pt → ℝ} {A B c : ℝ}
    (hf : PlaneAt (fun z => f (fromAP z)) q.ap A B)
    (le : sign w * f q ≤ sign w * c) (pos : 0 < A) (nn : 0 ≤ B)
    (speed : 0 ≤ A + B * (s q.ap).speed q.ap.w 1) :
    Shield q.ap ((-sign w, 0), 0) (OutNormal 1 (fun _ => 1) s (sign w) q.ap)
      (fun z => sign w * f (fromAP z) ≤ sign w * c) := by
  let S := sign w
  have hp : PlaneAt (fun z => S * f (fromAP z) - S*c) q.ap (S*A) (S*B) := by
    have h := (hf.diff.hasFDerivAt.const_mul S).sub_const (S*c)
    refine ⟨h.differentiableAt, fun r => ?_⟩
    rw [h.fderiv]
    simp [hf.fd]
    ring
  have sx : 0 < S*S := mul_self_pos.mpr (sign_ne _)
  apply Shield.plane_le hp (by rwa [fromAP_ap])
  · intro
    change S*A*(-S) + S*B*0 < 0
    rw [mul_zero, add_zero, mul_neg, neg_lt_zero, mul_right_comm]
    exact mul_pos sx pos
  · intro _ _ h
    apply h.outNormal zero_lt_one (sign_ne _)
    · rw [← mul_assoc]
      exact mul_nonneg sx.le nn
    · rw [mul_assoc S B, ← mul_add, ← mul_assoc]
      exact mul_nonneg sx.le speed

def rate (v : ℝ) := Real.exp (Real.log v / 8)

lemma ξ_plane {z : AP.Pt} (hv : 0 < z.v) :
    PlaneAt (fun r => ξ (fromAP r)) z (7/8 * z.w / rate z.v) (z.v / rate z.v) := by
  have v := (PlaneAt.v (p := z)).diff.hasFDerivAt
  have t := (PlaneAt.w (p := z)).diff.hasFDerivAt
  have hg : HasDerivAt (fun x => x / rate x) (7/8 / rate z.v) z.v := by
    have hh := (hasDerivAt_id' z.v).div
      ((Real.hasDerivAt_log hv.ne').div_const 8).exp (Real.exp_ne_zero _)
    unfold rate
    convert! hh using 1
    field_simp
    ring
  have h := (hg.hasFDerivAt.comp z v).mul t
  have eq : (fun r => ξ (fromAP r)) =
      ((fun x => x / rate x) ∘ AP.Pt.v) * AP.Pt.w :=
    funext fun r => (div_mul_eq_mul_div _ _ _).symm
  rw [eq]
  refine ⟨h.differentiableAt, fun r => ?_⟩
  rw [h.fderiv]
  simp [PlaneAt.v.fd, PlaneAt.w.fd]
  ring

lemma Target.protect (h : Target w b a p) (k : Cone w b a p q)
    (off : ¬foot w b a q) (live : Live s q) :
    Protected (imageD (Cone w b a p)) q.ap
      (OutNormal 1 (fun _ => 1) s (sign w) q.ap) := by
  have hx := h.pos k off
  have hv := q.ap_v_pos
  have hw : 0 < q.ap.w := mul_pos hx (Real.exp_pos _)
  have hr : 0 < rate q.ap.v := Real.exp_pos _
  have timePlane : PlaneAt (fun r => (fromAP r).t) q.ap q.ap.v⁻¹ 0 := by
    simpa only [Real.deriv_log] using!
      (PlaneAt.of_v (Real.differentiableAt_log hv.ne') (p := q.ap))
  have speed : 0 ≤ 7/8 * q.ap.w / rate q.ap.v +
      q.ap.v / rate q.ap.v * (s q.ap).speed q.ap.w 1 := by
    rw [div_mul_eq_mul_div q.ap.v, ← add_div]
    refine div_nonneg ?_ hr.le
    have eq : q.ap.v * q.ap.w = q.x := congrArg Pt.x (fromAP_ap q)
    rw [← mul_nonneg_iff_of_pos_left hv]
    linarith only [eq, live.speed]
  have time := wall (s := s) (f := Pt.t) timePlane k.time (by positivity) le_rfl
    (by rw [zero_mul, add_zero]; positivity)
  have ray := wall (s := s) (ξ_plane hv) k.ray (by positivity) (by positivity) speed
  refine .of_shield _ <| (time.and ray).mono_local ?_
  have back : Tendsto fromAP (𝓝 q.ap) (𝓝 q) := by
    simpa only [fromAP_ap] using (continuousAt_fromAP hv).tendsto
  have bd := k.base.lt_of_ne' (fun e => off (.inl (mul_left_cancel₀ (sign_ne _) e)))
  have node := back.fst_nhds.snd_nhds.const_mul (sign w)
  have left : ∀ᶠ r in 𝓝 q.ap, w = .past → b.lo ≤ (fromAP r).t := by
    by_cases e : w = .past
    · exact (back.fst_nhds.fst_nhds.eventually (le_mem_nhds ((k.left e).lt_of_ne'
        (fun he => off (.inr ⟨e, he⟩))))).mono fun _ hr _ => hr
    · exact .of_forall fun _ hw => (e hw).elim
  filter_upwards [node.eventually (le_mem_nhds bd), left,
    back.snd_nhds.eventually (eventually_ne_nhds k.ne),
    continuousAt_fst.fst.eventually (lt_mem_nhds hv)] with r d l nz pos
  exact fun walls => ⟨fromAP r, ⟨d, l, walls.1, walls.2, nz⟩, ap_fromAP pos⟩

/-!
## Propagation
-/

lemma onD {D : Pt → Prop} {P : AP.Pt → Prop} (h : ∀ p, D p → P p.ap) :
    ∀ p ∈ imageD D, P p := by
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

lemma works_red {D : Pt → Prop} (ws : Works D s) (hp : D p) :
    ReducedAt 1 (fun _ => 1) s p.ap :=
  (ws.full p hp).reduced ((ws.cd p hp).self_of_nhds.differentiableAt (by simp))

lemma live_of {D : Pt → Prop} (ws : Works D s) (safe : Safe D s) (hp : D p) (hx : 0 ≤ p.x) :
    Live s p :=
  ⟨ws.cd p hp, works_red ws hp, ws.equiv p hp,
    le_trans (mul_le_mul_of_nonneg_right (by norm_num) hx) (safe_point safe hp)⟩

section
/-- Cone-based comparison of a live field (reduced equations suffice)
with a solution. No speed condition on the latter. -/
lemma Target.unique {t : Raw} (h : Target w b a p)
    (live : ∀ q, Cone w b a p q → Live s q)
    (wt : Works (Cone w b a p) t)
    (base : ∀ q, Cone w b a p q → foot w b a q → s q.ap = t q.ap) :
    s p.ap = t p.ap :=
  Uniqueness.unique h.ringCompact (sign_ne _) (l := fun _ => 1)
    (fun _ _ => contDiffAt_const)
    (onD fun q k => (live q k).cd.self_of_nhds.of_le (by decide))
    (onD fun q k => (wt.cd q k).self_of_nhds.of_le (by decide))
    (onD fun q k => (live q k).red) (onD fun _ k => works_red wt k)
    (onD fun q k => (em _).imp (base q k) fun off => h.protect k off (live q k))
    (memD h.self)

lemma Target.restore (h : Target w b a p)
    (live : ∀ q, Cone w b a p q → Live s q)
    (base : ∀ q, Cone w b a p q → foot w b a q → FullAt 1 (fun _ => 1) s q.ap) :
    FullAt 1 (fun _ => 1) s p.ap :=
  Subsidiary.restore h.ringCompact (sign_ne _)
    (fun _ _ => contDiffAt_const)
    (onD fun q k => (live q k).cd.self_of_nhds.of_le (by decide))
    (fun _ _ _ _ => rfl) (onD fun q k => (live q k).equiv)
    (by simp) (onD fun q k => (live q k).red)
    (onD fun q k => (em _).imp (base q k) fun off =>
      (h.protect k off (live q k)).imp fun _ _ => Or.inl)
    _ (memD h.self)

lemma baseTarget (ok : b.Ok w) (hp : b.Within w p) : Target w b w.base p :=
  ⟨ok, hp, left_mem_uIcc, ((depth_iff ok).mp hp.1).1⟩

lemma left_band (ha : 0 < A) (v : ValidBox .past A b) (h : b.Within .past p)
    (ht : p.t = b.lo) : Wing.past.band A p := by
  refine ⟨inside v ha h, show Real.exp p.t ≤ 2*A from ?_⟩
  rw [ht, v.lo, Wing.start, Real.exp_log ha]
  linarith

/-- For gluing an exhaustion. -/
public lemma agree_box (ha : 0 < A) {seed : Seed} {t : Raw}
    (hs : Partial w A seed b s) (ht : Partial w A seed b t)
    (safe : Safe (b.Within w) s) (hp : b.Within w p) : s p.ap = t p.ap := by
  have h := baseTarget hs.box hp
  refine h.unique (fun q k => live_of hs.works safe (h.within k)
    (hs.box.depth_mem (h.within k).1).1) (restrict ht.works (fun _ => h.within)) ?_
  intro q k base
  have hq := h.within k
  rcases base with hx | ⟨rfl, hl⟩
  · exact (hs.foot q hq hx).trans (ht.foot q hq hx).symm
  · have bd := left_band ha hs.toValidBox hq hl
    exact (hs.band q hq bd).trans (ht.band q hq bd).symm

open Wing in
public theorem thin_unique {t : Raw} (ha : 0 < A)
    (ws : Works (past.domain A) s) (wt : Works (past.domain A) t)
    (safe : Safe (past.domain A) s)
    (bot : ∀ p, past.domain A p → p.x = 0 → s p.ap = t p.ap)
    (ε) (agree : ∀ p, past.band A p → p.x ≤ ε * Real.exp (p.t/8) → s p.ap = t p.ap)
    (p) (hp : past.domain A p) (hx : p.x ≤ ε * Real.exp (p.t/8)) :
    s p.ap = t p.ap := by
  obtain ⟨r, hr, cover⟩ := covers ha hp
  have v : ValidBox past A (past.grow A r) := ⟨grow_ok hr, rfl⟩
  have h := baseTarget v.box (cover.self_of_nhds hp)
  refine h.unique (fun q k => ?_)
    (restrict wt (fun _ k => inside v ha (h.within k))) ?_
  · have hq := inside v ha (h.within k)
    exact live_of ws safe hq hq.2.1.1
  · intro q k base
    rcases base with hx | ⟨-, hl⟩
    · exact bot q (inside v ha (h.within k)) hx
    · refine agree q (left_band ha v (h.within k) hl) ((div_le_iff₀ (Real.exp_pos _)).mp ?_)
      exact (show ξ q ≤ ξ p by simpa [sign] using k.ray).trans
        ((div_le_iff₀ (Real.exp_pos _)).mpr hx)

end

lemma Target.in_cut {x : ℝ} (h : Target w b a p)
    (hx : x ∈ stages w b) (hp : (cut b x).Within w p)
    (k : Cone w b a p q) : (cut b x).Within w q := by
  rw [Continue.in_cut h.ok hx] at hp ⊢
  exact ⟨h.within k, (h.depth k).trans hp.2⟩

lemma Target.band (h : Target w b a p) (ha : 0 < A) (v : ValidBox w A b)
    (hp : w.band A p) (k : Cone w b a p q) : w.band A q := by
  refine ⟨inside v ha (h.within k), ?_⟩
  cases w
  · exact (Real.exp_le_exp.mpr (by simpa [sign] using k.time)).trans hp.2
  · exact (show 0.95 ≤ p.x from hp.2).trans (by simpa [sign] using h.depth k)

/-!
## Gluing a step

Use backward cones in the Cauchy strip back to its entry a. Past costs a little
at the left wall; use just the open set where ξ of the tip ensures that
the cone avoids that wall. The known band covers the missing sliver.

Old and band overlaps: entire cone fits, so uniqueness. Thus full
equations hold on overlap with old stage when strictly beyond a.
For later tips, use a shorter cone (back to c) to restore estimates'
required full equations. Then glue these three pieces.
-/

/-- Where the past cone avoids the left wall. -/
def shadow (w : Wing) (b : Box) (a : ℝ) (p : Pt) : Prop :=
  w = .past → ξ p < a / Real.exp (b.lo/8)

variable {c d z : ℝ}

lemma shadow.cone (h : shadow w b a p) (k : Cone w b z p q) :
    shadow w b a q := by
  rintro rfl
  exact lt_of_le_of_lt (by simpa [sign] using k.ray) (h rfl)

lemma shadow.entry (h : shadow w b a p) (k : Cone w b z p q)
    (le : sign w * a ≤ sign w * z) (f : foot w b z q) : q.x = z := by
  rcases f with e|⟨rfl, hl⟩
  · exact e
  have sh := h.cone k rfl
  rw [ξ, hl, div_lt_div_iff_of_pos_right (Real.exp_pos _)] at sh
  exact False.elim ((not_le_of_gt sh) (by simpa [sign] using le.trans k.base))

namespace Step

def openCut (w : Wing) (b : Box) (a : ℝ) (p : Pt) : Prop :=
  sign w * a < sign w * p.x ∧ shadow w b a p

def patch (w : Wing) (b : Box) (a d : ℝ) (p : Pt) : Prop :=
  (cut b d).Within w p ∧ openCut w b a p

lemma product : Product (patch w b a d) :=
  ⟨fun h => h.1.2.2, fun h u hu => ⟨(product_box ..).add h.1 u hu, h.2⟩⟩

lemma near (h : openCut w b a p) : ∀ᶠ r in 𝓝 p, openCut w b a r := by
  have c : Continuous ξ :=
    continuous_fst.snd.div (Real.continuous_exp.comp (continuous_fst.fst.div_const _))
      (fun _ => Real.exp_ne_zero _)
  apply (continuousAt_const.mul continuousAt_fst.snd |>.eventually (lt_mem_nhds h.1)).and
  by_cases e : w = .past
  · exact (c.continuousAt.eventually (gt_mem_nhds (h.2 e))).mono fun _ h _ => h
  · exact .of_forall fun _ hw => (e hw).elim

variable {seed : Seed} (g : Step w A seed b a c d s)

include g

lemma tip (hp : (cut b d).Within w p) : b.Within w p :=
  ((in_cut g.v.box g.dst).mp hp).1

lemma target (hp : patch w b a d p) : Target w b a p :=
  ⟨g.v.box, g.tip hp.1, stage_depth g.v.box g.entry, hp.2.1.le⟩

lemma src_sub (hp : (cut b c).Within w p) : (cut b d).Within w p := by
  rw [in_cut g.v.box g.src] at hp
  exact (in_cut g.v.box g.dst).mpr ⟨hp.1, hp.2.trans g.cd⟩

variable {t : Raw} (r : Strip w b a d s t)
include r

lemma old_eq (hp : patch w b a d p) (hc : (cut b c).Within w p) : t p.ap = s p.ap := by
  have h := g.target hp
  refine h.unique (fun q k => r.live q (h.in_cut g.dst hp.1 k) k.base)
    (restrict g.old.works fun _ => h.in_cut g.src hc)
    (fun q k f => r.agree q (h.within k) (hp.2.2.entry k le_rfl f))

lemma band_eq (hp : patch w b a d p) (hb : w.band A p) : t p.ap = seed.collar p.ap := by
  have h := g.target hp
  refine h.unique (fun q k => r.live q (h.in_cut g.dst hp.1 k) k.base)
    (restrict g.ok.works fun _ => h.band g.ha g.v hb) ?_
  intro q k f
  have he := hp.2.2.entry k le_rfl f
  exact (r.agree q (h.within k) he).trans (g.old.band q ((in_cut g.v.box g.src).mpr
    ⟨h.within k, he.symm ▸ g.ac.le⟩) (h.band g.ha g.v hb k))

/-- Restore full equations on the patch, first for positive-
thickness overlap with the old stage. -/
lemma old_full (hp : openCut w b a p) (hc : (cut b c).Within w p) :
    FullAt 1 (fun _ => 1) t p.ap :=
  full_local g.old.box.uniqueDiff hc (g.old.works.cd p hc).self_of_nhds
    (r.live p (g.src_sub hc) hp.1.le).cd.self_of_nhds (g.old.works.full p hc)
    ((near hp).mono fun _ h k => (g.old_eq r ⟨g.src_sub k, h⟩ k).symm)

lemma works : Works (patch w b a d) t where
  cd _ hp := (r.live _ hp.1 hp.2.1.le).cd
  equiv _ hp := (r.live _ hp.1 hp.2.1.le).equiv
  full p hp := by
    rcases le_total (sign w * p.x) (sign w * c) with le|le
    · exact g.old_full r hp.2 ((in_cut g.v.box g.src).mpr ⟨g.tip hp.1, le⟩)
    have h : Target w b c p := ⟨g.v.box, g.tip hp.1, stage_depth g.v.box g.src, le⟩
    refine h.restore (fun q k => r.live q (h.in_cut g.dst hp.1 k) (g.ac.le.trans k.base)) ?_
    intro q k f
    exact g.old_full r ⟨g.ac.trans_le k.base, hp.2.2.cone k⟩
      ((in_cut g.v.box g.src).mpr ⟨h.within k, by rw [hp.2.2.entry k g.ac.le f]⟩)

omit r in
lemma cover (hp : (cut b d).Within w p) :
    (∀ᶠ q in 𝓝 p, (cut b d).Within w q → (cut b c).Within w q) ∨
    (∀ᶠ q in 𝓝 p, (cut b d).Within w q → w.band A q) ∨
    (∀ᶠ q in 𝓝 p, (cut b d).Within w q → patch w b a d q) := by
  rcases lt_or_ge (sign w * p.x) (sign w * c) with lt|le
  · exact .inl (((continuousAt_const.mul continuousAt_fst.snd).eventually
      (ge_mem_nhds lt)).mono fun _ lt h =>
      (in_cut g.v.box g.src).mpr ⟨g.tip h, lt⟩)
  right
  by_cases sh : shadow w b a p
  · exact .inr ((near ⟨g.ac.trans_le le, sh⟩).mono fun _ h k => ⟨k, h⟩)
  obtain ⟨rfl, ge⟩ := Classical.not_imp.mp sh
  have bound : p.x ≤ d := by simpa [sign] using ((in_cut g.v.box g.dst).mp hp).2
  have ht : p.t < Real.log (2*A) := by
    by_contra! ht
    refine ge (lt_of_le_of_lt ?_ (g.small rfl))
    have hd := (stage_pos g.v.box g.dst).le
    unfold ξ
    gcongr
  left
  filter_upwards [continuousAt_fst.fst.eventually (ge_mem_nhds ht)] with q h k
  exact ⟨inside g.v g.ha (g.tip k), (Real.le_log_iff_exp_le (mul_pos (by norm_num) g.ha)).mp h⟩

def three {X : Type} (i j k : X) : Option Bool → X
  | none => i
  | some false => j
  | some true => k

/-- Glue the step from the strip. -/
public lemma glue : ∃ u, Partial w A seed (cut b d) u := by
  let P := three ((cut b c).Within w) (w.band A) (patch w b a d)
  let v := three s seed.collar t
  let D := (cut b d).Within w
  have prod (i) : Product (P i) := by
    rcases i with _|(_|_)
    · exact product_box ..
    · exact product_band ..
    · exact product
  have works (i) : Works (P i) (v i) := by
    rcases i with _|(_|_)
    · exact g.old.works
    · exact g.ok.works
    · exact g.works r
  have cover (p) (hp : D p) : ∃ i, ∀ᶠ q in 𝓝 p, D q → P i q := by
    rcases g.cover hp with h|h|h
    · exact ⟨none, h⟩
    · exact ⟨some false, h⟩
    · exact ⟨some true, h⟩
  have agree (i j p) (_ : D p) (hi : P i p) (hj : P j p) : v i p.ap = v j p.ap := by
    rcases i with _|(_|_) <;> rcases j with _|(_|_)
    · rfl
    · exact g.old.band p hi hj
    · exact (g.old_eq r hj hi).symm
    · exact (g.old.band p hj hi).symm
    · rfl
    · exact (g.band_eq r hj hi).symm
    · exact g.old_eq r hi hj
    · exact g.band_eq r hi hj
    · rfl
  have valid := valid_cut g.v g.dst
  obtain ⟨u, wu, eu, on⟩ := paste (product_box ..) valid.box.uniqueDiff prod works cover agree
  refine ⟨u, valid, wu, on (some false), ?_, eu⟩
  intro p h e
  have old := (in_cut g.v.box g.src).mpr ⟨g.tip h, (by rw [e]; exact g.src.1.le)⟩
  exact (on none p h old).trans (g.old.foot p old e)

end Step

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Continue
