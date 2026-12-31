module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.SectionSection
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.PhaseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroBoxCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Landing

-- internal

/-!
# Resection estimates

Trace from a seam (slice at fixed cylinder time) to an optical section
(zero-th optical coordinate fixed). Use a short slab covered by an optical
box satisfying host-type hypotheses (`Section`). Uniform estimates on
momentum conversions and landings; the correspondence

* seam phase point + target section height
* optical point + section momentum

is bi-Lipschitz in the transverse regime. See `landing_back`, `lip`,
`lip_inv` and `perturb`.

Variables typically:

* `s` seam time, `z` phase point there (position, spatial momentum).
* `x` point in optical box; `B.y x` in short slab (spatially interior).
* `ξ` tangential momentum (covector on the section).
* `p` cylinder spatial momentum (`B.tangent` converts to section momentum
  via null lift to full covector, then restriction to section).

Auxiliary `R` controls low geometry. In the transverse regime we allow
a main scale `K ≥ R`, for frequency normalization and as reference
for transversality (not glancing to any power).

For FIO geometry see `.Graph`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Section

set_option autoImplicit false

open scoped Accelerate
set_option synthInstance.maxSize 512

open Fourth
open Scale Scale.Lift -- internal

open Mat (col) -- internal

variable {R K : Scale} {b : ℋ Slab} {B : ℋ Box}
variable {s t t' : ℋ ℝ} {x x' : ℋ (X 4)} {p p' ξ ξ' : ℋ (X 3)}
variable {z z' : ℋ (Ray.Phase 3)}
variable {d s' : ℋ ℝ}

open scoped Dominance EvRW
variable (h : Section R b B)
include h

/-! ## The chart; generator direction and flux -/

section Box

public theorem y_lip (hx : Ev (x ∈ B.dom)) (hx' : Ev (x' ∈ B.dom)) :
    R.g.Dom (B.y x - B.y x') ‖x - x'‖ := /-impl-/ by
  apply chart_lip h.convex hx hx'
  exact fun z hz => ⟨by evt [h.valid, hz] with v d; exact (v.smooth_y _ d).diff le_top,
    (Bd.zero_iff.mp (h.jac hz)).pd_of_jac⟩

public theorem inv_lip (hx : Ev (x ∈ b.zone)) (hx' : Ev (x' ∈ b.zone)) :
    R.g.Dom (B.inv x - B.inv x') ‖x - x'‖ := /-impl-/ by
  apply chart_lip (zone_convex h.toShort) hx hx'
  intro z hz
  refine ⟨by evt [h.valid, h.patch hz] with v d; exact (v.smooth_inv _ d).diff le_top, ?_⟩
  have c := Ev.and_iff.mp (h.covered hz)
  have e := (h.valid.and (h.patch hz)).mono fun a => a.1.jac_inv a.2
  apply Gauge.Dom.pd_of_jac
  evrw [e]
  exact Bd.zero_iff.mp (h.inv c.1)

public theorem inv_optical (hx : Core b x) :
    Optical b B (B.inv x) ∧ Ev (B.y (B.inv x) = x) := /-impl-/ by
  obtain ⟨d, e⟩ := Ev.and_iff.mp (h.covered (h.zone hx))
  exact ⟨⟨d, by evrw [e]; exact hx⟩, e⟩

public theorem gen_low (hx : Optical b B x) :
    R.Mag 0 (B.genP x) ∧ Ev (len (B.genDir x) = 1) := /-impl-/ by
  refine ⟨?_, (h.point hx).mono fun a => a.gen_unit⟩
  have adm := h.metric_adm hx
  have e : Ev (Ray.vel (b.g (B.y x)) 0 (B.genP x) 0 = 1) :=
    (h.point hx).mono fun a => by rw [a.gen_vel, a.time]
  dominance only [e, adm.lo_vel (B.genP x), (adm.vel (B.genP x)).coord 0]

-- begin internal

section
variable (hx : Optical b B x)
include hx

lemma gen_len : R.g.Dom (1 : ℋ ℝ) (len (B.genP x)) := by
  dominance only [(h.gen_low hx).1.len]

lemma det_ne : Ev ((b.g (B.y x)).det ≠ 0) := (h.point hx).mono fun a => a.g_ok.det

lemma det_lower : R.g.Dom (1 : ℋ ℝ) |(b.g (B.y x)).det| := by
  dominance! only [(Bd.zero_iff.mpr (h.metric_adm hx).inv).det_lo (h.det_ne hx)]

variable (hx' : Optical b B x')
include hx'

lemma metric_link (hd : R.g.Dom (x - x') d) :
    Link R d (b.g (B.y x)) (b.g (B.y x')) :=
  .pair (h.metric_adm hx).bd (h.metric_adm hx').bd
    (by dominance only [h.metric_lip (h.zone hx.core) (h.zone hx'.core), h.y_lip hx.dom hx'.dom, hd])

lemma col_link (hd : R.g.Dom (x - x') d) (j : Fin 3) :
    Link R d (col (B.J x) j.succ) (col (B.J x') j.succ) :=
  .pair ((h.jac_bd hx).tp.coord _) ((h.jac_bd hx').tp.coord _)
    (by dominance only [h.col_lip hx.dom hx'.dom j, hd])

lemma tangent_link (hp : R.Mag 0 p) (hp' : R.Mag 0 p')
    (hd : R.g.Dom (x - x') d) (he : R.g.Dom (p - p') d) :
    R.g.Dom (B.tangent x p - B.tangent x' p') d := by
  evrw [(h.point hx).mono (fun a => a.t_rows p), (h.point hx').mono (fun a => a.t_rows p')]
  have ht : Link R d (rows (B.J x)) (rows (B.J x')) :=
    .pi fun i => h.col_link hx hx' hd i
  have pLink : Link R d p p' := .pair (by dominance only [hp]) (by dominance only [hp']) he
  have kLink : Link R d (Ray.cov (b.g (B.y x)) 0 p) (Ray.cov (b.g (B.y x')) 0 p') :=
    (h.metric_link hx hx' hd).cov (h.metric_adm hx) (h.metric_adm hx') pLink
      (by dominance! only [hp]) (by dominance! only [hp'])
  exact (ht.mv kLink).diff

end

-- end internal

public theorem gen_lip (hx : Optical b B x) (hx' : Optical b B x') :
    R.g.Dom (B.genDir x - B.genDir x') ‖x - x'‖ := /-impl-/ by
  have v : Link R ‖x - x'‖ (B.gen x) (B.gen x') := by
    evrw [h.gen_eq hx, h.gen_eq hx']
    exact h.col_link hx hx' .self_norm 0
  have p : Link R ‖x - x'‖ (B.genP x) (B.genP x') := by
    evrw [h.genP_eq hx, h.genP_eq hx']
    exact ((h.metric_link hx hx' .self_norm).mv v).clm (X.tailL 3)
  exact ((p.length.inv (h.gen_len hx) (h.gen_len hx')).smul p).diff

public theorem flux_low (hx : Optical b B x) :
    R.Mag 0 (B.flux x (-1)) ∧ Ev (0 < B.flux x (-1)) := /-impl-/ by
  simp only [Box.flux, neg_neg, mul_one]
  constructor
  · dominance! only [h.metric_det hx, h.lapse hx]
  evt [h.point hx] with a
  exact mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr a.box_ok.det)) a.pos

/-- Lipschitz in all variables, using the tangential determinant formula. -/
public theorem flux_lip (hx : Optical b B x) (hx' : Optical b B x') :
    R.g.Dom (B.flux x (-1) - B.flux x' (-1)) ‖x - x'‖ := /-impl-/ by
  evrw [(h.point hx).mono (fun a => a.flux), (h.point hx').mono (fun a => a.flux)]
  have a := h.metric_link hx hx' .self_norm
  have pos := (h.det_ne hx).and (h.det_ne hx')
  have ai : Link R ‖x - x'‖ (b.g (B.y x)).inv (b.g (B.y x')).inv :=
    a.mat_inv pos (h.metric_adm hx).inv (h.metric_adm hx').inv
  have c : Link R ‖x - x'‖ (cap (B.J x) ((b.g (B.y x)).inv.mv dtCov))
      (cap (B.J x') ((b.g (B.y x')).inv.mv dtCov)) := by
    apply Link.cols; intro j; cases j using Fin.cases with
    | zero => exact ai.mv (Link.refl (.const dtCov))
    | succ j => simp only [cap₁]; exact h.col_link hx hx' .self_norm _
  exact ((a.det.abs.sqrt (by simpa only [abs_pos] using pos)
    (h.det_lower hx) (h.det_lower hx')).mul c.det.abs).diff

end Box

/-! ## Converting momentum; angles and scaling -/

section Tangency

public theorem tangent_low (hx : Optical b B x) (p : ℋ (X 3)) :
    R.g.Dom (B.tangent x p) ‖p‖ := /-impl-/ by
  evrw [(h.point hx).mono (fun a => a.t_rows p),
    ← (h.point hx).mono (fun a => Ray.mv_vel a.temp 0 p)]
  simpa using (h.rows_bd hx).mv ((h.metric_adm hx).bd.mv ((h.metric_adm hx).vel p))

public theorem tangent_smul (hx : Optical b B x) (p : ℋ (X 3)) {a : ℋ ℝ} (ha : Ev (0 ≤ a)) :
    Ev (B.tangent x (a • p) = a • B.tangent x p) := /-impl-/ by
  evt [h.point hx, ha] with v ha; exact v.t_smul _ ha

/-- Forward conversion needs only tangential columns of the Jacobian. -/
public theorem tangent_lip (hx : Optical b B x) (hx' : Optical b B x') (p p' : ℋ (X 3)) :
    R.g.Dom (B.tangent x p - B.tangent x' p') (‖p - p'‖ + ‖p‖ * ‖x - x'‖) := /-impl-/ by
  by_cases hd : R.g.Dom p ‖p - p'‖
  · dominance only [hd, h.tangent_low hx p, h.tangent_low hx' p']
  -- p' comparable to p; renormalize by |p|.
  let a : ℋ ℝ := ‖p‖⁻¹
  have ha : Ev (0 ≤ a) := Ev.all (inv_nonneg.mpr (norm_nonneg _))

  have ht : R.g.Dom (B.tangent x (a • p) - B.tangent x' (a • p'))
      (a * (‖p - p'‖ + ‖p‖ * ‖x - x'‖)) := by
    unfold a
    apply h.tangent_link hx hx'
    · dominance only [hd]
    · dominance only [hd]
    · dominance only [hd]
    · simp only [← smul_sub]; dominance only
  evrw [h.tangent_smul hx p ha, h.tangent_smul hx' p' ha] at ht
  simp only [← smul_sub, a] at ht
  dominance only [hd, ht]

/-- The component pairing with the generator. On unit cylinder
frequencies, minus this pairing is comparable to squared angle. -/
public theorem tangent_angle (hx : Optical b B x) (p : ℋ (X 3)) :
    Ev (B.tangent x p 0 ≤ 0) ∧
    R.g.Dom (B.tangent x p 0) (B.angle x p ^ 2 * ‖p‖) ∧
    R.g.Dom (B.angle x p ^ 2 * ‖p‖) (B.tangent x p 0) := /-impl-/ by
  refine ⟨(h.point hx).mono (fun a => a.tau_sign _), ?_⟩
  by_cases hp : Ev (p = 0)
  · evrw [hp, (h.point hx).mono (fun a => a.t_zero)]
    simp only [Pi.zero_apply, norm_zero, mul_zero, and_self]
    dominance only
  have hn : Ev (0 < len p) := (Ev.not_iff.mpr hp).mono (fun a => len_pos.mpr a)
  let v : ℋ (X 3) := (len p)⁻¹ • p
  have one : Ev (len v = 1) := hn.mono len_unit
  have gap := (h.metric_adm hx).ham_gap (one.and (h.gen_low hx).2)
  have val : Ev ((len p)⁻¹ * B.tangent x p 0 =
      -(Ray.ham (b.g (B.y x)) 0 v - Ray.speed (b.g (B.y x)) 0 (B.genDir x) ⬝ᵥ v)) := by
    evt [h.point hx, hn] with a hn
    rw [← a.tau_gap]; unfold v; rw [a.t_smul _ (inv_pos.mpr hn).le]; rfl
  unfold Box.angle
  have up : R.g.Dom (len p) ‖p‖ := Gauge.Dom.self_norm.len
  have lo : R.g.Dom p (len p) := .of_len .refl
  constructor <;> dominance! only [val, gap.1, gap.2, up, lo, hn]

public theorem tangent_untangent (hx : Optical b B x) (hξ : Ev (ξ 0 < 0)) :
    Ev (B.tangent x (B.untangent x ξ) = ξ) := /-impl-/ by
  evt [h.point hx, hξ] with v hn; exact v.right hn

public theorem untangent_tangent (hx : Optical b B x) (hp : Ev (B.tangent x p 0 < 0)) :
    Ev (B.untangent x (B.tangent x p) = p) := /-impl-/ by
  evt [h.point hx, hp] with v hn; exact v.left hn

public theorem untangent_low (hx : Optical b B x) (hξ : Ev (ξ 0 < 0)) :
    R.g.Dom (B.untangent x ξ) (‖ξ‖ ^ 2 / ξ 0) := /-impl-/ by
  have c : R.g.Dom (ξ 0) ‖ξ‖ := Gauge.Dom.self_norm.coord 0
  have u : R.g.Dom ξ (‖ξ‖ ^ 2 / ξ 0) := by dominance! only [c, hξ.mono (fun h => h.ne)]
  have k : R.g.Dom (X.cons 0 ξ) ‖ξ‖ := .cons (by dominance only) .self_norm
  have n : R.g.Dom (B.normal x ξ) (‖ξ‖ ^ 2 / ξ 0) := by
    evrw [(h.point hx).mono (fun a => a.normal ξ)]
    dominance! only [(h.metric_inv hx).bil k k, h.lapse hx]
  simpa only [one_mul, Box.untangent] using! ((h.inv_bd hx).tp.mv (n.cons u)).tail

public theorem traceBack_smul (hs : Ev (s ∈ b.I))
    (hx : Optical b B x) (hξ : Ev (ξ 0 < 0))
    {a : ℋ ℝ} (ha : Ev (0 < a)) :
    Ev (B.traceBack b.g s x (a • ξ) = Ray.dil a (B.traceBack b.g s x ξ)) := /-impl-/ by
  have ne : Ev (B.untangent x ξ ≠ 0) := by
    evt [h.point hx, hξ] with a hn
    intro e
    have t := a.right hn
    rw [e, a.t_zero] at t
    exact hn.ne' (congrFun t 0)
  have f := h.flows hx.core.1 hs (z := (X.tail (B.y x), B.untangent x ξ)) hx.core.2 ne
  evt [f, h.point hx, hξ, ha] with f v hn ha
  rw [Box.traceBack, v.ut_smul hn ha]; exact f.flow_dil ha

end Tangency

/-! ## Following a ray in optical coordinates -/

section Ray
variable (hs : Ev (s ∈ b.I)) (hz : Near b z.1) (hp : Ev (z.2 ≠ 0))
include hs hz hp

public theorem ray_optical (ht : Ev (t ∈ b.I)) :
    Optical b B (B.ray b.g s z t) ∧ Ev (B.y (B.ray b.g s z t) = endpt b.g s z t) := /-impl-/
  h.inv_optical (h.endpt_core hs ht hz hp)

-- begin internal

def tang (b : Slab) (B : Box) (s : ℝ) (z : Ray.Phase 3) (t : ℝ) : X 3 :=
  B.tangent (B.ray b.g s z t) (Ray.flow b.g 0 s t z).2

def U (b : Slab) (B : Box) (s : ℝ) (z : Ray.Phase 3) (t : ℝ) : ℝ :=
  B.ray b.g s z t 0

lemma U_deriv (ht : Ev (t ∈ b.I)) :
    Ev ((DifferentiableAt ℝ (U b B s z) t ∧ 0 ≤ deriv (U b B s z) t) ∧
      deriv (U b B s z) t =
        (vel b.g s z.2 (endpt b.g s z t) 0)⁻¹ *
          (-(B.L (B.ray b.g s z t) 0) * tang b B s z t 0)) := by
  have e := h.endpt_core hs ht hz hp
  obtain ⟨hx, y⟩ := h.ray_optical hs hz hp ht
  have a := h.point hx
  evrw [y] at a
  evt [a, y, h.deriv_endpt hs ht hz hp, h.toShort.valid hs e hp, h.cov_endpt hs ht hz hp]
    with a y hd v k
  have patch : endpt b.g s z t ∈ B.patch := ⟨_, a.dom, y⟩
  have d := ((a.good.smooth_inv _ patch).diff le_top).hasFDerivAt
  have j : StableAttractors.jac B.inv (endpt b.g s z t) = (B.J (B.ray b.g s z t)).inv := a.good.jac_inv patch
  suffices e : HasDerivAt (U b B s z) ((vel b.g s z.2 (endpt b.g s z t) 0)⁻¹ *
      (-B.L (B.ray b.g s z t) 0 * tang b B s z t 0)) t by
    rw [e.deriv]
    exact ⟨⟨e.differentiableAt, mul_nonneg (inv_nonneg.mpr v.future.le)
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr a.pos.le) (a.tau_sign _))⟩, rfl⟩
  have q := hasDerivAt_pi.mp (d.comp_hasDerivAt t hd) 0
  rw [map_smul, ← jac_mv, j, Pi.smul_apply, smul_eq_mul, vel, a.dU] at q
  rw [tang, a.tau, ← k]
  exact q

lemma U_mono : Ev ((∀ t ∈ b.I, DifferentiableAt ℝ (U b B s z) t) ∧
    MonotoneOn (U b B s z) b.I) := by
  have q : Ev (∀ t ∈ b.I, DifferentiableAt ℝ (U b B s z) t ∧ 0 ≤ deriv (U b B s z) t) :=
    Ev.forall_imp.mpr fun t ht => (h.U_deriv hs hz hp ht).mono fun p => p.1
  evt [q, h.interval] with q i
  exact ⟨fun t ht => (q t ht).1, monotoneOn_of_deriv_nonneg i.convex
    (fun t ht => (q t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (q t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (q t (interior_subset ht)).2)⟩

-- end internal

public theorem ray_move (ht : Ev (t ∈ b.I)) (ht' : Ev (t' ∈ b.I)) :
    R.g.Dom (B.ray b.g s z t - B.ray b.g s z t') (t - t') := /-impl-/ by
  have n := (h.endpt_core hs ht' hz hp).2
  have ne := h.flow_ne hs ht' hz hp
  have e := ((h.flows hs ht' hz hp).and (h.flows ht' ht n ne)).mono fun p => p.1.flow_trans p.2
  have c := (h.flow_move ht' ht n ne).1
  evrw [e] at c
  have c₀ : Close R (t - t') t t' := by dominance only
  exact (h.inv_lip (h.zone (h.endpt_core hs ht hz hp)) (h.zone (h.endpt_core hs ht' hz hp))).trans
    (c₀.cons c).norm

/-- Height nondecreasing along ray (future sign, no transversality hypothesis). -/
public theorem ray_mono :
    Ev (MonotoneOn (fun t => B.ray b.g s z t 0) b.I) := /-impl-/
  (h.U_mono hs hz hp).mono fun q => q.2

public theorem lands_smul (hx : Optical b B x) (hl : Ev (B.Lands b.g s z x ξ))
    {a : ℋ ℝ} (ha : Ev (0 < a)) :
    Ev (B.Lands b.g s (Ray.dil a z) x (a • ξ)) := /-impl-/ by
  evt [h.flows hs hx.core.1 hz hp, h.point hx, hl, ha] with f v l ha
  refine ⟨(endpt_dil f ha).trans l.1, ?_⟩
  rw [f.flow_dil ha, ← l.2]
  exact v.t_smul _ ha.le

end Ray

/-! ## Transverse regime -/

section Transverse
variable (hk : Ev (R.val ≤ K.val))
include hk

/-- Above a slab point with room in time,
the optical box contains a full neighborhood. -/
public theorem optical_near (hx : Optical b B x) (hr : Room K b (B.y x 0))
    (hd : ¬ K.Lo 0 (x' - x)) :
    Optical b B x' ∧ Room K b (B.y x' 0) := /-impl-/ by
  -- A small cylinder neighborhood in the patch. Its preimage
  -- traps a full optical neighborhood by continuation.
  let C : ℋ (Set (X 4)) := Metric.closedBall (B.y x) (√‖x' - x‖ + K.val⁻¹)
  have cs : Ev (∀ z ∈ C, z ∈ B.patch) := by
    apply Ev.forall_imp.mpr; intro z hz
    simp only [C, Metric.mem_closedBall, dist_eq_norm] at hz
    exact h.patch (h.zone (h.room_core hx.core hr (x' := z) (by dominance only [hd, hz])).1)
  have m : Ev (∀ z ∈ Metric.closedBall x ‖x' - x‖ ∩ B.dom, B.y z ∈ C) := by
    apply Ev.forall_imp.mpr; intro z hz
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, C, dist_eq_norm] at hz ⊢
    obtain ⟨d, a⟩ := Ev.and_iff.mp hz
    dominance only [hd, d, (of_le hk).dom (h.y_lip a hx.dom)]
  have mem : Ev (x' ∈ B.dom) := by
    evt [h.valid, hx.dom, cs, m] with v d cs m
    exact chart_open v d (norm_nonneg (x' - x)) (isCompact_closedBall _ _)
      (fun z => cs z) (fun z => m z) (by simp [dist_eq_norm])
  have q := h.room_core hx.core hr (x' := B.y x')
    (by dominance only [hd, (of_le hk).dom (h.y_lip mem hx.dom)])
  exact ⟨⟨mem, q.1⟩, q.2⟩

public theorem untangent_mag (ho : Output K b B x ξ) :
    K.Mag 0 (B.untangent x ξ) := /-impl-/ by
  have lo := (of_le hk).dom (h.tangent_low ho.toOptical (B.untangent x ξ))
  evrw [h.tangent_untangent ho.toOptical ho.neg] at lo
  dominance! only [ho.bd, ho.lo, lo.coord 0,
    (of_le hk).dom (h.untangent_low ho.toOptical ho.neg)]

-- begin internal

lemma close_y (hx : Optical b B x) (hx' : Optical b B x') (hd : Close K d x x') :
    Close K d (B.y x) (B.y x') :=
  ((of_le hk).dom (h.y_lip hx.dom hx'.dom)).trans hd.norm

lemma output_of_lo (hx : Optical b B x) (hp : K.Mag 0 p) (hl : K.Lo 0 (B.tangent x p 0)) :
    Output K b B x (B.tangent x p) := by
  refine ⟨hx, by dominance only [(of_le hk).dom (h.tangent_low hx p), hp], ?_, hl⟩
  evt [(h.tangent_angle hx p).1, hl.ne_zero] with le ne; exact le.lt_of_ne ne

lemma untangent_fixed (ho : Output K b B x ξ) (ho' : Output K b B x ξ')
    (hd : Close K d ξ ξ') :
    Close K d (B.untangent x ξ) (B.untangent x ξ') := by
  have hx := ho.toOptical
  have w : Link K d ξ ξ' :=
    .pair (Bd.zero_iff.mp ho.bd) (Bd.zero_iff.mp ho'.bd) hd
  have l := (of_le hk).mag (h.lapse hx)
  have n : Link K d (B.normal x ξ) (B.normal x ξ') := by
    evrw [(h.point hx).mono (fun a => a.normal ξ), (h.point hx).mono (fun a => a.normal ξ')]
    simp only [div_eq_mul_inv]
    exact ((Link.refl ((of_le hk).dom (h.metric_inv hx))).bil ((Link.refl (.const 0)).cons w)).mul
      (((Link.refl (by dominance only [l])).mul (w.apply 0)).inv
        (by dominance only [ho.lo, l]) (by dominance only [ho'.lo, l]))
  exact (((Link.refl ((of_le hk).dom (h.inv_bd hx)).tp).mv (n.cons w)).clm (X.tailL 3)).diff

lemma close_tangent (hx : Optical b B x) (hx' : Optical b B x') (hp : K.Mag 0 p)
    (hd : Close K d x x') (he : Close K d p p') :
    Close K d (B.tangent x p) (B.tangent x' p') := by
  dominance only [(of_le hk).dom (h.tangent_lip hx hx' p p'), hp, hd, he]

lemma close_untangent (ho : Output K b B x ξ) (ho' : Output K b B x' ξ')
    (hd : Close K d x x') (he : Close K d ξ ξ') :
    Close K d (B.untangent x ξ) (B.untangent x' ξ') := by
  have ha := h.untangent_mag hk ho
  by_cases hd' : K.Lo 0 d
  · dominance only [ha, h.untangent_mag hk ho', hd']
  -- Compare both at the second event. Forward Lips tells us the same p still has
  -- transverse landing polarity there.
  have c := h.close_tangent hk ho.toOptical ho'.toOptical ha hd .rfl
  evrw [h.tangent_untangent ho.toOptical ho.neg] at c
  have h₁ := h.output_of_lo hk ho'.toOptical ha ((c.coord 0).lo hd' ho.lo)
  evrw [← h.untangent_tangent ho'.toOptical h₁.neg]
  exact h.untangent_fixed hk h₁ ho' (c.symm.tri he)

-- end internal

public theorem output_tangent_iff (hx : Optical b B x) (hp : K.Mag 0 p) :
    Output K b B x (B.tangent x p) ↔ K.Lo 0 (B.angle x p) := /-impl-/ by
  obtain ⟨_, a, b⟩ := h.tangent_angle hx p
  exact ⟨fun h => by dominance only [hp, (of_le hk).dom a, h.lo],
    fun lo => h.output_of_lo hk hx hp (by dominance only [hp, (of_le hk).dom b, lo])⟩

/-- For the inverse Lipschitz bound, we can't directly use two-point
estimates on the whole formula because the possibly bad derivative
(normal-normal) could appear. See `close_untangent`. -/
public theorem untangent_lip (ho : Output K b B x ξ) (ho' : Output K b B x' ξ') :
    K.g.Dom (B.untangent x ξ - B.untangent x' ξ') ‖(x, ξ) - (x', ξ')‖ := /-impl-/ by
  have c := Close.self K (x, ξ) (x', ξ')
  exact h.close_untangent hk ho ho' c.fst c.snd

/-! ## Constructing landings -/

-- begin internal

section
variable (hs : Ev (s ∈ b.I)) (hz : Input K b z) (ht : Ev (t ∈ b.I))
include hs hz ht

lemma travel : Input K b (Ray.flow b.g 0 s t z) :=
  ⟨(h.endpt_core hs ht hz.near hz.ne).2, h.flow_mag hs hk ht hz.near hz.mag⟩

omit hk in
lemma optical : Optical b B (B.ray b.g s z t) :=
  (h.ray_optical hs hz.near hz.ne ht).1

lemma close_flow (hs' : Ev (s' ∈ b.I)) (hz' : Input K b z') (ht' : Ev (t' ∈ b.I))
    (cs : Close K d s s') (cz : Close K d z z') (ct : Close K d t t') :
    Close K d (Ray.flow b.g 0 s t z) (Ray.flow b.g 0 s' t' z') :=
  (h.flow_lip hk (q := (s, t, z)) (q' := (s', t', z')) ⟨hs, ht, hz.near, hz.mag⟩
    ⟨hs', ht', hz'.near, hz'.mag⟩).trans (cs.pair (ct.pair cz)).norm

lemma close_ray (hz' : Input K b z') (ht' : Ev (t' ∈ b.I))
    (cz : Close K d z z') (ct : Close K d t t') :
    Close K d (B.ray b.g s z t) (B.ray b.g s z' t') ∧
    Close K d (tang b B s z t) (tang b B s z' t') := by
  have e := h.zone (h.endpt_core hs ht hz.near hz.ne)
  have e' := h.zone (h.endpt_core hs ht' hz'.near hz'.ne)
  have f := h.close_flow hk hs hz ht hs hz' ht' .rfl cz ct
  have v := ((of_le hk).dom (h.inv_lip e e')).trans (ct.cons f.fst).norm
  exact ⟨v, h.close_tangent hk (h.optical hs hz ht) (h.optical hs hz' ht')
    (h.travel hk hs hz ht).mag v f.snd⟩

lemma lands_ray (lo : K.Lo 0 (tang b B s z t 0)) :
    Landing K b B s z (B.ray b.g s z t) (tang b B s z t) := by
  obtain ⟨hx, y⟩ := h.ray_optical hs hz.near hz.ne ht
  refine ⟨hs, hz, h.output_of_lo hk hx (h.travel hk hs hz ht).mag lo, ?_⟩
  evt [y] with y
  rw [Box.Lands, y]; exact ⟨rfl, rfl⟩

end

lemma retrace (ho : Output K b B x ξ) :
    Input K b (X.tail (B.y x), B.untangent x ξ) :=
  ⟨ho.core.2, h.untangent_mag hk ho⟩

-- end internal

public theorem ray_lip (hs : Ev (s ∈ b.I)) (hz : Input K b z) (hz' : Input K b z')
    (ht : Ev (t ∈ b.I)) (ht' : Ev (t' ∈ b.I)) :
    K.g.Dom (B.ray b.g s z t - B.ray b.g s z' t') ‖(z, t) - (z', t')‖ := /-impl-/ by
  have c := Close.self K (z, t) (z', t')
  exact (h.close_ray hk hs hz ht hz' ht' c.fst c.snd).1

/-- From output data: convert momentum and just trace back. -/
public theorem landing_back (hs : Ev (s ∈ b.I)) (ho : Output K b B x ξ) :
    Landing K b B s (B.traceBack b.g s x ξ) x ξ := /-impl-/ by
  have hz := h.retrace hk ho
  refine ⟨hs, h.travel hk ho.core.1 hz hs, ho, ?_⟩
  evt [h.flows ho.core.1 hs hz.near hz.ne, h.tangent_untangent ho.toOptical ho.neg] with f e
  rw [Box.Lands, Box.traceBack, endpt, f.flow_symm]
  exact ⟨X.cons_tail _, e⟩

/-- From an input ray, with transverse angle at the section reached. -/
public theorem landing_ray (hs : Ev (s ∈ b.I)) (hz : Input K b z) (ht : Ev (t ∈ b.I))
    (ha : K.Lo 0 (B.angle (B.ray b.g s z t) (Ray.flow b.g 0 s t z).2)) :
    Landing K b B s z (B.ray b.g s z t)
      (B.tangent (B.ray b.g s z t) (Ray.flow b.g 0 s t z).2) := /-impl-/
  h.lands_ray hk hs hz ht
    ((h.output_tangent_iff hk (h.optical hs hz ht) (h.travel hk hs hz ht).mag).mpr ha).lo

/-! ## Landings: span, Lipschitz and stability -/

variable (hl : Landing K b B s z x ξ)
include hl

-- begin internal

omit hk in
lemma ray_at : Ev (B.ray b.g s z (B.y x 0) = x ∧ tang b B s z (B.y x 0) = ξ) := by
  evt [h.valid, hl.output.dom, hl.lands] with v hx l
  rw [tang, Box.ray, l.1, v.inv_y hx]
  exact ⟨rfl, l.2⟩

omit hk in
lemma here : Ev (B.ray b.g s z (B.y x 0) = x) := (h.ray_at hl).mono fun q => q.1

omit hk in
lemma mom : Ev (tang b B s z (B.y x 0) = ξ) := (h.ray_at hl).mono fun q => q.2

lemma land_near (hz' : Input K b z') (ht : Ev (t ∈ b.I))
    (cz : Close K d z z') (ct : Close K d (B.y x 0) t) (hd : ¬ K.Lo 0 d) :
    Landing K b B s z' (B.ray b.g s z' t) (tang b B s z' t) := by
  apply h.lands_ray hk hl.time hz' ht
  apply ((h.close_ray hk hl.time hl.input hl.when hz' ht cz ct).2.coord 0).lo hd
  evrw [h.mom hl]; exact hl.output.lo

-- end internal

set_option linter.unusedSectionVars false in -- keep hk (uniform API)
/-- The input is uniquely determined. -/
public theorem back_eq : Ev (B.traceBack b.g s x ξ = z) := /-impl-/ by
  evt [h.flows hl.time hl.when hl.input.near hl.input.ne,
    h.point hl.output.toOptical, hl.lands, hl.output.neg] with f a l hn
  have space : X.tail (B.y x) = (Ray.flow b.g 0 s (B.y x 0) z).1 := congrArg X.tail l.1.symm
  rw [← l.2] at hn
  rw [Box.traceBack, space, ← l.2, a.left hn]
  exact f.flow_symm

public theorem angle_lo :
    K.Lo 0 (B.angle x (Ray.flow b.g 0 s (B.y x 0) z).2) := /-impl-/ by
  apply (h.output_tangent_iff hk hl.output.toOptical
    (h.travel hk hl.time hl.input hl.when).mag).mp
  evrw [hl.lands.mono (fun l => l.2)]
  exact hl.output

/-- The section height along a ray controls cylinder time, for
differences based at a landing. Use a monotonicity argument to reduce
to a local derivative lower bound (see `base_span`); the latter follows
from the derivative formula and stable transversality. -/
public theorem span (ht : Ev (t ∈ b.I)) :
    K.g.Dom (t - B.y x 0) (B.ray b.g s z t 0 - x 0) := /-impl-/ by
  have e : Ev (U b B s z (B.y x 0) = x 0) := (h.here hl).mono fun a => congrFun a 0
  evrw [← e]
  apply base_span h.interval (h.U_mono hl.time hl.input.near hl.input.ne)
    hl.when ht ((of_le hk).dom (by dominance only [h.dur_bd hl.when ht]))
  intro u hu hd
  have c : Close K (u - B.y x 0) u (B.y x 0) := by dominance only
  have land := h.land_near hk hl hl.input hu .rfl c.symm hd
  have l := (of_le hk).mag (h.lapse land.output.toOptical)
  have v := h.vel_mag hl.time hk (h.endpt_core hl.time hu hl.input.near hl.input.ne) hl.input.mag
  evrw [(h.U_deriv hl.time hl.input.near hl.input.ne hu).mono (fun a => a.2)]
  dominance! only [land.output.lo, l, v]

/-- Lipschitz bound: landing from input and section height. -/
public theorem lip (hl' : Landing K b B s z' x' ξ') :
    K.g.Dom ((x, ξ) - (x', ξ')) ‖(z, x 0) - (z', x' 0)‖ := /-impl-/ by
  have c := Close.self K (z, x 0) (z', x' 0)
  have ct : Close K ‖(z, x 0) - (z', x' 0)‖ (B.y x 0) (B.y x' 0) := by
    -- Compare both rays at the second landing time, then use the span
    -- inequality from the first landing.
    have cr := (h.close_ray hk hl.time hl.input hl'.when hl'.input hl'.when c.fst .rfl).1
    evrw [h.here hl'] at cr
    exact Close.symm ((h.span hk hl hl'.when).trans ((cr.coord 0).tri c.snd.symm))
  have q := h.close_ray hk hl.time hl.input hl.when hl'.input hl'.when c.fst ct
  evrw [h.here hl, h.here hl', h.mom hl, h.mom hl'] at q
  exact q.1.pair q.2

/-- Inverse Lipschitz bound (by tracing back). -/
public theorem lip_inv (hl' : Landing K b B s z' x' ξ') :
    K.g.Dom (z - z') ‖(x, ξ) - (x', ξ')‖ := /-impl-/ by
  have c := Close.self K (x, ξ) (x', ξ')
  have cy := h.close_y hk hl.output.toOptical hl'.output.toOptical c.fst
  evrw [← h.back_eq hk hl, ← h.back_eq hk hl']
  exact h.close_flow hk hl.when (h.retrace hk hl.output) hl.time hl'.when (h.retrace hk hl'.output)
    hl'.time (cy.coord 0) (cy.tail.pair (h.close_untangent hk hl.output hl'.output c.fst c.snd)) .rfl

-- begin internal

lemma adjust (hr : Room K b (B.y x 0)) {u : ℋ ℝ} (hu : ¬ K.Lo 0 (u - x 0)) :
    ∃ (x' : ℋ (X 4)) (ξ' : ℋ (X 3)), Landing K b B s z x' ξ' ∧ Ev (x' 0 = u) := by
  have e : Ev (U b B s z (B.y x 0) = x 0) := (h.here hl).mono fun a => congrFun a 0
  evrw [← e] at hu
  obtain ⟨t, ht, v, d⟩ := near_ivt hr (h.U_mono hl.time hl.input.near hl.input.ne)
    (fun _ ht => by evrw [e]; exact h.span hk hl ht) hu
  have ct : Close K (t - B.y x 0) t (B.y x 0) := by dominance only
  exact ⟨_, _, h.land_near hk hl hl.input ht .rfl ct.symm d, v⟩

-- end internal

/-- With room in time, any small perturbation of input
and section height still admits a landing. -/
public theorem perturb (hr : Room K b (B.y x 0)) {u : ℋ ℝ}
    (hd : ¬ K.Lo 0 (z' - z)) (hu : ¬ K.Lo 0 (u - x 0)) :
    ∃ (x' : ℋ (X 4)) (ξ' : ℋ (X 3)),
      Landing K b B s z' x' ξ' ∧ Ev (x' 0 = u) := /-impl-/ by
  have c := Close.self K z' z
  have d : ¬ K.Lo 0 ‖z' - z‖ := by dominance only [hd]
  have hz' : Input K b z' :=
    ⟨h.room_near hr hl.input.near (c.fst.tiny d), c.snd.symm.mag d hl.input.mag⟩
  -- First perturb only the ray (keeping cylinder landing time),
  -- then adjust time on the new ray.
  have land := h.land_near hk hl hz' hl.when c.symm .rfl d
  apply h.adjust hk land
  · evrw [(h.ray_optical hl.time hz'.near hz'.ne hl.when).2]
    exact hr
  have cr := (h.close_ray hk hl.time hl.input hl.when hz' hl.when c.symm .rfl).1
  evrw [h.here hl] at cr
  have diff := (cr.coord 0).tiny d
  evrw [← Ev.all (sub_add_sub_cancel u (x 0) (B.ray b.g s z' (B.y x 0) 0))]
  dominance only [diff, hu]

/-- Reach nearby mixed points, not just nearby input. -/
public theorem perturb_mixed (hr : Room K b (B.y x 0))
    (hd : ¬ K.Lo 0 ((x, z.2) - (x', p))) :
    Room K b (B.y x' 0) ∧
    ∃ y ξ' : ℋ (X 3), Landing K b B s (y, p) x' ξ' := /-impl-/ by
  have c := Close.self K (x, z.2) (x', p)
  have cx := c.fst
  have cp := c.snd
  have hd : ¬ K.Lo 0 ‖(x, z.2) - (x', p)‖ := by dominance only [hd]
  have hx := hl.output.toOptical
  obtain ⟨hx', r⟩ := h.optical_near hk hx hr (cx.symm.tiny hd)
  have cy := h.close_y hk hx hx' cx
  have hp := cp.mag hd hl.input.mag
  have ne : Ev (p ≠ 0) := hp.lo.ne_zero
  -- Take the seam foot for the new mixed point. This gives a nearby
  -- input, hence a landing at the relevant time.
  have c := (h.foot_lip hl.time hk (q := (B.y x, z.2)) (q' := (B.y x', p))
    ⟨hx.core, hl.input.mag⟩ ⟨hx'.core, hp⟩).trans (cy.pair cp).norm
  have f := h.foot_endpt hl.time hl.when hl.input.near hl.input.ne
  evrw [hl.lands.mono (fun l => l.1)] at f
  evrw [f] at c
  have i : Input K b (foot b.g s (B.y x', p), p) :=
    ⟨h.foot_near hl.time hx'.core ne, hp⟩
  have l := h.land_near hk hl i hx'.core.1 (Close.pair c cp) (cy.coord 0) hd
  unfold Box.ray at l
  evrw [(h.toShort.valid hl.time hx'.core ne).mono (fun v => v.event),
    (h.point hx').mono (fun a => a.good.inv_y a.dom)] at l
  exact ⟨r, _, _, l⟩

end Transverse

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Section
