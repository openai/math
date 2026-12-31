module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcBearings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Lift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Event.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.OfficeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Regular short crossings

For a short macro crossing, we read out tracking and covering information
from the optical chart. A saturation in a finer scale, as in
`Fourth.Macro.ClockAPI`, lets us choose a common aperture for any ruling
and time of given clearance. Thus simple plane initial fronts give the
deterministic chart supply.

* Generator momenta are multiples of new-coordinate minus-dU (up to
  spatial restriction). For transfer between host and actual chart
  we only need comparison of Jacobians and their inverses, not of
  phase flows.
* Secant bounds for both charts, hence spacetime coverage (`Chords`).
* `Brief`: feeding loom results into the office, and reading off
  crossing data. For active looms (`Lit`) this includes generator
  direction tracking by matching.
* Macro looms: the short plane fronts.
* A factory for macro crossings; choosing the aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Event

set_option autoImplicit false

noncomputable section

open scoped Accelerate EstAuto
open Ep (K shutter)
open Front Gauge Ray Set Filter Topology X

lemma bridge {E : Type} [NormedAddCommGroup E] {G : Gauge} {x y z : ℋ E} {r : ℋ ℝ}
    (a : G.Dom (x-y) r) (b : G.Dom (y-z) r) : G.Dom (x-z) r :=
  (a.add b).congr (.all (sub_add_sub_cancel ..))

/-! ## Tracking generator directions -/

def hat (x : X 3) := (len x)⁻¹ • x

lemma hat_smul (x : X 3) {c : ℝ} (hc : 0 < c) : hat (c • x) = hat x := by
  rw [hat, len_smul, abs_of_pos hc, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne',
    mul_one]; rfl

lemma tuned_lo {G : Gauge} {z : ℋ (Phase 3)} (h : Tune z) :
    G.Dom (1 : ℋ ℝ) ‖z.2‖ :=
  h.lo.of_ordinary.trans Dom.self_norm.len

/- A negative sign is crucial here. -/

def arrow : Mat 4 →L[ℝ] X 3 :=
  let r : Mat 4 →L[ℝ] X 4 := ContinuousLinearMap.proj 0
  let t : X 4 →L[ℝ] X 3 := ContinuousLinearMap.pi fun i => .proj i.succ
  (-(t.comp r))

open Mat in
/-- The generator direction is the normalized spatial part
of the negative label conormal. -/
lemma gen_arrow {b : Box} (h : b.Valid) {x} (m : x ∈ b.dom)
    (depth : b.depth x = 1) :
    b.genDir x = hat (arrow (b.J x).inv) := by
  have a := h.L_U x m
  have e : (b.metric x).mv (b.D x) =
      (b.L x 0)⁻¹ • -axis (X 4) 0 := by
    apply mv_injective (h.det_fr x m)
    funext i
    change b.fr i x ⬝ᵥ _ = _
    rw [← bil_eq_dot, h.norm_fr i 0 x m, mv_smul, mv_neg, Pi.smul_apply,
      Pi.neg_apply, mv_axis_apply, smul_eq_mul]
    fin_cases i
    · change 0 = _ * -b.D x 0
      simp [h.D_U _ m]
    · change -1 = _ * -b.L x 0
      rw [mul_neg, inv_mul_cancel₀ a.ne']
    · change 0 = _ * -b.E 0 x 0
      simp [h.E_U _ _ m]
    · change 0 = _ * -b.E 1 x 0
      simp [h.E_U _ _ m]
  rw [Box.metric, depth, _root_.inv_one, one_smul, pull, mm_mv, mm_mv] at e
  rw [← hat_smul _ (inv_pos.mpr a)]
  apply congrArg hat
  have d : (b.J x).tp.det ≠ 0 := by simpa using h.det_J x m
  rw [Box.genP, Box.gen, ← inv_mv_mv d ((ER.tensor _ _).mv _), e, ← tp_inv, mv_smul, mv_neg]
  funext i
  change _ * -(tp _ |>.mv _) i.succ = _
  rw [mv_axis_apply]; rfl

open Mat in
lemma arrow_ray [Epoch] [Cur] {R : Region} {l : Loom} {x : X 4}
    (h : l.Wound R) (m : x ∈ l.plate 5)
    (p : l.Launch R (l.reset R x)) (d : (jac (l.q R) x).det ≠ 0) :
    (l.ray R (l.reset R x)).2 =
      (l.μ - l.recoil (l.reset R x)) • arrow (jac (l.q R) x).inv := by
  funext i
  have e := h.steering m p ((jac (l.q R) x).inv.mv (axis (X 4) i.succ))
  dsimp only at e
  rw [← jac_mv, mv_inv_mv d] at e
  have z : axis (X 4) i.succ 0 = 0 := (axis_apply ..).trans (ite_eq_right i.succ_ne_zero.symm)
  have y : X.tail (axis (X 4) i.succ) = axis (X 3) i := by
    funext j; simp [X.tail]
  rw [z, zero_smul, sub_zero, y, axis_pi i, dotProduct_single_one] at e
  rw [e]
  change _ * mv _ _ 0 = _ * -(jac (l.q R) x).inv 0 i.succ
  rw [mv_axis_apply]
  ring

/-! ## Covering -/

open Metric

lemma covers {b : Box} (h : b.Valid) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (arena : b.dom = ball 0 r)
    (lip : ∀ x ∈ b.dom, dist x 0 ≤ c * dist (b.y x) (b.y 0)) :
    closedBall (b.y 0) (r/2/c) ⊆ b.patch := by
  let S := b.y '' closedBall 0 (r/2)
  have sub : closedBall 0 (r/2) ⊆ b.dom := arena.symm ▸ closedBall_subset_ball (half_lt_self hr)
  have cl : IsClosed S := ((isCompact_closedBall ..).image_of_continuousOn
    (h.smooth_y.continuousOn.mono sub)).isClosed
  have inc : S ⊆ b.patch := image_mono sub
  intro y hy
  by_contra bad
  obtain ⟨z, hz, ⟨x, hx, rfl⟩, out⟩ := (convex_closedBall ..).isPreconnected b.patch Sᶜ h.open_patch
    cl.isOpen_compl (fun z _ => (em (z ∈ S)).imp_left (fun h => inc h))
    ⟨_, mem_closedBall_self (by positivity), 0, sub (mem_closedBall_self (by positivity)), rfl⟩
    ⟨_, hy, fun p => bad (inc p)⟩
  exact out ⟨x, (lip x hx).trans (by rw [mul_comm]; exact (le_div_iff₀ hc).mp hz), rfl⟩

section
open scoped Dominance VDom VPrice

variable [Epoch] [Ladder]

/-- Secant control on the aperture. -/
structure Chords (G : Gauge) (b : ℋ Box) (p : ℋ (X 4)) (r : ℋ ℝ) : Prop where
  valid : Ev b.Valid
  dom : Ev (b.dom = ball 0 r)
  radius : Margin r
  thin : ¬ G.Dom (1 : ℋ ℝ) r
  center : K.g.Dom (b.y 0 - p) shutter
  lip (x y : ℋ (X 4)) : Ev (x ∈ b.dom) → Ev (y ∈ b.dom) →
    G.Dom (b.y x - b.y y) ‖x - y‖ ∧ G.Dom (x - y) ‖b.y x - b.y y‖

namespace Chords
variable {G : Gauge} {b : ℋ Box} {p : ℋ (X 4)} {r : ℋ ℝ} (h : Chords G b p r)
include h

omit [Ladder] in
lemma zero : Ev (0 ∈ b.dom) := by
  evt [h.dom, h.radius.2] with m n; exact m.symm ▸ mem_ball_self n

omit [Ladder] in
lemma bounds {c : ℋ ℝ} (cp : Ev (0 < c)) (big : ¬ G.Dom c 1) :
    Ev (∀ x ∈ b.dom, ∀ y ∈ b.dom,
      dist x y ≤ c * dist (b.y x) (b.y y) ∧
      dist (b.y x) (b.y y) ≤ c * dist x y) := by
  refine evOn (fun x mx => evOn (fun y my => ?_))
  obtain ⟨a, d⟩ := h.lip x y mx my
  simp_rw [dist_eq_norm]
  exact Ev.and (by dominance) (by dominance)

lemma room : Room p b := by
  have ra := h.radius.1
  have rp := h.radius.2
  have tiny := h.thin
  let c : ℋ ℝ := r⁻¹
  let d : ℋ ℝ := r⁻¹ ^ 3
  have a : Ev (0 < c) := by unfold c; dominance
  have e : Ev (0 < d) := by unfold d; dominance
  have dist : Ev (dist (b.y 0) p ≤ r^3) := by
    simp_rw [dist_eq_norm]
    dominance only [ra, rp, h.center, shutter_tiny]
  have le : Ev (d⁻¹ + r^3 ≤ r/2/c) := by unfold c d; dominance only [rp, tiny]
  refine ⟨d, by unfold d; dominance, ?_⟩
  evt [h.valid, h.dom, rp, a, e, h.zero, h.bounds a (by unfold c; dominance),
    h.bounds e (by unfold d; dominance), dist, le] with v m hr hc hd z hc' hd' n l
  refine ⟨hd, ?_, hd'⟩
  refine (closedBall_subset_closedBall' ?_).trans
    (covers v hr hc m fun x hx => (hc' x hx _ z).1)
  rw [dist_comm] at n; linarith only [n, l]

lemma small {δ : ℋ ℝ} (pos : Ev (0 < δ)) (lo : G.Dom (1 : ℋ ℝ) δ) :
    Ev (b.patch ⊆ closedBall p (δ/2)) := by
  simp_rw [Box.patch, image_subset_iff, subset_def, mem_preimage, mem_closedBall]
  refine evOn (fun x m => ?_)
  have n : G.Dom (b.y 0 - p) r :=
    Gives.std (by dominance only [h.center, shutter_tiny, h.radius.1])
  have j : Ev (dist x 0 < r) := by evt [m, h.dom] with m e; rw [e] at m; exact m
  vdom [n, j, h.thin, (h.lip x 0 m h.zero).1, lo, pos]

end Chords

/-! ## Transferring chord estimates to the actual chart -/

variable {G : Gauge} {R : Region}

lemma pert_tiny {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℋ Deck} {f g : ℋ (X 4 → E)} {x : ℋ (X 4)}
    (h : Rated K d (K.val ^ R.soft) .d f g)
    (a : Fast d) (m : Ev (x ∈ d.dom)) :
    K.g.Dom (g x - f x) shutter := by
  obtain ⟨F, e, b⟩ := h.env
  have j := (b x m (d.Ω * x 0)).val
  have i : K.g.Dom (K.val ^ R.soft * d.ℓ) shutter := by
    have b : K.g.Dom (K.val ^ R.soft) (Ep.H.val ^ (0.1 : ℝ)) := by
      cases R <;> simp only [Region.soft, Region.mesh, Region.base] <;> dominance
    have s : K.g.Dom d.ℓ (Ep.H.val ^ (-0.7 : ℝ)) := by
      rcases Ev.or_iff.mp a.light with k | k <;> unfold Ep.waist at k <;> dominance only [k]
    dominance only [b, s]
  exact (j.trans i).congr (by evt [e, m] with e m; exact (e x m).2)

lemma perturb {d : ℋ Deck} {p : ℋ (X 4)} {r t : ℋ ℝ}
    (b : MacroBounds K d (K.val ^ R.soft) t) (valid : Ev d.Valid)
    (a : Fast d)
    (h : Chords G d.host p r)
    (near : K.g.Dom (d.act.y 0 - d.host.y 0) shutter) :
    Chords G d.act p r where
  valid := valid.mono fun v => v.act
  dom := by evt [valid, h.dom] with v m; exact v.same.symm.trans m
  radius := h.radius
  thin := h.thin
  center := bridge near h.center
  lip x y m n := by
    have host_mem {z : ℋ (X 4)} (hz : Ev (z ∈ d.act.dom)) : Ev (z ∈ d.host.dom) := by
      evt [valid, hz] with v hz; exact v.same.symm ▸ hz
    obtain ⟨m₁, m₂⟩ := h.lip x y (host_mem m) (host_mem n)
    -- Compare increments via MVT on the error map
    have err : K.g.Dom ((d.act.y x - d.act.y y) - (d.host.y x - d.host.y y))
        (shutter * ‖x-y‖) := by
      refine (dom_segment (f := d.act.y - d.host.y) ?_).congr
        (.all (sub_sub_sub_comm ..))
      intro z mz
      have j : Ev (z ∈ d.dom) := by
        evt [m, n, mz, valid] with m n z v; exact v.convex.segment_subset n m z
      have dif : Ev (DifferentiableAt ℝ d.act.y z ∧ DifferentiableAt ℝ d.host.y z) := by
        evt [valid, j, host_mem j] with v m n
        exact ⟨(v.act.smooth_y _ m).diff le_top, (v.host.smooth_y _ n).diff le_top⟩
      refine ⟨dif.mono (fun f => f.1.sub f.2), fun i => ?_⟩
      let c : Mat 4 →L[ℝ] X 4 := ContinuousLinearMap.pi fun k =>
        (ContinuousLinearMap.proj i : X 4 →L[ℝ] ℝ).comp (.proj k)
      exact ((pert_tiny b.jac a j).clm c).congr (by
        evt [dif] with f
        exact (pd_sub i f.1 f.2).symm)
    have little : G.Dom ((d.act.y x - d.act.y y) - (d.host.y x - d.host.y y)) (r * ‖x-y‖) :=
      Gives.std (by dominance only [err, h.radius.1, shutter_tiny])
    constructor <;> vdom [little, m₁, m₂, h.thin]

/-! ## Short readout -/

abbrev Loom.output [Cur] (l : Loom) (o : Office R .crossing) (v : Site) :=
  o.deck v (l.shape R)

variable [Engine] {o : Office R .crossing} {l : ℋ Loom} {v : ℋ Site}
  {V : ℋ (Set (X 4))}

namespace Brief
variable (h : Brief G l o v V)
include h

lemma table :
    Table K (l.output o v) (K.val ^ R.soft) (Ep.H.val ^ (10000 : ℝ)) :=
  (h.weave.honors.short rfl).table

lemma bounds (t : ℋ ℝ) (time : Ev (l.s = t)) :
    MacroBounds K (l.output o v) (K.val ^ R.soft) t := by
  apply (h.weave.honors.short rfl).macroBounds
  have e : Ev (∀ x ∈ (l.shape R).dom, l.q R x 0 = l.lag + slot x) :=
    evOn fun _ m => h.weave.clock_actual (h.weave.inDom m) (by decide)
  evt [h.weave.honors.in_place, h.lag, time, e, h.room.2] with a lag tm e p
  intro x m
  let y := (o.move v (l.shape R)).shift x
  have slot_eq : slot y = slot x := congrFun (a.line x m) 0
  have n := l.plate_mono p (by norm_num : (1 : ℝ) ≤ 3) m
  refine ⟨one_mul 1, ?_, ?_⟩
  · change l.q R x 0 = slot x + _
    rw [e x n, lag, tm, add_comm]
  · change l.q R y 0 = slot x + _
    rw [e y (a.inside x m), slot_eq, lag, tm, add_comm]

lemma crossing {δ : ℋ ℝ} (pos : Ev (0 < δ)) (wide : G.Dom (1 : ℋ ℝ) δ)
    (p : ℋ (X 4)) (t : Ev (l.s = p 0)) (near : K.g.Dom (l.q R 0 - p) shutter) :
    At R l.ρ δ p (l.output o v) := by
  have cs : Chords G (l.output o v).host p l.ρ :=
    { valid := h.table.valid.mono fun h => h.host
      dom := h.ball
      radius := h.room
      thin := h.tiny_radius
      center := near
      lip := by
        intro x y m n
        have a := h.weave.target m
        have b := h.weave.target n
        exact ⟨h.weave.diff_q a b, h.weave.lower_q a b⟩ }
  have b := h.bounds _ t
  have cs' := perturb b h.table.valid h.weave.honors.fast cs
    (h.weave.honors.close _ h.weave.zero)
  exact {
    toTable := h.table
    toFast := h.weave.honors.fast
    bounds := b
    host := by
      evt [t] with j
      rw [← j]
      exact ⟨rfl, rfl, fun _ _ => rfl⟩
    dom := h.ball
    mid := .all rfl
    small := by
      evt [cs.small pos wide, cs'.small pos wide] with x y
      exact union_subset x y
    room_host := cs.room
    room_act := cs'.room }

/-- Host generator exactly the constructed direction, actual close to it. -/
lemma directions {x : ℋ (X 4)} (mx : Ev (x ∈ (l.shape R).target)) :
    Ev ((l.output o v).host.genDir x = hat (l.ray R (l.reset R x)).2) ∧
    K.g.Dom ((l.output o v).act.genDir x - (l.output o v).host.genDir x) shutter := by
  let d : ℋ Deck := l.output o v
  let p : ℋ (X 3) := (l.ray R (l.reset R x)).2
  let n : ℋ (X 3) := arrow (d.host.J x).inv
  let a : ℋ ℝ := l.μ - l.recoil (l.reset R x)
  have y := h.weave.target mx
  have s := h.weave.land y
  have c := h.recoil s.band
  have e : Ev (p = a • n) := by
    evt [y, h.weave.wound, h.launch s, h.table.valid, mx] with m w k v j
    exact arrow_ray w m k (v.host.det_J x j)
  have ag : G.Dom a 1 := by unfold a; vdom [c, h.mu, h.tiny_radius]
  have ap : Ev (0 < a) := by unfold a; vdom [c, h.charge, h.positive, h.tiny_radius]
  have b := h.bounds _ (.all rfl)
  have xdir : Ev (d.host.genDir x = hat n ∧
      d.act.genDir x = hat (arrow (d.act.J x).inv)) := by
    evt [h.table.valid, b.normal, mx] with v b j
    exact ⟨gen_arrow v.host j (b x j).1, gen_arrow v.act j (b x j).2.1⟩
  constructor
  · evt [e, xdir, ap] with e xdir pos
    change d.host.genDir x = hat p
    rw [xdir.1, e, hat_smul n pos]
  · have k : K.g.Dom (arrow (d.act.J x).inv - n) shutter := by
      simpa using ((pert_tiny b.jac_inv h.weave.honors.fast mx).clm arrow)
    have z : G.Dom (1 : ℋ ℝ) ‖p‖ := tuned_lo (h.ray_tune s)
    have lo : G.Dom (1 : ℋ ℝ) ‖n‖ := by dominance only [z, e, ag]
    have low := h.weaken (lo.trans (Dom.of_len .refl).norm)
    exact (k.bearing_right low).congr (by
      evt [xdir] with j; exact congrArg₂ (· - ·) j.2.symm j.1.symm)

lemma dummy {δ : ℋ ℝ} (pos : Ev (0 < δ)) (wide : G.Dom (1 : ℋ ℝ) δ)
    (p : ℋ (X 4)) (t : Ev (l.s = p 0)) (dir : ℋ (X 3))
    (dn : Ev (len dir = 1)) (seed : Ev (l.axis 0 = (X.tail p, dir)))
    (d : Ev (v.dummy = true)) :
    Dummy R l.ρ δ p dir (l.output o v) := by
  have c : Ev (l.q R 0 = p) := by
    evt [h.q_zero, t, seed] with k t e
    rw [k, t, e, event]; exact X.cons_tail _
  refine ⟨h.crossing pos wide p t (Dom.zero.congr (by evt [c] with c; simp [c])),
    ?_, ?_⟩
  · evt [d, h.weave.honors.in_place] with d a
    have pan : (o.panel v (l.shape R)).act = (o.panel v (l.shape R)).host := by
      simp [Office.panel, panel, d]
    apply Frame.deck_same
    rw [Office.pack, a.identity pan, Warp.Move.pack]
    dsimp only
    rw [pan]
    rfl
  · evt [c, (h.directions h.weave.zero).1, h.ray_zero, seed, dn, d] with c k z e dn d
    refine ⟨c, ?_, ?_⟩
    · rw [k, z, e]; simp [hat, dn]
    · change v.set R _ _ = ∅
      rw [Site.set, ite_eq_left d]

end Brief

namespace Lit
variable {i : ℋ Kit.Lens} {w : ℋ Ruling} {δ r : ℋ ℝ}
  (h : Lit G l o i w δ r v) (j : Snip G l)
include h

/-- Follow the direction on the central generator. -/
lemma crest_dir {t : ℋ ℝ} (ht : Ev (t ∈ l.J)) :
    K.g.Dom (hat (l.ray R (put 0 t 0)).2 - w.dir t) shutter := by
  have m := h.hearth.center ht
  let n : ℋ (X 3) := l.μ • (v.ray 0 t).2
  have a : K.g.Dom ((l.ray R (put 0 t 0)).2 - n) shutter := (h.center_match ht).snd
  have f : K.g.Dom (hat n - w.dir t) shutter :=
    (h.live.track 0 t Clamp.zero_range (h.inside ht)).2.congr (by
      evt [h.positive] with p
      unfold n; rw [hat_smul _ p]; rfl)
  exact bridge (a.bearing_left (h.hearth.ray_tune m).lo.of_ordinary) f

include j

lemma brief : Brief G l o v (Regular.space R w δ r) :=
  ⟨j, h.pass, fun _ => h.matched⟩

lemma tracks_host : Tracks w l.s (l.output o v).host := by
  intro x mx k
  let t : ℋ ℝ := x 1 + l.s
  have b := h.brief j
  have m := b.weave.target mx
  have eq : Ev (l.reset R x = put 0 t 0) := by
    evt [b.weave.wound, b.theta, m, k] with a θ m k
    obtain ⟨u, y, s⟩ := a.slots m
    rw [θ] at s
    rw [← put_self (l.reset R x), u, y, sub_eq_iff_eq_add.mp s]
    change U x = 0 ∧ Y x = 0 at k
    rw [k.1, k.2]
    rfl
  have ht : Ev (t ∈ l.J) := by
    evt [(b.weave.land m).time, eq] with k e; rw [e, slot_put] at k; exact k
  exact ⟨(h.crest ht).congr (by
    evt [eq] with e; rw [← e]; rfl),
    (h.crest_dir ht).congr (by
      evt [eq, (b.directions mx).1] with e d; rw [← e, d])⟩

lemma tracks_act : Tracks w l.s (l.output o v).act := by
  -- Use the common domain to avoid expensive defeq comparing host and actual boxes
  intro x
  refine fun (mx : Ev (x ∈ (l.shape R).target)) k => ?_
  obtain ⟨a, d⟩ := h.tracks_host j x mx k
  have b := h.brief j
  exact ⟨bridge (b.weave.honors.close x mx) a, bridge (b.directions mx).2 d⟩

lemma real (line : Ev (w = i.ruling R)) (pos : Ev (0 < δ)) (wide : G.Dom (1 : ℋ ℝ) δ) :
    TrueCrossing R l.ρ δ w l.s (l.output o v) := by
  have b := h.brief j
  have a := b.weave.honors
  have d := h.live.site.mono fun m => m.2.1
  have near : K.g.Dom (l.q R 0 - w.pt l.s) shutter := (h.crest h.first_time).congr (by
    evt [b.reset_zero] with e; rw [← e]; rfl)
  refine {
    toAt := b.crossing pos wide _ (.all rfl) near
    registered := (registered_iff ..).mpr ⟨?_, fun e => a.transfer e rfl d⟩
    act := ?_
    around := ?_
    tracks_host := h.tracks_host j
    tracks_act := h.tracks_act j }
  · obtain ⟨n, en, k⟩ := a.pins rfl d
    refine ⟨n, ?_, k⟩
    evt [en, line, h.live.site] with en e m
    rw [e, ← m.2.2.1]; exact en
  · evt [d] with d
    refine ⟨?_, rfl, fun _ _ => rfl⟩
    exact ite_eq_right (by simp [d])
  · have le : Ev (l.ρ ≤ l.pad) := by dominance only [b.thin_radius, b.pad_pos]
    evt [le, j.short, h.times, h.live.during] with le eq tm dr
    exact subset_trans (fun t m => show t ∈ l.J from
      ⟨(sub_le_sub_left le _).trans m.1.le, m.2.le.trans (add_le_add eq.ge le)⟩)
      (subset_trans tm dr)

end Lit

/-! ## Plane sections -/

variable {δ ρ : ℋ ℝ}

section
omit [Ladder] [Engine]

section
omit [Epoch]

/-- Choose a component for a graphing direction. -/
def pivot (x : X 3) := Classical.epsilon fun i => ‖x i‖ = ‖x‖

lemma pivot_ok (x : X 3) : ‖x (pivot x)‖ = ‖x‖ :=
  Classical.epsilon_spec (p := fun i => ‖x i‖ = ‖x‖) (IsGreatest.pi_norm x).1

def slit (i : Fin 3) : X 2 →L[ℝ] X 3 :=
  ContinuousLinearMap.pi (i.insertNth (α := fun _ => X 2 →L[ℝ] ℝ) 0
    fun j => .proj j)

lemma slit_lo (i : Fin 3) (y : X 2) (c : ℝ) :
    ‖y‖ ≤ ‖slit i y - c • axis (X 3) i‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  simpa [axis_apply, i.succAbove_ne, Ne.symm (i.succAbove_ne j), slit] using
    norm_le_pi_norm (slit i y - c • axis (X 3) i) (i.succAbove j)

lemma fixed {E : Type} [Norm E] (f : Fin 3 → E) (i : ℋ (Fin 3)) : G.Dom (f i) 1 := by
  obtain ⟨j, d⟩ := Finite.exists_max (fun j => ‖f j‖)
  exact (Dom.const (f j)).mono_left (.all (d _))

/-- The section has no curvature; its launch direction is constant
along each fixed-label plane. -/
def plane (ρ s μ : ℝ) (z : ℝ → Phase 3) : Loom where
  ρ := ρ
  s := s
  e := s
  axis := z
  μ := μ
  b := axis (X 3) (pivot (z 0).2)
  wave := (slit (pivot (z 0).2)).prod 0
  clock x := U x
  lag := s
  span := 0

end

/-- Relation of the scales for the aperture ρ and clearance δ. -/
structure Common (G : Gauge) (δ ρ : ℋ ℝ) : Prop where
  pos : Ev (0 < δ)
  wide : G.Dom (1 : ℋ ℝ) δ
  radius : Margin ρ
  thin : ¬ G.Dom (1 : ℋ ℝ) (Real.sqrt ρ)
  weaken : Gives G K.g

omit [Epoch] in
lemma snip_plane (s μ : ℋ ℝ) (z : ℋ (ℝ → Phase 3)) :
    Snip G (plane ρ s μ z) :=
  ⟨.all rfl, .all rfl, .all rfl, .all rfl, fun y =>
    Dom.self_norm.mono_left (.all (slit_lo _ y _))⟩

omit [Epoch] in
lemma mantle_plane (h : Common G δ ρ) (s μ : ℋ ℝ) (z : ℋ (ℝ → Phase 3))
    (pos : Ev (0 < μ)) (lo : G.Dom (1 : ℋ ℝ) μ) (hi : G.Dom μ 1)
    (normal : Ev (len (z 0).2 = 1)) :
    Mantle G (plane ρ s μ z) := by
  have t : Tune (z 0) :=
    ⟨Dom.refl.congr (normal.mono fun e => e.symm),
      Dom.refl.congr_right (normal.mono fun e => e.symm)⟩
  exact {
    order := .all le_rfl
    compact := Dom.zero.congr (.all (sub_self s).symm)
    room := h.radius
    thin := h.thin
    weaken := h.weaken
    charge := lo
    positive := pos
    mu := hi
    b := fixed (axis (X 3)) _
    wave := fixed (fun i => (slit i).prod 0) _
    isotropic := .all (by intro _ v w; change 0 ⬝ᵥ _ = 0 ⬝ᵥ _; simp)
    perp := .all (by intro _ v; exact zero_dotProduct _)
    tune := t
    transverse := by
      refine (tuned_lo t).trans (Dom.refl.mono_left ?_)
      exact .all (by
        intro
        change |‖(z 0).2‖| ≤ |(z 0).2 ⬝ᵥ axis _ (pivot (z 0).2)|
        simpa [axis_pi] using (pivot_ok (z 0).2).ge) }

def artificial (p : X 4) (dir : X 3) (u : ℝ) := (X.tail p - u • dir, dir)

def placeholder (ρ : ℝ) (p : X 4) (dir : X 3) :=
  plane ρ (p 0) 1 (artificial p dir)

omit [Epoch] in
lemma art_low {p : ℋ (X 4)} {dir : ℋ (X 3)} (dn : Ev (len dir = 1))
    {k : ℕ∞} {u c : ℋ ℝ} (hc : G.Dom (1 : ℋ ℝ) c) :
    G.Drift k (artificial p dir) u (fun _ => c) 1 := by
  have d : G.Dom dir 1 := Dom.of_len (Dom.refl.congr (dn.mono fun m => m.symm))
  refine (Drift.sub (Drift.const (X.tail p)) (Drift.of_linear
    ((ContinuousLinearMap.id ℝ ℝ).smulRight dir) ?_)).prodMk (Drift.const dir)
  intro i
  change G.Dom ((axis ℝ i) • dir) (1 * c)
  vdom [d, hc]

omit [Epoch] in
lemma art_contact (p : X 4) (dir : X 3) (dn : len dir = 1) (u : ℝ) :
    dir ⬝ᵥ (deriv (artificial p dir) u).1 + 1 = 0 := by
  have d : HasDerivAt (artificial p dir) (-dir, 0) u := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    simpa using ((hasDerivAt_id' u).smul_const dir).const_sub (X.tail p)
  simp [d.deriv, ← len_sq_dot, dn]

end

omit [Engine] in
lemma placeholder_hearth (h : Common G δ ρ) (p : ℋ (X 4)) (dir : ℋ (X 3))
    (dn : Ev (len dir = 1)) :
    Hearth R G (placeholder ρ p dir) where
  toMantle := mantle_plane h _ _ (artificial p dir) (.all one_pos) .refl .refl dn
  regular u _ := .all (by
    intro; change ContDiffAt ℝ _ (artificial _ _) _
    unfold artificial; fun_prop)
  low _ _ := art_low dn .refl
  high _ _ := art_low dn (lit R)
  contact u _ := Scale.Negl.zero.congr (dn.mono fun d => (art_contact p dir d u).symm)

lemma Hearth.trivial_trip (h : Hearth R G l) (t : Ev (l.e = l.s))
    {x : ℋ (X 4)} (m : Sample l x) :
    G.Dom (l.pre R x - event l.s (l.axis 0)) l.pad := by
  have u : Ev (l.pre R (put 0 l.s 0) = event l.s (l.axis 0)) :=
    .all (by intro; rw [Loom.pre, Loom.ray, l.seed_center, slot_put, flow, flow_self])
  have gap : G.Dom (x - put 0 l.s 0) l.pad := by
    apply by_slots <;> simp only [map_sub, U_put, Y_put, slot_put, sub_zero]
    · dominance only [Hearth.label m.band G, h.thin_radius]
    · vdom [t, m.time.mono fun p => And.intro p.1 p.2]
    · dominance only [Hearth.side m.band G, h.thin_radius]
  vdom [u, (h.pre_diff m (h.center h.first_time)).trans gap.norm]

lemma blank_crossing (vo : Valid o) (h : Common G δ ρ)
    (d : Ev (v.active = false ∧ v.dummy = true))
    (ve : Venue o v {q | R.safeAt (δ/2) q})
    (p : ℋ (X 4)) (dir : ℋ (X 3))
    (hp : Ev (R.safeAt δ p)) (dn : Ev (len dir = 1)) :
    Dummy R ρ δ p dir ((placeholder ρ p dir).output o v) := by
  let l : ℋ Loom := placeholder ρ p dir
  have seed : Ev (l.axis 0 = (X.tail p, dir)) :=
    .all (by intro; change artificial _ _ _ = _; simp [artificial])
  have a : Hearth R G l := placeholder_hearth h p dir dn
  have b : Brief G l o v {q | R.safeAt (δ/2) q} := {
    toSnip := snip_plane (p 0) 1 (artificial p dir)
    toHearth := a
    plain := .inl rfl
    valid := vo
    venue := ve
    visits := by
      intro x m
      have k : G.Dom (l.pre R x - p) l.pad := (a.trivial_trip (.all rfl) m).congr (by
        evt [seed] with e; rw [e, event]; congr 1; exact X.cons_tail _)
      have s : Ev (δ/2 + dist (l.pre R x) p ≤ δ) := by
        vdom [k, a.thin, h.wide, h.pos]
      evt [hp, s] with hp s
      exact (closedBall_subset_closedBall' s).trans hp
    aligns := by
      intro g
      exfalso
      exact Ev.not_iff.mp (d.mono fun e => by simp [e.1]) g }
  exact b.dummy h.pos h.wide p (.all rfl) dir dn seed (d.mono fun x => x.2)

def multiplier (v : Site) (s : ℝ) := (len (v.ray 0 s).2)⁻¹

/-- Plane loom using the site's axis; scale to unit central frequency. -/
def seeded (ρ : ℝ) (v : Site) (s : ℝ) :=
  plane ρ s (multiplier v s) fun u => dil (multiplier v s) (v.ray u s)

lemma live_crossing (vo : Valid o) (h : Common G δ ρ)
    {i : ℋ Kit.Lens} {w : ℋ Ruling} {r : ℋ ℝ} (line : Ev (w = i.ruling R))
    (rg : Regular.Live o i w δ r v) (ma : Margin r)
    (wide : G.Dom (1 : ℋ ℝ) r)
    (mild : ∀ u t : ℋ ℝ, Ev (Front.range u) → Ev (t ∈ Regular.times R w δ r) →
      MildAxis v G u t)
    (s : ℋ ℝ) (m : Ev (s ∈ w.times)) (hp : Ev (R.safeAt δ (w.pt s))) :
    TrueCrossing R ρ δ w s ((seeded ρ v s).output o v) := by
  let l : ℋ Loom := seeded ρ v s
  -- Entire runway is in the live time range
  have thin : ¬ G.Dom r l.pad := by
    change ¬ G.Dom r (Real.sqrt ρ); dominance only [wide, h.thin]
  have le : Ev (l.pad ≤ r) := by dominance only [thin, ma.2]
  have times : Ev (l.J ⊆ Regular.times R w δ r) := by
    evt [le, m, hp] with le m hp
    intro t nt
    change t ∈ Icc (s-l.pad) (s+l.pad) at nt
    exact ⟨s, m, hp, by vprice [nt.1, nt.2]⟩
  have ms : Ev (s ∈ Regular.times R w δ r) := by
    evt [m, hp, ma.2] with m hp r; exact ⟨s, m, hp, by simpa using r.le⟩
  -- Frequency
  let f : ℋ ℝ := len (v.ray 0 s).2
  obtain ⟨b, a, pos⟩ : G.Dom f 1 ∧ G.Dom (1 : ℋ ℝ) f ∧ Ev (0 < f) :=
    mild_freq (mild 0 s Clamp.zero_range ms)
  have n : Ev (len (dil f⁻¹ (v.ray 0 s)).2 = 1) := by
    evt [pos] with p
    rw [dil, len_smul, abs_of_pos (inv_pos.mpr p)]
    exact inv_mul_cancel₀ p.ne'
  have lit : Lit G l o i w δ r v := {
    toMantle := mantle_plane h s f⁻¹ (fun u => dil f⁻¹ (v.ray u s))
      (pos.mono fun p => inv_pos.mpr p)
      (by dominance only [a, b])
      (by dominance only [a, b]) n
    plain := .inl rfl
    valid := vo
    live := rg
    margin := ma
    thin_m := thin
    times := times
    axis := .all rfl
    mild := fun u t m nt => mild u t m (by evt [times, nt] with a b; exact a b)
    short := .inr (.all rfl) }
  exact lit.real (snip_plane _ _ _) line h.pos h.wide

/-! ## Factory and saturation

Choose a clearance and obtain a further halo margin from the office.
We need uniformity over all cleared sites. Saturation gets us a smaller
scale (still tending to infinity), in which we have the desired input
bounds for axes and margins. We can therefore afford an aperture of
inverse-subpower size (in K) that's tiny even compared to these inputs,
just by using the inverse of this new scale.
-/

section
open scoped Sat.Tactic
omit [Ladder] [Engine]

def pick [Cur] (R : Region) (w : Ruling) :=
  Classical.epsilon fun i : Kit.Lens => i.Ok ∧ w = i.ruling R

lemma pick_spec [Cur] {w : Ruling} (h : w ∈ R.rulings) :
    (pick R w).Ok ∧ w = (pick R w).ruling R :=
  Classical.epsilon_spec (Region.mem_rulings.mp h)

def factory [Cur] (o : Office R .crossing) (blank : Site) (line : Kit.Lens → Site) :
    Builders where
  dummy ρ p dir := (placeholder ρ p dir).output o blank
  real ρ w s :=
    let v := line (pick R w)
    (seeded ρ v s).output o v

structure Scope (R : Region) (line : ℋ (Kit.Lens → Site)) (δ r : ℋ ℝ) (S : Scale) : Prop where
  wide : S.g.Dom (1 : ℋ ℝ) δ
  buffer : S.g.Dom (1 : ℋ ℝ) r
  mild (i : ℋ Kit.Lens) (w : ℋ Ruling) :
    Ev i.Ok → Ev (w = i.ruling R) →
      ∀ u t : ℋ ℝ, Ev (Front.range u) → Ev (t ∈ Regular.times R w δ r) →
        MildAxis (line i) S.g u t

variable {line : ℋ (Kit.Lens → Site)} {r : ℋ ℝ}

lemma scope_sat (B : Scale) : Sat fun z : ℋ ℝ => Scope R line δ r (B.enlarge z) := by sati

lemma choose_scope
    (d : Margin δ) (m : Margin r)
    (live : ∀ (i : ℋ Kit.Lens) (w : ℋ Ruling), Ev i.Ok → Ev (w = i.ruling R) →
      Regular.Live o i w δ r (line i)) :
    ∃ S ρ, Common S.g δ ρ ∧ Scope R line δ r S := by
  obtain ⟨S, b, s⟩ : ∃ S, K.Bd 0 S.val ∧ Scope R line δ r S := by
    apply K.exists_smaller _ scope_sat
    intro S lift _
    exact {
      wide := lift.dom (by dominance only [d.1])
      buffer := lift.dom (by dominance only [m.1])
      mild := fun i w oi eq u t hu ht =>
        let h := ((live i w oi eq).axis u t hu ht).1
        ⟨lift.sym h.1, lift.dom h.2⟩ }
  have e : Ev (S.val ≤ K.val) := by dominance only [b]
  have lo : Ev (1 < S.val) := .all S.one_lt
  have a : K.Mag 0 S.val⁻¹ := by dominance only [b, lo]
  have thin : ¬ S.g.Dom (1 : ℋ ℝ) (Real.sqrt S.val⁻¹) := by dominance
  exact ⟨S, S.val⁻¹, ⟨d.2, s.wide, ⟨a, .all (inv_pos.mpr S.pos)⟩, thin, Gives.small e⟩, s⟩

end

lemma supply (h : Openings) (R : Region) : ∃ b, Builders.Good R R.rulings b := by
  obtain ⟨o, vo, blank, line, d, all⟩ := h.regular R .crossing (.inl rfl)
  refine ⟨factory o blank line, ?_⟩
  intro δ md pos
  obtain ⟨-, r, mr, live⟩ := all δ ⟨md, pos⟩
  have venue := (all (δ/2) ⟨by dominance, by dominance⟩).1
  obtain ⟨S, ρ, c, s⟩ := choose_scope ⟨md, pos⟩ mr live
  refine ⟨ρ, {
    pos := c.radius.2
    size := c.radius.1
    dummy := blank_crossing vo c d venue
    real := ?_ }⟩
  intro w t hw ht hp
  let i : ℋ Kit.Lens := pick R w
  obtain ⟨oi, eq⟩ : Ev i.Ok ∧ Ev (w = i.ruling R) :=
    Ev.and_iff.mp (hw.mono fun h => pick_spec h)
  exact live_crossing vo c eq (live i w oi eq) mr s.buffer (s.mild i w oi eq) t ht hp

end

public theorem crossings :
    Usually (∀ R : Region, ∃ b, Builders.Good R R.rulings b) := by
  refine (ladder.and (engine.and openings)).mono ?_
  rintro _ ⟨lad, eng, h⟩
  exact supply h

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Event
