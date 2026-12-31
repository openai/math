module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop.RigNPolygonLoom
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop

open scoped Names

open_stabilization_methods

/-!
# Step tension and perturbation

Nominal step covectors admit quantitative duals at a common vertex.
This has two uses:

* We will repair any two consecutive steps, including a small spatial
  or temporal mismatch at their common corner.
* We can arrange clearance perturbations from arbitrary time-displacement
  requests, with no first-order ray defects. Each such request for a vertex
  is honored exactly, plus a displacement due *only* to the requests
  at its neighbors. This locality is important in the counting argument.

We also establish step stability and the direction law throughout.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open Set _root_.Filter Cal Mirror Mirror.Festival SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Code
open SmoothBranching.Hb (Arm Cord Socket)
open scoped Matrix Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable [Stock]

def Stress (θ : Hy ℝ) := θ ≲ s.b^1500

def feed [UIdx] (θ : ℝ) (x y : V 4) : Stroke :=
  serve (M θ) unit x y

def draft [UIdx] (t : Tick) := feed 0 (warp t) (warp t.succ)

def rivet [UIdx] (n : Nib) := (draft n.leg).tip n.h

def slash [UIdx] (t : Tick) (h : Half) (f : Stroke) (G : Mat 4 4) :=
  (amp t)⁻¹ • f.swipe G h

def tone [UIdx] (t : Tick) := M 0 (warp t)

structure Bay (θ : Hy ℝ) (l : Hy Tick) (x y : Hy (V 4)) : Prop where
  stress : Stress θ
  skip : Skip l
  start : x ≋[s.b^75] warp l
  finish : y ≋[s.b^75] warp l.succ

/-- Shifted ends satisfy both leg and bend scaling. -/
structure Throwing (θ : Hy ℝ) (t : Hy Tick) (z : Hy (V 4))
    (n : Hy Nib) (p w : Hy (V 3)) : Prop where
  sits : On t n
  feather : Feather z w (head t) n.skew
  size : ‖p‖ ≐ 1
  throws : Ev (Throws (M θ z) p w)

lemma Stress.bound {θ} (h : Stress θ) : θ ≲ s.b^1500 := h

lemma calm : Stress 0 := by unfold Stress; ugrow []

lemma Skip.nominal {l : Hy Tick} (h : Skip l) : Bay 0 l (warp l) (warp l.succ) :=
  ⟨calm, h, .rfl, .rfl⟩

variable {θ : Hy ℝ} {l t : Hy Tick} {x y z : Hy (V 4)}

section
variable [SiteCore] [Deal]

lemma Stress.near (h : Stress θ) : θ ↝ₛ 0 := near_zero_iff.mpr (by drum [h.bound])

lemma Stress.small (h : Stress θ) : 0 ≋[unit⁻¹ * s.b^75] θ :=
  Close.real.mpr (by drum [h.bound])

lemma Mark.lands (h : Mark t) (hz : z ≋[s.b^75] warp t) : Inset t z :=
  ⟨h, hz.mono (by drum [])⟩

lemma warp_snug (h : z ≋[s.b^75] warp (s.place t)) : z ≋[s.b^75] warp t :=
  h.trans (.of_eq (warp_place t))

lemma SetDial.stress {u : Hy Param} (h : SetDial u) : Stress (pin u) := by unfold Stress; drum [h.dial]

namespace SetUp

variable [UIdx] (g : SetUp)
include g

lemma feed_echo {θ : ℝ} (k : GoodKey θ) (d : ℤ) (x y : V 4) :
    feed θ (post (d * s.P) x) (post (d * s.P) y) = feed θ x y := by
  rw [feed, ←serve_shift, k.echo g]; rfl

lemma draft_echo t d : draft (s.shift d t) = draft t := by
  rw [draft, Score.succ_shift, g.warp_echo, g.warp_echo, g.feed_echo zeroKey]; rfl

lemma rivet_echo n d : rivet (n.shift d) = rivet n := by
  change (draft (s.shift d n.leg)).tip n.h = _
  rw [g.draft_echo]; rfl

lemma tone_echo t d : tone (s.shift d t) = tone t := by
  rw [tone, g.warp_echo]
  exact congrFun (zeroKey.echo g d) (warp t)
end SetUp

namespace Bay

variable (b : Bay θ l x y)
include b

lemma hop : Hop θ unit x y :=
  b.skip.tap.hop.move (by drum []) b.stress.small b.start.symm b.finish.symm

lemma bright : Bright (feed θ x y) := b.hop.bright

lemma stable : feed θ x y ≋[s.b^70] draft l :=
  (b.skip.tap.hop.stable (by drum []) b.stress.small b.start.symm b.finish.symm).symm.mono
    (by drum [])

lemma length : Ev (0 < lag x y) ∧ lag x y ≐ unit := by
  have a := b.skip.tap.length
  have e : lag x y ≋[s.b^75] lag (warp l) (warp l.succ) :=
    (b.finish.compV 0).sub (b.start.compV 0)
  drum [a, e.val]

lemma slash_close (hz : x ≋[unit] z) (h : Hy Half) :
    ‖(feed θ x y).note h‖ ≐ 1 ∧ wheel l ≋[unit] slash l h (feed θ x y) (M θ z) := by
  obtain ⟨p, q⟩ := b.hop.ticket.swipe hz h
  refine ⟨p, ?_⟩
  have f := (b.start.symm.throw b.finish.symm unit).mono (show unit⁻¹ * s.b^75 ≲ unit from by drum [])
  have r : (amp l)⁻¹ ≲ 1 := by drum [b.skip.tap.scale]
  have u := ((f.trans q).scale r).mono (show 1 * unit ≲ unit from by ugrow [])
  refine u.congr ?_ (.of_forall rfl)
  apply Ev.of_forall
  intro
  rw [wheel, flipcar, throwV, throwV, mul_inv, smul_smul]

end Bay

variable {n m : Hy Nib}

@[elab_without_expected_type]
lemma Bay.throwing (b : Bay θ n.leg x y)
    (h : On t n) (pz : z ≋[s.b^75] warp t) :
    Throwing θ t z n ((feed θ x y).note n.h)
      (slash n.leg n.h (feed θ x y) (M θ z)) := by
  have v : warp n.leg ≋[unit] warp n.tip := by
    rcases half_cases n.h with e|e
    · exact .of_eq (e.mono fun v => by rw [Nib.tip, v]; rfl)
    · exact b.skip.tap.close.trans (.of_eq (e.mono fun v => by rw [Nib.tip, v]; rfl))
  have hz := (v.trans (.of_eq h.warp)).trans (pz.symm.mono (by drum []))
  obtain ⟨a, q⟩ := b.slash_close ((b.start.mono (by drum [])).trans hz) n.h
  refine ⟨h, ((wheel_feather h b.skip).echo (by drum [pz])).paste (.small q (by drum [])), a, ?_⟩
  have nz : Ev (‖(feed θ x y).note n.h‖ ≠ 0) := by ugrow [a]
  filter_upwards [nz, b.skip.tap.scale.1, b.bright.pos] with _ nz l r
  exact ⟨norm_ne_zero_iff.mp nz, _, mul_pos (inv_pos.mpr l) r, (smul_smul ..)⟩

lemma Throwing.plume {p w : Hy (V 3)} (h : Throwing θ t z n p w)
    {u v c} (hz : Here z u) (stress : Stress θ)
    (hv : head t ↝ₛ v) (wide : Wide v)
    (hc : n.skew ↝ₛ c) :
    (hz.bend stress.near hv wide (b := s.b) (by drum []) (by drum [])).Plume p w c :=
  ⟨h.size, h.throws, h.feather.get hz hv hc⟩

end

/-! ## Step duals -/

def High (t : Hy Tick) (n : Hy Nib) := On t n ∧ Skip n.leg

variable [SiteCore] [Deal]

lemma Skip.solved (h : Skip l) : Ev ((draft l).Solves (M 0) (warp l) (warp l.succ)) :=
  h.tap.hop.solves h.tap.exact_step

namespace High

variable {n m : Hy Nib} (h : High t n)
include h

lemma thrown :
    Throwing 0 t (warp t) n (sp (rivet n)) (slash n.leg n.h (draft n.leg) (tone t)) := by
  have a := h.2.nominal
  have b := a.throwing (n := n) h.1 .rfl
  exact b

lemma cov : Ev (rivet n = wav (tone t) (sp (rivet n))) := by
  filter_upwards [h.1.warp, h.2.solved] with _ e l
  rw [rivet, tone, ←e, Nib.tip]
  cases n.h
  · exact l.right
  · exact l.left

lemma thrum : Thrum (tone t) (rivet n) := by
  have r : Thrum (tone t) (wav (tone t) (sp (rivet n))) :=
    h.1.star.mark.center.thrum (Near.const 0) h.thrown.size
  refine ⟨r.sliced, ?_, ?_, ?_, r.up_size, r.up_time⟩
  · filter_upwards [h.cov, r.null] with _ e v; rwa [e]
  · have e := h.cov.mono fun w => congrArg (fun x => ‖lifted (tone t) x‖) w
    ugrow [e, r.size]
  · have e := h.cov.mono fun w => congrArg (fun x => bracket (tone t) x Shop.up) w
    ugrow [e, r.time]

lemma gap (j : High t m) (e : Ev (n ≠ m)) :
    bracket (tone t) (rivet n) (rivet m) ≐ s.b^2 := by
  obtain ⟨_, hz⟩ := h.1.star.mark.center.here
  obtain ⟨_, v, w, -⟩ := h.1.star.mark.heading
  obtain ⟨_, hn⟩ := skew_lim n
  obtain ⟨_, hm⟩ := skew_lim m
  have l := h.thrown.plume hz calm v w hn
  have r := j.thrown.plume hz calm v w hm
  have g : bracket (tone t) (wav (tone t) (sp (rivet n))) (wav (tone t) (sp (rivet m))) ≐ s.b^2 :=
    l.gap r (h.1.diff j.1 e hn hm)
  have d := (h.cov.and j.cov).mono fun q => congrArg₂ (bracket (tone t)) q.1 q.2
  ugrow [d, g]

lemma two (j : High t m) (e : Ev (n ≠ m)) :
    Pluck (tone t) (s.b^2) (rivet n) (rivet m) Shop.up :=
  h.thrum.two j.thrum (h.gap j e) (by drum []) (by drum [])

lemma three {o : Hy Nib} (j : High t m) (k : High t o)
    (nm : Ev (n ≠ m)) (no : Ev (n ≠ o)) (mo : Ev (m ≠ o)) :
    Pluck (tone t) (s.b^2) (rivet n) (rivet m) (rivet o) :=
  h.thrum.three j.thrum k.thrum (h.gap j nm) (h.gap k no) (j.gap k mo) (by drum [])

end High

/-! ## Two-step repair

Use the winch with duals at the nominal junction. Its patch is
purely spatial and much smaller than the clearance displacement.
-/

def cleat [UIdx] (t : Tick) (n m : Nib) :=
  key3 (tone (s.place t)) (rivet n) (rivet m) Shop.up

/-- Correction tool at corner t between two native steps. -/
def spindle [UIdx] (t : Tick) : Winch :=
  ⟨unit, s.b^130, (draft t.pred).j 0, (draft t).j 0,
    cleat t (minus t) (plus t), cleat t (plus t) (minus t)⟩

lemma SetUp.spindle_echo [UIdx] (g : SetUp) t d :
    spindle (s.shift d t) = spindle t := by
  simp [spindle, cleat, plus_shift, minus_shift, g.tone_echo, g.rivet_echo, g.draft_echo]

/-- Step-ready with residual for patching. -/
structure Strung (θ : Hy ℝ) (l : Hy Tick) (x y : Hy (V 4)) : Prop extends Bay θ l x y where
  slip : late (M θ) unit x y ≺ s.b^130

structure Couple (θ : Hy ℝ) (t : Hy Tick) (x y y' z : Hy (V 4)) : Prop where
  left : Strung θ t.pred x y
  right : Strung θ t y' z

omit [Stock] [SiteCore] [Deal] in
lemma up_dot x : Shop.up ⬝ᵥ x = x 0 := by simp [Shop.up]

namespace Couple

variable {y' : Hy (V 4)} (c : Couple θ t x y y' z)
include c

omit [SiteCore] [Deal] in
lemma pair : High (s.place t) (minus t) ∧ High (s.place t) (plus t) := by
  have v := c.left.skip
  have w := c.right.skip
  exact ⟨⟨by simpa only [Nib.star, minus_tip] using nib_skip (minus t) v, v⟩,
         nib_skip (plus t) w, w⟩

lemma pluck :
    Pluck (tone (s.place t)) (s.b^2) (rivet (minus t)) (rivet (plus t)) Shop.up ∧
    Pluck (tone (s.place t)) (s.b^2) (rivet (plus t)) (rivet (minus t)) Shop.up :=
  ⟨c.pair.1.two c.pair.2 (.of_forall (by intro; simp [plus, minus])),
   c.pair.2.two c.pair.1 (.of_forall (by intro; simp [plus, minus]))⟩

lemma repair : Repair (spindle t) ((s.b^2)⁻¹) (s.b^75)
    (warp t.pred) (warp t) (warp t.succ) θ x y y' z := by
  obtain ⟨u, v⟩ := c.pluck
  have l := c.left.skip.tap.hop
  have m := c.left.finish.symm
  simp only [Tick.succ_pred] at l m
  refine ⟨l, c.right.skip.tap.hop, ?_, ?_, .of_forall rfl, ?_, u.size, v.size, ?_, ?_, ?_,
    c.left.start.symm, m, c.right.start.symm, c.right.finish.symm, c.right.stress.small,
    c.left.slip, c.right.slip⟩
  · exact ready.mono fun h => pow_pos h.b_pos 130
  · apply Ev.of_forall; intro
    change (draft t.pred).j 0 = _
    rw [draft, Tick.succ_pred]; rfl
  · filter_upwards [u.law, v.law] with _ u v
    have e : (serve (M 0) (spindle t).d (warp t.pred) (warp t)).j = rivet (minus t) := by
      change _ = (draft t.pred).j
      rw [draft, Tick.succ_pred]; rfl
    rw [e]
    exact ⟨u.1, v.2.1, u.2.1, v.1⟩
  all_goals simp only [spindle]; drum []

lemma fixes_time : Ev ((spindle t).patch (M θ) x y y' z 0 = 0) := by
  obtain ⟨u, v⟩ := c.pluck
  filter_upwards [u.law, v.law] with _ u v
  have u : (spindle t).u 0 = 0 := (up_dot _).symm.trans u.2.2
  have v : (spindle t).v 0 = 0 := (up_dot _).symm.trans v.2.2
  simp [Winch.patch, Winch.move, u, v]

lemma fixes_small : ‖(spindle t).patch (M θ) x y y' z‖ ≲ s.b^128 := by
  have e := c.repair.patched
  change _ ≲ (s.b^2)⁻¹ * s.b^130 at e
  exact e.trans (by drum [])

end Couple

lemma Strung.change {x' y' : Hy (V 4)} (h : Strung θ l x y)
    (hx : x ≋[s.b^140] x') (hy : y ≋[s.b^140] y') : Strung θ l x' y' := by
  refine ⟨⟨h.stress, h.skip, ((hx.symm.mono (by drum [])).trans h.start),
    ((hy.symm.mono (by drum [])).trans h.finish)⟩, ?_⟩
  have e := h.hop.late_close (by drum []) .rfl hx hy
  drum [h.slip, e.val]

/-! ## Local displacements -/

section
omit [SiteCore] [Deal]

abbrev Request := Tick → ℝ

variable [UIdx]

/-- Opposite ends of a short step. -/
def Kin (t k : Tick) :=
  ∃ n : Nib, s.Step n.leg ∧ t = n.star ∧ k = n.op.star

/-- Keep still around terminal ends and the downbeat of each cycle. -/
def Mute (t : Tick) :=
  Downbeat t ∨ Ended t ∨ (∃ k, Ended k ∧ Kin t k)

structure Proper (f : Request) : Prop where
  size (t : Tick) : |f t| ≤ s.b^80
  mute {t : Tick} : Mute t → f t = 0
  echo (t : Tick) (d) : f (s.shift d t) = f t

def charge (f : Request) (n : Nib) : ℝ :=
  rivet n.op ⬝ᵥ (f n.op.star • Shop.up)

structure Paid (f : Request) (t : Tick) (x : V 4) : Prop where
  small : ‖x‖ ≤ s.b^76
  spatial : Downbeat t → x 0 = 0
  quiet : Ended t → x = 0
  share (n : Nib) : s.Step n.leg → t = n.star → rivet n ⬝ᵥ x = charge f n

def rebate (f : Request) (t : Tick) := Classical.epsilon (Paid f t)
def sway (f : Request) (t : Tick) := f t • Shop.up + rebate f t

/-- Position including the clearance displacement (at every corner). -/
def stage (f : Request) (t : Tick) := warp t + sway f (s.place t)

variable {t k : Tick}

lemma Kin.symm (h : Kin t k) : Kin k t := by
  obtain ⟨n, w, rfl, rfl⟩ := h; exact ⟨n.op, w, rfl, by rw [op_op]⟩

lemma Kin.direction (h : Kin t k) : s.Adj t k ∨ s.Adj k t := by
  obtain ⟨n, w, rfl, rfl⟩ := h; exact nib_step n w

lemma Kin.one (h : Kin t k) : |t.i - k.i| = 1 := by
  rcases h.direction with ⟨l, -, rfl, rfl⟩|⟨l, -, rfl, rfl⟩ <;> simp

lemma Kin.shift (h : Kin t k) d : Kin (s.shift d t) (s.shift d k) := by
  obtain ⟨n, w, rfl, rfl⟩ := h
  exact ⟨n.shift d, (Score.step_shift ..).mpr w, (nib_star_shift ..).symm, (nib_star_shift n.op d).symm⟩

lemma Mute.shift (h : Mute t) d : Mute (s.shift d t) := by
  unfold Mute; rw [downbeat_shift, ended_shift]
  apply h.imp_right
  exact Or.imp_right (by rintro ⟨k, u, v⟩; exact ⟨_, u.shift d, v.shift d⟩)

@[simp] lemma mute_shift t d : Mute (s.shift d t) ↔ Mute t :=
  ⟨fun h => by simpa using h.shift (-d), (·.shift d)⟩

variable {f f' : Request}

lemma Proper.terminal (h : Proper f) (e : Ended t) : f t = 0 := h.mute (.inr (.inl e))

lemma Proper.pay_terminal (h : Proper f) (e : Ended t) : Paid f t 0 := by
  refine ⟨by rw [norm_zero]; positivity, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro n u rfl
  have k : Kin n.star n.op.star := ⟨n, u, rfl, rfl⟩
  rw [charge, h.mute (.inr (.inr ⟨_, e, k.symm⟩))]
  simp

lemma Proper.sway_terminal (h : Proper f) (e : Ended t) : sway f t = 0 := by
  have w : Paid f t (rebate f t) := Classical.epsilon_spec ⟨_, h.pay_terminal e⟩
  rw [sway, h.terminal e, zero_smul, w.quiet e, zero_add]

lemma Paid.locality {x} (p : Paid f t x)
    (h : ∀ k, Kin t k → f k = f' k) : Paid f' t x := by
  refine ⟨p.small, p.spatial, p.quiet, ?_⟩
  intro n a e
  rw [p.share n a e, charge, charge, h _ ⟨n, a, e, rfl⟩]

lemma rebate_local (h : ∀ k, Kin t k → f k = f' k) :
    rebate f t = rebate f' t := by
  have e : Paid f t = Paid f' t :=
    funext fun _ => propext ⟨(·.locality h), (·.locality (fun k e => (h k e).symm))⟩
  rw [rebate, rebate, e]

lemma stage_gap (a : s.Spot t) (h : ∀ k, Kin t k → f k = f' k) :
    stage f t - stage f' t = (f t - f' t) • Shop.up := by
  simp [stage, a.fixed, sway, rebate_local h, sub_smul]

lemma SetUp.stage_place (g : SetUp) f t : stage f (s.place t) = stage f t := by
  simp [stage, g.warp_place]

lemma SetUp.stage_tip (g : SetUp) (h : Proper f) (p : Plug) (hp : p.Valid) :
    stage f p.tip = p.stop 0 := by
  have w : s.Spot p.tip := g.score.terminal_spot hp p.d
  rw [stage, w.fixed, h.sway_terminal ⟨p, hp, rfl⟩, add_zero, (g.meets_tip p).1]

end

section
variable [UIdx] {f : Request} (g : SetUp) (h : Proper f)
include g h

lemma charge_echo n d : charge f (n.shift d) = charge f n := by
  unfold charge
  rw [show (n.shift d).op = n.op.shift d from rfl, g.rivet_echo, nib_star_shift, h.echo]

lemma Paid.echo {t x} (p : Paid f t x) (d) : Paid f (s.shift d t) x := by
  refine ⟨p.small, by simpa using p.spatial, by simpa using p.quiet, ?_⟩
  rintro n
  obtain ⟨n, rfl⟩ : ∃ m : Nib, n = m.shift d := ⟨_, (nib_unshift n d).symm⟩
  rw [nib_star_shift, g.rivet_echo, charge_echo g h]
  exact fun a e => p.share n ((Score.step_shift ..).mp a) (s.toScore.shift_injective d e)

lemma rebate_echo t d : rebate f (s.shift d t) = rebate f t := by
  have e : Paid f (s.shift d t) = Paid f t :=
    funext fun _ => propext ⟨fun p => by simpa using p.echo g h (-d), (·.echo g h d)⟩
  rw [rebate, rebate, e]

lemma SetUp.stage_echo t d :
    stage f (s.shift d t) = post (d * s.P) (stage f t) := by
  rw [stage, g.warp_echo, Score.place_shift, sway, h.echo, rebate_echo g h, stage, sway]
  unfold post; abel

end

/-! ### Paying all the requests -/

lemma pay_two {G : Hy (Mat 4 4)} {i j : Hy (V 4)} {a b : Hy ℝ}
    (x : Pluck G (s.b^2) i j Shop.up) (y : Pluck G (s.b^2) j i Shop.up)
    (ha : a ≲ s.b^80) (hb : b ≲ s.b^80) :
    Ev (∃ z, ‖z‖ ≤ s.b^76 ∧ i ⬝ᵥ z = a ∧ j ⬝ᵥ z = b ∧ z 0 = 0) := by
  have e : Ev (‖a • key3 G i j Shop.up + b • key3 G j i Shop.up‖ ≤ s.b^76) :=
    by vdrum [ha, hb, x.size, y.size]
  filter_upwards [e, x.law, y.law] with _ e x y
  refine ⟨_, e, ?_⟩
  rw [← up_dot (_ + _)]
  simp [dotProduct_add, dotProduct_smul, x, y]

lemma pay_three {G : Hy (Mat 4 4)} {i j k : Hy (V 4)} {a b c : Hy ℝ}
    (x : Pluck G (s.b^2) i j k) (y : Pluck G (s.b^2) j k i) (w : Pluck G (s.b^2) k i j)
    (ha : a ≲ s.b^80) (hb : b ≲ s.b^80) (hc : c ≲ s.b^80) :
    Ev (∃ z, ‖z‖ ≤ s.b^76 ∧ i ⬝ᵥ z = a ∧ j ⬝ᵥ z = b ∧ k ⬝ᵥ z = c) := by
  have e : Ev (‖a • key3 G i j k + b • key3 G j k i + c • key3 G k i j‖ ≤ s.b^76) :=
    by vdrum [ha, hb, hc, x.size, y.size, w.size]
  filter_upwards [e, x.law, y.law, w.law] with _ e x y w
  exact ⟨_, e, by simp [dotProduct_add, dotProduct_smul, x, y, w]⟩

lemma rivet_size {n : Hy Nib} (h : Skip n.leg) : ‖rivet n‖ ≲ 1 := by
  have b := h.nominal.bright
  change Bright (draft n.leg) at b
  rcases half_cases n.h with e|e
  · have j : Ev (‖rivet n‖ = ‖(draft n.leg).i‖) :=
      e.mono fun e => by rw [rivet, e]; rfl
    ugrow [j, b.i]
  · have j : Ev (‖rivet n‖ = ‖(draft n.leg).j‖) :=
      e.mono fun e => by rw [rivet, e]; rfl
    ugrow [j, b.j]

def Requested (f : Hy Request) := Ev (Proper f)

namespace Requested

variable {f : Hy Request} (p : Requested f)
include p

omit [SiteCore] [Deal] in
lemma ev : Ev (Proper f) := p

omit [SiteCore] [Deal] in
lemma small (t : Hy Tick) : ‖f t • Shop.up‖ ≲ s.b^80 := by
  rw [show (fun [UIdx] => ‖f t • Shop.up‖) = (fun [UIdx] => |f t| * ‖Shop.up‖) from
    funext fun _ => norm_smul ..]
  ugrow [p.ev.mono (·.size t)]

lemma charge_size {n : Hy Nib} (h : High t n) : charge f n ≲ s.b^80 := by
  exact (dot_est (rivet_size (n := n.op) h.2) (p.small _)).trans (by ugrow [])

lemma exists_paid (s' : Star t) : Ev (∃ z, Paid f t z) := by
  by_cases e : Ev (Ended t)
  · exact (p.ev.and e).mono fun w => ⟨_, w.1.pay_terminal w.2⟩
  replace e := ev_not.mpr e
  have i : High t (plus t) := ⟨s'.plus, s'.plus.skip e⟩
  have j : High t (minus t) := ⟨s'.minus, s'.minus.skip e⟩
  have ij : Ev (plus t ≠ minus t) := .of_forall (by intro; simp [plus, minus])
  have ji := ij.mono Ne.symm
  by_cases q : Ev (∃ n, Extra t n)
  · obtain ⟨n, q⟩ := ev_exists.mp q
    have k : On t n := q.mono (·.1)
    have k : High t n := ⟨k, k.skip e⟩
    have ik : Ev (plus t ≠ n) := q.mono fun w e => w.2 (by rw [←e, plus_tip])
    have jk : Ev (minus t ≠ n) := q.mono fun w e => w.2 (by rw [←e, minus_tip])
    have ki := ik.mono Ne.symm
    have kj := jk.mono Ne.symm
    have z := pay_three (i.three j k ij ik jk) (j.three k i jk ji ki) (k.three i j ki kj ij)
      (p.charge_size i) (p.charge_size j) (p.charge_size k)
    filter_upwards [ready, e, q, z] with _ g e q z
    obtain ⟨z, a, b, c, d⟩ := z
    refine ⟨z, a, fun h => (g.fork_nozero q h).elim, fun h => (e h).elim, ?_⟩
    intro m l w
    rcases (show Sits t m by rw [w]; exact sits_step _ l).cases with rfl|rfl|x
    · exact b
    · exact c
    · rwa [g.fork_unique x q]
  · have z := pay_two (i.two j ij) (j.two i ji) (p.charge_size i) (p.charge_size j)
    filter_upwards [e, ev_not.mpr q, z] with _ e q z
    obtain ⟨z, a, b, c, d⟩ := z
    refine ⟨z, a, fun _ => d, fun h => (e h).elim, ?_⟩
    intro m l w
    rcases (show Sits t m by rw [w]; exact sits_step _ l).cases with rfl|rfl|x
    · exact b
    · exact c
    · exact (q ⟨_, x⟩).elim

lemma paid (s' : Star t) : Ev (Paid f t (rebate f t)) :=
  (p.exists_paid s').mono Classical.epsilon_spec

lemma sway_small (s' : Star t) : ‖sway f t‖ ≲ s.b^76 := by
  unfold sway
  vdrum [p.small t, (p.paid s').mono (·.small)]

lemma stage_nom (h : Mark t) : stage f t ≋[s.b^75] warp t := by
  unfold Close stage
  simp only [add_sub_cancel_left]
  drum [p.sway_small h.star]

lemma inset (h : Mark t) : Inset t (stage f t) := h.lands (p.stage_nom h)

lemma stage_time (s' : Star t) (zero : Ev (Downbeat t)) :
    Ev (stage f t 0 = warp t 0) := by
  filter_upwards [p.ev, s'.fixed, zero, p.paid s'] with _ p e h u
  simp [stage, e, sway, p.mute (.inl h), u.spatial h]

lemma beat_zero {j : Hy Node} (h : Ev (j ∈ s.c.nodes)) :
    Ev (stage f ⟨.cy j, 0⟩ 0 = 0) := by
  have r : Star ⟨.cy j, 0⟩ := h.mono (Score.spot_cy _).mpr
  exact (p.stage_time r (.of_forall (dvd_zero _))).mono fun e => e.trans (warp_zero _)

lemma rebate_eq (n : Hy Nib) (h : Skip n.leg) :
    Ev (rivet n ⬝ᵥ (stage f n.tip - warp n.tip) =
        charge f n.op + charge f n) := by
  filter_upwards [h.ev, p.paid (nib_skip n h).star] with _ h g
  rw [stage, add_sub_cancel_left]
  change rivet n ⬝ᵥ sway f n.star = _
  rw [sway, dotProduct_add, g.share n h rfl]
  simp [charge]

lemma strung0 (h : Skip l) : Strung 0 l (stage f l) (stage f l.succ) := by
  have x := p.stage_nom h.start
  have y := p.stage_nom h.finish
  refine ⟨⟨calm, h, x, y⟩, ?_⟩
  have i := p.rebate_eq (plus l) h
  have j := p.rebate_eq (plus l).op h
  have e : Ev ((draft l).j ⬝ᵥ (stage f l.succ - warp l.succ) -
               (draft l).i ⬝ᵥ (stage f l - warp l) = 0) :=
    (i.and j).mono fun w => sub_eq_zero.mpr (w.2.trans ((add_comm ..).trans w.1.symm))
  have v := h.tap.hop.two_point (by drum []) .rfl .rfl .rfl .rfl x.symm y.symm
  change (draft l).j 0 * _ ≋[_] (draft l).j ⬝ᵥ _ - (draft l).i ⬝ᵥ _ at v
  have g : Bright (draft l) := h.nominal.bright
  drum [v.val, g.j0, e, h.tap.exact_step]

lemma strung (a : Stress θ) (h : Skip l) :
    Strung θ l (stage f l) (stage f l.succ) := by
  have k := p.strung0 h
  refine ⟨⟨a, h, k.start, k.finish⟩, ?_⟩
  have e : 0 ≋[unit⁻¹ * s.b^200] θ := Close.real.mpr (by drum [a.bound])
  have g := k.hop.late_close (by drum []) e .rfl .rfl
  drum [g.val, k.slip]

end Requested

/-! ## Pairs of stationary labels

Muted stars include the terminal ends, their immediate neighbors, and
the downbeats. Distinct muted stars cannot have short joins, except
possibly neighboring ones. Moreover none are near gate times at
the step scale.
-/

section
omit [SiteCore] [Deal]
variable [UIdx]
namespace SetUp

variable (g : SetUp) {t k : Tick}
include g

lemma end_kin_unique (e : Ended t) {k' : Tick} (h : Kin t k) (j : Kin t k') : k = k' := by
  obtain ⟨n, u, rfl, rfl⟩ := h
  obtain ⟨m, v, w, rfl⟩ := j
  rw [g.loud_unique e (sits_step n u) u (by rw [w]; exact sits_step m v) v]

lemma both_down (h : Downbeat t) (j : Downbeat k) (d : |t.i - k.i| ≤ s.n) :
    t.i = k.i := by
  by_contra ne
  have u : s.N ∣ |t.i - k.i| := by
    rcases abs_choice (t.i - k.i) with q|q
    · rw [q]; exact dvd_sub h j
    · rw [q]; exact dvd_neg.mpr (dvd_sub h j)
  have a := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) u
  have := g.plenty
  have := g.score.n_pos
  omega

lemma end_down (p : Plug) (a : p.Valid) (j : Downbeat k) (d : |p.tip.i - k.i| ≤ s.n) :
    False := by
  obtain ⟨v, e⟩ := j
  rw [e, mul_comm] at d
  exact g.margin (g.score.terminal_spot a p.d).corner.post v d

lemma down_unrelated (pt : s.Post t) (pk : s.Post k)
    (a : Downbeat t) (b : Downbeat k) (w : t.i = k.i) (e : t ≠ k) :
    t.row.Trunk ∧ Drum.Unrelated s t k := by
  have u := g.downbeat_cycle pt a
  have v := g.downbeat_cycle pk b
  rcases t with ⟨(_ | _), _⟩ <;> try contradiction
  rcases k with ⟨(_ | _), _⟩ <;> try contradiction
  refine ⟨trivial, fun j h k => e (Tick.ext ?_ w)⟩
  exact congrArg Row.cy (((Gates.support_cy ..).mp h).symm.trans ((Gates.support_cy ..).mp k))

end SetUp
end

variable {k : Hy Tick}

lemma adj_close (h : Ev (s.Adj t k)) : warp t ≋[unit] warp k := by
  simp only [Score.Adj, ev_exists, ev_and] at h
  obtain ⟨l, u, v, w⟩ := h
  refine (Skip.tap u).close.congr ?_ ?_
  · filter_upwards [ready, v] with _ g e; rw [←e, g.warp_place]
  · filter_upwards [ready, w] with _ g e; rw [←e, g.warp_place]

lemma kin_close (h : Ev (Kin t k)) : warp t ≋[unit] warp k := by
  rcases ev_or.mp (h.mono (·.direction)) with e|e
  · exact adj_close e
  · exact (adj_close e).symm

lemma adj_lag (h : Ev (s.Adj t k))
    (hx : x ≋[s.b^75] warp t) (hy : y ≋[s.b^75] warp k) :
    Ev (0 < lag x y) ∧ lag x y ≐ unit := by
  simp only [Score.Adj, ev_exists, ev_and] at h
  obtain ⟨l, u, v, w⟩ := h
  refine Bay.length ⟨calm, u, hx.trans (.of_eq ?_), hy.trans (.of_eq ?_)⟩
  · filter_upwards [ready, v] with _ g e; rw [←e, g.warp_place]
  · filter_upwards [ready, w] with _ g e; rw [←e, g.warp_place]

lemma Inset.down_join (p : Inset t x) (q : Inset k y)
    (a : Ev (Downbeat t)) (b : Ev (Downbeat k)) (h : Fleeting θ x y) :
    Ev (t = k) := by
  have w : x 0 ≋[1] y 0 := (Close.real.mpr h.short.shR).symm
  have e : Ev (t.i = k.i) := by
    filter_upwards [ready, a, b, p.sync q w] with _ g a b u using g.both_down a b u
  have d := (q.stamp.trans (.of_eq (e.mono fun e => congrArg s.tap e.symm))).trans p.stamp.symm
  by_contra f
  have u : Ev (t.row.Trunk ∧ Drum.Unrelated s t k) := by
    filter_upwards [ready, p.mark.peg.ev, q.mark.peg.ev, a, b, e, ev_not.mpr f] with _ g h j a b e f
      using g.down_unrelated h j a b e f
  obtain ⟨_, v, -⟩ := q.mark.heading
  have z := p.gap q u.left u.right (by drum [d.symm.val]) v
    (velocity := 0) (r := 0) (by rw [zero_smul]; exact .const 0)
  simp only [smul_zero, sub_zero] at z
  have nz : Ev (‖sp x - sp y‖ = ‖sp (y - x)‖) := .of_forall (by intro; rw [norm_sub_rev, sp_sub])
  have d' : lag x y ≲ s.e := d.val
  show False
  drum [z, nz, d', h.speed]

lemma Fits.down (q : Inset t x) (h : Ev (Downbeat t))
    {p : Hy Plug} (k : Fits p) (w : p.leave ≋[1] x 0) : False := by
  have d := coeval (((leave_bar p).symm.trans w).trans q.bar)
  apply ev_const.mp
  filter_upwards [ready, k.valid, h, d] with _ g a h d using g.end_down _ a h d

def Hushed (t : Hy Tick) (x : Hy (V 4)) :=
  Star t ∧ Ev (Mute t) ∧ x ≋[s.b^75] warp t

namespace Hushed

variable (u : Hushed t x)
include u

lemma inset : Inset t x := u.1.mark.lands u.2.2

lemma cases :
    Ev (Downbeat t) ∨ ∃ p, Fits p ∧ Ev (t = p.tip ∨ Kin p.tip t) ∧ x ≋[unit] p.stop 0 := by
  have e : Ev (Downbeat t ∨ ∃ p : Plug, p.Valid ∧ (t = p.tip ∨ Kin p.tip t)) := by
    apply u.2.1.mono
    intro; rintro (h | ⟨_, a, w⟩ | ⟨_, ⟨_, a, rfl⟩, w⟩)
    · exact .inl h
    · exact .inr ⟨_, a, .inl w⟩
    · exact .inr ⟨_, a, .inr w.symm⟩
  apply (ev_or.mp e).imp_right
  intro h
  obtain ⟨p, h⟩ := ev_exists.mp h
  refine ⟨p, h.left, h.right, ((u.2.2.mono (by drum [])).trans ?_).trans (.of_eq (meets_tip p))⟩
  rcases ev_or.mp h.right with w|w
  · exact .of_eq (w.mono (congrArg warp))
  · exact (kin_close w).symm

lemma gate_time {p : Hy Plug} (h : Fits p) : ¬ x 0 ≋[unit] p.enter := by
  intro e
  rcases u.cases with a|⟨q, b, -, w⟩
  · exact h.down u.inset a (h.drift.trans (e.symm.mono (by drum [])))
  · exact b.cluster_gate h ((w.symm.compV 0).trans e)

lemma join (v : Hushed k y) (h : Fleeting θ x y) :
    Ev (t = k ∨ Kin t k) := by
  have w : y 0 ≋[1] x 0 := Close.real.mpr h.short.shR
  rcases u.cases with a | ⟨p, g, s, m⟩ <;> rcases v.cases with b | ⟨q, j, r, n⟩
  · exact (u.inset.down_join v.inset a b h).mono Or.inl
  · exact (j.down u.inset a (((n.symm.compV 0).mono (by drum [])).trans w)).elim
  · exact (g.down v.inset b (((m.symm.compV 0).mono (by drum [])).trans w.symm)).elim
  · filter_upwards [ready, g.cluster j m n h, g.valid, s, r] with _ ready e a s r
    rw [←e] at r
    rcases s with s|s <;> rcases r with r|r
    · exact .inl (s.trans r.symm)
    · exact .inr (by rw [s]; exact r)
    · exact .inr (by rw [r]; exact s.symm)
    · exact .inl (ready.end_kin_unique ⟨_, a, rfl⟩ s r)

end Hushed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop
