module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigNPolygonPerch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop

open scoped Names

open_stabilization_methods

/-!
# Causal geometry promises for placement

Work directly with physical vertices indexed by all (lifted) ticks.
We check the conditions ensuring placement, apart from counting
and quantitative budget details that will be taken up later.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open Set _root_.Filter Cal Mirror Mirror.Festival SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Code
open SmoothBranching.Hb (Arm Cord Socket)
open scoped Matrix Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Branching.Cyl SmoothBranching.Cyl

/-! ## Timelike stepping in pairs -/

def Reach (g : Met) (x y : V 4) := (Lor.ofSlice g).Causal X x y

def Jump (g : Met) (d : ℝ) (x y : V 4) :=
  ∀ a, Around d x a → ∀ b, Around d y b → (Lor.ofSlice g).Chron X a b

section
variable [Lor.PathTheory]

lemma Hit.reach {g x y p} (h : Hit g X x p y) (l : x 0 ≤ y 0) : Reach g x y := by
  have a : (Lor.ofSlice g).Causal X (tx (x 0) (ray g (x 0) (sp x, p) (x 0)).1)
      (tx (y 0) (ray g (x 0) (sp x, p) (y 0)).1) := by
    have z := Icc_subset_uIcc (a := x 0) (b := y 0)
    refine Lor.Causal.of_deriv (q := fun t => tx t (ray g (x 0) (sp x, p) t).1) l
      (fun _ ht => (h.1.lives.sub (z ht)).base_deriv.differentiableAt)
      (fun {_} ht => h.1.mem _ (z ht)) (fun t ht => ?_)
    have u := h.1.lives.sub (z ht)
    rw [u.base_deriv.deriv]
    exact tang_causal u.finish.1.sliced u.finish.2
  rwa [ray_self, tx_sp, h.2, tx_sp] at a

omit [Lor.PathTheory] in
lemma Reach.trans {g x y z} (h : Reach g x y) (j : Reach g y z) : Reach g x z :=
  Lor.Causal.trans h j

omit [Lor.PathTheory] in
lemma a_self {d : ℝ} (hd : 0 ≤ d) (x) : Around d x x := by
  simpa [Around] using mul_nonneg hd (rad_nonneg x)

lemma Jump.trans {g x y z d} (h : Jump g d x y) (j : Jump g d y z) (hd : 0 ≤ d) :
    Jump g d x z :=
  fun a ha b hb => (h a ha y (a_self hd _)).trans (j y (a_self hd _) b hb)

lemma jump_of_reach [Lor.PushAPI] {g : Met} (reg : (Lor.ofSlice g).Regular 1 X)
    {d e} {x y} (dx : x ∈ X) (lt : d < e)
    (h : ∀ a, Around e x a → ∀ b, Around d y b → Reach g a b) : Jump g d x y := by
  intro a ha b hb
  have n : ∀ᶠ a' in 𝓝 a, Around e x a' :=
    ((continuous_id.sub continuous_const).norm.tendsto a).eventually
      (ge_mem_nhds (lt_of_le_of_lt ha (mul_lt_mul_of_pos_right lt (rad_pos_iff.mpr dx))))
  have m : X ∈ 𝓝 a := reg.isOpen.mem_nhds (Lor.Causal.left_mem (h a n.self_of_nhds b hb))
  obtain ⟨c, r, u⟩ := ((Lor.PathTheory.frequent_chron reg.toGoodOn m).1.and_eventually n).exists
  exact reg.pushUp.left r (h c u b hb)

end

lemma GoodKey.path [Console] [Tuned] {θ} (h : GoodKey θ) :
    (Lor.ofSlice (Phys θ)).Regular 1 X :=
  Lor.regular_ofSlice (fun x hx => (h.live x hx).sliced) isOpen_X
    (fun x hx => ((h.live x hx).cd.of_le (by decide)).contDiffWithinAt)

variable [Stock]

section
variable [UIdx]

/-- Physical event & vertex -/
def planet (t : Tick) (x : Param) := ofI (center t x)
def crown (t : Tick) (x : Param) := (perch t x).phys

def fog := Kit.clearance s.b

def Vault (x : Param) (t k : Tick) := Jump (Phys (pin x)) fog (planet t x) (planet k x)

lemma planet_mem (t : Tick) (x : Param) : planet t x ∈ X := ph_in _

lemma SetUp.fog_pos (g : SetUp) : 0 < fog := pow_pos g.b_pos _

lemma vault_all [Lor.PathTheory] (g : SetUp) {x}
    (f : ∀ t, s.Step t.pred → s.Step t → Vault x t.pred t.succ)
    {t k} (h : s.Corner t) (j : s.Corner k) (e : t.row = k.row)
    (p : Even t.i ↔ Even k.i) (d : t.i < k.i) : Vault x t k := by
  have a := (step_of_lt h j e d).1
  have l : t.succ.i < k.i := by
    have ne : t.succ.i ≠ k.i := fun h => by
      rw [←h] at p
      change Even t.i ↔ Even (t.i + 1) at p
      rw [Int.even_add_one] at p
      exact (not_iff_self p.symm)
    exact lt_of_le_of_ne (Int.add_one_le_of_lt d) ne
  have b := (step_of_lt a.finish j e l).1
  have w : Vault x t t.succ.succ := by
    simpa using f _ (by simpa) b
  rcases (show t.succ.succ.i ≤ k.i from Int.add_one_le_of_lt l).eq_or_lt with r|r
  · rwa [← (show t.succ.succ = k by ext; exact e; exact r)]
  · exact Jump.trans w (vault_all g f b.finish j e (by simpa using p) r) g.fog_pos.le
termination_by (k.i - t.i).toNat
decreasing_by simp; omega

end

variable [SiteCore] [Deal] {t k : Hy Tick} {x : Hy Param}

lemma haze : Ev (0 < fog) ∧ fog ≐ s.b^1000000 := ⟨ready.mono (·.fog_pos), by
  change s.b^1000000 ≐ s.b^1000000; drum []⟩

lemma SetDial.inside [ChangeAPI] (hx : SetDial x) (j : Mark t) :
    Ev (center t x ∈ Cyl.inside) := (hx.central j).in_inside

variable [ChangeAPI]

section
variable [Lor.PathTheory]

lemma Bay.reach {a b : Hy (V 4)} (h : Bay (pin x) t a b)
    (e : Ev (late (M (pin x)) unit a b = 0)) :
    Ev (Reach (Phys (pin x)) (ofI a) (ofI b)) := by
  filter_upwards [near_key h.stress.near, h.hit e, h.length.1] with _ k v l
  have c := v.mono (pit_sub.trans arena_inside)
  apply (k.ph_hit c).reach
  rw [ph_time c.start, ph_time c.finish]
  exact qTime_strictMono.monotone (le_of_lt (sub_pos.mp l))

lemma Couple.reach {a b c : Hy (V 4)} (h : Couple (pin x) t a b b c) :
    Ev (Reach (Phys (pin x)) (ofI a) (ofI c)) := by
  let y : Hy (V 4) := b + (spindle t).patch (M (pin x)) a b b c
  have d : y ≋[s.b^75] b := by
    unfold Close y
    simp only [add_sub_cancel_left]; drum [h.fixes_small]
  have l : Bay (pin x) t.pred a y :=
    ⟨h.left.stress, h.left.skip, h.left.start, d.trans h.left.finish⟩
  have r : Bay (pin x) t y c :=
    ⟨h.right.stress, h.right.skip, d.trans h.right.start, h.right.finish⟩
  obtain ⟨e, f⟩ := ev_and.mp (h.repair.ready.mono (·.exact_pair))
  filter_upwards [l.reach e, r.reach f] with _ u v using u.trans v

lemma SetDial.jump [Lor.PushAPI] (hx : SetDial x)
    (p : Skip t.pred) (q : Skip t) : Ev (Vault x t.pred t.succ) := by
  have w : Ev (∀ a, Around (2 * fog) (planet t.pred x) a →
      ∀ b, Around fog (planet t.succ x) b → Reach (Phys (pin x)) a b) := by
    ship (a j b k)
    obtain ⟨c, e⟩ := (hx.central p.start).around j (by drum [haze])
    obtain ⟨d, f⟩ := (hx.central q.finish).around k (by drum [haze])
    have left := p.strung hx
    simp only [Tick.succ_pred] at left
    have h : Couple (pin x) t (toI a) (center t x) (center t x) (toI b) :=
      ⟨left.change (c.mono (by drum [haze])) .rfl,
       (q.strung hx).change .rfl (d.mono (by drum [haze]))⟩
    filter_upwards [e, f, h.reach] with _ e f r
    rwa [e, f] at r
  filter_upwards [w, hx.key, haze.1] with _ w k d
  exact jump_of_reach k.path (planet_mem _ _) (show fog < 2 * fog by rw [two_mul]; exact lt_add_of_pos_right _ d) w

lemma SetDial.vault [Lor.PushAPI] (hx : SetDial x) (a : Mark t) (b : Mark k)
    (e : Ev (t.row = k.row)) (p : Ev (Even t.i ↔ Even k.i))
    (ne : Ev (t ≠ k)) (le : Ev (planet t x 0 ≤ planet k x 0)) :
    Ev (Vault x t k) := by
  have h : Ev (∀ t, s.Step t.pred → s.Step t → Vault x t.pred t.succ) := by
    ship (t p q); exact hx.jump p q
  filter_upwards [a.ev, b.ev, e, p, ne, le, hx.inside a, hx.inside b, hx.measured, h]
    with _ a b e p ne le i j m h
  apply vault_all m.setup h a b e p
  contrapose! le
  rw [planet, planet, ph_time i, ph_time j]
  apply qTime_strictMono
  exact m.lt_of_lt b a e.symm (lt_of_le_of_ne le fun g => ne (by ext; exact e; exact g.symm))

end

/-! ## Spacing and adjacency in physical space -/

section
omit [SiteCore] [Deal] [ChangeAPI]
variable [UIdx]

def Hooked (x : Param) (t k : Tick) :=
  ∃ a p b, Around fog (planet t x) a ∧ Around fog (planet k x) b ∧ Hit (Phys (pin x)) X a p b

/-- Step incidence with marked stars -/
def NearPair (t k : Tick) (n : Nib) :=
  s.Step n.leg ∧ n.star = t ∧ n.op.star = k

lemma NearPair.sits {t k : Tick} {n} (h : NearPair t k n) : Sits t n := by
  refine ⟨h.1.leg, ?_, h.2.1⟩
  unfold Nib.tip
  cases n.h
  · exact h.1.finish
  · exact h.1.start

lemma nearPair_of_adj {t k : Tick} (h : s.Adj t k ∨ s.Adj k t) : ∃ n, NearPair t k n := by
  rcases h with ⟨t, j, rfl, rfl⟩|⟨t, j, rfl, rfl⟩
  · exact ⟨plus t, j, rfl, rfl⟩
  · exact ⟨aft t, j, rfl, rfl⟩

lemma SetUp.neighbors (g : SetUp) (t : Tick) :
    ∃ k₁ k₂ k₃, ∀ k n, NearPair t k n → k = k₁ ∨ k = k₂ ∨ k = k₃ := by
  refine ⟨(plus t).op.star, (minus t).op.star, ?_⟩
  obtain ⟨m, v⟩ : ∃ m, ∀ n, Extra t n → n = m := by
    by_cases h : ∃ n, Extra t n
    · obtain ⟨m, v⟩ := h; exact ⟨m, fun _ a => g.fork_unique a v⟩
    · exact ⟨plus t, fun n a => (h ⟨n, a⟩).elim⟩
  refine ⟨m.op.star, fun k n p => ?_⟩
  rw [←p.2.2]
  rcases p.sits.cases with rfl|rfl|e
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · rw [v n e]
    exact .inr (.inr rfl)

end

omit [ChangeAPI] in
lemma haze_small : fog ≺ 1 := by drum [haze]

namespace SetDial

variable (hx : SetDial x)
include hx

lemma space (a : Star t) (b : Star k) (ne : Ev (t ≠ k)) :
    Ev (fog * rad (planet t x) ≤ ‖planet k x - planet t x‖) := by
  apply of_not_not
  intro f
  have h : Ev (Around fog (planet t x) (planet k x)) :=
    (ev_not.mpr f).mono fun h => le_of_not_ge h
  have u := ((hx.central a.mark).around h haze_small).1
  simp only [planet, toI_ofI] at u
  have e := (a.buffer hx).disjoint ((b.buffer hx).spill (u.mono (by drum [haze])))
  exact ev_not.mp ne e

lemma neighbor (m : Star t) (l : Star k) (ne : Ev (t ≠ k))
    (h : Ev (Hooked x t k)) : Ev (∃ n, NearPair t k n) := by
  simp only [Hooked, ev_exists, ev_and] at h
  obtain ⟨a, p, b, i, j, w⟩ := h
  have ca := hx.central m.mark
  have cb := hx.central l.mark
  obtain ⟨u, e⟩ := ca.around i haze_small
  obtain ⟨v, f⟩ := cb.around j haze_small
  have r : Ev (Hit (M (pin x)) Cyl.inside (toI a) p (toI b)) := by
    apply chamber_hit hx.small (ca.close u haze_small) (cb.close v haze_small)
    filter_upwards [w, e, f] with _ w e f; rwa [e, f]
  have left := (m.buffer hx).spill (u.symm.mono (by drum [haze]))
  have right := (l.buffer hx).spill (v.symm.mono (by drum [haze]))
  suffices h : Ev (s.Adj t k ∨ s.Adj k t) from h.mono nearPair_of_adj
  rcases ev_or.mp (.of_forall (le_total (toI a 0) (toI b 0))) with d | d
  · exact ev_or.mpr (.inl (left.clear right ne hx ((r.and d).mono fun g => ⟨g.2, p, g.1⟩)))
  · exact ev_or.mpr (.inr (right.clear left (ne.mono Ne.symm) hx
      ((r.and d).mono fun g => ⟨g.2, _, g.1.rev⟩)))

end SetDial

/-! ## Aim between adjacent stars -/

def Focus [UIdx] (x : Param) (v w : Vertex) (q : Half) :=
  Around (budget * s.b) v.x w.x ∧
  ∃ h : Half, fog * rad v.x ≤ h.sign * (w.x 0 - v.x 0) ∧
    ∃ n, rad n = 1 ∧ rad (n - axis) ≤ 0.001 ∧ (h ≠ q → n = axis) ∧
      Through (Phys (pin x)) X (v.x 0) (sp v.x, sp (v.k n)) (w.x 0) ∧
      Around (s.r / fog) w.x (Flight.pos (Phys (pin x)) v.x (sp (v.k n)) (w.x 0))

section
open scoped SmoothBranching.Ultra.Grow
omit [Stock] [SiteCore] [Deal] [ChangeAPI]

lemma q_tangent (x y : V 4) : lag x y * depth y ≤ qTime (y 0) - qTime (x 0) := by
  have e : Real.exp (lag x y) * depth y = depth x := by
    rw [depth, depth, ←Real.exp_add]; unfold lag; congr 1; abel
  have v := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (lag x y)) (depth_pos y).le
  rw [e, add_mul, one_mul] at v
  change _ ≤ -depth y - -depth x
  rw [neg_sub_neg]; exact le_sub_iff_add_le.mpr v

lemma q_gap {x y : V 4} {b} (hx : x ∈ inside) (hy : y ∈ inside) (h : Half)
    (p : b ≤ (h.sign * lag x y) * depth x)
    (q : b ≤ (h.sign * lag x y) * depth y) :
    b ≤ h.sign * (ofI y 0 - ofI x 0) := by
  rw [ph_time hx, ph_time hy]
  cases h
  · exact p.trans (by simpa [lag, Half.sign] using q_tangent y x)
  · exact q.trans (by simpa [lag, Half.sign] using q_tangent x y)

lemma depth_cost {x y : Hy (V 4)} (h : lag x y ≺ 1) : depth x ≐ depth y := by
  have a : Real.exp (lag x y) ↝ₛ 1 := by
    simpa only [Real.exp_zero] using (near_zero_iff.mpr h).map Real.continuous_exp.continuousAt
  have e : Ev (Real.exp (lag x y) * depth y = depth x) := by
    apply Ev.of_forall; intro
    rw [depth, depth, ←Real.exp_add]; unfold lag; congr 1; abel
  ugrow [e, a.shA one_ne_zero]

lemma depth_p (x : Hy (V 4)) : Ev (0 < depth x) := .of_forall (depth_pos x)
lemma ph_r (x : Hy (V 4)) : Ev (0 < rad (ofI x)) := .of_forall (rad_pos_iff.mpr (ph_in x))

lemma Central.neighborhood {x y : Hy (V 4)} (c : Central x)
    {d e : Hy ℝ} (h : y ≋[d] x) (s : d ≺ 1) (u : d ≺ e) (p : Ev (0 < e)) :
    Ev (Around e (ofI x) (ofI y)) := by
  unfold Around
  ugrow [(c.ofI_close h.symm s).symm.est, c.radius, u, p, ph_r x]

end

omit [ChangeAPI] in
lemma unit_gap {x y : Hy (V 4)} (c : Central x) (k : Central y)
    (d : x ≋[unit] y) {h : Hy Half}
    (p : Ev (0 < h.sign * lag x y)) (q : h.sign * lag x y ≐ unit) :
    Ev (Around (budget * s.b) (ofI x) (ofI y)) ∧
    Ev (fog * rad (ofI x) ≤ h.sign * (ofI y 0 - ofI x 0)) := by
  refine ⟨c.neighborhood d.symm (by drum []) (by drum []) (by drum []), ?_⟩
  have b : lag x y ≺ 1 := by unfold lag; drum [(d.symm.compV 0).val]
  have i : Ev (fog * rad (ofI x) ≤ (h.sign * lag x y) * depth x) := by
    drum [haze, c.radius, p, q, depth_p x]
  have j : Ev (fog * rad (ofI x) ≤ (h.sign * lag x y) * depth y) := by
    drum [haze, c.radius, p, q, depth_p y, depth_cost b]
  filter_upwards [c.in_inside, k.in_inside, i, j] with _ v w a b using q_gap v w h a b

/-- Short step, chosen either way -/
def Fletch (n : Hy Nib) := Skip n.leg

variable {n : Hy Nib}

namespace Fletch

variable (j : Fletch n) (hx : SetDial x)
include j

section
omit [SiteCore] [Deal] [ChangeAPI]

lemma skip : Skip n.leg := j
lemma op : Fletch n.op := j
lemma on : On n.star n := nib_skip n j

lemma mark : Mark n.tip := j.on.mark
lemma sound : Sound n := j.on.sound

end

include hx

lemma central : Central (center n.tip x) := hx.central j.mark

lemma hop : center n.tip x ≋[unit] center n.op.tip x := by
  refine ((hx.warp j.mark).mono (by drum [])).trans (Close.trans ?_ ((hx.warp j.op.mark).symm.mono (by drum [])))
  rcases half_cases n.h with e|e
  · refine j.skip.tap.close.congr ?_ ?_
    all_goals filter_upwards [e] with _ e; simp only [Nib.tip, Nib.op, e]; rfl
  · refine j.skip.tap.close.symm.congr ?_ ?_
    all_goals filter_upwards [e] with _ e; simp only [Nib.tip, Nib.op, e]; rfl

lemma gap :
    Ev (Around (budget * s.b) (planet n.tip x) (planet n.op.tip x)) ∧
    Ev (fog * rad (planet n.tip x) ≤ n.h.sign * (planet n.op.tip x 0 - planet n.tip x 0)) := by
  apply unit_gap (j.central hx) (j.op.central hx) (j.hop hx)
  all_goals
    have e : Ev (n.h.sign * lag (center n.tip x) (center n.op.tip x) = span n.leg x) := by
      apply Ev.of_forall; intro
      simp only [Nib.tip, Nib.op]
      cases n.h <;> simp [Half.sign, lag, span, time, Half.op]
    drum [e, j.skip.span_size hx]

lemma axis_tiny : Ev (rad (n.sky x - axis) ≤ 0.001) := by
  have b : n.sky x - axis ↝ₛ 0 := near0.mpr (by drum [j.sound.error hx j.mark])
  have p := b.map continuous_rad.continuousAt
  exact p.mem (ge_mem_nhds (by simp; norm_num))

lemma axis_exact : Ev (n.h ≠ quiet n.star → n.sky x = axis) := by
  obtain ⟨_, _, _, l⟩ := j.mark.look hx
  filter_upwards [l.pilot_sky, j.on.ev, ready] with _ h a g e
  have k : pilot n.tip = n := (g.axial_of a e).symm
  rwa [k] at h

def landing [UIdx] (n : Nib) (x : Param) :=
  land (M (pin x)) (center n.tip x) (time n.op.tip x - time n.tip x) (n.p x)

lemma ticket :
    Ticket (pin x) (center n.tip x) (time n.op.tip x - time n.tip x) (n.p x) := by
  have a : time n.op.tip x ≋[unit] time n.tip x := (j.hop hx).symm.compV 0
  exact ⟨hx.small, j.central hx, near_zero_iff.mpr (by drum [a.val]), j.sound.mass hx⟩

lemma lands : landing n x ≋[s.r / s.b^6] center n.op.tip x := by
  have c := fly_compare (r := time n.op.tip x) (j.ticket hx)
    (by drum []) (j.sound.close hx).symm .rfl
  have d : sp (landing n x) ≋[s.r / s.b^6] sp (n.op.event x) := by
    refine c.fst.congr ?_ ?_
    · exact .of_forall (by intro; simp [landing, land, fly, time])
    · filter_upwards [j.sound.flies hx] with _ h
      rw [n.event_time]
      exact congrArg Prod.fst h.2
  have e : landing n x 0 ≋[s.r / s.b^6] n.op.event x 0 :=
    .of_eq (.of_forall (by intro; rw [n.op.event_time]; simp [landing, land, time]))
  refine Close.trans ?_ (j.op.sound.close hx)
  simpa only [tx_sp] using e.txV d

lemma lands_near : Ev (Around (s.r / fog) (planet n.op.tip x) (ofI (landing n x))) :=
  (j.op.central hx).neighborhood (j.lands hx) (by drum []) (by drum [haze]) (by drum [haze])

lemma lands_time : Ev (ofI (landing n x) 0 = planet n.op.tip x 0) := by
  have c := j.op.central hx
  filter_upwards [c.in_inside, (c.close (j.lands hx).symm (by drum [])).in_inside] with _ a b
  rw [planet, ph_time a, ph_time b]
  simp [landing, land, time]

lemma land_ray : Ev (Hit (Phys (pin x)) X (planet n.tip x)
    (sp ((crown n.tip x).k (n.sky x))) (ofI (landing n x))) := by
  filter_upwards [(j.ticket hx).inner, hx.key, hx.inside j.mark, j.mark.rack_seat hx,
    j.sound.tip_wav hx j.mark, (j.sound.freq hx).2] with _ a k b r e f
  rw [crown, (perch n.tip x).sp_phys_k (inside_frame b)]
  have g : Hit (Phys (pin x)) X (planet n.tip x) (n.u x) (ofI (landing n x)) :=
    (k.ph_hit a).smul (inv_pos.mpr f)
  have z := g.smul r.pos
  rw [e, tipWav, smul_inv_smul₀ r.pos.ne'] at z
  exact z

lemma focus : Ev (Focus x (crown n.tip x) (crown n.op.tip x) (quiet n.star)) := by
  filter_upwards [(j.gap hx).1, (j.gap hx).2, j.sound.sky_rad hx j.mark, j.axis_tiny hx, j.axis_exact hx,
    j.lands_time hx, j.lands_near hx, j.land_ray hx] with _ a b r d e t h k
  have p := k.1
  rw [t] at p
  have s : Around (s.r / fog) (planet n.op.tip x)
      (Flight.pos (Phys (pin x)) (planet n.tip x) (sp ((crown n.tip x).k (n.sky x)))
        (planet n.op.tip x 0)) := by
    rwa [←t, Flight.pos, k.2, tx_sp]
  exact ⟨a, n.h, b, n.sky x, r, d, e, p, s⟩

end Fletch

omit [SiteCore] [Deal] [ChangeAPI] in
lemma SetUp.crown_place [UIdx] (g : SetUp) {t : Tick} (p : s.Post t) x :
    crown (s.place t) x = crown t x := by
  rw [crown, g.perch_place p]; rfl

lemma SetDial.focus (hx : SetDial x) (h : Ev (∃ n, NearPair t k n)) :
    Ev (Focus x (crown t x) (crown k x) (quiet t)) := by
  obtain ⟨n, a⟩ := ev_exists.mp h
  have j : Fletch n := a.mono (·.1)
  filter_upwards [a, j.focus hx, j.mark.ev, j.op.mark.ev, ready] with _ a h m l g
  rw [←a.2.1, ←a.2.2]
  simp only [Nib.star, g.crown_place m.post, g.crown_place l.post]; exact h

/-! ## Physical frames -/

def roof : ℝ := cutAll 0.201

def run [UIdx] := basisF.p * repeats

omit [Stock] [SiteCore] [Deal] [ChangeAPI] in
lemma roof_pos : 0 < roof := zero_lt_one.trans (cutAll_pos _)

section
open SmoothBranching.Extensions
omit [Stock] [SiteCore] [Deal] [ChangeAPI]

lemma clock_phys [Console] {θ} (v : Vertex) (h : v.x ∈ inside)
    (c : v.L • v.E.col 0 = Z θ v.x) :
    table.Y θ v.phys.x = v.phys.L • (v.phys.E *ᵥ tx 1 0) := by
  dsimp only [Vertex.phys]
  have m : v.E *ᵥ tx 1 0 = v.E.col 0 := by
    rw [←up_tx, Shop.up, Matrix.mulVec_single]; simp
  rw [←Matrix.mulVec_mulVec, m, ←smul_smul, ←Matrix.mulVec_smul, c, z_in h]

lemma phys_post (v : Vertex) (a : ℝ) :
    Vertex.phys { v with x := post a v.x } = v.phys.scale (Real.exp (-a)) := by
  dsimp only [Vertex.phys, Vertex.scale]
  have e : ofI (post a v.x) = Real.exp (-a) • ofI v.x := by
    simpa only [post, Ch.sgn, neg_one_mul] using! place_shift .i v.x a
  rw [e, post_time, post, frame_shift, neg_add_rev, Real.exp_add, mul_assoc]

lemma plate_phys_size {v : Hy Vertex} {E}
    (h : Central v.x) (k : v.E ↝ₛ E) :
    ‖v.phys.E‖ ≲ 1 := by
  have m := h.look.map (contDiff_frame .i).continuous.continuousAt
  simp only [post, frame_shift] at m
  exact Near.shB (Filter.Tendsto.matrix_mul m k)

end

section
omit [ChangeAPI]

omit [Deal] [SiteCore] in
lemma SetUp.tour [UIdx] (g : SetUp) : s.P = Cyl.shift (run : ℤ) := by rw [g.clocked, run, Nat.cast_mul]

lemma Chime.crown_echo [UIdx] {x : Param} (c : Chime x) {t : Tick} (p : s.Post t) d :
    crown (s.shift d t) x = (crown t x).scale (2 ^ (-d * run)) := by
  rw [crown, c.perch_echo p]
  change Vertex.phys { perch t x with x := post _ (perch t x).x } = _
  rw [phys_post, ←exp_shift, shift_mul, Int.cast_neg, neg_mul, ←c.tour]
  rfl

lemma roof_plenty : Ev (2 / budget ≤ roof) := by drum [Ev.of_forall roof_pos]

end

namespace SetDial
open Stabilization

variable (hx : SetDial x) (m : Mark t)
include hx m

lemma crown_cont : Ev (ContinuousWithinAt (crown t) cube x) :=
  (m.peg.perch_cts hx).mono fun c => c.shThen Vertex.continuous_phys.continuousAt

lemma clock : Ev (basisF.Y (pin x) (crown t x).x =
    (crown t x).L • ((crown t x).E *ᵥ tx 1 0)) := by
  filter_upwards [hx.inside m, m.perch_col hx] with _ h c using clock_phys _ h c

lemma cabin : Ev ((crown t x).x ∈ cavity basisF.ρ) := (hx.central m).cabin hire.ρ

lemma tube : Ev ((crown t x).x ∈ domI ∧ rad (sp (toI (crown t x).x)) < basisF.w) := by
  simp only [crown, Vertex.phys, toI_ofI]
  exact ev_and.mpr ⟨.of_forall (ofI_mem _), (hx.central m).rad_sp.mem (gt_mem_nhds hire.w.1)⟩

lemma ready_site (j : Ev (s.Here t)) : Ev (Ready roof budget (basisF.g (pin x)) (crown t x)) := by
  have c := hx.central m
  obtain ⟨_, _, _, l⟩ := m.look hx
  have v : Ev (center t x 0 ∈ Ico 0 s.P) := by
    filter_upwards [hx.measured, m.ev, j] with _ h m j using h.here m.post j
  have dep : depth (center t x) ≐[Budget.level 1] 1 := by
    have lo := v.mono (fun r => Real.exp_le_exp.mpr (neg_le_neg r.2.le))
    have hi := v.mono (fun r => Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.1))
    have a := size_std (tune.P.map (fun u => Real.exp (-u))) (.of_forall (Real.exp_pos _))
    unfold depth
    drum [lo, hi, a, Ev.of_forall (Real.exp_pos (-s.P))]
  show Ev _
  boat
  · filter_upwards [m.perch_seat hx, c.in_inside] with _ r d
    exact (Seat.phys r (inside_frame d)).good (ph_in _)
  · filter_upwards [hx.cabin m, roof_plenty] with _ h a
    exact (div_nonpos_of_nonpos_of_nonneg h.1.le (rad_nonneg _)).trans (sub_nonneg.mpr a)
  · change Ev (rad (ofI (center t x)) ∈ Icc _ _)
    exact ev_and.mpr ⟨by drum [dep, c.radius, ph_r (center t x)], by drum [dep, c.radius]⟩
  · have a := l.unit_lim.shA one_ne_zero
    change Ev (depth (center t x) * (perch t x).L ∈ Icc _ _)
    exact ev_and.mpr ⟨by drum [dep, a, depth_p (center t x), (m.perch_seat hx).mono (·.pos)], by drum [dep, a]⟩
  · unfold crown
    drum [plate_phys_size (v := perch t x) c l.frame_lim]

lemma round_eye : Ev (IsRound (plate t x) ((perch t x).E.col 0) 0.0001) := by
  obtain ⟨u, _, _, l⟩ := m.look hx
  have a : Continuous (fun A : Mat 4 4 => A.col 0) :=
    continuous_pi (fun j => by change Continuous (fun A : Mat 4 4 => A j 0); fun_prop)
  have z := l.plate_lim.prodMk (l.frame_lim.map a.continuousAt)
  simp only [nest_col] at z
  have r : IsRound (hub u) (erect (hub u)) 0.0001 := by
    rw [erect, up_tx]; exact (round u).smul (inv_pos.mpr (plumb u).hurdle)
  filter_upwards [Tendsto.eventually z r.eventually, l.seat] with _ h v using h v.sliced.isSymm

end SetDial

/-! ## Opening the sectors -/

section
omit [Stock] [SiteCore] [Deal] [ChangeAPI]
open Branching.Rig.Flight SmoothBranching.Rig.Flight

lemma cone_expand {C B} (cb : C ≤ B) {c ν g h x p} (v : Flight.Cone c C ν g h x p) :
    Flight.Cone c B ν g h x p := by
  have co q : Flight.cost C ν x q ≤ Flight.cost B ν x q :=
    mul_le_mul_of_nonneg_right cb (Real.exp_pos _).le
  refine ⟨⟨v.segment, ?_, ?_⟩, ?_⟩
  · intro hc e
    obtain ⟨q, k, r, u⟩ := v.future hc e
    exact ⟨q, k, r.trans (mul_le_mul_of_nonneg_right cb (rad_nonneg _)), u⟩
  · intro q k
    have z := v.bounds q k
    refine ⟨z.lower.trans (mul_le_mul_of_nonneg_right cb (rad_nonneg _)),
      z.upper.trans (mul_le_mul_of_nonneg_right cb (add_nonneg (rad_nonneg _) (abs_nonneg _))), fun w => ?_⟩
    refine (z.flow w).trans (mul_le_mul_of_nonneg_right (co q) ?_)
    exact add_nonneg (div_nonneg (norm_nonneg _) (rad_nonneg _)) (mul_nonneg (norm_nonneg _) (rad_nonneg _))
  · exact fun q k w j => (v.lens q k w j).trans
      (mul_le_mul_of_nonneg_right (co q) (div_nonneg (norm_nonneg _) (rad_nonneg _)))

lemma unique_expand {C B} (cp : 0 < C) (cb : C ≤ B) {c g h x p y q}
    (v : Flight.Unique c C g h x p y q) : Flight.Unique c B g h x p y q :=
  fun u => v (u.trans (div_le_div_of_nonneg_left (rad_nonneg _) cp cb))

lemma sector_angle {g v} (w : Seat g v) (inside : v.x ∈ Cyl.inside)
    (r : IsRound (g v.x) (v.E.col 0) 0.0001)
    (eye : |dir (sp (v.k axis)) 2| ≤ 0.7)
    {B x p} (pb : B⁻¹ ≤ 0.01)
    (f : Launch B v.phys (Kit.sectors 0 .future) x p) :
    |dir p 2| ≤ 0.9 := by
  obtain ⟨n, e, a, k⟩ := f.angle
  rw [v.sp_phys_k (inside_frame inside)] at k
  have err : |dir p 2 - dir (sp (v.k n)) 2| ≤ 0.01 :=
    (norm_le_pi_norm _ 2).trans (k.trans pb)
  rw [abs_le] at eye err ⊢
  change min (rad (n - axis)) (rad (n + axis)) ≤ 0.01 at e
  rcases min_le_iff.mp e with h|h
  · have u := abs_lt.mp (w.sky_sub r a rad_axis)
    have j := abs_le.mp (rad_eye (dir (sp (v.k n)) - dir (sp (v.k axis))))
    rw [Pi.sub_apply] at j
    constructor <;> linarith only [u, j, eye, err, h]
  · have u := abs_lt.mp (w.sky_add r a rad_axis)
    have j := abs_le.mp (rad_eye (dir (sp (v.k n)) + dir (sp (v.k axis))))
    rw [Pi.add_apply] at j
    constructor <;> linarith only [u, j, eye, err, h]

end

def Beamlet [UIdx] (t : Tick) (x : Param) (h : Half) :=
  Flight.Launch budget (crown t x) (Kit.sectors 0 h)

namespace SetDial

variable (hx : SetDial x)
include hx

lemma beam_start (m : Mark t) {h : Hy Half} {a : Hy (V 4)} {p : Hy (V 3)}
    (f : Ev (Beamlet t x h a p)) {R} (hr : 0 < R) :
    Ev (Dance.Start R h a p) := by
  have c := hx.central m
  have d : Ev (Around budget⁻¹ (ofI (center t x)) a) := by
    filter_upwards [f] with _ f
    unfold Around; rw [mul_comm, ←div_eq_mul_inv]; exact f.near
  obtain ⟨u, e⟩ := c.around d (by drum [])
  have pb : Ev (budget⁻¹ ≤ 0.01) := by drum []
  obtain ⟨_, _, _, l⟩ := m.look hx
  filter_upwards [(c.close u (by drum [])).cabin hr, e, f, m.perch_seat hx, hx.inside m, hx.round_eye m,
      l.eye, pb] with _ j e f w i r eye pb
  rw [e] at j
  refine ⟨j, f.unit, fun h => sector_angle (x := a) w i r eye pb ?_⟩
  rw [←h]; exact f

lemma beam_cone (m : Mark t) {h : Hy Half} {a : Hy (V 4)} {p : Hy (V 3)}
    (f : Ev (Beamlet t x h a p)) :
    Ev (Flight.Cone Forte.mid budget (Flight.rate brief.θ.S) (Phys (pin x)) h a p) := by
  obtain ⟨C, _, _, hr, v⟩ := hire.extra.clear
  have cb : Ev (C ≤ budget) := by drum []
  filter_upwards [hx.small.ev v, hx.beam_start m f hr, cb] with _ r u b using cone_expand b (r.cone u)

lemma beam_unique (m : Mark t) (j : Mark k) {h : Hy Half}
    {a b : Hy (V 4)} {p q : Hy (V 3)} (f : Ev (Beamlet t x h a p)) (g : Ev (Beamlet k x h b q)) :
    Ev (Flight.Unique Forte.mid budget (Phys (pin x)) h a p b q) := by
  obtain ⟨C, p, _, hr, v⟩ := hire.extra.clear
  have cb : Ev (C ≤ budget) := by drum []
  filter_upwards [hx.small.ev v, hx.beam_start m f hr, hx.beam_start j g hr, cb] with _ r u w b
  exact unique_expand (zero_lt_one.trans_le p) b (r.unique u w)

end SetDial

/-! ## Physical promises in ordinary form -/

omit [Stock] [SiteCore] [Deal] [ChangeAPI] in
lemma Central.stamp_log {z : Hy (V 4)} (c : Central z) :
    ell (ofI z) + z 0 ↝ₛ ell (ofI (0 : V 4)) := by
  have l := (c.ofI_look.map continuous_rad.continuousAt).map
    (Real.continuousAt_log (rad_eq_zero.not.mpr (ph_in _)))
  apply l.congr
  apply Ev.of_forall; intro
  change ell _ = _
  rw [ell, ell, rad_smul, abs_of_pos (inv_pos.mpr (depth_pos _)),
      Real.log_mul (inv_ne_zero (depth_pos _).ne') (rad_eq_zero.not.mpr (ph_in _)),
      Real.log_inv, depth, Real.log_exp, neg_neg, add_comm]

lemma SetDial.bar (hx : SetDial x) (m : Mark t) :
    Ev (|ell (planet t x) + s.tap t.i - ell (ofI (0 : V 4))| ≤ 1) := by
  have h := (hx.central m).stamp_log
  have v := (hx.inset m).stamp.val
  unfold planet
  have z := h.sub (Near.const (ell (ofI (0 : V 4))))
  rw [sub_self] at z
  have e : Ev (ell (ofI (center t x)) + s.tap t.i - ell (ofI (0 : V 4)) =
      (ell (ofI (center t x)) + center t x 0 - ell (ofI (0 : V 4))) - (center t x 0 - s.tap t.i)) := by
    apply Ev.of_forall; intro; abel
  drum [v, z.sh0, e]

structure Pledge [UIdx] (x : Param) : Prop extends chime : Chime x where
  bar {t : Tick} : s.Spot t → |ell (planet t x) + s.tap t.i - ell (ofI (0 : V 4))| ≤ 1
  clock {t : Tick} : s.Spot t → basisF.Y (pin x) (crown t x).x =
    (crown t x).L • ((crown t x).E *ᵥ tx 1 0)
  cabin {t : Tick} : s.Spot t → (crown t x).x ∈ cavity basisF.ρ
  tube {t : Tick} : s.Spot t → (crown t x).x ∈ domI ∧ rad (sp (toI (crown t x).x)) < basisF.w
  ready {t : Tick} : s.Spot t → s.Here t → Ready roof budget (basisF.g (pin x)) (crown t x)
  space {t k : Tick} : s.Spot t → s.Spot k → t ≠ k →
    fog * rad (planet t x) ≤ ‖planet k x - planet t x‖
  vault {t k : Tick} : s.Spot t → s.Spot k → t.row = k.row → (Even t.i ↔ Even k.i) →
    t ≠ k → planet t x 0 ≤ planet k x 0 → Vault x t k
  neighbor {t k : Tick} : s.Spot t → s.Spot k → t ≠ k → Hooked x t k → ∃ n, NearPair t k n
  aim {t k : Tick} : (∃ n, NearPair t k n) → Focus x (crown t x) (crown k x) (quiet t)
  cone {t : Tick} {h a p} : s.Spot t → Beamlet t x h a p →
    Flight.Cone Forte.mid budget (Flight.rate brief.θ.S) (Phys (pin x)) h a p
  unique {t k : Tick} {h a p b q} : s.Spot t → s.Spot k →
    Beamlet t x h a p → Beamlet k x h b q →
    Flight.Unique Forte.mid budget (Phys (pin x)) h a p b q

lemma pledge [Lor.PathTheory] [Lor.PushAPI] : Ev (∀ x ∈ cube, Pledge x) := by
  ship (x hx)
  have d : SetDial x := hx
  show Ev _
  boat
  · exact d.chime
  · ship (t m); exact d.bar (Star.mark m)
  · ship (t m); exact d.clock (Star.mark m)
  · ship (t m); exact d.cabin (Star.mark m)
  · ship (t m); exact d.tube (Star.mark m)
  · ship (t m h); exact d.ready_site (Star.mark m) h
  · ship (t k a b e); exact d.space a b e
  · ship (t k a b e h n l); exact d.vault (Star.mark a) (Star.mark b) e h n l
  · ship (t k a b e h); exact d.neighbor a b e h
  · ship (t k h); exact d.focus h
  · ship (t h a p m f); exact d.beam_cone (Star.mark m) f
  · ship (t k h a p b q m n f g); exact d.beam_unique (Star.mark m) (Star.mark n) f g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop
