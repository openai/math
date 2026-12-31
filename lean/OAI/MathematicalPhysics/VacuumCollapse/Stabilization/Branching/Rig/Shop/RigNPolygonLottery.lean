module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop.RigNPolygonTension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop

open scoped Names

open_stabilization_methods

/-!
# The clearance lottery

Choose the time displacement at each movable star from a finite grid.
Thanks to the locality of the neighbor repayments, there is *at most
one* bad value for a given pair-test when varying the draw at one end.
This gives simultaneous clearance, including all metric parameters,
even with narrow buffers around positions.

We attach slots to the steps in the same process. Like the clearance
perturbations, these are chosen once, before continuous dials vary.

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

lemma lottery {C I : Type} (checks : Finset C) (key : C → I) (m : ℕ)
    (bad : C → (I → ℕ) → Prop)
    (single : ∀ c ∈ checks, ∀ f g : I → ℕ, (∀ i, f i < m) → (∀ i, g i < m) →
      (∀ i, i ≠ key c → f i = g i) → bad c f → bad c g → f (key c) = g (key c))
    (lt : checks.card < m) :
    ∃ f : I → ℕ, (∀ i, f i < m) ∧ ∀ c ∈ checks, ¬bad c f := by
  classical
  by_contra! h
  let V := checks.image key
  let T := (i : V) → Fin m
  have hp := Nat.zero_lt_of_lt lt
  have : Nonempty T := ⟨fun _ => ⟨0, hp⟩⟩
  let run (t : T) (i : I) := if h : i ∈ V then (t ⟨i, h⟩).val else 0
  have r (t : T) (i) : run t i < m := by
    unfold run; split
    · exact Fin.isLt _
    · exact hp
  have atV (t : T) (i : V) : run t i = t i := dite_eq_left i.property
  have w (t : T) : ∃ c : checks, bad c (run t) := by
    obtain ⟨c, m, b⟩ := h (run t) (r t)
    exact ⟨⟨c, m⟩, b⟩
  choose c b using w
  let k (a : checks) : V := ⟨key a, Finset.mem_image_of_mem _ a.property⟩
  let e (p : T × Fin m) : T × checks :=
    (Function.update p.1 (k (c p.1)) p.2, c p.1)
  have inj : Function.Injective e := by
    rintro ⟨p, x⟩ ⟨q, y⟩ d
    simp only [e, Prod.mk.injEq] at d
    obtain ⟨d, w⟩ := d
    rw [←w] at d
    have eq (i) (h : i ≠ key (c p)) : run p i = run q i := by
      unfold run; split
      · rename_i m
        have n : (⟨i, m⟩ : V) ≠ k (c p) := fun f => h (congrArg Subtype.val f)
        have t := congrFun d ⟨i, m⟩
        rw [Function.update_of_ne n, Function.update_of_ne n] at t
        rw [t]
      · rfl
    apply Prod.ext
    · show p = q
      funext i
      apply Fin.ext; rw [←atV, ←atV]
      by_cases f : i.val = key (c p)
      · rw [f]
        exact single _ (c p).property _ _ (r p) (r q) eq (b p) (by rw [w]; exact b q)
      · exact eq _ f
    · have u := congrFun d (k (c p))
      rwa [Function.update_self, Function.update_self] at u
  have j := Fintype.card_le_of_injective e inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at j
  exact j.not_gt (Nat.mul_lt_mul_of_pos_left lt Fintype.card_pos)

/-- Decode the plug from any arm tick. -/
def socketKey (t : Tick) : Plug := match t.row with
  | .path (.arm a) d => ⟨a, d⟩
  | _ => ⟨.into default, 0⟩

abbrev Lot := Tick → ℕ

inductive Test
  | hop | back | gate | peg | slot
  deriving DecidableEq

def tests : Finset Test := {.hop, .back, .gate, .peg, .slot}

variable [Stock]

section
variable [UIdx]

@[simp] lemma gate_key (p : Plug) : socketKey p.gatePost = p := by
  unfold socketKey Plug.gatePost; rw [Score.gate_row]

@[simp] lemma tip_key (p : Plug) : socketKey p.tip = p := rfl

@[simp] lemma leg_key (p : Plug) : socketKey p.leg = p := by
  unfold socketKey Plug.leg; rw [Score.armLeg_row]

open Classical in
def anchor (t : Tick) := if s.Corner t then warp t 0 else (socketKey t).enter

def pool := (Finset.Icc (-1 : ℤ) 1).biUnion fun i => s.ticks.image (s.shift i)

def checks := pool ×ˢ pool ×ˢ tests

def urn := checks.card + 1

def Ticketed (f : Lot) := ∀ t, f t < urn

open Classical in
def call (f : Lot) (t : Tick) :=
  if Mute t then 0 else f (s.rep t) * s.b^90

def point (f : Lot) := stage (call f)

def slot (f : Lot) (t : Tick) :=
  (warp t 0 + warp t.succ 0) / 2 + f (s.rep t) * s.b^40

def Clash (f : Lot) (t k : Tick) :=
  ∃ x y u, ‖x - point f t‖ ≤ s.b^110 ∧ ‖y - point f k‖ ≤ s.b^110 ∧
    u ∈ cube ∧ Chord (M (pin u)) x y

def Loose (t k : Tick) :=
  s.Spot t ∧ ¬Mute t ∧ s.Spot k ∧ t ≠ k ∧ ¬Kin t k

def Bad (t k : Tick) (f : Lot) : Test → Prop
  | .hop => Loose t k ∧ Clash f t k
  | .back => Loose t k ∧ Clash f k t
  | .gate => s.Spot t ∧ ¬Mute t ∧ |point f t 0 - anchor k| ≤ s.b^110
  | .peg => |slot f t - anchor k| ≤ s.b^55
  | .slot => t ≠ k ∧ |slot f t - slot f k| ≤ s.b^55

structure Compare (t k : Tick) : Prop where
  peg : s.Post t
  peg' : s.Post k
  gap : |t.i - k.i| < s.n

structure Win (f : Lot) : Prop where
  ticket : Ticketed f
  avoids (t k) : Compare t k → ∀ j, ¬ Bad t k f j

def lot := Classical.epsilon Win

lemma anchor_mark {t} (h : s.Corner t) : anchor t = warp t 0 := ite_eq_left h

lemma gate_anchor (p : Plug) : anchor p.gatePost = p.enter := by
  rw [anchor, ite_eq_right (show ¬s.Corner p.gatePost from s.toScore.not_corner_gate _ _), gate_key]

lemma Compare.shift {t k} (h : Compare t k) d : Compare (s.shift d t) (s.shift d k) :=
  ⟨by simpa using h.peg, by simpa using h.peg', by simpa using h.gap⟩

lemma plug_enter_shift (p : Plug) d : (p.shift d).enter = p.enter + d * s.P := by
  simp [Plug.enter, Plug.shift, Plug.gate, Plug.repeatTime, add_mul, add_assoc]

lemma Loose.shift {t k} (h : Loose t k) d : Loose (s.shift d t) (s.shift d k) := by
  unfold Loose; rw [Score.spot_shift, mute_shift, Score.spot_shift]
  obtain ⟨a, b, c, n, m⟩ := h
  exact ⟨a, b, c, (s.toScore.shift_injective d).ne n,
    fun w => m (by simpa using w.shift (-d))⟩

end

variable [SiteCore] [Deal]

namespace SetUp

section
variable [UIdx] (g : SetUp)
include g

omit [SiteCore] [Deal] in
lemma pool_mem {t} (h : s.Post t) (v : |s.period t| ≤ 1) : t ∈ pool :=
  Finset.mem_biUnion.mpr ⟨s.period t, Finset.mem_Icc.mpr (abs_le.mp v),
    Finset.mem_image.mpr ⟨s.rep t, (g.score.post_mem_ticks ((Score.post_rep ..).mpr h)).mpr
      (g.score.rep_here t), Score.shift_rep ..⟩⟩

lemma anchor_echo {t} (h : s.Post t) d : anchor (s.shift d t) = anchor t + d * s.P := by
  rcases h.cases with v | ⟨a, -, e, rfl⟩
  · rw [anchor_mark ((Score.corner_shift ..).mpr v), anchor_mark v, g.warp_echo, post_time]
  · change anchor (s.shift d (Plug.mk a e).gatePost) = anchor (Plug.mk a e).gatePost + _
    rw [←Plug.gatePost_shift, gate_anchor, gate_anchor, plug_enter_shift]

lemma slot_echo (f : Lot) t d : slot f (s.shift d t) = slot f t + d * s.P := by
  unfold slot
  rw [Score.succ_shift, g.warp_echo, g.warp_echo, g.score.rep_shift, post_time, post_time]
  ring

variable {f : Lot} (p : Proper (call f))
include p

lemma point_echo t d : point f (s.shift d t) = post (d * s.P) (point f t) :=
  g.stage_echo p ..

variable (v : ∀ u ∈ cube, GoodKey (pin u))
include v

lemma clash_shift {t k} (h : Clash f t k) d :
    Clash f (s.shift d t) (s.shift d k) := by
  obtain ⟨x, y, u, a, b, w, r⟩ := h
  refine ⟨post (d * s.P) x, post (d * s.P) y, u, ?_, ?_, w, ?_⟩
  · rwa [g.point_echo p, post_sub]
  · rwa [g.point_echo p, post_sub]
  · rwa [←chord_shift, (v _ w).echo g]

lemma bad_shift {t k j} (r : Compare t k) (h : Bad t k f j) d :
    Bad (s.shift d t) (s.shift d k) f j := by
  cases j with
  | hop => exact ⟨h.1.shift d, g.clash_shift p v h.2 d⟩
  | back => exact ⟨h.1.shift d, g.clash_shift p v h.2 d⟩
  | gate => rwa [Bad, Score.spot_shift, mute_shift, g.point_echo p, post_time, g.anchor_echo r.peg',
                 add_sub_add_right_eq_sub]
  | peg => rwa [Bad, g.slot_echo, g.anchor_echo r.peg', add_sub_add_right_eq_sub]
  | slot =>
    obtain ⟨h, b⟩ := h
    exact ⟨(s.toScore.shift_injective d).ne h,
      by rwa [g.slot_echo, g.slot_echo, add_sub_add_right_eq_sub]⟩

lemma extend
    (a : ∀ c ∈ checks, ¬ (Compare c.1 c.2.1 ∧ Bad c.1 c.2.1 f c.2.2))
    (t k) (r : Compare t k) (j) : ¬ Bad t k f j := by
  intro h
  let d := -s.period k
  apply a (s.shift d t, s.shift d k, j) _ ⟨r.shift d, g.bad_shift p v r h d⟩
  refine Finset.mem_product.mpr ⟨g.pool_mem (r.shift d).peg ?_,
    Finset.mem_product.mpr ⟨g.pool_mem (r.shift d).peg' ?_, ?_⟩⟩
  · rw [g.score.period_shift]; exact g.periods r.gap.le
  · simp [g.score.period_shift, d]
  · cases j <;> simp [tests]
end
end SetUp

/-! ## Number of tickets -/

omit [SiteCore] [Deal] in
lemma SetUp.ticks_card [UIdx] (g : SetUp) :
    (s.ticks.card : ℝ) ≤ s.rows.card * (s.N : ℝ) := by
  have w : s.ticks.card ≤ s.rows.card * (Finset.Ico (0 : ℤ) s.N).card :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_image_le)
  rw [Int.card_Ico, sub_zero] at w
  rw [←Int.toNat_of_nonneg g.score.N_pos.le]
  exact_mod_cast w

lemma row_count : ↑s.rows.card ≲ 1 := by
  obtain ⟨c, e⟩ := std_zero_iff.mp tune.plan
  have h : Ev ((s.rows.card : ℝ) = (Score.mk c 0).rows.card) :=
    e.mono fun e => by rw [←e]; rfl
  ugrow [h]

lemma span_count : ↑s.N ≐ ↑s.n := by
  simp only [Score.N, Int.cast_mul]
  drum []

lemma tick_count : ↑s.ticks.card ≲ ↑s.n := by
  have e : Ev (0 ≤ (s.ticks.card : ℝ)) := .of_forall (by intro; positivity)
  drum [e, ready.mono (·.ticks_card), row_count, span_count]

lemma urn_count : ↑urn ≲ (s.n : ℝ)^2 := by
  have p : Ev ((pool.card : ℝ) ≤ 3 * s.ticks.card) := by
    apply Ev.of_forall; intro
    have a : pool.card ≤ (Finset.Icc (-1 : ℤ) 1).card * s.ticks.card :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_image_le)
    norm_num at a
    exact_mod_cast a
  have q : Ev (0 ≤ (pool.card : ℝ)) := .of_forall (by intro; positivity)
  simp only [urn, checks, Finset.card_product, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  drum [p, q, tick_count]

omit [SiteCore] [Deal] in
lemma SetUp.proper [UIdx] (g : SetUp) (a : urn * s.b^90 ≤ s.b^80)
    {f : Lot} (h : Ticketed f) : Proper (call f) where
  size t := by
    have b := g.b_pos
    unfold call; split
    · rw [abs_zero]; positivity
    · rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (h (s.rep t)).le) (pow_nonneg b.le _)).trans a
  mute w := ite_eq_left w
  echo t d := by
    unfold call; rw [g.score.rep_shift]; split
    · rename_i w; rw [ite_eq_left ((mute_shift ..).mp w)]
    · rename_i w; rw [ite_eq_right (mt (mute_shift t d).mpr w)]

lemma proper : Ev (∀ f : Lot, Ticketed f → Proper (call f)) := by
  have w : Ev (urn * s.b^90 ≤ s.b^80) := by drum [urn_count]
  filter_upwards [ready, w] with _ g w using fun _ => g.proper w

/-! ## Varying one draw -/

section
omit [SiteCore] [Deal]

variable [UIdx]

def gapDraw (t : Tick) (f g : Lot) : ℝ := g (s.rep t) - (f (s.rep t) : ℝ)

structure Toss (t k : Tick) (f g : Lot) : Prop extends Compare t k where
  first_ok : Ticketed f
  second_ok : Ticketed g
  agree (i) : i ≠ s.rep t → f i = g i
  diff : g (s.rep t) ≠ f (s.rep t)

namespace Toss

variable {t k : Tick} {f g : Lot} (a : Toss t k f g)
include a

lemma gap_size : 1 ≤ |gapDraw t f g| := by
  have h : (1 : ℤ) ≤ |(g (s.rep t) : ℤ) - f (s.rep t)| := by
    have := a.diff; rw [le_abs]; omega
  unfold gapDraw
  exact_mod_cast h

variable (r : SetUp)
include r

lemma same {i : Tick} (w : |t.i - i.i| ≤ s.n) (e : t ≠ i) :
    f (s.rep i) = g (s.rep i) :=
  a.agree _ (fun h => e (r.rep_inj w h.symm))

lemma call_same {i : Tick} (w : |t.i - i.i| ≤ s.n) (e : t ≠ i) :
    call g i = call f i := by
  unfold call; rw [a.same r w e]

lemma slot_same (e : t ≠ k) : slot g k = slot f k := by
  unfold slot; rw [a.same r a.gap.le e]

lemma point_left (s' : s.Spot t) (m : ¬Mute t) :
    point g t - point f t = (gapDraw t f g * s.b^90) • Shop.up := by
  have h (i) (w : Kin t i) : call g i = call f i :=
    a.call_same r (w.one.trans_le (by have := r.score.length; omega))
      (fun e => by have v := w.one; rw [e, sub_self, abs_zero] at v; omega)
  unfold point
  rw [stage_gap s' h, call, call, ite_eq_right m, ite_eq_right m, gapDraw, sub_mul]

lemma point_same (l : Loose t k) : point g k = point f k := by
  obtain ⟨_, _, sk, ne, p⟩ := l
  have h (i) (w : Kin k i) : call g i = call f i :=
    a.call_same r (by
      have u := abs_le.mp w.one.le; have v := abs_lt.mp a.gap
      rw [abs_le]; omega)
      (by rintro rfl; exact p w.symm)
  unfold point
  apply sub_eq_zero.mp
  rw [stage_gap sk h, a.call_same r a.gap.le ne, sub_self, zero_smul]

end Toss

lemma slot_draw (t : Tick) (f g : Lot) : slot g t - slot f t = gapDraw t f g * s.b^40 := by
  rw [slot, slot, add_sub_add_left_eq_sub, gapDraw, sub_mul]

end

variable {t k : Hy Tick} {f g : Hy Lot}

structure Flip (t k : Hy Tick) (f g : Hy Lot) : Prop where
  toss : Ev (Toss t k f g)

def jump [UIdx] (t : Tick) (f g : Lot) := gapDraw t f g * s.b^90

lemma clash_open [ChangeAPI] (b : Ev (Ticketed f))
    (i : Mark t) (j : Mark k) (h : Ev (Clash f t k)) :
    ∃ (θ : Hy ℝ) (x y : Hy (V 4)), Stress θ ∧
      x ≋[s.b^110] point f t ∧ y ≋[s.b^110] point f k ∧ Fleeting θ x y := by
  simp only [Clash, ev_exists, ev_and] at h
  obtain ⟨x, y, u, hx, hy, d, c⟩ := h
  have p : Requested (call f) := (proper.and b).mono fun w => w.1 f w.2
  have d : SetDial u := d
  have px := Close.tighten .rfl hx
  have py := Close.tighten .rfl hy
  have cx := i.lands ((px.mono (by drum [])).trans (p.stage_nom i))
  have cy := j.lands ((py.mono (by drum [])).trans (p.stage_nom j))
  exact ⟨_, _, _, d.stress, px, py, fleeting d.small cx.center cy.center c⟩

lemma clash_lag [ChangeAPI] (b : Ev (Ticketed f)) (b' : Ev (Ticketed g))
    (i : Mark t) (j : Mark k) (h : Ev (Clash f t k)) (h' : Ev (Clash g t k))
    {d : Hy ℝ} (hd : s.b^110 ≺ d)
    (hx : point f t ≋[d] point g t)
    (a : Ev (sp (point f t) = sp (point g t)))
    (l : Ev (sp (point f k) = sp (point g k))) :
    (point g k 0 - point f k 0) - (point g t 0 - point f t 0) ≺ d := by
  obtain ⟨θ, x, y, p, m, n, w⟩ := clash_open b i j h
  obtain ⟨θ', x', y', p', m', n', w'⟩ := clash_open b' i j h'
  have u := ((m.spV.trans (.of_eq a)).trans m'.spV.symm)
  have v := ((n.spV.trans (.of_eq l)).trans n'.spV.symm)
  have z : ‖sp (y' - x') - sp (y - x)‖ ≺ d := by
    simp only [sp_sub]
    ugrow [hd, (v.symm.sub u.symm).est]
  have c := w.collision w' (((m.mono (by ugrow [hd])).trans hx).trans
    (m'.symm.mono (by ugrow [hd]))) (Close.real.mpr (by drum [p.bound, p'.bound, hd])) z
  have e := (((n'.compV 0).sub (m'.compV 0)).sub ((n.compV 0).sub (m.compV 0))).val
  have r : Ev ((point g k 0 - point f k 0) - (point g t 0 - point f t 0) =
      (point g k 0 - point g t 0) - (point f k 0 - point f t 0)) :=
    .of_forall (sub_sub_sub_comm ..)
  unfold lag at c
  ugrow [c, e, r, hd]

namespace Flip

variable (a : Flip t k f g)
include a

omit [SiteCore] [Deal] in
lemma size : Ev (1 ≤ |gapDraw t f g|) := a.toss.mono (·.gap_size)

lemma jump_size : s.b^110 ≺ jump t f g := by
  unfold jump
  drum [a.size]

lemma slot_moves : s.b^55 ≺ slot g t - slot f t := by
  have w : Ev (slot g t - slot f t = _) := .of_forall (slot_draw t f g)
  drum [a.size, w]

lemma left (i : Ev (s.Spot t)) (m : Ev (¬Mute t)) :
    Ev (point g t - point f t = jump t f g • Shop.up) := by
  filter_upwards [ready, a.toss, i, m] with _ g a i m using a.point_left g i m

lemma time (i : Ev (s.Spot t)) (m : Ev (¬Mute t)) :
    Ev (point g t 0 - point f t 0 = jump t f g) :=
  (a.left i m).mono fun e => by simpa [Shop.up] using congrArg (· 0) e

lemma flight [ChangeAPI] (l : Ev (Loose t k)) :
    (Ev (Clash f t k) → Ev (Clash g t k) → False) ∧
    (Ev (Clash f k t) → Ev (Clash g k t) → False) := by
  have p := a.toss.mono (·.first_ok)
  have q := a.toss.mono (·.second_ok)
  have r : Ev (point f k = point g k) := by
    filter_upwards [ready, a.toss, l] with _ g a l using (a.point_same g l).symm
  simp only [Loose, ev_and] at l
  obtain ⟨i, m, j, -⟩ := l
  have u : Ev (sp (point f t) = sp (point g t)) :=
    (a.left i m).mono fun e => by
      symm; apply sub_eq_zero.mp
      rw [←sp_sub, e]
      rw [up_tx, ←tx_smul, sp_tx, smul_zero]
  have v := r.mono (congrArg sp)
  have w : Ev (point g k 0 - point f k 0 = 0) :=
    r.mono fun e => by rw [e, sub_self]
  have h : point g t ≋[jump t f g] point f t := by
    have b := (a.left i m).mono fun e => (congrArg norm e).trans (norm_smul _ _)
    simp only [Real.norm_eq_abs] at b
    unfold Close; ugrow [b]
  constructor <;> intro b c
  · ugrow [clash_lag p q (Star.mark i) (Star.mark j) b c a.jump_size h.symm u v,
           a.time i m, w]
  · ugrow [clash_lag p q (Star.mark j) (Star.mark i) b c a.jump_size (.of_eq r) v u,
           a.time i m, w]

omit a [Stock] [SiteCore] [Deal] in
private lemma via {x y z d : Hy ℝ} (h : Ev (|x - z| ≤ d)) (j : Ev (|y - z| ≤ d)) : y - x ≲ d :=
  Close.val (Close.trans (y := z) (Close.real.mpr (by ugrow [j]))
    (.symm (Close.real.mpr (by ugrow [h]))))

lemma no [ChangeAPI] (j : Test)
    (h : Ev (Bad t k f j)) (h' : Ev (Bad t k g j)) : False := by
  cases j <;> simp only [Bad, ev_and] at h h'
  · exact (a.flight h.1).1 h.2 h'.2
  · exact (a.flight h.1).2 h.2 h'.2
  · ugrow [via h.2.2 h'.2.2, a.time h.1 h.2.1, a.jump_size]
  · exact a.slot_moves (via h h')
  · refine a.slot_moves (via h.2 ?_)
    filter_upwards [ready, a.toss, h'.1, h'.2] with _ g a e l
    rwa [←a.slot_same g e]

end Flip

lemma single [ChangeAPI] :
    Ev (∀ j ∈ tests, ∀ t k f g, Toss t k f g → Bad t k f j → ¬Bad t k g j) := by
  ship (j m)
  obtain ⟨j', e⟩ := fin_standard tests m
  ship (t k f g a h)
  refine ev_not.mpr fun h' => Flip.no (t := t) (k := k) (f := f) (g := g) ⟨a⟩ j' ?_ ?_
  · filter_upwards [h, e] with _ h e; rwa [←e]
  · filter_upwards [h', e] with _ h e; rwa [←e]

variable [ChangeAPI]

lemma win : Ev (Win lot) := by
  filter_upwards [ready, proper, dial_set, single] with _ g p d e
  apply Classical.epsilon_spec
  have w := lottery checks (fun c => s.rep c.1) urn
    (fun c f => Compare c.1 c.2.1 ∧ Bad c.1 c.2.1 f c.2.2)
  obtain ⟨f, h, a⟩ := w (by
    intro c m f g fh gh agree x y
    by_contra! ne
    exact e _ (Finset.mem_product.mp (Finset.mem_product.mp m).2).2
      _ _ _ _ ⟨x.1, fh, gh, agree, ne.symm⟩ x.2 y.2) (Nat.lt_succ_self _)
  exact ⟨f, h, g.extend (p f h) d a⟩

lemma draw : Requested (call lot) := (proper.and win).mono fun w => w.1 _ w.2.ticket

/-! ## Using the clearance -/

def seed [UIdx] := point lot

structure Buffer (t : Hy Tick) (x : Hy (V 4)) : Prop where
  star : Star t
  dist : x ≋[s.b^120] seed t

omit [SiteCore] [Deal] [ChangeAPI] in
lemma Compare.flip [UIdx] {t k} (h : Compare t k) : Compare k t :=
  ⟨h.peg', h.peg, by rw [abs_sub_comm]; exact h.gap⟩

omit [ChangeAPI] in
lemma compare (a : Peg t) (b : Peg k) (h : s.tap t.i ≋[1] s.tap k.i) :
    Ev (Compare t k) := by
  have w : Ev (|s.tap t.i - s.tap k.i| < s.H) := by drum [h.val]
  filter_upwards [ready, a.ev, b.ev, w] with _ g a b w
  rw [←g.bar_tap, abs_lt] at w
  refine ⟨a, b, ?_⟩
  have l : t.i < s.n + k.i := g.tap_mono.lt_iff_lt.mp (by rw [tap_add]; linarith only [w])
  have r : k.i < s.n + t.i := g.tap_mono.lt_iff_lt.mp (by rw [tap_add]; linarith only [w])
  rw [abs_lt]; omega

namespace Buffer

variable {x y : Hy (V 4)} (a : Buffer t x)
include a

omit [SiteCore] [Deal] [ChangeAPI] in
lemma spill (e : y ≋[s.b^120] x) : Buffer t y := ⟨a.star, e.trans a.dist⟩

lemma warp : x ≋[s.b^75] warp t :=
  (a.dist.mono (by drum [])).trans (draw.stage_nom a.star.mark)

lemma inset : Inset t x := a.star.mark.lands a.warp

lemma hush (h : Ev (Mute t)) : Hushed t x := ⟨a.star, h, a.warp⟩

omit [ChangeAPI] in
lemma range : Ev (‖x - point lot t‖ ≤ s.b^110) := by
  change Ev (‖x - seed t‖ ≤ _)
  drum [a.dist]

lemma clear (b : Buffer k y) (ne : Ev (t ≠ k))
    {u : Hy Param} (d : SetDial u)
    (h : Ev (Chord (M (pin u)) x y)) : Ev (s.Adj t k) := by
  have f := fleeting d.small a.inset.center b.inset.center h
  have r := compare a.star.mark.peg b.star.mark.peg
    ((a.inset.bar.symm.trans (Close.real.mpr f.short.shR).symm).trans b.inset.bar)
  have w : Ev (Kin t k) := by
    by_contra q
    have m : Ev (Mute t ∧ Mute k) := by
      filter_upwards [win, a.star.ev, b.star.ev, ne, d.mem, h, a.range, b.range, r, ev_not.mpr q]
        with _ w i j ne d h l m r q
      have z : Clash lot t k := ⟨_, _, _, l, m, d, h⟩
      exact ⟨of_not_not fun e => w.avoids _ _ r .hop ⟨⟨i, e, j, ne, q⟩, z⟩,
        of_not_not fun e => w.avoids _ _ r.flip .back
          ⟨⟨j, e, i, ne.symm, fun v => q v.symm⟩, z⟩⟩
    exact q (((a.hush m.left).join (b.hush m.right) f |>.and ne).mono
      fun w => w.1.resolve_left w.2)
  rcases ev_or.mp (w.mono (·.direction)) with v|v
  · exact v
  · filter_upwards [(adj_lag v b.warp a.warp).1, h] with _ p h
    exact (h.1.not_gt (sub_pos.mp p)).elim

lemma disjoint (b : Buffer k x) : Ev (t = k) := by
  by_contra n
  have h : Ticket (pin 0) x 0 axis :=
    ⟨dial_zero.small, a.inset.center, .const 0,
     (Near.const axis).shS (by simp [axis])⟩
  have j := h.hit (fun _ z => z.in_inside)
  simp [land, fly] at j
  have e := a.clear b (ev_not.mpr n) dial_zero (j.mono fun w => ⟨le_rfl, _, w⟩)
  exact ev_const.mp ((adj_lag e a.warp b.warp).1.mono fun p => (sub_pos.mp p).false)

lemma gate_sep {p : Hy Plug} (h : Fits p) : ¬ x 0 ≋[s.b^120] p.enter := by
  intro e
  have d : seed t 0 ≋[s.b^120] p.enter := (a.dist.symm.compV 0).trans e
  have r := compare a.star.mark.peg h.gate
    ((a.inset.bar.symm.trans (e.mono (by drum []))).trans h.gate_bar)
  have z : Ev (|seed t 0 - p.enter|≤ s.b^110) := by drum [d.val]
  have m : Ev (Mute t) := by
    filter_upwards [win, a.star.ev, r, z] with _ w i r z
    exact of_not_not fun v => w.avoids _ _ r .gate ⟨i, v, by rw [gate_anchor]; exact z⟩
  exact (a.hush m).gate_time h (e.mono (by drum []))

end Buffer

/-! ## Parking the cut times -/

def slots [UIdx] : Slots :=
  fun t i => slot lot t + i.val * s.b^60

section
omit [ChangeAPI]
section
variable [UIdx]

lemma SetUp.slots_echo (g : SetUp) t d i :
    slots (s.shift d t) i = slots t i + d * s.P := by
  rw [slots, slots, g.slot_echo, add_right_comm]

omit [SiteCore] [Deal] in
lemma SetUp.slots_step (g : SetUp) t {i j} (h : i<j) :
    s.b^60 ≤ slots t j - slots t i := by
  rw [slots, slots, add_sub_add_left_eq_sub, ←sub_mul]
  apply le_mul_of_one_le_left (pow_nonneg g.b_pos.le _)
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast (show i.val + 1 ≤ j.val from h)

omit [SiteCore] [Deal] in
lemma SetUp.slots_mono (g : SetUp) t : StrictMono (slots t) :=
  fun _ _ h => sub_pos.mp ((pow_pos g.b_pos _).trans_le (g.slots_step _ h))

omit [SiteCore] [Deal] in
lemma SetUp.slots_gap (g : SetUp) t {i j} (h : |slots t i - slots t j| < s.b^60) :
    i = j := by
  rcases lt_trichotomy i j with w|w|w
  · exact False.elim ((g.slots_step t w).not_gt (by rw [abs_sub_comm] at h; exact (abs_lt.mp h).2))
  · exact w
  · exact False.elim ((g.slots_step t w).not_gt (abs_lt.mp h).2)

end

lemma anchor_timing (h : Peg t) : anchor t ≋[1] s.tap t.i := by
  rcases h.cases with v|⟨p, w, e⟩
  · exact (.trans (.of_eq (v.ev.mono anchor_mark)) v.inset.bar)
  · exact w.gate_bar.congr (e.mono fun e => by rw [e, gate_anchor])
      (e.mono fun e => by rw [e])

omit [SiteCore] [Deal] in
lemma slot_offset (t : Hy Tick) (i : Hy (Fin 8)) : slots t i ≋[s.b^60] slot lot t := by
  have a : Ev (|(i.val : ℝ)| < 8) := by
    apply Ev.of_forall; intro
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast i.isLt
  rw [Close.real]
  simp only [slots, add_sub_cancel_left]
  ugrow [a]

end

lemma slot_center (t : Hy Tick) :
    slot lot t ≋[s.b^30] ((warp t 0 + warp t.succ 0) / 2) := by
  have a : Ev (|(lot (s.rep t) : ℝ)| < urn) := by
    filter_upwards [win] with _ w
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast w.ticket (s.rep t)
  rw [Close.real]
  simp only [slot, add_sub_cancel_left]
  drum [a, urn_count]

lemma slot_timing (h : Skip t) : slot lot t ≋[1] s.tap t.i := by
  have w : ((warp t 0 + warp t.succ 0) / 2) ≋[1] warp t 0 := by
    have a : Ev ((warp t 0 + warp t.succ 0) / 2 - warp t 0 = (warp t.succ 0 - warp t 0) / 2) :=
      .of_forall (by intro; ring)
    exact Close.real.mpr (by drum [a, (h.tap.close.symm.compV 0).val])
  exact ((slot_center _).mono (by drum [])).trans (w.trans h.start.inset.bar)

lemma slots_separated (a : Skip t) (b : Skip k) (i j : Hy (Fin 8))
    (h : Ev (|slots t i - slots k j| < s.b^400)) :
    Ev (t = k ∧ i = j) := by
  have d := ((slot_offset t i).symm.trans
    (Close.real.mpr (by drum [h]))).trans (slot_offset k j)
  have r := compare a.start.peg b.start.peg
    (((slot_timing a).symm.trans (d.mono (by drum []))).trans (slot_timing b))
  have e : Ev (|slot lot t - slot lot k| ≤ s.b^55) := by drum [d.val]
  have h : Ev (|slots t i - slots k j| < s.b^60) := by drum [h]
  filter_upwards [ready, win, r, e, h] with _ g w r e h
  have l : t = k := of_not_not fun n => w.avoids _ _ r .slot ⟨n, e⟩
  exact ⟨l, g.slots_gap k (by rwa [l] at h)⟩

lemma slots_away (a : Skip t) (b : Peg k) {z : Hy ℝ} (e : z ≋[s.b^75] anchor k)
    (i : Hy (Fin 8)) : Ev (s.b^400 ≤ |slots t i - z|) := by
  by_contra h
  have d : slots t i ≋[s.b^60] z := Close.real.mpr (by drum [(ev_not.mpr h).mono not_le.mp])
  have m := ((slot_offset t i).symm.trans d).trans (e.mono (by drum []))
  have r := compare a.start.peg b
    (((slot_timing a).symm.trans (m.mono (by drum []))).trans (anchor_timing b))
  have m : Ev (|slot lot t - anchor k| ≤ s.b^55) := by drum [m.val]
  apply ev_const.mp
  filter_upwards [win, r, m] with _ w r m using w.avoids _ _ r .peg m

lemma parking (p : Hy Drum)
    (h : ∀ t : Hy Tick, Peg t → p.stamp t ≋[s.b^75] anchor t) :
    Ev (p.Parking s slots) := by
  have m : Ev (∀ t, s.Step t → ∀ i, p.Mid s t (slots t i)) := by
    ship (t a i)
    have a : Skip t := a
    have c (t : Hy Tick) (l : Mark t) : warp t 0 ≋[s.b^75] p.stamp t :=
      ((h t l.peg).trans (.of_eq (l.ev.mono anchor_mark))).symm
    have l := c _ a.start
    have r := c _ a.finish
    have d := (r.sub l).val
    have w : (warp t 0 + warp t.succ 0) / 2 ≋[s.b^75] (p.stamp t + p.stamp t.succ) / 2 := by
      rw [Close.real]; simp only [←sub_div]
      ugrow [(l.add r).val]
    have e := (((slot_offset _ i).mono (by drum [])).trans (slot_center t)).trans
      (w.mono (by drum []))
    have v := a.tap.length
    unfold lag at v
    unfold Drum.Mid Drum.duration
    drum [v, d, e.val]
  have u : Ev (∀ t k, s.Step t → s.Post k → ∀ i, s.b^400 ≤ |slots t i - p.stamp k|) := by
    ship (t k a b i); exact slots_away a b (h k b) i
  have v : Ev (∀ t k i j, s.Step t → s.Step k → |slots t i - slots k j| < s.b^400 → t = k ∧ i = j) := by
    ship (t k i j a b d); exact slots_separated a b i j d
  filter_upwards [ready, m, u, v] with _ g m u v
  exact ⟨fun _ => g.slots_echo _, fun _ => g.slots_mono _, m _, u _ _, v _ _ _ _⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop
