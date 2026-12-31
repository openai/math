module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Tracks
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Basic

/-!
# Joining the neck pieces

The storyboard is made before choosing any actual plays.
A stroke relates two poses if there is always a good way
of animating in between them.

* Schedule: `stitch` four walks for the four phases (before dip,
  dipping down, dipping up, after dip), concatenating **nodes** at
  step boundaries.
* Render the actual reel. For dates use equal intervals (the number
  of steps is large but finite; the price here is the valuation of
  the duration, still one). Choose one play per stroke.
* Helper to form walks: subdivide a rewinding or its inverse by depth.

This is abstracting out the run concatenation; the concrete itinerary
and poses are in `Step`.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WindingPlacement
open Analysis.AsymptoticField Asymptotic.Wind LaunchLabels LaunchLabels.Address Cadence
open BufferedCylinder LaunchDepth Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section

namespace Story

/-! ## Stitching walks -/

section
omit [Scale]
variable {α : Type} {r : α → α → Prop} {a b m n : ℕ} {u v y : α} {X Y : ℕ → α}

structure Run (r : α → α → Prop) (X : ℕ → α) (a b : ℕ) (u v : α) : Prop where
  start : X a = u
  stop : X b = v
  edge {i} : a ≤ i → i < b → r (X i) (X (i + 1))

def Walk (r : α → α → Prop) (n : ℕ) (u v : α) : Prop :=
  ∃ X, Run r X 0 n u v

theorem Run.extend (h : Run r X a b u v) (an : a ≤ n) (bn : b ≤ n)
    (e : EqOn Y X (Iic n)) : Run r Y a b u v where
  start := (e an).trans h.start
  stop := (e bn).trans h.stop
  edge ai ib := by rw [e (ib.le.trans bn), e (Nat.le_trans ib bn)]; exact h.edge ai ib

theorem Walk.one (h : r u v) : Walk r 1 u v := by
  refine ⟨fun i => if i = 0 then u else v, rfl, rfl, ?_⟩
  intro i _ hi
  obtain rfl := Nat.lt_one_iff.mp hi
  exact h

theorem Walk.extend (w : Walk r n u v) (e : X a = u) :
    ∃ Y, EqOn Y X (Iic a) ∧ Run r Y a (a + n) u v ∧ ∀ i, a + n ≤ i → Y i = v := by
  obtain ⟨Z, h⟩ := w
  let Y := fun i => if i < a then X i else Z (min (i - a) n)
  have trap i (hi : a + n ≤ i) : Y i = v :=
    (ite_eq_right (by omega : ¬i < a)).trans (by rw [min_eq_right (by omega), h.stop])
  have next {i} (hi : a ≤ i) (hi' : i ≤ a + n) : Y i = Z (i - a) := by
    unfold Y; rw [ite_eq_right hi.not_gt, min_eq_left (by omega)]
  have mid : Y a = u := by rw [next le_rfl (by omega), Nat.sub_self, h.start]
  refine ⟨Y, ?_, ⟨mid, trap _ le_rfl, ?_⟩, trap⟩
  · intro i hi
    rcases (mem_Iic.mp hi).eq_or_lt with rfl | hi
    · exact mid.trans e.symm
    exact ite_eq_left hi
  intro i hi hi'
  rw [next hi hi'.le, next (by omega) hi', show i + 1 - a = i - a + 1 by omega]
  exact h.edge zero_le (by omega)

theorem Walk.trans (w : Walk r m u v) (w' : Walk r n v y) : Walk r (m + n) u y := by
  obtain ⟨_, h⟩ := w
  obtain ⟨Y, e, g, -⟩ := w'.extend h.stop
  have f := h.extend zero_le le_rfl e
  exact ⟨Y, f.start, g.stop, fun {i} hi hi' =>
    (lt_or_ge i m).elim (f.edge hi) (fun h => g.edge h hi')⟩

end

/-! ## Poses -/

open Quiet (Supported Sound)

/-- Two ways of laying out all labels for the start of the dip:
`dock` (how they truly start the dip); `refuge` (all in the small ball,
but on A lanes exactly correct). -/
structure Harbor where
  core : 𝓡
  dock : AsymptoticVector3 → AsymptoticVector3
  refuge : AsymptoticVector3 → AsymptoticVector3

/-- Pose. During the dip `chart` stays *at the dock*. -/
structure Node where
  depth : ℝ
  chart : AsymptoticVector3 → AsymptoticVector3
  thread : AsymptoticVector3 ≃ AsymptoticVector3 := Equiv.refl _

variable [w : Params] [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet] [Address]

structure Sheltered (H : Harbor) : Prop where
  norm : ‖H.core‖ = 1
  ge : 100 ≤ H.core
  left : EqOn H.dock H.refuge (disk ∩ lanes false)
  inside {p} : p ∈ disk → clen (H.refuge p) ≤ H.core / 4
  right {p} : p ∈ disk ∩ lanes true → 100 * H.core < clen (H.dock p)
  shelf : Shelf disk splitDepth H.dock

/-- At a cut in the dip. The thread takes the entire refuge along. -/
structure Submerged (H : Harbor) (u : Node) : Prop where
  chart : u.chart = H.dock
  small : Supported (H.core / 4) u.thread
  warp : Warp u.thread.symm ((splitDepth / u.depth) ^ 2)
  shelf : Shelf disk u.depth (u.thread ∘ H.refuge)

/-- A play of step quality. Enough to transport through
any day or encore shelf, separately for reset and auxiliary. -/
structure Clip (a b : 𝓡) (P : Play) : Prop where
  good : P.Good encoreW 1 neckT neckL univ
  before {t} : t ∈ thicken neckT (Iic a) → P.Rest t id
  after {t} : t ∈ thicken neckT (Ici b) → P.Rest t (P.f b)
  exterior {x} : 1 < ‖x‖ → P.f b x = x

/-- Animation from u to v. In the dip (`wet`) we relate
by thread; otherwise directly by chart. -/
structure Anim (H : Harbor) (wet : Prop) (u v : Node) (a b : 𝓡) (P : Play) : Prop where
  clip : Clip a b P
  chart : ¬ wet → EqOn (P.f b ∘ u.chart) v.chart disk
  thread : wet → P.f b ∘ u.thread = ⇑v.thread
  quiet : wet → ∃ A Q, Reel.Muffle H.core a b P A Q

structure Near (d d' : ℝ) : Prop where
  next : d' ≤ buckle * d
  prev : d ≤ buckle * d'

/-- A stroke guarantees animation for any unit interval of time.
`wet` = in dip; `rise` = depth running upwards. -/
structure Stroke (H : Harbor) (wet rise : Prop) (u v : Node) : Prop where
  near : Near u.depth v.depth
  down : ¬ rise → v.depth ≤ u.depth
  up : rise → u.depth ≤ v.depth
  shelf : ¬ wet → Shelf disk u.depth u.chart
  idle : ¬ wet → u.thread = Equiv.refl _
  idle' : ¬ wet → v.thread = Equiv.refl _
  submerged : wet → Submerged H u
  submerged' : wet → Submerged H v
  play : ∀ a b : 𝓡, a < b → ‖b - a‖ = 1 → ∃ P, Anim H wet u v a b P

/-- Storyboard for all the neck steps. -/
structure Board where
  H : Harbor
  sheltered : Sheltered H
  enter : ℕ
  turn : ℕ
  exit : ℕ
  m : ℕ
  x : ℕ → Node
  enter_pos : 0 < enter
  enter_lt : enter < turn
  turn_lt : turn < exit
  exit_lt : exit < m
  bound : (m : ℝ) ≤ w.B 860
  chart_first : EqOn (x 0).chart (gate₂ t2.m) disk
  chart_last : EqOn (x m).chart (gate₁ 0) disk
  depth_first : (x 0).depth = R₂ t2.m
  depth_last : (x m).depth = R₁ 0
  depth_enter : (x enter).depth = splitDepth
  depth_turn : (x turn).depth = dipDepth
  depth_exit : (x exit).depth = splitDepth
  edge {i} : i < m →
    Stroke H (enter ≤ i ∧ i < exit) (turn ≤ i ∧ i < exit) (x i) (x (i + 1))
  trap {i} : m ≤ i → x i = x m

abbrev surface (H) := Stroke H False False
abbrev dip (H) (rise) := Stroke H True rise

/-- For a balanced excursion use two dipping walks, same step count,
starting and ending at exactly the same node. -/
theorem stitch {H : Harbor} (h : Sheltered H) {a n b : ℕ}
    (ha : 0 < a) (hn : 0 < n) (hb : 0 < b)
    (count : ((a + n + n + b : ℕ) : ℝ) ≤ w.B 860) {u v y z : Node}
    (p : Walk (surface H) a u v)
    (q : Walk (dip H False) n v y)
    (r : Walk (dip H True) n y v)
    (s : Walk (surface H) b v z)
    (e : EqOn u.chart (gate₂ t2.m) disk) (e' : EqOn z.chart (gate₁ 0) disk)
    (du : u.depth = R₂ t2.m) (dv : v.depth = splitDepth) (dy : y.depth = dipDepth)
    (dz : z.depth = R₁ 0) : Nonempty Board := by
  obtain ⟨_, p⟩ := p
  obtain ⟨_, ep, q, -⟩ := q.extend p.stop
  obtain ⟨_, eq, r, -⟩ := r.extend q.stop
  obtain ⟨X, er, s, last⟩ := s.extend r.stop
  replace r := r.extend (Nat.le_add_right ..) le_rfl er
  replace eq := (er.mono (Iic_subset_Iic.mpr (Nat.le_add_right ..))).trans eq
  replace q := q.extend (Nat.le_add_right ..) le_rfl eq
  replace p := p.extend zero_le le_rfl
    ((eq.mono (Iic_subset_Iic.mpr (Nat.le_add_right ..))).trans ep)
  refine ⟨H, h, a, a + n, a + n + n, a + n + n + b, X, ha, by omega, by omega, by omega, count,
    p.start.symm ▸ e, s.stop.symm ▸ e', p.start.symm ▸ du, s.stop.symm ▸ dz,
    q.start.symm ▸ dv, q.stop.symm ▸ dy, r.stop.symm ▸ dv, ?_,
    fun hi => (last _ hi).trans s.stop.symm⟩

  intro i hi
  rcases lt_or_ge i (a + n + n) with hir | hir
  · rw [eq_true hir, and_true, and_true]
    rcases le_or_gt (a + n) i with hiq | hiq
    · rw [eq_true ((Nat.le_add_right ..).trans hiq), eq_true hiq]
      exact r.edge hiq hir
    rw [eq_false hiq.not_ge]
    rcases le_or_gt a i with hip | hip
    · rw [eq_true hip]
      exact q.edge hip hiq
    rw [eq_false hip.not_ge]
    exact p.edge zero_le hip
  rw [eq_false hir.not_gt, and_false, and_false]
  exact s.edge hir hi

namespace Board

/-! ## Rendering -/

variable (b : Board) {i j : ℕ}

theorem m_pos : 0 < b.m := (zero_le.trans_lt b.exit_lt)

def cut (i : ℕ) := neck + i / b.m / 100

theorem first : b.cut 0 = neck := by simp [cut]

theorem last : b.cut b.m = t1.launch := by
  have := b.m_pos
  rw [cut, div_self (by positivity), neck, show t1.launch = Day.launch from rfl]
  ring

theorem strict : StrictMono b.cut :=
  fun _ _ h => add_lt_add_right ((div_lt_div_iff_of_pos_right (by norm_num)).mpr
    ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr b.m_pos)).mpr (Nat.cast_lt.mpr h))) _

theorem norm (h : i < j) : ‖b.cut j - b.cut i‖ = 1 := by
  rw [cut, cut, add_sub_add_left_eq_sub, ← sub_div, ← sub_div, ← Nat.cast_sub h.le,
    norm_div, norm_div, norm_natCast_col (Nat.sub_pos_of_lt h).ne', norm_natCast_col b.m_pos.ne',
    show ‖(100 : 𝓡)‖ = 1 from norm_natCast_col (n := 100) (by decide), div_one, div_one]

abbrev wet (i) := b.enter ≤ i ∧ i < b.exit

theorem can (hi : i < b.m) : ∃ P,
    Anim b.H (b.wet i) (b.x i) (b.x (i + 1)) (b.cut i) (b.cut (i + 1)) P :=
  (b.edge hi).play _ _ (b.strict (Nat.lt_succ_self _)) (b.norm (Nat.lt_succ_self _))

def play (i) := if h : i < b.m then (b.can h).choose else (b.can b.m_pos).choose

theorem anim (hi : i < b.m) :
    Anim b.H (b.wet i) (b.x i) (b.x (i + 1)) (b.cut i) (b.cut (i + 1)) (b.play i) := by
  rw [play, dite_eq_left hi]
  exact (b.can hi).choose_spec

/-- Allocate actual dates and choose plays. -/
def render : Reel := { b, b.H with
  cut := b.cut
  play := b.play
  chart i := (b.x i).chart
  depth i := (b.x i).depth
  thread i := (b.x i).thread
}

theorem through : b.enter < b.exit := b.enter_lt.trans b.turn_lt

theorem base_dip (h : b.enter ≤ i ∧ i ≤ b.exit) : b.render.base i = splitDepth := ite_eq_left h

theorem base_outside (h : i ∉ Ioo b.enter b.exit) : b.render.base i = (b.x i).depth := by
  by_cases hi : b.enter ≤ i ∧ i ≤ b.exit
  · rw [b.base_dip hi]
    rcases hi.1.eq_or_lt with rfl | lo
    · exact b.depth_enter.symm
    rcases hi.2.eq_or_lt with rfl | hi
    · exact b.depth_exit.symm
    exact (h ⟨lo, hi⟩).elim
  exact ite_eq_right hi

theorem base_step [Separated w] (hi : i < b.m) :
    b.render.base (i + 1) ≤ b.render.base i ∧ b.render.base i ≤ buckle * b.render.base (i + 1) := by
  by_cases W : b.wet i
  · rw [b.base_dip ⟨W.1, W.2.le⟩, b.base_dip ⟨Nat.le_succ_of_le W.1, W.2⟩]
    exact ⟨le_rfl, by tfast⟩
  rw [b.base_outside (fun h => W ⟨Nat.le_of_lt_succ h.1, (Nat.lt_succ_self _).trans h.2⟩),
    b.base_outside (fun h => W ⟨h.1.le, h.2⟩)]
  exact ⟨(b.edge hi).down (fun h => W ⟨b.enter_lt.le.trans h.1, h.2⟩),
    (b.edge hi).near.prev⟩

theorem timing [Separated w] : b.render.Timing := { b with
  first := b.first
  last := b.last
  cut_lt h _ := b.strict h
  cut_norm h _ := b.norm h
  down := antitoneOn_of_succ_le ordConnected_Iic fun i _ _ (hi : i < b.turn) =>
    (b.edge ((hi.trans b.turn_lt).trans b.exit_lt)).down fun h => hi.not_ge h.1
  up := monotoneOn_of_le_succ ordConnected_Icc fun i _ h h' =>
    (b.edge ((show i < b.exit from h'.2).trans b.exit_lt)).up ⟨h.1, h'.2⟩
  tail := antitoneOn_of_succ_le ordConnected_Icc fun _ _ h h' =>
    (b.edge h'.2).down fun g => h.1.not_gt g.2
  depth_next hi := (b.edge hi).near.next
  depth_prev hi := (b.edge hi).near.prev
  base := antitoneOn_of_succ_le ordConnected_Iic fun _ _ _ h => (b.base_step h).1
  base_prev hi := (b.base_step hi).2
}

theorem step_lt (h : b.wet i) : i < b.m := h.2.trans b.exit_lt

theorem sub (h : i ∈ Icc b.enter b.exit) : Submerged b.H (b.x i) := by
  rcases h.1.eq_or_lt with rfl | lo
  · exact (b.edge (b.through.trans b.exit_lt)).submerged ⟨le_rfl, b.through⟩
  cases i with
  | zero => exact (Nat.not_lt_zero _ lo).elim
  | succ i =>
    exact (b.edge ((show i < b.exit from h.2).trans b.exit_lt)).submerged'
      ⟨Nat.le_of_lt_succ lo, h.2⟩

theorem dock : b.render.dock = b.H.dock :=
  (b.sub ⟨le_rfl, b.through.le⟩).chart

theorem shelf (hi : i < b.m) : Shelf disk (b.render.base i) (b.x i).chart := by
  by_cases W : b.wet i
  · rw [b.base_dip ⟨W.1, W.2.le⟩, ((b.edge hi).submerged W).chart]
    exact b.sheltered.shelf
  rw [b.base_outside fun h => W ⟨h.1.le, h.2⟩]
  exact (b.edge hi).shelf W

/-- Actual placement matches up; not resetting this one. -/
theorem pitch (hi : i < b.m) :
    EqOn (b.render.endpoint i ∘ b.render.anchor i) (b.render.anchor (i + 1)) disk := by
  change EqOn (((b.play i).f (b.cut (i + 1)) ∘ (b.x i).thread) ∘ (b.x i).chart)
    ((b.x (i + 1)).thread ∘ (b.x (i + 1)).chart) disk
  by_cases W : b.wet i
  · rw [(b.anim hi).thread W, ((b.edge hi).submerged W).chart, ((b.edge hi).submerged' W).chart]
    exact fun _ _ => rfl
  rw [(b.edge hi).idle W, (b.edge hi).idle' W]
  exact (b.anim hi).chart W

/-- Thread is identity at all cuts away from the dip interior.
Use next stroke, or previous at the ends. -/
theorem idle (h : i ∉ Ioo b.enter b.exit) : (b.x i).thread = Equiv.refl _ := by
  have := b.through
  have := b.exit_lt
  simp only [mem_Ioo] at h
  rcases le_or_gt b.m i with m | m
  · obtain ⟨j, hj⟩ : ∃ j, b.m = j + 1 := ⟨b.m - 1, by omega⟩
    rw [b.trap m, hj]
    exact (b.edge (by omega)).idle' (by omega)
  rcases eq_or_ne i b.enter with rfl | ne
  · obtain ⟨j, hj⟩ : ∃ j, b.enter = j + 1 := ⟨b.enter - 1, by have := b.enter_pos; omega⟩
    rw [hj]
    exact (b.edge (by omega)).idle' (by omega)
  exact (b.edge m).idle (by omega)

variable {t : 𝓡}

theorem cmd (hi : i < b.m) (ht : t ∈ b.render.band i) :
    b.render.cmd t = (b.play i).cmd t := by
  obtain ⟨x, ⟨l, r⟩, hx⟩ := ht
  refine Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) ?_
  intro j hj ne
  have h := (b.anim (Finset.mem_range.mp hj)).clip
  rcases ne.lt_or_gt with ji | ij
  · exact (h.after ⟨x, (b.strict.monotone ji).trans l, hx⟩).cmd
  exact (h.before ⟨x, r.trans (b.strict.monotone ij), hx⟩).cmd

theorem cmd_before (ht : t ∈ thicken neckT (Iic neck)) : b.render.cmd t = 0 := by
  rw [← b.first] at ht
  obtain ⟨x, l, hx⟩ := ht
  exact Finset.sum_eq_zero fun i hi => ((b.anim (Finset.mem_range.mp hi)).clip.before
    ⟨x, le_trans l (b.strict.monotone (Nat.zero_le i)), hx⟩).cmd

theorem cmd_after (ht : t ∈ thicken neckT (Ici t1.launch)) : b.render.cmd t = 0 := by
  rw [← b.last] at ht
  obtain ⟨x, l, hx⟩ := ht
  refine Finset.sum_eq_zero fun i hi => ?_
  replace hi := Finset.mem_range.mp hi
  exact ((b.anim hi).clip.after ⟨x, (b.strict.monotone hi).trans l, hx⟩).cmd

omit w [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet] [Address] in
theorem apart_far {c : 𝓡} (big : 100 ≤ c) (norm : ‖c‖ = 1)
    {x y : AsymptoticVector3} (hx : clen x ≤ c / 4) (hy : 100 * c < clen y) :
    1 ≤ ‖x - y‖ := by
  have h := clen_sub_le x (x - y)
  rw [sub_sub_cancel] at h
  rw [← norm, ← norm_clen]
  exact norm_mono (by linarith) (by linarith)

theorem aux_left (hi : i ∈ b.render.dipCuts) {p} (hp : p ∈ disk) :
    clen (b.render.aux i p) ≤ b.H.core / 4 :=
  (b.sub hi).small.inside (Equiv.injective _) (b.sheltered.inside hp)

include b in
theorem recorded [Separated w] :
    ∃ _ : Interlude, Recorded := by
  let r : Interlude := ⟨b.render⟩
  have T : paneT ≤ neckT := by tfast
  have L : paneL ≤ neckL := by tfast
  have dock : reel.dock = b.H.dock := b.dock
  exact ⟨r, {
    timing := b.timing
    play hi := (b.anim hi).clip.good
    before hi := (b.anim hi).clip.before
    after hi := (b.anim hi).clip.after
    exterior hi := (b.anim hi).clip.exterior
    cmd hi := fun _ => b.cmd hi
    cmd_before := b.cmd_before
    cmd_after := b.cmd_after
    pane hi := (b.shelf hi).pane (b.anim hi).clip.good T L
    chart_first := b.chart_first
    chart_last := b.chart_last
    anchor_next hi := b.pitch hi
    dock hi := (b.sub hi).chart.trans b.dock.symm
    thread_trivial hi := b.idle hi
    thread_next hi := (b.anim (b.step_lt hi)).thread hi
    warp hi := (b.sub hi).warp
    aux_here {i} hi := by
      change EqOn ((b.x i).thread ∘ b.H.refuge) ((b.x i).thread ∘ (b.x i).chart) _
      rw [(b.sub hi).chart]
      exact b.sheltered.left.symm.comp_left
    pane_aux h :=
      have hi := b.step_lt h
      ((b.edge hi).submerged h).shelf.pane (b.anim hi).clip.good T L
    apart_aux {i} h t _ hp q hq :=
      have hi := b.step_lt h
      have s := (b.edge hi).submerged h
      have far : 100 * b.H.core < clen ((b.x i).chart q) := by
        rw [s.chart]; exact b.sheltered.right hq
      gap_after (b.anim hi).clip.good L (s.shelf.unit hp.1) ((b.shelf hi).unit hq.1)
        (apart_far b.sheltered.ge b.sheltered.norm (b.aux_left ⟨h.1, h.2.le⟩ hp.1) far) t
    core_norm := b.sheltered.norm
    core_ge := b.sheltered.ge
    small hi := (b.sub hi).small
    left hp := by rw [dock, b.sheltered.left hp]; exact b.sheltered.inside hp.1
    right hp := by rw [dock]; exact b.sheltered.right hp
    aux_left hi := b.aux_left hi
    quiet hi := (b.anim (b.step_lt hi)).quiet hi
    listen h := by
      rw [dock]
      have K : paneL ≤ 1 := by tfast
      exact b.sheltered.shelf.pane h.good T K
  }⟩

end Board

/-! ## Making a stroke -/

omit [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet]

/-- A workspace transition that can be animated on any requested
interval. Optionally, request quiet on the given ball as well. -/
def Move (f : AsymptoticVector3 → AsymptoticVector3) (c : Option 𝓡 := none) : Prop :=
  ∀ a b : 𝓡, a < b → ‖b - a‖ = 1 → ∃ P,
    Clip a b P ∧ P.f b = f ∧
    ∀ r ∈ c, ∃ A Q, Reel.Muffle r a b P A Q

variable {f : AsymptoticVector3 → AsymptoticVector3} {H : Harbor} {u v : Node}

theorem dry {c} (m : Move f c)
    (near : Near u.depth v.depth) (down : v.depth ≤ u.depth)
    (s : Shelf disk u.depth u.chart)
    (idle : u.thread = Equiv.refl _) (idle' : v.thread = Equiv.refl _)
    (eq : EqOn (f ∘ u.chart) v.chart disk) :
    surface H u v :=
  ⟨near, fun _ => down, False.elim, fun _ => s, fun _ => idle, fun _ => idle',
    False.elim, False.elim, fun a b hab norm =>
    let ⟨p, g, e, _⟩ := m a b hab norm
    ⟨p, g, fun _ => e.symm ▸ eq, False.elim, False.elim⟩⟩

theorem wet {rise : Prop} (m : Move f (some H.core))
    (near : Near u.depth v.depth) (down : ¬ rise → v.depth ≤ u.depth)
    (up : rise → u.depth ≤ v.depth)
    (su : Submerged H u) (sv : Submerged H v)
    (eq : f ∘ u.thread = ⇑v.thread) :
    dip H rise u v := by
  refine ⟨near, down, up, fun k => (k trivial).elim, fun k => (k trivial).elim,
    fun k => (k trivial).elim, fun _ => su, fun _ => sv, ?_⟩
  intro a b hab norm
  obtain ⟨p, g, e, q⟩ := m a b hab norm
  exact ⟨p, g, fun k => (k trivial).elim, fun _ => e.symm ▸ eq,
    fun _ => q _ rfl⟩

end Story

end

/-!
## Subdividing a rewinding into priced steps
-/

namespace Story

variable {s : Single} {n m : Hyper ℕ}

section
variable [Params]
/-- Length difference that takes one step to cover. -/
structure Stride (s : Single) (n m : Hyper ℕ) : Prop where
  fits : s.fits m
  lt : n < m
  cost : ratio s (m - n) ≤ buckle

theorem Stride.start (h : Stride s n m) : s.fits n := h.fits.mono h.lt.le
theorem Stride.diff (h : Stride s n m) : s.fits (m - n) := h.fits.sub n
theorem Stride.pos (h : Stride s n m) : 0 < m - n := tsub_pos_of_lt h.lt
theorem Stride.add (h : Stride s n m) : n + (m - n) = m := add_tsub_cancel_of_le h.lt.le
end

theorem ratio_zero (s : Single) : ratio s 0 = 1 := by
  rw [ratio, Single.len_zero, norm_one, Real.sqrt_one]

theorem ratio_mono (hm : s.fits m) (h : n ≤ m) : ratio s n ≤ ratio s m :=
  Real.sqrt_le_sqrt (s.norm_len_mono hm h)

theorem ratio_pos (h : s.fits n) : 0 < ratio s n := one_pos.trans_le (ratio_ge h)

theorem ratio_add (hn : s.fits n) (hm : s.fits m) :
    ratio s (n + m) = ratio s m * ratio s n := by
  rw [ratio, s.len_add hn hm, norm_mul, Real.sqrt_mul (norm_nonneg _), mul_comm]; rfl

theorem ratio_diff (hm : s.fits m) (h : n ≤ m) :
    ratio s m = ratio s (m - n) * ratio s n := by
  rw [← ratio_add (hm.mono h) (hm.sub n), add_tsub_cancel_of_le h]

theorem stride_of_ratio [Params] (hn : s.fits n) (hm : s.fits m) (lt : ratio s n < ratio s m)
    (le : ratio s m ≤ buckle * ratio s n) : Stride s n m := by
  have h := lt_of_not_ge fun g => lt.not_ge (ratio_mono hn g)
  rw [ratio_diff hm h.le, mul_le_mul_iff_of_pos_right (ratio_pos hn)] at le
  exact ⟨hm, h, le⟩

theorem ratio_exists (s : Single) {d : ℝ} (h : 1 ≤ d) : ∃ n, s.fits n ∧ ratio s n = d := by
  obtain ⟨n, hn, e⟩ := s.exists_norm_len (one_le_pow₀ (n := 2) h)
  exact ⟨n, hn, by rw [ratio, e, Real.sqrt_sq (zero_le_one.trans h)]⟩

variable [w : Params] [Separated w]

abbrev count := ⌈w.B 830⌉₊

omit [Scale] in
theorem count_pos : 0 < count := Nat.ceil_pos.mpr (by tfast)

omit [Scale] in
theorem count_le :
    ((count + 2 + count + count + (3 + count) : ℕ) : ℝ) ≤ w.B 860 := by
  push_cast
  have h : (count : ℝ) ≤ w.B 830 + 1 := (Nat.ceil_lt_add_one (by tfast)).le
  linarith only [h, show 4 * w.B 830 + 9 ≤ w.B 860 by tfast]

omit [Separated w] in
theorem Stride.small (h : Stride s n m) : ‖s.len (m - n)‖ ≤ buckle ^ 2 :=
  (Real.sqrt_le_iff.mp h.cost).2

theorem Stride.near (h : Stride s n m) : Near (ratio s n) (ratio s m) where
  next := by
    rw [ratio_diff h.fits h.lt.le]
    exact mul_le_mul_of_nonneg_right h.cost (ratio_pos h.start).le
  prev := (ratio_mono h.fits h.lt.le).trans
    (le_mul_of_one_le_left (ratio_pos h.fits).le (by tfast))

omit [Scale] in
theorem Near.refl {d} (hd : 0 ≤ d) : Near d d :=
  let h := le_mul_of_one_le_left hd (show 1 ≤ buckle by tfast)
  ⟨h, h⟩

omit [Separated w] [Scale] in
theorem Near.symm {d d'} (h : Near d d') : Near d' d := ⟨h.prev, h.next⟩

omit [Separated w] [Scale] in
theorem Near.mul {d d' c} (h : Near d d') (hc : 0 ≤ c) : Near (c * d) (c * d') :=
  ⟨(mul_le_mul_of_nonneg_left h.next hc).trans_eq (mul_left_comm ..),
    (mul_le_mul_of_nonneg_left h.prev hc).trans_eq (mul_left_comm ..)⟩

/-- A span of winding to subdivide; intervals are of gear lengths. -/
structure Span (s : Single) (n m : Hyper ℕ) : Prop where
  lo : s.fits n
  hi : s.fits m
  lt : ratio s n < ratio s m
  le : ratio s m ≤ splitDepth

namespace Span

open Real

theorem walk (h : Span s n m) :
    Walk (fun i j => Stride s i j ∧ j ≤ m) count n m := by
  have hn := ratio_pos h.lo
  have hm := ratio_pos h.hi
  let a := log (ratio s n)
  let d := (log (ratio s m) - a) / count
  have ha : 0 ≤ a := log_nonneg (ratio_ge h.lo)
  have hp : 0 < (count : ℝ) := Nat.cast_pos.mpr count_pos
  have hd : 0 < d := div_pos (sub_pos.mpr (log_lt_log hn h.lt)) hp
  have le : d ≤ w.S 250 :=
    (div_le_iff₀ hp).mpr <| calc
      _ ≤ log splitDepth := sub_le_self _ ha |>.trans (log_le_log hm h.le)
      _ ≤ w.S 250 * w.B 830 := by rw [log_exp]; tfast
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by tfast)
  have pick (i : ℕ) : ∃ k, s.fits k ∧ ratio s k = exp (a + d * i) ∧
      (i = 0 → k = n) ∧ (i = count → k = m) := by
    rcases eq_or_ne i 0 with rfl | ne
    · exact ⟨n, h.lo, by rw [Nat.cast_zero, mul_zero, add_zero]; exact (exp_log hn).symm,
        fun _ => rfl, fun e => (count_pos.ne e).elim⟩
    rcases eq_or_ne i count with rfl | ne'
    · exact ⟨m, h.hi, by rw [show d * count = _ from div_mul_cancel₀ _ hp.ne',
          add_sub_cancel, exp_log hm],
        fun e => (ne e).elim, fun _ => rfl⟩
    obtain ⟨k, hk, eq⟩ := ratio_exists s (one_le_exp (show 0 ≤ a + d * i by positivity))
    exact ⟨k, hk, eq, fun e => (ne e).elim, fun e => (ne' e).elim⟩
  choose X fits eq z top using pick
  have step i : Stride s (X i) (X (i + 1)) := by
    refine stride_of_ratio (fits _) (fits _) ?_ ?_
    · rw [eq, eq, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc]
      exact exp_lt_exp.mpr (lt_add_of_pos_right _ hd)
    rw [eq, eq, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc, exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr le) (exp_pos _).le
  exact ⟨X, z _ rfl, top _ rfl, fun _ hi =>
    ⟨step _, (monotone_nat_of_le_succ (fun i => (step i).lt.le) hi).trans_eq (top _ rfl)⟩⟩

variable {α : Type} {r : α → α → Prop}

theorem ascending (h : Span s n m) (f : Hyper ℕ → α)
    (step : ∀ i j, Stride s i j → j ≤ m → r (f i) (f j)) :
    Walk r count (f n) (f m) :=
  let ⟨X, w⟩ := h.walk
  ⟨f ∘ X, congrArg f w.start, congrArg f w.stop,
    fun a b => step _ _ (w.edge a b).1 (w.edge a b).2⟩

theorem descending (h : Span s n m) (f : Hyper ℕ → α)
    (step : ∀ i j, Stride s i j → j ≤ m → r (f j) (f i)) :
    Walk r count (f m) (f n) := by
  obtain ⟨X, w⟩ := h.walk
  refine ⟨fun i => f (X (count - i)), by rw [Nat.sub_zero, w.stop],
    by rw [Nat.sub_self, w.start], ?_⟩
  intro i _ hi
  have e := w.edge zero_le (show count - (i + 1) < count by omega)
  rw [show count - (i + 1) + 1 = count - i by omega] at e
  exact step _ _ e.1 e.2

end Span

omit [Separated w]
open scoped Built

variable [Address] [Day] [Hall] [Act] [Encore] [LaunchDepth.Cabinet] [ok : Built]
include ok

theorem dipSpan : ∃ n, Span Day.deck.s n toSplit ∧ dayD n = dipDepth := by
  obtain ⟨n, h, e⟩ := ratio_exists Day.deck.s (show 1 ≤ dipDepth by tfast)
  have l : dayD n < dayD toSplit :=
    e.trans_lt ((show dipDepth < splitDepth by tfast).trans_eq beforeDepth.symm)
  exact ⟨n, ⟨h, GridOK.fits_split, l, beforeDepth.le⟩, e⟩

theorem daySpan : Span Day.deck.s (length₁ 0) toSplit where
  lo := fits₁ _
  hi := GridOK.fits_split
  lt := by
    change dayD _ < dayD _
    rw [depth₁, GridOK.top₁, beforeDepth]; tfast
  le := beforeDepth.le

theorem encoreSpan : Span Encore.deck.s 0 Act.extra' where
  lo := Encore.deck.s.fits_zero
  hi := GridOK.fits_extra'
  lt := by rw [ratio_zero, ratio, GridOK.len_extra', ← Real.exp_half]; tfast
  le := by rw [ratio, GridOK.len_extra', ← Real.exp_half]; tfast

end Story

end PressureFeedback.WindingPlacement

end

end OAI.MathematicalPhysics.NavierStokes
