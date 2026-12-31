module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Fits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitCenters

/-!
# Rail geometry

Preparations for the hop and crossing tests (`Hops`, `Tracks`).

* Time bookkeeping. `Nearby`: within half a period.
* Internal: knot and edge indexing, geometry of a
  pair of casts on a common `Rail` (the casts at the two ends
  of the same polygon edge). `Sheet` collects hypotheses.
* External: cast ray calculus, knot spacing preliminaries and
  test coverage. Recall (`Lottery`) `Ripe`, `Lit`, `Light` for
  knot, lens and cast validity; `Window` for the time window
  ± twice the period, covered by tests.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

open scoped Accelerate FastAdditive
set_option autoImplicit false

namespace Shop
open scoped EvRW
open Ep Ray

/-- Stage after obtaining Atlas; available by `Aero.usually` in Altitude. -/
class Studio [Epoch] : Prop extends Material where
  margin : ∃ C : ℝ, Ev (Atlas C)

variable [Epoch] [Studio]

def cost : ℝ := Studio.margin.choose
theorem book : Ev (Atlas cost) := Studio.margin.choose_spec
theorem cost_pos : 0 < cost := Ev.const_iff.mp (book.mono fun h => h.pos)
theorem credit_pos : 0 < cost⁻¹ := inv_pos.mpr cost_pos

/-! ## Dates, half-period range and shorter ranges -/

theorem large : 2 ≤ design.B := Material.flat.wide.large
theorem B_pos : 0 < design.B := (by norm_num : (0 : ℝ) < 2).trans_le large
theorem Δ_huge : 1000 * (design.B + design.τ + 1) < Δ := by
  rw [← Material.period]; exact Material.flat.long.time
theorem huge : 1000 * design.τ < Δ := by linarith [Δ_huge, B_pos]

section
omit [Studio]

theorem mark_eq {i j : ℤ} (h : |mark i - mark j| < Δ) : i = j := by
  by_contra ne
  rw [← mark_sub, mark, abs_mul, abs_of_pos Δ_pos] at h
  have : (1 : ℝ) ≤ |((i - j : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne)
  exact h.not_ge (le_mul_of_one_le_left Δ_pos.le this)

/-- Gate time, epoch i. -/
def tick (i : ℤ) := gateTime + mark i

theorem tick_eq {i j : ℤ} (h : |tick i - tick j| < Δ) : i = j :=
  mark_eq (by rwa [tick, tick, add_sub_add_left_eq_sub] at h)

omit [Epoch] in
theorem rev {x y b : ℝ} (h : |x - y| ≤ b) : |y - x| ≤ b := by
  rwa [abs_sub_comm]

omit [Epoch] in
theorem chain {x y z a b : ℝ} (h : |x - y| ≤ a) (g : |y - z| ≤ b) :
    |x - z| ≤ a + b :=
  (abs_sub_le x y z).trans (add_le_add h g)

variable {t s : ℋ ℝ} {i j : ℋ ℤ}

abbrev Nearby (t s : ℋ ℝ) := Ev (|t - s| ≤ Δ / 2)

theorem Nearby.symm (h : Nearby t s) : Nearby s t := h.mono fun g => rev g

theorem Nearby.span (h : Nearby t s) : Span K.g s t :=
  Span.short ⟨Δ / 2, by simpa using h⟩

omit [Epoch] in
theorem tight (e : t =ₚ s) {r : ℝ} (p : 0 < r) : Ev (|t - s| < r) := by
  exact e.tiny.cv.norm.eventually (gt_mem_nhds (by simpa using p : ‖(0 : ℝ)‖ < r))

theorem Nearby.of (e : t =ₚ s) : Nearby t s :=
  (tight e (half_pos Δ_pos)).mono fun h => h.le

theorem Nearby.window (h : Nearby t s) :
    ∃ j : ℋ ℤ, Ev (Window (t + mark j)) ∧ Ev (Window (s + mark j)) := by
  suffices Ev (∃ j, Window (t + mark j) ∧ Window (s + mark j)) by
    simpa only [Ev.exists_iff, Ev.and_iff] using this
  evt [h]
  obtain ⟨j, g⟩ := (existsUnique_add_zsmul_mem_Ico Δ_pos t 0).exists
  rw [zsmul_eq_mul, zero_add] at g
  obtain ⟨a, b⟩ : 0 ≤ t + mark j ∧ t + mark j < Δ := g
  have w : |t + mark j| ≤ Δ := (abs_of_nonneg a).trans_le b.le
  refine ⟨j, abs_le.mp (w.trans (le_mul_of_one_le_left Δ_pos.le one_le_two)), abs_le.mp ?_⟩
  rw [two_mul, ← sub_add_cancel s t, add_assoc]
  exact (abs_add_le _ _).trans (add_le_add ((rev h).trans (half_le_self Δ_pos.le)) w)

theorem Nearby.tick (h : Nearby (tick i) (tick j)) : Ev (i = j) :=
  h.mono fun g => tick_eq (g.trans_lt (half_lt_self Δ_pos))

theorem half_of_quarter (h : Ev (|t - s| ≤ Δ / 4)) : Nearby t s :=
  h.mono fun g => g.trans (div_le_div_of_nonneg_left Δ_pos.le (by norm_num) (by norm_num))

/-- Short even on short-flight scale. -/
def Brief (t s : ℝ) := |t - s| ≤ design.τ / 3
abbrev Young (t s : ℋ ℝ) := Ev (Brief t s)

end

variable {t s : ℋ ℝ} {i j : ℋ ℤ}

theorem to_brief {x y : ℝ} (h : |x - y| ≤ design.τ / 4) : Brief x y :=
  h.trans (div_le_div_of_nonneg_left tau_pos.le (by norm_num) (by norm_num))

theorem Brief.within {x y : ℝ} (h : Brief x y) : |x - y| ≤ design.τ :=
  h.trans (div_le_self tau_pos.le (by norm_num))

namespace Young

theorem refl (t : ℋ ℝ) : Young t t := by
  evt []; rw [Brief, sub_self, abs_zero]; exact div_nonneg tau_pos.le (by norm_num)

theorem near (h : Young t s) : Nearby t s :=
  h.mono fun g => g.trans (by linarith only [huge, Δ_pos])

theorem span (h : Young t s) : Span K.g s t :=
  h.near.span

/-- If both young on the same clock, then in sky range. -/
theorem both {r : ℋ ℝ} (h : Young t r) (g : Young s r) : Ev (|t - s| ≤ design.τ) := by
  evt [h, g]
  exact (chain h (rev g)).trans (by linarith only [tau_pos])

theorem sync {u v : ℋ ℝ} (h : Young t u) (g : Young s v) (e : t =ₚ s) :
    Ev (|u - v| ≤ Δ / 4) := by
  evt [h, g, tight e tau_pos] with h g d
  exact (chain (rev h) (chain d.le g)).trans (by linarith only [huge, Δ_pos])

theorem anchored (h : Young t (tick i)) (g : Young s (tick j))
    (e : Nearby t s) : Ev (i = j) := by
  evt [h, g, e]
  exact tick_eq ((chain (rev h) (chain e g)).trans_lt (by linarith only [huge, Δ_pos]))

end Young

/-! ## Geometry on a sheet -/

/-- Internal bundle of frequently used facts. -/
structure Sheet [Cur] : Prop extends Atlas cost, Desk, Display where
  size (p) : Ep.board.IsWire p → 5 ≤ (wire p).n
  noLoop : Ep.board.NoLoop

theorem sheet : Ev Sheet := by
  have n : Ev (∀ p, board.IsWire p → 5 ≤ (wire p).n) := by
    rw [Ev.forall_iff]
    intro p
    exact Ev.imp_iff.mpr fun h => (Cable.final_draft h).many 5
  evt [book, desk, display, n, book_wf] with a d g n w
  exact ⟨a, d, g, n, w.noLoop⟩

section

omit [Studio]
variable [Cur]

def next (l : Lens) : Lens := ⟨l.track, l.index + 1, l.epoch⟩

/-- Internal edge joining bends `l` (start) and `m` (stop), in
either time orientation; fan parameter `b` at start, `1 - b`
at stop. -/
structure Stroke (l m : Lens) (b : ℝ) : Prop where
  start : l.Ok
  stop : m.Ok
  step : b = 1 ∧ m = next l ∨ b = 0 ∧ l = next m

def Rail (c d : Cast) : Prop :=
  ∃ r : Link, r.Ok ∧ (c = r.left ∧ d = r.right ∨ c = r.right ∧ d = r.left)

theorem Rail.symm {c d : Cast} (h : Rail c d) : Rail d c := by
  obtain ⟨r, g, (h | h)⟩ := h
  · exact ⟨r, g, .inr h.symm⟩
  · exact ⟨r, g, .inl h.symm⟩

/-- The port and epoch of a stem on track `(q,j)`. -/
def Tag (p : Port) (i : ℤ) (q : Port) (j : ℤ) : Prop :=
  (board.HasOut p ∧ p = q ∧ i = j) ∨
    (board.IsWire q ∧ p = board.dst q ∧ i = j + board.shift q)

/-- Terminal edge: lens connected along its fan at `b` to a
gate by the indicated port. Includes initial edge. -/
structure Pin (l : Lens) (b : ℝ) (p : Port) (i : ℤ) : Prop where
  ok : l.Ok
  endpt :
    b = 0 ∧ l.index = 0 ∧ p = l.track ∧ i = l.epoch ∨
    b = 1 ∧ l.index + 1 = (wire l.track).n ∧ p = board.dst l.track ∧
      i = l.epoch + board.shift l.track

variable {l m : Lens} {b b' : ℝ} {p : Port} {i : ℤ}

theorem Pin.tag (h : Pin l b p i) : Tag p i l.track l.epoch := by
  rcases h.endpt with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
  · exact .inl ⟨h.ok.1.out, rfl, rfl⟩
  · exact .inr ⟨h.ok.1, rfl, rfl⟩

theorem Tag.unique {q q' j j'} (h : Tag p i q j) (h' : Tag p i q' j') (w : board.WF) :
    q = q' ∧ j = j' := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;>
    rcases h' with ⟨g, rfl, e⟩ | ⟨g, m, e⟩
  · exact ⟨rfl, e⟩
  · subst p; exact (w.separate _ (g.dst w) h).elim
  · exact (w.separate _ (h.dst w) g).elim
  · obtain rfl := w.inj _ _ h g m
    exact ⟨rfl, add_right_cancel e⟩

theorem Pin.unique (h : Pin l b p i) (g : Pin m b' p i) (w : board.WF) :
    l = m := by
  obtain ⟨et, ee⟩ := h.tag.unique g.tag w
  refine Lens.ext et ?_ ee
  have ne : m.track ≠ board.dst m.track := by
    intro H
    exact w.separate _ (g.ok.1.dst w) (H ▸ g.ok.1.out)
  have h₁ := h.endpt
  rw [et] at h₁
  rcases h₁ with ⟨-, a, rfl, -⟩ | ⟨-, a, rfl, -⟩ <;>
    rcases g.endpt with ⟨-, z, e, -⟩ | ⟨-, z, e, -⟩
  · exact a.trans z.symm
  · exact (ne e).elim
  · exact (ne e.symm).elim
  · exact Nat.add_right_cancel (a.trans z.symm)

theorem Pin.rail (h : Pin l b p i) : Rail (.fan l b) (.stem p i) := by
  obtain ⟨q, k, j⟩ := l
  obtain ⟨⟨w, hk⟩, e⟩ := h
  dsimp at hk e ⊢
  rcases e with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, n, rfl, rfl⟩
  · exact ⟨⟨p, 0, i⟩, ⟨w, hk.le⟩, .inr (by simp [Link.right, Link.left, hk, Link.rightLens])⟩
  · have a : ¬k + 1 < (wire q).n := n.ge.not_gt
    exact ⟨⟨q, k + 1, j⟩, ⟨w, n.le⟩, .inl (by simp [Link.right, Link.left, a, Link.leftLens])⟩

theorem Stroke.rev (h : Stroke l m b) : Stroke m l (1 - b) := by
  refine ⟨h.stop, h.start, ?_⟩
  rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem Stroke.rail (h : Stroke l m b) : Rail (.fan l b) (.fan m (1 - b)) := by
  have aux {l : Lens} (g : (next l).Ok) : Rail (.fan l 1) (.fan (next l) 0) := by
    have e : l.index + 1 < (wire l.track).n := g.2
    refine ⟨⟨l.track, l.index + 1, l.epoch⟩, ⟨g.1, e.le⟩, .inl ?_⟩
    simp [Link.left, Link.right, e, Link.leftLens, Link.rightLens, next]
  rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [sub_self]; exact aux h.stop
  · rw [sub_zero]; exact (aux h.start).symm

theorem into (h : l.Ok) : (∃ m, Stroke l m 0) ∨ (∃ p i, Pin l 0 p i) := by
  rcases l with ⟨q, _|k, j⟩
  · exact .inr ⟨_, _, h, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact .inl ⟨⟨q, k, j⟩, h, ⟨h.1, lt_trans (Nat.lt_succ_self k) h.2⟩, .inr ⟨rfl, rfl⟩⟩

theorem away (h : l.Ok) : (∃ m, Stroke l m 1) ∨ (∃ p i, Pin l 1 p i) := by
  rcases Nat.lt_or_eq_of_le h.2 with e | e
  · exact .inl ⟨next l, h, ⟨h.1, e⟩, .inl ⟨rfl, rfl⟩⟩
  · exact .inr ⟨_, _, h, .inr ⟨rfl, e, rfl, rfl⟩⟩

theorem Stroke.color (h : Stroke l m b) : l.track = m.track ∧ l.epoch = m.epoch := by
  rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

def Neighbors (l m : Lens) : Prop := l = m ∨ ∃ b, Stroke l m b

theorem Neighbors.color (h : Neighbors l m) : l.track = m.track ∧ l.epoch = m.epoch := by
  rcases h with rfl | ⟨_, h⟩
  · exact ⟨rfl, rfl⟩
  · exact h.color

theorem same_copy (tr : l.track = m.track) (ix : l.index = m.index) (e : |l.t - m.t| < Δ) :
    l = m := by
  apply Lens.ext tr ix
  let date (l : Lens) := ((wire l.track).leg l.index).t
  change |(date l + mark l.epoch) - (date m + mark m.epoch)| < Δ at e
  rw [show date l = date m by unfold date; rw [tr, ix], add_sub_add_left_eq_sub] at e
  exact mark_eq e

end

namespace Sheet

variable [Cur] (S : Sheet)
include S

variable {c d : Cast} {l m : Lens} {b : ℝ}

theorem pin_or_free (h : l.Ok) :
    Free l ∨ (∃ b p i, Pin l b p i) := by
  by_cases z : l.index = 0
  · exact .inr ⟨_, _, _, h, .inl ⟨rfl, z, rfl, rfl⟩⟩
  rcases Nat.lt_or_eq_of_le h.2 with e | e
  · left; rw [S.count _ h.1] at e
    exact ⟨Nat.pos_of_ne_zero z, e⟩
  · exact .inr ⟨_, _, _, h, .inr ⟨rfl, e, rfl, rfl⟩⟩

theorem free_end (h : Stroke l m b) : Free l ∨ Free m := by
  have claim {l : Lens} (g : (next l).Ok) : Free l ∨ Free (next l) := by
    have n := S.size l.track g.1
    have k : l.index + 1 < (wire l.track).n := g.2
    rw [S.count l.track g.1] at n k
    dsimp [Free, next]
    omega
  rcases h.step with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact claim h.stop
  · exact (claim h.start).symm

/-! Geometry of rail partners -/

theorem lit (h : Rail c d) : c.Ok := by
  rcases h with ⟨r, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (S.link k).left
  · exact (S.link k).right

theorem rail_step (h : Rail c d) :
    |d.u - c.u| ∈ Set.Icc cost⁻¹ (design.τ / 4) := by
  have f {r : Link} (g : r.Ok) : |r.right.u - r.left.u| ∈ Set.Icc cost⁻¹ (design.τ / 4) := by
    have J := S.link g
    rw [Cast.u, Cast.u, J.src, J.dst, abs_of_pos (credit_pos.trans_le J.step.1)]
    exact J.step
  rcases h with ⟨r, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact f k
  · rw [abs_sub_comm]; exact f k

theorem rail_forward (h : Rail c d) (t : c.u ≤ d.u) :
    ∃ r : Link, r.Ok ∧ c = r.left ∧ d = r.right := by
  rcases h with ⟨r, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨_, k, rfl, rfl⟩
  · have J := S.link k
    rw [Cast.u, Cast.u, J.src, J.dst] at t
    exact ((sub_pos.mp (credit_pos.trans_le J.step.1)).not_ge t).elim

theorem sync (h : Rail c d) (t : ℝ) :
    dflow stationI c.u t c.z = dflow stationI d.u t d.z := by
  have f {r : Link} (g : r.Ok) :
      dflow stationI r.left.u t r.left.z = dflow stationI r.right.u t r.right.z := by
    have J := S.link g
    have nz : r.start.2 ≠ 0 := by
      intro hz
      have n := (S.flight J.left).unit
      simp [← J.start, freq, dir, dil, hz] at n
    rw [Cast.u, Cast.u, J.src, J.dst, ← J.start, ← J.stop, ← J.join]
    rw [(S.flow nz _ _).dflow_dir]
    exact ((S.flow nz _ _).dflow_change (S.flow nz _ _)).symm
  rcases h with ⟨r, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact f k
  · exact (f k).symm

theorem same_pt (h : Rail c d) (t : ℝ) : c.pt t = d.pt t :=
  (congrArg (event t) (S.sync h t) : _)

theorem same_dir (h : Rail c d) (t : ℝ) : c.dir t = d.dir t :=
  congrArg Prod.snd (S.sync h t)

/-- Within half a period, if not apart, they are genuine neighbors (no shift). -/
theorem neighbors (a : l.Ok) (b : m.Ok) (e : |l.t - m.t| ≤ Δ / 2) (n : ¬ Apart l m) :
    Neighbors l m := by
  obtain ⟨tr, ix⟩ := Classical.not_imp.mp n
  let m' := { m with epoch := l.epoch }
  suffices h : Neighbors l m' by
    have brief : |m'.t - l.t| ≤ design.τ / 4 := by
      rcases h with h | ⟨_, h⟩
      · rw [h, sub_self, abs_zero]; exact div_nonneg tau_pos.le (by norm_num)
      · exact (S.rail_step h.rail).2
    have eq : m' = m :=
      same_copy rfl rfl ((chain brief e).trans_lt (by linarith only [huge, Δ_pos]))
    rwa [eq] at h
  rcases lt_trichotomy l.index m.index with k | k | k
  · have j : m'.index = l.index + 1 := by change m.index = _; omega
    exact .inr ⟨1, a, b, .inl ⟨rfl, Lens.ext tr.symm j rfl⟩⟩
  · exact .inl (Lens.ext tr k rfl)
  · have j : l.index = m.index + 1 := by omega
    exact .inr ⟨0, a, b, .inr ⟨rfl, Lens.ext tr j rfl⟩⟩

theorem loc_shift (a : Knot) (d : Dice) (j : ℤ) :
    loc d (a.shift j) = loc d a + X.cons (mark j) 0 := by
  cases a with
  | gate =>
    simp [Knot.shift, loc, gatePt, mark_add, ← X.cons_add, add_assoc]
  | bend l =>
    have e : atLens d (l.shift j) = (atLens d l).shift (mark j) := by
      change ((model d l.track).leg l.index).shift (mark (l.epoch + j)) =
        (((model d l.track).leg l.index).shift _).shift _
      rw [Leg.shift_shift, mark_add]
    simp [Knot.shift, loc, e, Leg.event, event, Leg.before, Leg.shift,
      flow_periodic (S.period j), ← X.cons_add]

theorem date_shift (a : Knot) (d : Dice) (j : ℤ) :
    date d (a.shift j) = date d a + mark j := by
  simp [date, S.loc_shift]

end Sheet

/-! ## External forms of the cast ray calculus -/

variable {a b : ℋ Knot} {c d : ℋ Cast} {l : ℋ Lens}

namespace Light

variable (h : Light c)
include h

theorem flight : Ev (c.Flight cost) := by
  evt [book, h] with b h
  exact b.flight h

theorem ripe : Ripe c.knot := h.flight.mono fun f => f.knot.ok

theorem aim : Aim c.z.2 := h.flight.mono fun f => f.unit

theorem base : Ev (c.pt c.u = c.knot.pt) := h.flight.mono fun f => f.base

theorem launch : Ev (c.z.1 = X.tail c.knot.pt) := by
  evt [h.flight] with f
  rw [← f.launch, event, X.tail_cons]

theorem lands (t : ℋ ℝ) :
    Ev (land stationI c.knot.pt c.z.2 t = c.pt t) := by
  evt [h.launch] with e
  rw [land, run, ← e]
  rfl

theorem bears (t : ℋ ℝ) : Ev (bearing stationI c.knot.pt c.z.2 t = c.dir t) := by
  evt [h.launch] with e
  rw [bearing, run, ← e]
  rfl

theorem direction : Ev (c.dir c.u = c.z.2) := by
  evrw [← h.bears c.u]
  exact h.aim.initial ..

theorem steers (t : ℋ ℝ) : Aim (c.dir t) := by
  evrw [← h.bears t]
  exact reg.aim _ h.aim.shell _

theorem passes (t s : ℋ ℝ) : Ev (land stationI (c.pt t) (c.dir t) s = c.pt s) := by
  evrw [← h.bears t, ← h.lands t, ← h.lands s]
  exact reg.continue_land _ h.aim.shell _ _

theorem course (t s : ℋ ℝ) : Ev (bearing stationI (c.pt t) (c.dir t) s = c.dir s) := by
  evrw [← h.bears t, ← h.bears s, ← h.lands t]
  exact reg.continue_bearing _ h.aim.shell _ _

theorem lip (u v : ℋ ℝ) : c.pt v - c.pt u ≲ₒ (v - u) := by
  evrw [← h.lands u, ← h.lands v]
  exact reg.land_along _ h.aim.shell _ _

theorem glide (e : t =ₚ s) : c.pt t =ₚ c.pt s :=
  upTo_iff.mpr (e.tiny.smaller (h.lip s t).of_ordinary)

theorem aligns {d : ℋ Cast} (g : Light d)
    (pt : c.pt t =ₚ d.pt s) (angle : c.dir t =ₚ d.dir s)
    {u v : ℋ ℝ} (span : Span K.g t u) (e : u =ₚ v) :
    c.pt u =ₚ d.pt v ∧ c.dir u =ₚ d.dir v := by
  evrw [← h.passes t u, ← g.passes s v, ← h.course t u, ← g.course s v]
  exact ⟨reg.land_close (h.steers t).shell span pt angle e,
    reg.bearing_close (h.steers t).shell span pt angle e⟩

theorem echo (j : ℋ ℤ) : Ev (c.Echo j) := by
  evt [book, h] with b h
  exact b.echo h j

theorem shift (j : ℋ ℤ) : Light (c.shift j) := (h.echo j).mono fun e => e.ok

theorem shift_pt (t : ℋ ℝ) (j : ℋ ℤ) :
    Ev ((c.shift j).pt (t + mark j) = c.pt t + X.cons (mark j) 0) := by
  evt [h.echo j] with e
  rw [Cast.pt, Cast.pt, e.pose, event, event, ← X.cons_add, add_zero]

theorem copy_time (j : ℋ ℤ) : Ev ((c.shift j).u = c.u + mark j) :=
  (h.echo j).mono fun e => e.u

end Light

namespace Ripe

variable (h : Ripe a)
include h

theorem facts : Ev (a.Local cost) := by
  evt [book, h] with b h
  exact b.knot h

theorem sharp (time : Ev (|t - a.t| ≤ design.τ)) (ne : ¬t =ₚ a.t) :
    Sharp stationI K.g a.pt t := by
  refine short_sky ?_ time ?_
  · evt [tube, h.facts] with T k
    exact (T.region _ (subset_closure k.region)).1.le
  · refine Gauge.Dom.trans ?_ Gauge.Dom.refl.norm
    exact Classical.byContradiction fun h => ne (Strict.upTo h)

end Ripe

omit [Studio] in
theorem Lit.ripe (h : Lit l) : Ripe (.bend l) := h

omit [Studio] in
theorem Lit.light (h : Lit l) : Light (.rule l) := h

theorem Lit.copy_time (h : Lit l) (j : ℋ ℤ) : Ev ((l.shift j).t = l.t + mark j) :=
  h.light.copy_time j

theorem Lit.under (h : Lit l) : Ev (l.Placed cost) := by
  evt [book, h] with B h; exact B.lens h

/-! ## Coverage of tests -/

theorem Ripe.sample (ha : Ripe a) (w : Ev (Window (a.t + mark i))) :
    Ev (a.shift i ∈ knots) := by
  evt [sheet, ha, w] with S ha w
  apply S.knot_mem
  · revert ha; cases a <;> exact id
  · simpa only [Knot.t, S.knot_echo ha, Pi.add_apply, X.cons_zero] using w

/-- Both knot tests are invariant under simultaneous shift.
So they apply even before recentering. -/
theorem tickets (ha : Ripe a) (hb : Ripe b) (e : Nearby b.t a.t) :
    Ticket 0 (errTime a b) ∧ Ticket 3 (errLink a b) := by
  obtain ⟨i, x, y⟩ := e.symm.window
  have time : Ev (errTime (a.shift i) (b.shift i) = errTime a b) := by
    evt [sheet] with S
    funext d q
    simp [errTime, S.date_shift]
  have link : Ev (errLink (a.shift i) (b.shift i) = errLink a b) := by
    evt [sheet] with S
    funext d q
    have f (x : X 4) (u : ℝ) : land stationI (x + X.cons (mark i) 0) q (u + mark i) =
        land stationI x q u + X.cons (mark i) 0 := by
      simp [land, run, dflow_periodic (S.period i), ← X.cons_add]
    rw [errLink, errLink, S.loc_shift, S.loc_shift, S.date_shift, f, add_sub_add_right_eq_sub]
  evrw [← time, ← link]
  exact ⟨Test.ticket lucky.time (ha.sample x) (hb.sample y),
    Test.ticket lucky.link (ha.sample x) (hb.sample y)⟩

theorem tune_mem (c : ℋ Cast) (hc : Ev c.Ok) (w : Ev (Window c.u)) (b : ℋ ℝ)
    (hb : Ev (b = 0 ∨ b = 1)) : Ev (tune c b ∈ casts) := by
  evt [display, hc, w, hb] with d hc w hb
  exact d.cast_mem hc w hb

theorem tune_zero_mem (c : ℋ Cast) (hc : Ev c.Ok) (w : Ev (Window c.u)) :
    Ev (tune c 0 ∈ casts) :=
  tune_mem c hc w 0 (Ev.all (.inl rfl))

/-! ## Gates, ports and pairs -/

omit [Epoch] [Studio] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.UpTo.deny {E : Type*} [NormedAddCommGroup E]
    {x y : ℋ E} (h : x =ₚ y) : ¬ K.Lo 0 (x - y) := by
  simp only [UpTo, dist_eq_norm] at h
  exact fun g => h g.norm

abbrev Gate (a : ℋ Addr) := Ev (a ∈ board.gates)

section
variable {x y : ℋ Addr}

omit [Studio] in
theorem Gate.ripe (h : Gate x) (i : ℋ ℤ) : Ripe (.gate x i) := h

theorem Gate.spacing (hx : Gate x) (hy : Gate y)
    (hit : (Knot.gate x i).pt =ₚ (Knot.gate y j).pt) :
    Ev (Knot.gate x i = Knot.gate y j) := by
  have e : Ev (i = j) := Nearby.tick (Nearby.of (hit.proj 0))
  revert hit; evrw [e]
  intro hit
  change gatePt x j =ₚ gatePt y j at hit
  evrw [Material.seated.gate_pt hx j, Material.seated.gate_pt hy j] at hit
  have eq : Ev (x = y) := by
    by_contra ne
    apply hit.deny
    simp only [add_sub_add_right_eq_sub]
    exact Seated.gate_gap hx hy (Ev.not_iff.mpr ne)
  evt [eq]; rw [eq]

end

variable {o o' : ℋ Port} {θ : ℋ ℝ}

theorem stem_angle (h : Light (.stem o i)) (g : Light (.stem o' i))
    (e : Ev (o.gate = o'.gate))
    (z : (Cast.stem o i).z.2 =ₚ (Cast.stem o' i).z.2) :
    Ev (o = o') := by
  by_contra ne
  exact z.deny (Seated.angle h g (Ev.not_iff.mpr ne) e)

theorem probe_angle {x : ℋ Addr} (h : Light (.stem o i)) (g : Light (.probe x i))
    (e : Ev (o.gate = x)) :
    ¬ (Cast.stem o i).z.2 =ₚ (Cast.probe x i).z.2 := by
  revert g
  evrw [← e]; intro g z
  have detect : Ev (board.node o.gate).detect := g.mono fun k => k.2
  exact z.deny (Seated.probe_angle h detect)

abbrev Pairing (c d : ℋ Cast) := Ev (Rail c d)

omit [Studio] in
theorem Pairing.symm (h : Pairing c d) : Pairing d c := h.mono fun g => g.symm

theorem Pairing.light (h : Pairing c d) : Light c := by
  evt [sheet, h] with S h; exact S.lit h

theorem Pairing.pt (h : Pairing c d) (t : ℋ ℝ) : Ev (c.pt t = d.pt t) := by
  evt [sheet, h] with S h; exact S.same_pt h t

theorem Pairing.dir (h : Pairing c d) (t : ℋ ℝ) : Ev (c.dir t = d.dir t) := by
  evt [sheet, h] with S h; exact S.same_dir h t

theorem Pairing.step (h : Pairing c d) : Ev (|d.u - c.u| ∈ Set.Icc cost⁻¹ (design.τ / 4)) := by
  evt [sheet, h] with S h; exact S.rail_step h

theorem Pairing.lands (h : Pairing c d) :
    Ev (land stationI c.knot.pt c.z.2 d.u = d.knot.pt) := by
  evrw [h.light.lands d.u, h.pt d.u]
  exact h.symm.light.base

theorem Pairing.bears (h : Pairing c d) :
    Ev (bearing stationI c.knot.pt c.z.2 d.u = d.z.2) := by
  evrw [h.light.bears d.u, h.dir d.u]
  exact h.symm.light.direction

theorem Pairing.young (h : Pairing c d) : Young d.u c.u :=
  h.step.mono fun g => to_brief g.2

theorem Pairing.sharp (h : Pairing c d) : Sharp stationI K.g c.knot.pt d.u := by
  apply h.light.ripe.sharp
  · exact h.young.mono fun g => g.within
  · intro e
    exact Ev.const_iff.mp (by
      evt [h.step, tight e credit_pos] with s t
      exact t.not_ge s.1)

abbrev Pinned (l : ℋ Lens) (θ : ℋ ℝ) (p : ℋ Port) (i : ℋ ℤ) :=
  Ev (Pin l θ p i)

omit [Studio] in
theorem Pinned.pair (h : Pinned l θ o i) : Pairing (.fan l θ) (.stem o i) :=
  h.mono fun g => g.rail

theorem Pinned.young (h : Pinned l θ o i) : Young l.t (tick i) :=
  h.pair.symm.young

end Shop

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
