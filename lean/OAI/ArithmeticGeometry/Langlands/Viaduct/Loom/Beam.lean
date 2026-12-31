module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Anchor
public import OAI.NumberTheory.Langlands.Grid.GridGen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # P5 Bridge: beam of vertices

Labelling convention: seat `(n, k)` is copy `k` at stage `n`.
Thus each vertex in an array can be put at any stage
(provided one uses distinct copies). All copies already placed
on one big rank-one stage (in the sense of theater).

A Beam is one orientation: pins at all rows, beads at all
columns. Each edge matches its column's bead within the row pin.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

open Grid Filter Topology

/-- Stage and copy (one reserved and infinitely many of two colors). -/
abbrev Seat := ℕ × Option (Bool × ℕ)

def rate (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem rate_pos (n) : 0 < rate n := by unfold rate; positivity

theorem rate_anti : Antitone rate := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)

theorem rate_tendsto : Tendsto rate atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

structure Beam (L : Type) where
  edge : Seat → Seat → L
  bead : Seat → L
  pin : Seat → L
  k : Seat → ℝ

variable {ι L : Type}

namespace Beam

variable (B : Beam L)

/-- Label an ordinary edge or, when its row is anchored (none), substitute
the bead. -/
def mark : Option Seat → Seat → L
  | none => B.bead
  | some i => B.edge i

variable [CompleteLattice L] [Ranked L]

def thread (r c : ι → Seat) (p : Expr ι) : L :=
  p.eval (fun i => B.edge (r i) (c i))

structure Good (e : ℝ) : Prop where
  top : rk (⊤ : L) = 1
  nonneg (a : Seat) : 0 ≤ B.k a
  mass (a : Seat) : 1 - rate a.1 ≤ B.k a * rk (B.pin a)
  thin (a : Seat) {ι : Type} (r c : ι → Seat) (p : Expr ι) :
    ink (B.pin a) (B.k a) (B.thread r c p) ≤ rk (B.thread r c p)
  fresh (a : Seat) {ι : Type} (r : ι → Option Seat) (c : ι → Seat) (p : Expr ι) :
    (∀ i, r i ≠ some a) →
    let x := p.eval (fun i => B.mark (r i) (c i))
    rk (B.pin a ⊓ x) = rk (B.pin a) * rk x
  bead_rank (j) : |rk (B.bead j) - e| ≤ rate j.1
  near (a j) :
    slack (B.pin a) (B.k a) (B.edge a j) (B.bead j) ≤ rate a.1 + rate j.1
  bead_ind (i) {j k} : j ≠ k →
    rk (B.bead j ⊓ B.mark i k) = rk (B.bead j) * rk (B.mark i k)

end Beam

/-! ### Budgets under lattice expressions -/

def leaves : Expr ι → ℝ
  | .top | .bot | .var _ => 1
  | .sup p q | .inf p q => leaves p + leaves q

theorem term_bound [Lattice L] [BoundedOrder L] (d : L → L → ℝ)
    (hd : ∀ x y u v, d (x ⊔ u) (y ⊔ v) + d (x ⊓ u) (y ⊓ v) ≤ d x y + d u v)
    (x y : ι → L) (nn : ∀ p : Expr ι, 0 ≤ d (p.eval x) (p.eval y))
    {c : ℝ} (top : d ⊤ ⊤ ≤ c) (bot : d ⊥ ⊥ ≤ c) (var : ∀ i, d (x i) (y i) ≤ c)
    (p : Expr ι) : d (p.eval x) (p.eval y) ≤ leaves p * c := by
  induction p with
  | top => simpa only [leaves, one_mul, Expr.eval] using top
  | bot => simpa only [leaves, one_mul, Expr.eval] using bot
  | var i => simpa only [leaves, one_mul, Expr.eval] using var i
  | sup p q hp hq =>
    rw [leaves, add_mul]
    exact (le_add_of_nonneg_right (nn (.inf p q))).trans <|
      (hd ..).trans (add_le_add hp hq)
  | inf p q hp hq =>
    rw [leaves, add_mul]
    exact (le_add_of_nonneg_left (nn (.sup p q))).trans <|
      (hd ..).trans (add_le_add hp hq)

/-! ### Changing one row -/

def erase (a i : Seat) : Option Seat := if i = a then none else some i

namespace Beam

variable (B : Beam L)

def drop (a i j : Seat) : L := B.mark (erase a i) j

theorem drop_eq (a j) : B.drop a a j = B.bead j := by
  rw [drop, erase, ite_eq_left rfl, mark]

theorem drop_ne {a i} (h : i ≠ a) (j) : B.drop a i j = B.edge i j := by
  rw [drop, erase, ite_eq_right h, mark]

namespace Good

variable [CompleteLattice L] [Ranked L] {B} {e : ℝ}

theorem small (h : B.Good e) (a) : B.k a * rk (B.pin a) ≤ 1 := by
  simpa only [thread, Expr.eval, ink, inf_top_eq, h.top] using
    h.thin a (ι := Unit) (fun _ => a) (fun _ => a) .top

variable [CutOK L]

theorem ink_le (h : B.Good e) (a) {x}
    (hx : rk (B.pin a ⊓ x) = rk (B.pin a) * rk x) :
    ink (B.pin a) (B.k a) x ≤ rk x := by
  rw [ink, hx, ← mul_assoc]
  exact mul_le_of_le_one_left (rk_nonneg _) (h.small a)

theorem slack_bound (h : B.Good e) (a) {x}
    (hx : rk (B.pin a ⊓ x) = rk (B.pin a) * rk x) :
    slack (B.pin a) (B.k a) x x ≤ 2 * rate a.1 := by
  have h1 : rk x ≤ 1 := h.top ▸ rk_mono le_top
  rw [slack, inf_idem, ink, hx, ← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right (h.mass a) (rk_nonneg x),
    mul_le_mul_of_nonneg_left h1 (rate_pos a.1).le]

omit [CutOK L] in
theorem fresh_mark (h : B.Good e) (a) {i} (hi : i ≠ some a) (j) :
    rk (B.pin a ⊓ B.mark i j) = rk (B.pin a) * rk (B.mark i j) :=
  h.fresh a (fun _ => i) (fun _ => j) (.var ()) (fun _ => hi)

/-- Anchor row a: replace all edges at a by the bead for their column.
Only the columns need to be at late stages besides a. -/
theorem anchor (h : B.Good e) (a : Seat) (r c : ι → Seat) {n}
    (ha : n ≤ a.1) (hc : ∀ i, n ≤ (c i).1) (p : Expr ι) :
    |rk (B.thread r c p) - rk (p.eval (fun i => B.drop a (r i) (c i)))| ≤
      leaves p * 2 * rate n := by
  let f i := B.edge (r i) (c i)
  let g i := B.drop a (r i) (c i)
  have bd (t : Expr ι) :
      |rk (t.eval f) - rk (t.eval g)| ≤
        slack (B.pin a) (B.k a) (t.eval f) (t.eval g) := by
    apply abs_sub_le_slack (h.nonneg a) (h.thin a r c t)
    exact h.ink_le a (h.fresh a (erase a ∘ r) c t (fun i => by
      dsimp only [Function.comp_apply, erase]
      split
      · simp
      · exact fun he => ‹r i ≠ a› (Option.some.inj he)))
  have ha' : 2 * rate a.1 ≤ 2 * rate n :=
    mul_le_mul_of_nonneg_left (rate_anti ha) zero_le_two
  rw [mul_assoc]
  refine (bd p).trans (term_bound _ (slack_submod _ (h.nonneg a)) f g ?_ ?_ ?_ ?_ p)
  · exact fun t => (abs_nonneg _).trans (bd t)
  · exact (h.slack_bound a (by rw [inf_top_eq, h.top, mul_one])).trans ha'
  · exact (h.slack_bound a (by rw [inf_bot_eq, rk_bot, mul_zero])).trans ha'
  · intro i
    dsimp only [f, g]
    by_cases he : r i = a
    · rw [he, drop_eq]
      exact (h.near a (c i)).trans (by linarith only [rate_anti ha, rate_anti (hc i)])
    · rw [drop_ne _ he]
      exact (h.slack_bound a (h.fresh_mark a (mt Option.some.inj he) (c i))).trans ha'

theorem edge_rank (h : B.Good e) (a j : Seat) :
    |rk (B.edge a j) - e| ≤ rate a.1 + 2 * rate j.1 := by
  have bd : |rk (B.edge a j) - rk (B.bead j)| ≤ rate a.1 + rate j.1 :=
    (abs_sub_le_slack (h.nonneg a) (h.thin a (fun _ => a) (fun _ => j) (.var ()))
      (h.ink_le a (h.fresh_mark a (i := none) (by simp) j))).trans (h.near a j)
  exact (abs_sub_le _ (rk (B.bead j)) _).trans <|
    (add_le_add bd (h.bead_rank j)).trans (by linarith)

/-! ### Keep a fixed pin on a reserved row -/

/-- Select row stage to get small *relative* errors at a fixed pin. -/
structure Tight (B : Beam L) (a : Seat) (η : ℝ) : Prop where
  positive : 0 < rk (B.pin a)
  small : 3 * rate a.1 ≤ η
  relative {ι : Type} (r c : ι → Seat) (p : Expr ι) :
    let y := B.thread r c p
    rk (B.pin a ⊓ y) ≤ rk (B.pin a) * ((1 + η) * rk y)
  close (j : Seat) (hj : a.1 ≤ j.1) :
    rdist (B.pin a ⊓ B.bead j) (B.pin a ⊓ B.edge a j) ≤ rk (B.pin a) * η

private theorem close_aux (h : B.Good e) (a j : Seat) :
    B.k a * rdist (B.pin a ⊓ B.bead j) (B.pin a ⊓ B.edge a j) ≤ rate a.1 + rate j.1 := by
  have hy := h.ink_le a (h.fresh_mark a (i := none) (by simp) j)
  have hx := h.thin a (fun _ => a) (fun _ => j) (.var ())
  simp only [ink, mark, thread, Expr.eval] at hx hy
  refine le_trans ?_ (h.near a j)
  rw [rdist, gap, gap, inf_comm (B.pin a ⊓ B.bead j), inf_inf_inf_comm, inf_idem,
    slack, ink]
  linarith only [hx, hy]

private theorem tight (h : B.Good e) (a : Seat) {η : ℝ}
    (hs : rate a.1 < η / 3) (he : η ≤ 1) :
    Tight B a η := by
  have hm := h.mass a
  have hpos : 0 < B.k a * rk (B.pin a) := by linarith
  have hk : 0 < B.k a := pos_of_mul_pos_left hpos (rk_nonneg _)
  have hy : 0 < η := by linarith [rate_pos a.1]
  have bd : 2 * η / 3 ≤ B.k a * (rk (B.pin a) * η) := by
    have : 2 / 3 ≤ B.k a * rk (B.pin a) := by linarith
    linarith only [mul_le_mul_of_nonneg_right this hy.le]
  refine ⟨pos_of_mul_pos_right hpos hk.le, by linarith, ?_, ?_⟩
  · intro _ r c p y
    have hs' : 1 ≤ B.k a * rk (B.pin a) * (1 + η) := by linarith
    apply le_of_mul_le_mul_left _ hk
    refine (h.thin a r c p).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact le_mul_of_one_le_left (rk_nonneg _) hs'
  · intro j hj
    apply le_of_mul_le_mul_left _ hk
    exact (h.close_aux a j).trans (by linarith [rate_anti hj])

theorem find_tight (h : B.Good e) {η : ℝ} (hy : 0 < η) (he : η ≤ 1) :
    ∃ m, Tight B (m, none) η := by
  obtain ⟨m, hm⟩ := (rate_tendsto.eventually (gt_mem_nhds (show 0 < η / 3 by linarith))).exists
  exact ⟨m, h.tight _ hm he⟩

end Good
end Beam
end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
