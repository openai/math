module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Slide.Mean
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire

/-!
# Price of the exterior split panels

With `Ready` (two elementary price bounds, queued for final closure),
we obtain Coupling by verifying the fork estimates used in `Mean`:

* Center lower bound selecting a child: `split_winner`.
* Two upper bounds for either child, routing via the last leg's
  position in the child (for inheritance), or via the favored endpoint
  (for the extra estimate with tunable slope c): `elbow_logs`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Slide

open Real

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K]
  {s : Set I} {P : Pre O K s}
  {α Ω : Type}

structure Ready (q : Charge P) : Prop where
  tag {p} : Active s p → ∀ (α : Type) [Fintype α] [Nonempty α],
    q.h (∑ a, P.mark (.tag p (code α a))) =
      exp (q.width p * log (Nat.card α))
  add {p} : Active s p → ∀ {x y}, P.Lives p x → P.Lives p y →
    q.h (x + y) ≤ exp (q.width p * log 2) * max (q.h x) (q.h y)

variable [DecidableEq I]

lemma dist_swap (q : Charge P) (x y : s) : dist q x y = dist q y x := by
  rw [dist, dist, Finset.pair_comm]

lemma dist_self (q : Charge P) (x : s) : dist q x x = 0 := by
  simpa [dist] using q.width_singleton x.property

namespace Ready

variable {q : Charge P} (h : Ready q)

include h

lemma cable_price (α : Type) [Fintype α] [Nonempty α] (x y : s) :
    q.h (∑ a : α, cable P x y a) = exp (dist q x y * log (Nat.card α)) := by
  rw [q.bill_eq (sum_bill P (cable_note P x y))]
  apply h.tag
  simp [Active, Set.insert_subset_iff]

lemma cable_le (α : Type) [Fintype α] (x y : s)
    (b : ℝ) (hb : Nonempty α → dist q x y * log (Nat.card α) ≤ b) :
    q.h (∑ a : α, cable P x y a) ≤ exp b := by
  rcases isEmpty_or_nonempty α with _|e
  · simp [q.zero, exp_nonneg]
  · rw [h.cable_price]
    exact exp_le_exp.mpr (hb e)

omit [DecidableEq I] in
lemma sticker_le (α : Type) [Fintype α] (x : s) :
    q.h (∑ a : α, sticker P x a) ≤ 1 := by
  rcases isEmpty_or_nonempty α with _|e
  · simp [q.zero]
  · have hx : Active s {x.val} := by simp [Active]
    unfold sticker
    rw [h.tag hx, q.width_singleton x.property, zero_mul, exp_zero]

lemma moves : Moves q := by
  intro Ω B l w x y hp
  have e := q.ofBill_mono (board_move P l.j (l.T w) x y)
  simp only [map_mul, q.ofBill_bill] at e
  change l.cost q w x ≤ _ * l.cost q w y at e
  refine ⟨pos_of_mul_pos_right (hp.trans_le e) (q.nn _), fun hz => ?_⟩
  have d : dist q x y = 0 := hz.elim id (by rw [dist_swap]; exact id)
  apply log_le_log hp
  refine e.trans (mul_le_of_le_one_left (q.nn _) ?_)
  rw [← exp_zero]
  exact h.cable_le _ _ _ _ (by rw [d, zero_mul]; simp)

variable {B : Choir P Ω}
variable {R U : Type} [Fintype R] [Fintype U]
variable (l : Lot B) (x y z : s) (C : l.ι → R → U → ℤ)

private lemma elbow_bound (o : Option Ω)
    (hp : 0 < (l.child x y (elbow C)).cost q o z)
    (w : s) (b : ℝ) (hb : Nonempty U → dist q w z * log (Nat.card U) ≤ b) :
    (l.child x y (elbow C)).log q o z ≤
      b + dist q y w * log (Nat.card R) + dist q x z * log (Nat.card R) + l.log q o w := by
  have e := q.ofBill_mono (panel_bound P x y l.j (l.T o) z C w)
  simp only [map_mul, q.ofBill_bill] at e
  have mul {u a b : ℝ} {v} (ha : u ≤ exp a) (hb : q.h v ≤ exp b) :
      u * q.h v ≤ exp (a + b) := by
    rw [exp_add]; exact mul_le_mul ha hb (q.nn _) (exp_nonneg _)
  apply (log_le_iff_le_exp hp).mpr
  refine e.trans (mul ?_ ?_)
  · apply le_trans (mul_le_mul ?_ (h.sticker_le _ z) (q.nn _) (exp_nonneg _))
      (mul_one _).le
    exact mul (mul (h.cable_le U w z b hb) (h.cable_le _ _ _ _ (fun _ => le_rfl)))
      (h.cable_le _ _ _ _ (fun _ => le_rfl))
  · exact le_exp_log _

lemma elbow_logs (o : Option Ω) (hp : 0 < (l.child x y (elbow C)).cost q o z)
    {d c : ℝ} (eq : dist q x z + dist q y z = d)
    (bd : Nonempty U → d * log (Nat.card U) ≤ d * log (Nat.card R) + c) :
    (l.child x y (elbow C)).log q o z ≤ l.log q o z + d * log (Nat.card R) ∧
    ∀ r : ℝ, 0 ≤ r → dist q y z = r*d →
      (l.child x y (elbow C)).log q o z ≤ l.log q o y + d * log (Nat.card R) + r*c := by
  constructor
  · refine (h.elbow_bound l x y z C o hp z 0 (by simp [dist_self])).trans ?_
    rw [← eq]; exact le_of_eq (by ring)
  · intro r hr he
    refine (h.elbow_bound l x y z C o hp y (r * (d * log (Nat.card R) + c)) ?_).trans ?_
    · intro ne
      rw [he, mul_assoc]
      exact mul_le_mul_of_nonneg_left (bd ne) hr
    · rw [dist_self, mul_add, ← mul_assoc r, ← he, ← eq]
      exact le_of_eq (by ring)

lemma split_winner {p} (hp : Active s p) (hx : x.val ∈ p) (hy : y.val ∈ p) (hz : z.val ∈ p)
    (hl : l.Here p) (pos : 0 < l.cost q none z) {c : ℝ}
    (s : Tensor.Placement.Split l.ι (dist q x y) c) :
    let b := dist q x y * log (Nat.card s.R)
    let wins (k : Lot B) :=
      0 < k.cost q none z ∧ l.log q none z + b ≤ k.log q none z + q.width p * log 2
    wins (l.child x y (elbow s.C)) ∨ wins (l.child y x (elbow s.D)) := by
  intro b wins
  let a := q.width p * log 2
  let r := l.child x y (elbow s.C)
  let t := l.child y x (elbow s.D)
  have suff (k : Lot B) (e : l.cost q none z * exp b ≤ exp a * k.cost q none z) : wins k := by
    have nz := mul_pos pos (exp_pos b)
    have w := pos_of_mul_pos_right (nz.trans_le e) (exp_nonneg _)
    refine ⟨w, ?_⟩
    rw [add_comm (k.log _ _ _)]
    simpa [Lot.log, log_mul pos.ne' (exp_pos _).ne', log_mul (exp_pos _).ne' w.ne']
      using log_le_log nz e
  have v : l.cost q none z * exp b ≤ exp a * max (r.cost q none z) (t.cost q none z) := by
    have lives := fun wt : Pattern l.ι s.R => panel_lives P x y l.j (l.T none) z wt hx hy hz hl
    have add := h.add hp (lives (elbow s.C)) (lives (turn (elbow s.D)))
    have e := congrArg q.ofBill (panel_split P x y l.j (l.T none) z s)
    simp only [map_mul, q.ofBill_bill, h.cable_price] at e
    rw [e, q.bill_eq (panel_turn ..)] at add
    exact add
  rcases max_choice (r.cost q none z) (t.cost q none z) with hr|ht
  · left; exact suff r (hr ▸ v)
  · right; exact suff t (ht ▸ v)

variable [Fintype Ω] {μ : Mass Ω} (A : Leg q μ)

private lemma inherit_logs (fair : B.Fair q μ)
    (pos : 0 < (l.child x y (elbow C)).cost q none A.z)
    {d c : ℝ} (bd : Nonempty U → d * log (Nat.card U) ≤ d * log (Nat.card R) + c)
    (r : ℝ) (hr : 0 ≤ r)
    (eq : dist q x A.z + dist q y A.z = d)
    (eq' : dist q y A.z = r*d)
    (corners : ∀ ω, dist q x (A.corner ω) + dist q y (A.corner ω) = d) :
    let k := l.child x y (elbow C)
    let b := d * log (Nat.card R)
    (∀ ω, k.via A ω ≤ l.via A ω + b) ∧
    (∀ ω, k.dest A ω ≤ l.dest A ω + b) ∧
    (∀ ω, A.corner ω = y → k.via A ω ≤ l.dest A ω + b + r*c) := by
  intro k b
  have nz := Moves.positive h.moves fair k A.z pos
  have center ω := h.elbow_logs l x y A.z C (some ω) (nz _ _) eq bd
  refine ⟨fun ω => (center ω).1, fun ω => ?_, fun ω e => ?_⟩
  · exact (h.elbow_logs l x y _ C (some ω) (nz _ _) (corners ω) bd).1
  · rw [Lot.dest, e]; exact (center ω).2 r hr eq'

lemma forks : Forks q := by
  intro Ω _ μ A B fair p hp hx hy hz l hl pos c
  let d := dist q A.x A.y
  have hz' : dist q A.y A.z = (1 - μ.hit A.right) * d := (dist_swap ..).trans A.zy
  have eq : dist q A.x A.z + dist q A.y A.z = d := by
    rw [A.xz, hz']; unfold d; ring
  have corners (ω : Ω) : dist q A.x (A.corner ω) + dist q A.y (A.corner ω) = d := by
    unfold Leg.corner
    split
    · rw [dist_self, add_zero]
    · rw [dist_self, zero_add, dist_swap]
  obtain ⟨s⟩ := Tensor.Placement.exists_split l.ι d c
  rcases h.split_winner l A.x A.y A.z hp hx hy hz hl pos s with ⟨nz,w⟩|⟨nz,w⟩
  · obtain ⟨v,u,t⟩ := h.inherit_logs l _ _ _ A fair nz s.plus
      _ (μ.miss_nn _) eq hz' corners
    exact ⟨_, _, nz,w,v,u, Or.inl fun ω e => t ω (by simp [Leg.corner,e])⟩
  · obtain ⟨v,u,t⟩ := h.inherit_logs l _ _ _ A fair nz s.minus
      _ (μ.hit_nn _) ((add_comm ..).trans eq) A.xz (fun ω => (add_comm ..).trans (corners ω))
    exact ⟨_, _, nz,w,v,u, Or.inr fun ω e => t ω (by simp [Leg.corner,e])⟩

theorem coupling : Coupling q := Forks.coupling h.moves h.forks

end Ready

/-- Positivity of price at one placement implies it everywhere.
A formal consequence of our positivity conclusion even at weight zero. -/
lemma Coupling.positive {q : Charge P} (hc : Coupling q)
    {L β : Type} [Fintype L] [Fintype α] [Fintype β]
    (j : L → α → β) (T : α → P.V) (f g : L → s)
    (hf : 0 < q.h (place P j T f)) : 0 < q.h (place P j T g) := by
  let μ : Mass Bool := ⟨(fun b => if b then 0 else 1), by simp, by simp⟩
  have e : μ.hit id = 0 := by simp [Mass.hit, μ]
  let A l : Leg q μ := ⟨f l, g l, f l, id, by simp [e, dist_self], by simp [e]⟩
  exact (hc μ A j T hf).1 true

end Slide

end OAI.NumberTheory.Langlands.BlochKato.Price
