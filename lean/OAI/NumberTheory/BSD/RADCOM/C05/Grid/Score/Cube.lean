module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Block
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Maximum principle and model equality

A separately midpoint convex function bounded above on an intervals
product attains an upper bound at corners (`Cube.maximum`). Apply on
the diagonal cube, then two rounds of propagation; `FullProfile.k_eq`
gives the vanishing of the score K−model.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

/-- Both blocks varying over the same rectangular box with endpoints in
a subfield. -/
structure Cube (S : Subfield ℝ) where
  lo : Block
  hi : Block
  lo_in : lo.In S
  hi_in : hi.In S
  le : lo ≤ hi

namespace Cube

variable {S : Subfield ℝ} (c : Cube S)

structure Has (u : Duo) : Prop where
  mem : u.In S
  lo (b) : c.lo ≤ u b
  hi (b) : u b ≤ c.hi

abbrev Ends := Bool → Fin 3 → Bool

def corner (e : Ends) : Duo := fun b i => cond (e b i) (c.hi i) (c.lo i)

theorem has_corner (e : Ends) : c.Has (c.corner e) where
  mem b i := by
    unfold corner; cases e b i
    · exact c.lo_in i
    · exact c.hi_in i
  lo b i := by
    unfold corner; cases e b i
    · exact le_rfl
    · exact c.le i
  hi b i := by
    unfold corner; cases e b i
    · exact c.le i
    · exact le_rfl

/-- Coordinates outside `I` are pinned to one of the endpoints. -/
def Pins (u : Duo) (I : Finset (Bool × Fin 3)) : Prop :=
  ∀ b i, (b, i) ∉ I → u b i = c.lo i ∨ u b i = c.hi i

def Mid (f : Duo → ℝ) : Prop :=
  ∀ u v, Duo.Cost S v → c.Has u → c.Has (u + v) → c.Has (u + v + v) →
    2 * f (u + v) ≤ f u + f (u + v + v)

private theorem interval_max {g : ℝ → ℝ} {a b k : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (ga : g a ≤ k) (gb : g b ≤ k)
    (bounded : ∃ M, ∀ x ∈ S, a ≤ x → x ≤ b → g x ≤ M)
    (mid : ∀ x ∈ S, ∀ t ∈ S, 0 ≤ t → a ≤ x → x + t + t ≤ b →
      2 * g (x + t) ≤ g x + g (x + t + t))
    {x : ℝ} (hx : x ∈ S) (l : a ≤ x) (r : x ≤ b) : g x ≤ k := by
  let s := g '' {y | y ∈ S ∧ a ≤ y ∧ y ≤ b}
  have bd : BddAbove s := by
    obtain ⟨M, h⟩ := bounded
    use M
    rintro _ ⟨y, ⟨hy, p, q⟩, rfl⟩
    exact h y hy p q
  have h : ∀ y ∈ S, a ≤ y → y ≤ b → g y ≤ sSup s :=
    fun y hy p q => le_csSup bd ⟨y, ⟨hy, p, q⟩, rfl⟩
  have : sSup s ≤ (sSup s + k) / 2 := by
    apply csSup_le
    · exact ⟨_, x, ⟨hx, l, r⟩, rfl⟩
    rintro _ ⟨y, ⟨hy, p, q⟩, rfl⟩
    rcases le_total (y - a) (b - y) with e|e
    · have i := mid a ha (y - a) (S.sub_mem hy ha)
        (by linarith) le_rfl (by linarith)

      rw [show a + (y - a) = y by linarith] at i
      linarith [h (y + (y - a)) (S.add_mem hy (S.sub_mem hy ha)) (by linarith) (by linarith)]
    · have hz := S.sub_mem hy (S.sub_mem hb hy)
      have i := mid _ hz _ (S.sub_mem hb hy) (by linarith) (by linarith) (by linarith)
      rw [sub_add_cancel, show y + (b - y) = b by linarith] at i
      linarith [h _ hz (by linarith) (by linarith)]
  linarith [h _ hx l r]

private def set (u : Duo) (b : Bool) (i : Fin 3) (x : ℝ) : Duo :=
  fun b' i' => if b' = b ∧ i' = i then x else u b' i'

private theorem set_add (u : Duo) (b : Bool) (i : Fin 3) (x t : ℝ) :
    set u b i (x + t) = set u b i x + Duo.cost b (.axis i) t := by
  funext b' i'
  by_cases a : b' = b
  · by_cases j : i' = i <;> simp [set, Duo.cost, Ray.vec, a, j]
  · simp [set, Duo.cost, a]

private theorem set_self (u : Duo) (b : Bool) (i : Fin 3) : set u b i (u b i) = u := by
  funext b' i'
  unfold set
  split
  · next h => rw [h.1, h.2]
  · rfl

variable {c} {u : Duo} {b : Bool} {i : Fin 3} {x : ℝ}

private theorem Has.set' (h : c.Has u) (b) (hx : x ∈ S)
    (p : c.lo i ≤ x) (q : x ≤ c.hi i) : c.Has (set u b i x) where
  mem d j := by
    unfold set
    split
    · exact hx
    · exact h.mem d j
  lo d j := by
    unfold set
    split
    · next k => rw [k.2]; exact p
    · exact h.lo d j
  hi d j := by
    unfold set
    split
    · next k => rw [k.2]; exact q
    · exact h.hi d j

private theorem Pins.set' {I} (h : c.Pins u (insert (b, i) I))
    (hx : x = c.lo i ∨ x = c.hi i) : c.Pins (set u b i x) I := by
  intro d j n
  unfold set
  split
  · next k => rw [k.2]; exact hx
  · next k => exact h d j (by simp [k, n])

private theorem Pins.corner' (h : c.Pins u ∅) : ∃ e, u = c.corner e := by
  classical
  use fun b i => decide (u b i ≠ c.lo i)
  funext b i
  by_cases k : u b i = c.lo i
  · simp [corner, k]
  · simpa [corner, k] using (h b i (by simp)).resolve_left k

variable {f : Duo → ℝ} {k : ℝ}

theorem maximum (mid : c.Mid f)
    (bounded : ∃ M, ∀ u, c.Has u → f u ≤ M)
    (corners : ∀ e, f (c.corner e) ≤ k)
    (hu : c.Has u) : f u ≤ k := by
  obtain ⟨M, hM⟩ := bounded
  suffices ∀ I, c.Pins u I → f u ≤ k from
    this Finset.univ (fun b i n => False.elim (n (Finset.mem_univ _)))
  intro I
  induction I using Finset.induction_on generalizing u with
  | empty =>
    intro h
    obtain ⟨e, rfl⟩ := h.corner'
    exact corners e
  | @insert p I _ ih =>
    obtain ⟨b, i⟩ := p
    intro h
    rw [← set_self u b i]
    refine interval_max (g := fun x => f (set u b i x)) (c.lo_in i) (c.hi_in i)
      ?_ ?_ ?_ ?_ (hu.mem b i) (hu.lo b i) (hu.hi b i)
    · exact ih (hu.set' b (c.lo_in i) le_rfl (c.le i)) (h.set' (.inl rfl))
    · exact ih (hu.set' b (c.hi_in i) (c.le i) le_rfl) (h.set' (.inr rfl))
    · exact ⟨M, fun _ hx p q => hM _ (hu.set' b hx p q)⟩
    · intro x hx t ht nn p q
      simp only [set_add]
      apply mid _ _ (.step _ _ ht nn)
      · exact hu.set' b hx p (by linarith)
      · rw [← set_add]
        exact hu.set' b (S.add_mem hx ht) (by linarith) (by linarith)
      · rw [← set_add, ← set_add]
        exact hu.set' b (S.add_mem (S.add_mem hx ht) ht) (by linarith) q

theorem Mid.sub (mid : c.Mid f) {g : Duo → ℝ}
    (aff : ∀ u d, Duo.Cost S d → g u + g (u + d + d) = 2 * g (u + d)) :
    c.Mid (fun u => f u - g u) := by
  intro u v cost a b e
  linarith only [aff u _ cost, mid u v cost a b e]

theorem compare (mid : c.Mid f) {g : Duo → ℝ}
    (aff : ∀ u d, Duo.Cost S d → g u + g (u + d + d) = 2 * g (u + d))
    (bounded : ∃ M, ∀ u, c.Has u → f u - g u ≤ M)
    (corners : ∀ e, f (c.corner e) ≤ g (c.corner e))
    (hu : c.Has u) : f u ≤ g u :=
  sub_nonpos.mp (maximum (mid.sub aff) bounded (fun e => sub_nonpos.mpr (corners e)) hu)

end Cube

/-! ## Diagonal cube -/

namespace Duo

variable (u : Duo)

theorem cap_A : u.cap .A = (u false).a := mul_one _
theorem cap_B : u.cap .B = (u false).b := mul_one _
theorem cap_C : u.cap .C = (u true).a := one_mul _
theorem cap_H : u.cap .H = (u true).b := one_mul _
theorem cap_X : u.cap .X = (u false).b * (u true).b := rfl
theorem cap_Y : u.cap .Y = (u false).det * (u true).a := rfl
theorem cap_Z : u.cap .Z = (u false).a * (u true).det := rfl
theorem cap_D : u.cap .D = (u false).det * (u true).det := rfl

end Duo

namespace FullProfile

def diag (S : Subfield ℝ) : Cube S where
  lo := 0
  hi := ![1, 1, 0]
  lo_in _ := S.zero_mem
  hi_in i := by fin_cases i <;> simp
  le i := by fin_cases i <;> simp

variable {S : Subfield ℝ} {u : Duo}

theorem diag_has (hu : u.Box S) (d : u.Diagonal) : (diag S).Has u where
  mem := hu.1
  lo b i := by
    change 0 ≤ _
    fin_cases i
    · change 0 ≤ u b 0; rw [(u b).coord₀, d b, sub_zero]; exact (hu.2 b).a
    · change 0 ≤ u b 1; rw [(u b).coord₁, d b, sub_zero]; exact (hu.2 b).b
    · exact (d b).ge
  hi b i := by
    fin_cases i
    · change u b 0 ≤ 1; rw [(u b).coord₀, d b, sub_zero]; exact (hu.2 b).le_a
    · change u b 1 ≤ 1; rw [(u b).coord₁, d b, sub_zero]; exact (hu.2 b).le_b
    · exact (d b).le

theorem diag_flat (hu : (diag S).Has u) : u.Diagonal :=
  fun b => le_antisymm (hu.hi b 2) (hu.lo b 2)

theorem diag_box (hu : (diag S).Has u) : u.Box S := by
  refine ⟨hu.mem, fun b => ?_⟩
  have x := diag_flat hu b
  have a : (u b).a = u b 0 := by rw [(u b).coord₀, x, sub_zero]
  have q : (u b).b = u b 1 := by rw [(u b).coord₁, x, sub_zero]
  have p : 0 ≤ u b 0 := hu.lo b 0
  have r : 0 ≤ u b 1 := hu.lo b 1
  refine ⟨⟨a.symm ▸ p, q.symm ▸ r, ?_⟩, ?_, ?_⟩
  · simpa [Block.det, x, a, q] using mul_nonneg p r
  · simpa [x, a] using (show u b 0 ≤ 1 from hu.hi b 0)
  · simpa [x, q] using (show u b 1 ≤ 1 from hu.hi b 1)

private def bit (e : Bool) : ℝ := cond e 1 0

private theorem bit_t (a b c d : Bool) :
    min (min (bit b * bit d) (bit a * bit b * bit c))
      (bit a * (bit c * bit d)) ≤ (bit a * bit b) * (bit c * bit d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [bit]

private theorem bit_k (a b c d : Bool) :
    min (bit b + bit d)
      (min (min (bit a + bit b) (bit a + bit d))
        (min (bit c + bit b) (bit c + bit d))) ≤
      bit b * bit d + bit a * bit b * bit c + bit a * (bit c * bit d) -
        (bit a * bit b) * (bit c * bit d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [bit]

variable {v : Duo → Values} (h : FullProfile S v)
include h

theorem corners (e : Cube.Ends) :
    let r := (diag S).corner e
    (v r).t ≤ r.cap .D ∧ (v r).k ≤ r.model := by
  intro r
  have hr : (diag S).Has r := (diag S).has_corner e
  have x (b) := diag_flat hr b
  have a (b) : (r b).a = bit (e b 0) := by
    rw [show bit (e b 0) = r b 0 from rfl, (r b).coord₀, x, sub_zero]
  have q (b) : (r b).b = bit (e b 1) := by
    rw [show bit (e b 1) = r b 1 from rfl, (r b).coord₁, x, sub_zero]
  have g := h.good (diag_box hr)
  constructor
  · apply g.upper_t.trans
    simp only [h.cap (diag_box hr), Duo.cap_X, Duo.cap_Y, Duo.cap_Z, Duo.cap_D,
      Block.det, a, q, x, zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact bit_t ..
  · apply g.upper_k.trans
    simp only [h.cap (diag_box hr), Duo.model, Duo.cap_X, Duo.cap_Y, Duo.cap_Z, Duo.cap_D,
      Duo.cap_A, Duo.cap_B, Duo.cap_C, Duo.cap_H, Block.det,
      a, q, x, zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact bit_k ..

theorem diag_t (hu : (diag S).Has u) : (v u).ExactT := by
  refine le_antisymm (h.good (diag_box hu)).lower_t ?_
  rw [h.cap (diag_box hu)]
  refine Cube.compare (f := fun u => (v u).t) (g := fun u => u.cap .D)
    ?_ (fun u _ c => c.cap u .D) ?_ (fun e => (h.corners e).1) hu
  · exact fun _ _ c x y z =>
      (h.step c (diag_box x) (diag_box y) (diag_box z)).mid_t
  · refine ⟨1, fun u a => ?_⟩
    have b := diag_box a
    have l := ((h.good b).upper_t.trans (min_le_right ..))
    rw [h.cap b] at l
    exact (sub_le_self _ (b.nonneg _)).trans (l.trans (b.cap_le _))

theorem diag_k (hu : (diag S).Has u) : (v u).ExactK := by
  refine le_antisymm (h.good (diag_box hu)).lower_k ?_
  rw [← (show (v u).r .D = (v u).t from h.diag_t hu), h.cap (diag_box hu),
    add_comm (u.cap .D), ← le_sub_iff_add_le]
  refine Cube.compare (f := fun u => (v u).k) (g := Duo.model)
    ?_ (fun u _ c => c.model u) ?_ (fun e => (h.corners e).2) hu
  · exact fun _ _ c x y z =>
      (h.step c (diag_box x) (diag_box y) (diag_box z)).mid_k
  · refine ⟨3, fun u a => ?_⟩
    have b := diag_box a
    have l := ((h.good b).upper_k.trans (min_le_left ..))
    rw [h.cap b] at l
    linarith only [l, b.cap_le .B, b.cap_le .H, b.model]

/-! ## Propagation -/

theorem t_eq (hu : u.In S) (hs : u.Small 3) : (v u).t = u.cap .D := by
  rw [← h.cap (hs.box hu (by norm_num))]
  symm
  change (v u).ExactT
  rw [show (3:ℝ) = 1 + 2 by norm_num] at hs
  refine Duo.propagate le_rfl (P := fun u => (v u).ExactT)
    (fun _ b d => h.diag_t (diag_has b d)) ?_ hu hs
  intro r d c a x y z
  have b := a.add c.mem
  exact (h.step c ⟨a, x⟩ ⟨b, y⟩ ⟨b.add c.mem, z⟩).down_t

theorem exact_k (hu : u.In S) (hs : u.Small 5) : (v u).ExactK := by
  have le : (1:ℝ) ≤ 3 := by norm_num
  rw [show (5:ℝ) = 3 + 2 by norm_num] at hs
  refine Duo.propagate le (P := fun u => (v u).ExactK)
    (fun _ b d => h.diag_k (diag_has b d)) ?_ hu hs
  intro r d c a x y z mid
  have b := a.add c.mem
  have f := b.add c.mem
  apply (h.step c (x.box a le) (y.box b le) (z.box f le)).down_k mid
  rw [h.t_eq a x, h.t_eq f z, h.t_eq b y, c.cap]

theorem k_eq (hu : u.In S) (hs : u.Small 5) : (v u).k = u.model := by
  have a := h.exact_k hu hs
  rw [Values.ExactK, h.cap (hs.box hu (by norm_num))] at a
  unfold Duo.model
  linarith only [a, h.t_eq hu (hs.mono (by norm_num))]


end FullProfile

end OAI.NumberTheory.BSD.RADCOM.C05.Four
