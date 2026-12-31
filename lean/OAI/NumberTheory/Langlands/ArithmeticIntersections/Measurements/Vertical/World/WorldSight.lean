module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldDiagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldConvex

/-!
# Uniform chart visibility

For templates and some diagonal arguments we need to witness a literal
ray with countably many conditions. Reading on intermediate times follows
by convexity. Faced with uncountably many liveness requirements, we strengthen
to simultaneous liveness on bounded sets in each component (`Sight`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

variable {s r : ℝ} {I J : Set ℝ}

/-- Live on bounded parts of I, uniformly. -/
def Sight (w : World D) (I : Set ℝ) (Z : Raw p Ls) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in D.U, ∀ t ∈ I, |t| ≤ k → (w.k n).Live t (Z n)

theorem Sight.mono (h : w.Sight I Z) (hs : J ⊆ I) : w.Sight J Z :=
  fun k => (h k).mono fun _ h t ht => h t (hs ht)

theorem Sight.extend (h : u.Sight I Z) (hs : u ≤ v) : v.Sight I Z := by
  intro k
  filter_upwards [h k,World.sub hs,u.good,v.good] with _ h hs hu hv t ht hb
  exact (h t ht hb).extend hs hu hv

theorem Sight.liveAt (h : w.Sight I Z) (ht : t ∈ I) : w.LiveAt t Z :=
  (h ⌈|t|⌉₊).mono fun _ h => h t ht (Nat.le_ceil _)

theorem Sight.union (h : w.Sight I Z) (h' : w.Sight J Z) : w.Sight (I ∪ J) Z :=
  fun k => ((h k).and (h' k)).mono fun _ g t ht => ht.elim (g.1 t) (g.2 t)

theorem Sight.cases (h : w.Sight (Set.Ici t) Z) (h' : w.Sight (Set.Iic t) Z) :
    w.Sight Set.univ Z :=
  (h.union h').mono fun x _ => le_total t x

theorem sight_zero : w.Sight I 0 :=
  fun _ => .of_forall fun _ _ _ _ => Kit.live_zero

theorem Sight.neg (h : w.Sight I Z) : w.Sight I (-Z) :=
  fun k => (h k).mono fun _ h t ht hb => (h t ht hb).neg

theorem Sight.add (h : w.Sight I Y) (h' : w.Sight I Z) : w.Sight I (Y+Z) :=
  fun k => ((h k).and (h' k)).mono fun _ g t ht hb => (g.1 t ht hb).add (g.2 t ht hb)

theorem Sight.sub (h : w.Sight I Y) (h' : w.Sight I Z) : w.Sight I (Y-Z) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

variable {f : ℕ → World D} {X : ℕ → Raw p Ls}

theorem diag_sight (h : ∀ᶠ i in atTop, (f i).Sight I (X i)) :
    ∀ᶠ g in D.diagonal, (diag g f).Sight I (splice g X) := by
  refine eventually_countable_forall.mpr fun k => ?_
  filter_upwards [diag_k f,eventually_slow (h.mono fun _ h => h k)] with g he h
  rwa [he]

variable [Process] [Helpers] [Nontrivial N] {c : ℝ}

theorem Val.between (h : w.Val t Z b) (h' : w.Val s Z (b - (s-t)*c))
    (hr : r ∈ Set.uIcc t s) (hz : w.LiveAt r Z) :
    w.Val r Z (b - (r-t)*c) := by
  rw [← segment_eq_uIcc] at hr
  obtain ⟨a,d,ha,hd,he,rfl⟩ := hr
  obtain rfl : a = 1-d := by linarith
  rw [smul_eq_mul,smul_eq_mul, show b - ((1-d)*t+d*s-t)*c =
    (1-d)*b+d*(b-(s-t)*c) by ring]
  exact (h.full.vertical_interp h'.full ⟨hd,by linarith⟩).val hz

theorem Sight.right (hv : w.Sight (Set.Ici t) Z)
    (h : ∀ k : ℕ, w.Val (t+k) Z (b - k*c)) : w.Right t Z b c := by
  have h0 : w.Val t Z b := by simpa using h 0
  intro s hs
  obtain ⟨k,hk⟩ := exists_nat_gt (s-t)
  refine h0.between (s := t+k) ?_ ?_ (hv.liveAt hs)
  · simpa using h k
  · exact Set.mem_uIcc_of_le hs (by linarith)

theorem Sight.left (hv : w.Sight (Set.Iic t) Z)
    (h : ∀ k : ℕ, w.Val (t-k) Z (b + k*c)) : w.Left t Z b c := by
  have h0 : w.Val t Z b := by simpa using h 0
  intro s hs
  obtain ⟨k,hk⟩ := exists_nat_gt (t-s)
  refine h0.between (s := t-k) ?_ ?_ (hv.liveAt hs)
  · simpa using h k
  · rw [Set.uIcc_comm]
    exact Set.mem_uIcc_of_le (by linarith) hs


theorem diag_right (h : ∀ᶠ i in atTop, (f i).Right t (X i) b c)
    (hv : ∀ᶠ i in atTop, (f i).Sight (Set.Ici t) (X i)) :
    ∀ᶠ g in D.diagonal, (diag g f).Right t (splice g X) b c := by
  have hs : ∀ᶠ g in D.diagonal, ∀ k : ℕ,
      (diag g f).Val (t+k) (splice g X) (b - k*c) :=
    eventually_countable_forall.mpr fun k => diag_val
      (h.mono fun _ h => by simpa using h (t+k) (by simp))
  exact ((diag_sight hv).and hs).mono fun _ h => h.1.right h.2

theorem diag_left (h : ∀ᶠ i in atTop, (f i).Left t (X i) b c)
    (hv : ∀ᶠ i in atTop, (f i).Sight (Set.Iic t) (X i)) :
    ∀ᶠ g in D.diagonal, (diag g f).Left t (splice g X) b c := by
  have hs : ∀ᶠ g in D.diagonal, ∀ k : ℕ,
      (diag g f).Val (t-k) (splice g X) (b + k*c) :=
    eventually_countable_forall.mpr fun k => diag_val
      (h.mono fun _ h => by simpa using h (t-k) (by simp))
  exact ((diag_sight hv).and hs).mono fun _ h => h.1.left h.2

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
