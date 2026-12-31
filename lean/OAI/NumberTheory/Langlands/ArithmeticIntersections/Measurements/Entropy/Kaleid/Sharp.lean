module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Tile.Fill

/-!
# High and low fraction decisions

Evaluate an entry on a pure tuple of the right total frequency.
The deletion condition `Sharp` at a cube: signs outside
the tolerance box are forced. It suffices to check a single
entry against each forced sign if the margins are known sharp.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Function (update)
open Air Mesh

variable {P Q : Type}

variable {s : Finset ℕ}

structure Pixel where
  D : Tube
  k : ℕ
  w : Shard
  v : ℝ
  pos : 0 < v
  stamp_eq : stamp D w = v

def Pixel.eval (c : Pixel) (g : Loom) := g c.D c.k c.w

namespace Row

variable {D : Tube} {v : ℝ} {f : ℕ → ℝ} {b : ℝ} {x : ℕ → Air D} {z : Air D}

lemma trim (h : Row v s f b x z) {i} (hi : i ∈ s) {y : Air D}
    (hy : Pure (f i * v) y) :
    Row v (s.erase i) f (f i + b) x (y*z) where
  nn j hj := h.nn j (Finset.mem_of_mem_erase hj)
  tail := add_nonneg (h.nn i hi) h.tail
  left j hj := h.left j (Finset.mem_of_mem_erase hj)
  right := by rw [add_mul]; exact hy.mul h.right
  total := by rw [← add_assoc,Finset.sum_erase_add _ _ hi]; exact h.total

lemma erase (h : Row v s f b x z) {i} (hi : i ∈ s) :
    Row v (s.erase i) f (f i + b) x (x i*z) :=
  h.trim hi (h.left i hi)


lemma last (h : Row v s f b x z) {y : Air D} (hy : Pure (b*v) y) :
    Row v s f b x y := { h with right := hy }

lemma update (h : Row v s f b x z) {i} {y : Air D} (hy : Pure (f i * v) y) :
    Row v s f b (update x i y) z :=
  { h with
    left := by
      intro j hj
      by_cases e : j=i
      · subst j; rwa [Function.update_self]
      rw [Function.update_of_ne e]; exact h.left _ hj }

lemma bound (h : Row v s f b x z) {i} (hi : i ∈ s) : f i ≤ 1 :=
  (Finset.single_le_sum h.nn hi).trans ((le_add_of_nonneg_right h.tail).trans h.total.le)

lemma cap (h : Row v s f b x z) : b ≤ 1 :=
  (le_add_of_nonneg_left (Finset.sum_nonneg h.nn)).trans h.total.le

end Row

/-- `Must t a f i r` means the deviation in direction r
at slot i is beyond tolerance. -/
def Must (t : ℝ) (a f : ℕ → ℝ) (i : ℕ) (r : Bool) : Prop :=
  t < sg r * (f i - a i)

/-- Forced slots force the sign. -/
def Sharp (s : Finset ℕ) (g : Cube) (t : ℝ) (a f : ℕ → ℝ) (c : Pixel)
    (x : ℕ → Air c.D) (z : Air c.D) : Prop :=
  ∀ ⦃i⦄, i ∈ s → ∀ ⦃r⦄, Must t a f i r →
    ∀ ε : Signs, ε i ≠ r → c.eval (g ε) x z = 0


/-- Check a single entry at signs p. -/
def Taut (s : Finset ℕ) (p : Signs) (g : Loom) (m : ℕ → Loom)
    (t : ℝ) (a f : ℕ → ℝ) (c : Pixel) (x : ℕ → Air c.D) (z : Air c.D) : Prop :=
  ∀ ⦃i⦄, i ∈ s → ∀ ⦃r⦄, Must t a f i r →
    c.eval g x z = if p i = r then c.eval (m i) x (x i*z) else 0

/-- Separation at some slot. -/
def Off (s : Finset ℕ) (t : ℝ) (a f : ℕ → ℝ) : Prop :=
  ∃ i ∈ s, t < |f i - a i|

def plus : Signs := fun _ => true

variable {g g' : Cube} {m : ℕ → Cube} {c : Pixel}
    {x : ℕ → Air c.D} {z : Air c.D} {t u : ℝ} {a f : ℕ → ℝ}

lemma must_some {i} (h : t < |f i - a i|) : ∃ r, Must t a f i r := by
  rcases lt_abs.mp h with h'|h'
  · exact ⟨true, by simpa [Must,sg] using h'⟩
  · exact ⟨false, by simpa [Must,sg] using h'⟩

lemma Must.off {i r} (h : Must t a f i r) (hi : i ∈ s) : Off s t a f :=
  ⟨i,hi,h.trans_le (by simpa using le_abs_self (sg r * (f i - a i)))⟩

lemma Off.must (h : Off s t a f) : ∃ i ∈ s, ∃ r, Must t a f i r :=
  let ⟨_,hi,d⟩ := h
  ⟨_,hi,must_some d⟩


lemma Taut.agree {p l l' n} (h : Taut s p l n t a f c x z)
    (k : Taut s p l' n t a f c x z) (off : Off s t a f) :
    c.eval l x z = c.eval l' x z := by
  obtain ⟨i,hi,r,d⟩ := off.must
  rw [h hi d,k hi d]

lemma Taut.of_agree {p l l' n} (h : Taut s p l n t a f c x z)
    (k : Off s t a f → c.eval l' x z = c.eval l x z) :
    Taut s p l' n t a f c x z :=
  fun _ hi _ d => (k (d.off hi)).trans (h hi d)

lemma Sharp.taut (h : Sharp s g t a f c x z) (e : Edge s g m) (p) :
    Taut s p (g p) (fun i => m i p) t a f c x z := by
  intro i hi r d
  split
  · next he => exact e.right hi (h hi d _ (by simp [he]))
  · exact h hi d _ ‹_›

lemma Edge.sharp (e : Edge s g m) {p}
    (smaller : ∀ j ∈ s, Sharp (s.erase j) (m j) t a f c x (x j*z))
    (anchor : Taut s p (g p) (fun i => m i p) t a f c x z) :
    Sharp s g t a f c x z := by
  intro i hi r d ε ne
  have bad : ε i = (!r) := by cases r <;> simpa using ne
  refine (e.half_iff hi p (!r) ?_).mpr ?_ ε bad

  · intro j hj n η he
    exact smaller j hj (Finset.mem_erase.mpr ⟨n,hi⟩) d η (by simp [he])
  · have iff : (p i = !r) ↔ ¬ p i = r := by cases r <;> simp
    rw [if_congr iff rfl rfl,ite_not]
    exact anchor hi d

namespace Sharp

lemma agree (h : Sharp s g t a f c x z) (e : Edge s g m)
    (h' : Sharp s g' t a f c x z) (e' : Edge s g' m)
    (off : Off s t a f) (ε) :
    c.eval (g ε) x z = c.eval (g' ε) x z :=
  (h.taut e _).agree (h'.taut e' _) off

lemma mono (h : Sharp s g t a f c x z) (l : t ≤ u) :
    Sharp s g u a f c x z :=
  fun _ hi r d => h hi (r := r) (lt_of_le_of_lt l d)

lemma change (h : Sharp s g t a f c x z) {b : ℕ → ℝ}
    (l : ∀ i ∈ s, t + |a i - b i| ≤ u) :
    Sharp s g u b f c x z := by
  intro i hi r d
  refine h hi (r := r) ?_
  unfold Must at d ⊢
  have : sg r * (a i - b i) ≤ |a i - b i| := by simpa using le_abs_self (sg r * (a i - b i))
  linarith [l i hi]

lemma of_val (h : Sharp s g t a f c x z)
    (e : ∀ ε, c.eval (g' ε) x z = c.eval (g ε) x z) :
    Sharp s g' t a f c x z :=
  fun _ hi _ d ε n => (e ε).trans (h hi d ε n)

lemma add (h : Sharp s g t a f c x z) (h' : Sharp s g' t a f c x z) :
    Sharp s (g+g') t a f c x z :=
  fun _ hi _ d ε n => (congrArg₂ (· + ·) (h hi d ε n) (h' hi d ε n)).trans (add_zero _)

lemma sub (h : Sharp s g t a f c x z) (h' : Sharp s g' t a f c x z) :
    Sharp s (g-g') t a f c x z :=
  fun _ hi _ d ε n => sub_eq_zero.mpr ((h hi d ε n).trans (h' hi d ε n).symm)

end Sharp

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
