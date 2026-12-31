module

public import OAI.NumberTheory.Langlands.BlochKato.Price.DualityAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Kiosk

/-!
# Statement of coupon duality

Manuscript label price:thm:duality. Positions are labelled in a
common ambient set. Our rooms use stable finite-matrix presentation.
We include ordinary (not abstract supply) coefficient-restriction
formulas for the second case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k]

/-! Read-only supply at exponent n. -/

/-- An array, columns indexed by ℕ with implicit zero padding,
tensored n times then tensor a side coupon. The coefficient slots are
independent in the n copies. -/
def table {V : Type} (t : V → V → V) (col : ℕ → V) (x : V) :
    (n : ℕ) → (Fin n → ℕ) → V
  | 0, _ => x
  | n+1, j => t (col (j 0)) (table t col x n (Fin.tail j))

section
variable {s : Set I} (C : Pre (o k) k s)

/-- Column of a pencil, a marked array of the corresponding coefficients. -/
def col (P : Pencil k I) (j : ℕ) :=
  P.sum fun m p => p j • C.mark m

def rows (P : Pencil k I) (x : C.V) :=
  table (fun v w => C.t v w) (col C P) x

def Delivery (t : Test k I) (n : ℕ) (x y : C.V) : Prop :=
  C.Gives s (rows C t.Q x n) (rows C t.P y n)

end

/-- Costs in problem (i). -/
def relative {s : Set I} (C : Room k s) (t : Test k I) (n : ℕ) : Set ℝ :=
  {r | ∃ x y, Delivery C.toPre t n x y ∧ 0 < C.h y ∧ r = C.h x / C.h y}

/-! Ordinary arrays, in the same zero-padded conventions. -/

abbrev Sheet (k J : Type) [Zero k] := Mark J →₀ k

namespace Sheet

def zip (m n : Mark I) : Mark I :=
  Finsupp.zipWith Nat.pair (by decide) m n

def kron (u v : Sheet k I) : Sheet k I :=
  u.sum fun m a => v.sum fun n b => Finsupp.single (zip m n) (a * b)

def coeff (s : Set I) (P : Pencil k I) (j : ℕ) : Sheet k s :=
  P.sum fun m p => Finsupp.single (m.subtypeDomain (· ∈ s)) (p j)

variable (p : Finset I)

def diag {r : ℕ} (x : Fin r → k) : Sheet k (p : Set I) :=
  ∑ i, Finsupp.single ((Mark.tag p i.val).subtypeDomain (· ∈ p)) (x i)

def rows (P : Pencil k I) {r : ℕ} (x : Fin r → k) :=
  table kron (coeff (p : Set I) P) (diag p x)

/-- Ordinary simultaneous integral restriction, witnessed by finite matrices. -/
def Gives {α : Type} [Fintype I] (u v : α → Sheet k I) : Prop :=
  ∃ L : I → (ℕ × ℕ) →₀ o k, ∀ j m,
    ((u j).sum fun b a => (∏ i, (L i (m i, b i) : k)) * a) = v j m

def fee (w : ℝ) {r : ℕ} (x : Fin r → k) :=
  softs w fun i => ‖x i‖

end Sheet

/-- Costs in problem (ii). -/
def diagonal (p : Finset I) (w : ℝ) (t : Test k I) (n : ℕ) : Set ℝ :=
  {c | ∃ (a b : ℕ) (x : Fin a → k) (y : Fin b → k),
    Sheet.Gives (Sheet.rows p t.Q x n) (Sheet.rows p t.P y n) ∧
    0 < Sheet.fee w y ∧ c = Sheet.fee w x / Sheet.fee w y}

/-! Asymptotics and conclusion. All infima are real; positivity, existence and
bounds are explicit below. -/

section
variable (cost : ℕ → Set ℝ)

def rate (n : ℕ) : ℝ := sInf (cost n)
def cap : ℝ := ⨅ n : {n : ℕ // 0 < n}, rate cost n ^ ((n.val : ℝ)⁻¹)
end

open Filter Topology

structure Rates (cost : ℕ → Set ℝ) (w : ℝ) : Prop where
  available (n) : 0 < n → (cost n).Nonempty
  pos : 0 < cap cost
  lower (n) : 0 < n → ∀ r ∈ cost n, cap cost ^ n ≤ r
  limits : Tendsto (fun n => rate cost n ^ ((n : ℝ)⁻¹)) atTop (𝓝 (cap cost))
  zero : w = 0 → cap cost ∈ cost 1

/-- Relative coupon duality. Any extension must at least honor the original
deals; the optimum is attained in a strict extension. -/
structure Relative (p : Finset I) (C : Room k (p : Set I)) (t : Test k I) : Prop
    extends Rates (relative C t) (C.width p) where
  upper {s : Set I} (D : Room k s) : (p : Set I) ⊆ s → C.Honors D →
    D.profile t ≤ cap (relative C t)
  compat {s : Set I} (D : Room k s) (f : C.Hom D) : C.Honors D
  honors {s : Set I} (D : Room k s) : C.Pass D → C.Honors D
  attain : ∃ D : Room k (p : Set I),
    Nonempty (C.Hom D) ∧ D.Hit t ∧ D.profile t = cap (relative C t)

/-- Absolute (diagonal-side) coupon duality. -/
structure Absolute (p : Finset I) (w : ℝ) (t : Test k I) : Prop
    extends Rates (diagonal p w t) w where
  upper {s : Set I} (D : Room k s) : (p : Set I) ⊆ s → D.width p = w →
    D.profile t ≤ cap (diagonal p w t)
  attain : ∃ D : Room k (p : Set I),
    D.width p = w ∧ D.Hit t ∧ D.profile t = cap (diagonal p w t)

/-- Combined statement. `p` is the finite extent, labels in ambient type `I`.
Tests carry the condition that the rows of Q span all the rows of P. -/
def CouponDuality : Prop :=
  ∀ {k I : Type} [NormedField k] [IsUltrametricDist k]
    (p : Finset I), p.Nonempty → ∀ (t : Test k I), t.On p → t.P ≠ 0 →
    (∀ C, Relative p C t) ∧
    (∀ w, 0 ≤ w → (p.card = 1 → w = 0) → Absolute p w t)

end Counter

end OAI.NumberTheory.Langlands.BlochKato.Price
