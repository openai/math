module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.RoundDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Boost.Boost

/-!
# Complex wires and nodes

Definitions for the Hodge grid. For the orbit geometry, see Ad G.1–2. In
particular:

* A wire matrix acts by inverse transpose on labels.
* The complex pairing has no conjugation. Its real part has a minus
  sign for the two imaginary parts. Thus the label real coordinates
  are `Re`, `Im`, and to turn by `g` we really act by real form
  `labels g := rMat g⁻¹ᵀ`.
* `dilate` in this notation is by **label** e^t.
* A node need not be localized, though in the ultimate grid
  all nodes are localized; the generality is for heat steps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad

open _root_.Matrix Matrix
open scoped UpperHalfPlane

variable {S : World} {I : Span}

section Many

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Complex wire action. -/
def turn (x : S.Pad I (α × Fin 2)) (g : Matrix α α ℂ) :=
  x.act (labels g)

/-- Wire cost, measured via label shear in the reverse direction. -/
def wireCost (x : S.Pad I (α × Fin 2)) (f : Matrix β α ℂ) (y : S.Pad I (β × Fin 2)) :=
  y.shearCost (rMat fᵀ) x

end Many

/-- Scalar complex label action. -/
def phase (x : S.Pad I (Fin 2)) (z : ℂ) := x.act (rMul z)

/-- Conjugation. -/
def bar (x : S.Pad I (Fin 2)) := x.act rConj

def twinUnit : Unit ⊕ Unit ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun := ![Sum.inl (), Sum.inr ()]
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

def double (x : S.Pad I Unit) : S.Pad I (Fin 2) :=
  (x.ten x).perm twinUnit

/-- Complex Maxwell. -/
structure Node (x : S.Pad I (Fin 2)) : Prop where
  round : x.Round
  phase (z : ℂ) : ‖z‖ = 1 → x.phase z = x

/-- Speed bound for complex shear, label x into y. -/
def SPD (x y : S.Pad I (Fin 2)) (K : ℝ) : Prop :=
  ∀ z : ℂ, x.shearCost (rMul z) y ≤ K * ‖z‖

def PairSPD (x y : S.Pad I (Fin 2)) (K : ℝ) : Prop :=
  x.SPD y K ∧ y.SPD x K

/-- Speed bound for log-scaling. -/
def Speed (x : S.Pad I (Fin 2)) (p : ℝ) : Prop :=
  ∀ t, dist (x.dilate t) x ≤ p * |t|

section

variable {x y : S.Pad I (Fin 2)} {K K' : ℝ}

lemma SPD.mono (h : x.SPD y K) (le : K ≤ K') : x.SPD y K' :=
  fun z => (h z).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))

lemma PairSPD.mono (h : x.PairSPD y K) (le : K ≤ K') : x.PairSPD y K' :=
  ⟨h.1.mono le, h.2.mono le⟩

lemma PairSPD.symm (h : x.PairSPD y K) : y.PairSPD x K := ⟨h.2, h.1⟩

lemma SPD.nonneg (h : x.SPD y K) : 0 ≤ K := by
  have := h 1
  rw [norm_one, mul_one] at this
  exact le_trans (by unfold shearCost; exact dist_nonneg) this

lemma PairSPD.nonneg (h : x.PairSPD y K) : 0 ≤ K := h.1.nonneg

lemma SPD.pair (h : x.SPD x K) : x.PairSPD x K := ⟨h, h⟩

lemma Speed.mono (h : x.Speed K) (le : K ≤ K') : x.Speed K' :=
  fun t => (h t).trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))

lemma Speed.nonneg (h : x.Speed K) : 0 ≤ K := by simpa using dist_nonneg.trans (h 1)

end

/-! ## Pairs -/

/-- The elliptic field on two complex wires, in tensor pair order. -/
def sky (x y : S.Pad I (Fin 2)) (z : ℍ) : S.Pad I (Fin 2 ⊕ Fin 2) :=
  (x.ten y).act (Twin.lab (Boost.frame z))

/-- Convenient pair abbreviation. -/
abbrev Couple (S : World) (I : Span) := S.Pad I (Fin 2) × S.Pad I (Fin 2)

/-- Elliptic pair with finite Lip bound; our heat domain. -/
structure Easy (P : Couple S I) : Prop where
  fst : P.1.Node
  snd : P.2.Node
  lip : ∃ K, LipschitzWith K (sky P.1 P.2)

def apart (P Q : Couple S I) := dist P.1 Q.1 ^ 2 + dist P.2 Q.2 ^ 2

lemma apart_nonneg (P Q : Couple S I) : 0 ≤ apart P Q := by unfold apart; positivity

@[simp] lemma apart_self (P : Couple S I) : apart P P = 0 := by simp [apart]

lemma apart_comm (P Q : Couple S I) : apart P Q = apart Q P := by
  rw [apart, apart, dist_comm P.1, dist_comm P.2]

lemma apart_ten (P Q : Couple S I) : apart P Q = dist (P.1.ten P.2) (Q.1.ten Q.2) ^ 2 :=
  (dist_sq_ten ..).symm

lemma apart_triangle (P Q R : Couple S I) : apart P R ≤ 2 * (apart P Q + apart Q R) := by
  rw [apart_ten, apart_ten, apart_ten]
  apply (pow_le_pow_left₀ dist_nonneg (dist_triangle _ (Q.1.ten Q.2) _) 2).trans
  nlinarith [sq_nonneg (dist (P.1.ten P.2) (Q.1.ten Q.2) - dist (Q.1.ten Q.2) (R.1.ten R.2))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
