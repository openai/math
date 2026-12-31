module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomIndex
public import OAI.NumberTheory.Langlands.UFrame.OrderedRing
public import OAI.Analysis.Langlands.GrowthBasic
public import OAI.RingTheory.Langlands.ConvexIdeal.OrderedQuot
public import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Rank coefficient rings for thin-band calculations

Bounded hyperreals modulo little-o of a power of the reference mass.
Positive powers in the quotient can be nonzero nilpotents.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open Filter
open scoped Topology

namespace ZRank

open RingTheory.Langlands

abbrev H := thinU.H ℝ

def limited : Subring H where
  carrier := {x | Limited x}
  zero_mem' := limited_zero
  one_mem' := limited_one
  add_mem' := Limited.add
  neg_mem' := Limited.neg
  mul_mem' := Limited.mul

def m' : H := thinU.cls zMass

lemma m'_pos : 0 < m' := by
  unfold m'
  ultra with i
  exact zMass_pos i

lemma m'_le_one : m' ≤ 1 := by
  unfold m'
  ultra with i
  exact zMass_le_one i

lemma m'_limited : Limited m' :=
  limited_one.of_le m'_pos.le m'_le_one

def ideal (k : ℕ) : Ideal limited where
  carrier := {x | x.val ≺ₙ m' ^ k}
  zero_mem' := zero_ltO.mpr (pow_ne_zero _ m'_pos.ne')
  add_mem' := LtO.add
  smul_mem' x _ h := Limited.mul_ltO x.prop h

lemma convex (k : ℕ) : ConvexIdeal (ideal k) :=
  fun _ _ hx h hy => (leO_of_le (K := H) hx h).trans_lt hy

end ZRank

open ZRank in
def ZRank (k : ℕ) : Type := limited ⧸ ideal k
deriving CommRing

namespace ZRank

variable {k l : ℕ}

instance : LinearOrder (ZRank k) := (convex k).order

instance : IsOrderedRing (ZRank k) := (convex k).orderedRing

def mk (k : ℕ) : limited →+* ZRank k :=
  Ideal.Quotient.mk (ideal k)

lemma monotone_mk : Monotone (mk k) :=
  (convex k).monotone_mk

lemma mk_eq {x y : limited} :
    mk k x = mk k y ↔ x.val - y.val ≺ₙ m' ^ k :=
  Ideal.Quotient.eq

lemma mk_eq_zero {x : limited} : mk k x = 0 ↔ x.val ≺ₙ m' ^ k :=
  Ideal.Quotient.eq_zero_iff_mem

instance : Nontrivial (ZRank k) := by
  refine ⟨1, 0, ?_⟩
  rw [← map_one (mk k), ne_eq, mk_eq_zero]
  exact not_ltO.mpr (m'_limited.pow k)

def m (k : ℕ) : ZRank k :=
  mk k ⟨m', m'_limited⟩

lemma m_nonneg : 0 ≤ m k := by
  rw [← map_zero (mk k)]
  exact monotone_mk m'_pos.le

lemma m_le_one : m k ≤ 1 := by
  rw [← map_one (mk k)]
  exact monotone_mk m'_le_one

lemma pow_m_pos : 0 < m k ^ k := by
  refine lt_of_le_of_ne (pow_nonneg m_nonneg _) (Ne.symm ?_)
  rw [m, ← map_pow, ne_eq, mk_eq_zero]
  exact ltO_irrefl _

lemma std_limited (x : ℝ) : Limited (thinU.std x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  refine limited_iff.mpr ⟨n, ?_⟩
  ultra with i
  exact hn.le

def real : ℝ →+* limited where
  toFun x := ⟨thinU.std x, std_limited x⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Real scalars. -/
def std (k : ℕ) : ℝ →+* ZRank k :=
  (mk k).comp real

lemma strictMono_std : StrictMono (std k) := by
  refine Monotone.strictMono_of_injective ?_ (std k).injective
  exact fun _ _ h => monotone_mk (thinU.std_le.mpr h)

/-- The final-order term. -/
def lead (k : ℕ) : ℝ →+ ZRank k where
  toFun x := std k x * m k ^ k
  map_zero' := by simp
  map_add' _ _ := by rw [map_add, add_mul]

lemma lead_apply (x : ℝ) : lead k x = std k x * m k ^ k := rfl

lemma std_mul_lead (x y : ℝ) : std k x * lead k y = lead k (x * y) := by
  rw [lead_apply, lead_apply, map_mul, mul_assoc]

lemma lead_one : lead k 1 = m k ^ k := by rw [lead_apply, map_one, one_mul]

lemma strictMono_lead : StrictMono (lead k) := by
  refine Monotone.strictMono_of_injective ?_ ?_
  · intro x y h
    exact mul_le_mul_of_nonneg_right (strictMono_std.monotone h) pow_m_pos.le
  · rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h
    have : (0 : ZRank k) < std k x⁻¹ * lead k x := by
      rw [std_mul_lead, inv_mul_cancel₀ h, lead_one]
      exact pow_m_pos
    rw [hx, mul_zero] at this
    exact lt_irrefl _ this

lemma ideal_anti (h : l ≤ k) : ideal k ≤ ideal l := by
  intro x hx
  exact LtO.trans_le hx (leO_of_le (pow_nonneg m'_pos.le _)
    (pow_le_pow_of_le_one m'_pos.le m'_le_one h))

def lower (h : l ≤ k) : ZRank k →+* ZRank l :=
  Ideal.Quotient.factor (ideal_anti h)

@[simp] lemma lower_mk (h : l ≤ k) (x : limited) : lower h (mk k x) = mk l x := rfl

/-! ### From sequences -/

def Bdd (x : ZIdx → ℝ) : Prop := Limited (thinU.cls x)

open Classical in
def cls (k : ℕ) (x : ZIdx → ℝ) : ZRank k :=
  if hx : Bdd x then mk k ⟨_, hx⟩ else 0

lemma cls_def {x : ZIdx → ℝ} (hx : Bdd x) :
    cls k x = mk k ⟨_, hx⟩ :=
  dite_eq_left hx

end ZRank

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
