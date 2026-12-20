module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Stock
import Mathlib.Tactic.Ring

/-!
# Encoding and tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Finset Wing Tile

abbrev Key := Option Pin

lemma card_pin : Fintype.card Pin = 4 := by decide
lemma card_key : Fintype.card Key = 5 := by simp [Key, card_pin]

lemma weights (n : ℕ) (hn : 0 < n) (s : Finset Key) :
    ∃ w : Key → ℕ, ∀ a b : Key → Fin n,
      (∑ i ∈ s, w i * (a i).val) = (∑ i ∈ s, w i * (b i).val) →
        ∀ i ∈ s, a i = b i := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨w,h⟩ := ih
    let v := fun j => if j = i then 1 else n * w j
    refine ⟨v, fun a b e => ?_⟩
    have split (c : Key → Fin n) :
        (∑ j ∈ insert i s, v j * (c j).val) = (c i).val + n * ∑ j ∈ s, w j * (c j).val := by
      rw [sum_insert hi, show v i = 1 from ite_eq_left rfl, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun j hj => by
        have : j ≠ i := fun e' => hi (e' ▸ hj)
        simp [v, this, mul_assoc]
    rw [split, split] at e
    have z := congrArg (· % n) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)] at z
    rw [z] at e
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Fin.ext z
    · exact h a b (mul_left_cancel₀ hn.ne' (add_left_cancel e)) j hj

namespace Grid

variable {K : Type} [MetricSpace K] (g : Grid K)

def wt := (weights g.n g.pos univ).choose

abbrev Tuple := Key → Fin g.n

theorem inhabited_tuple : Nonempty g.Tuple := ⟨fun _ => ⟨0,g.pos⟩⟩

def code : g.Tuple ↪ ℕ where
  toFun a := ∑ i, g.wt i * (a i).val
  inj' _ _ e := funext fun i => (weights _ g.pos univ).choose_spec _ _ e i (mem_univ _)

lemma size_tuple : size g.Tuple = (g.n : ℝ)^5 := by
  simp [size, Tuple, card_pin]

def value [Group K] (a : g.Tuple) : K :=
  (g.v (a (some .x)))⁻¹ *
    (g.v (a (some .y)) * g.v (a none) * (g.v (a (some .s)))⁻¹) * g.v (a (some .r))

def encode {R : Type*} [Ring R] (f : Key → R) : R := ∑ i, ↑(g.wt i) * f i

end Grid

structure Layout where
  v : Vertex
  u : Vertex
  ne : v ≠ u
  c : Bool

namespace Layout
variable (a : Layout)

def src : Pin → Vertex
  | .x | .y => a.v
  | .r | .s => a.u

def w : Pin → Wing
  | .x => here a.v
  | .y => aux a.c false
  | .r => here a.u
  | .s => aux a.c true

lemma inj : Function.Injective a.w := by
  intro i j
  cases i <;> cases j <;> simp [w, a.ne, a.ne.symm]

variable {a b : Layout}

lemma same (hne : a.c ≠ b.c) (i j) : a.w i = b.w j → a.src i = b.src j := by
  cases i <;> cases j <;> simp [w, src, hne]

lemma apart {c} (hne : c ≠ a.c) (i j) : aux c j ≠ a.w i := by
  cases i <;> simp [w,hne]

end Layout

section
variable {R : Type*} [Ring R] [Lab R]

lemma out.sum_le {J : Type*} (s : Finset J) (f : J → R) (U : Cut R) :
    out (∑ j ∈ s, f j) U ≤ ∑ j ∈ s, out (f j) U := by
  obtain ⟨x,rfl⟩ := U.exists_im
  simp only [out, Cut.map_im, mass_im, sum_mul]
  exact rk_sum_le ..

lemma Grid.cm_left {K : Type} [MetricSpace K] (g : Grid K)
    (f : Key → R) (b : R) (U : Cut R) :
    out (cm (g.encode f) b) U ≤ ∑ i, out (cm (f i) b) U := by
  rw [encode, cm, sum_mul, mul_sum, ← sum_sub_distrib]
  apply (out.sum_le ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc, cross (Nat.cast_commute _ _).symm, ← mul_sub]
  exact out.mul_le ..

lemma out.cm_zero {a b : R} (h : Commute a b) (U : Cut R) :
    out (cm a b) U = 0 := by rw [cm, h.eq, sub_self, out.zero]

end

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d} [LinearOrder I]
variable {W : Arena E G} {η : ℝ} {S : Solution W η}

namespace Stock
variable (P : Stock S)

def connector (c : Bool) := E.digit S.q (P.pin (aux c false)) (P.pin (aux c true))

def digit (a : Layout) : Key → R
  | some i => P.D (a.src i) (a.w i)
  | none => P.connector a.c

def test (a) := g.encode (P.digit a)

private def pairZone (c : Bool) :=
  P.zone (wing (aux c false)) ∪ P.zone (wing (aux c true))

private lemma connector_on (c) : On (P.pairZone c) (P.connector c) :=
  E.digit_on (Or.inl (P.pin_in _)) (Or.inr (P.pin_in _)) _

private lemma other {c j} (h : ∀ b, wing (aux c b) ≠ j) :
    Disjoint (P.pairZone c) (P.zone j) :=
  Set.disjoint_union_left.mpr ⟨P.sep (h _), P.sep (h _)⟩

private lemma connector_comm {a : Layout} {c} (ne : c ≠ a.c) (i) :
    Commute (P.connector c) (P.digit a i) := by
  cases i with
  | none =>
    exact (P.connector_on c).comm (P.connector_on a.c) <|
      Set.disjoint_union_right.mpr ⟨P.other (by simp [ne]), P.other (by simp [ne])⟩
  | some i =>
    exact (P.connector_on c).comm (P.D_on Set.subset_union_left Set.subset_union_right)
      (Set.disjoint_union_right.mpr ⟨P.other (by simp), P.other (by simp [Layout.apart ne])⟩)

lemma digit_low (hη : 0 ≤ η) {a b : Layout} (ne : a.c ≠ b.c) (i j) :
    out (cm (P.digit a i) (P.digit b j)) P.U ≤ η * mass P.U := by
  have easy {x y : R} (h : Commute x y) : out (cm x y) P.U ≤ η * mass P.U := by
    rw [out.cm_zero h]; exact mul_nonneg hη (mass_nn _)
  cases i with
  | none => exact easy (P.connector_comm ne j)
  | some i =>
    cases j with
    | none => exact easy (P.connector_comm ne.symm (some i)).symm
    | some j =>
      rw [digit, digit]
      by_cases w : a.w i = b.w j
      · rw [w, Layout.same ne i j w]
        exact easy (Commute.refl _)
      by_cases v : a.src i = b.src j
      · rw [v]; exact P.star _ w
      apply easy
      apply (P.D_on Set.subset_union_left Set.subset_union_right).comm
        (P.D_on Set.subset_union_left Set.subset_union_right)
      rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨P.sep (by simpa), P.cw ..⟩, (P.cw ..).symm, P.sep (by simpa)⟩

lemma test_low (hη : 0 ≤ η) {a b : Layout} (ne : a.c ≠ b.c) :
    out (cm (P.test a) (P.test b)) P.U ≤ (25*η) * mass P.U := by
  apply (g.cm_left ..).trans
  apply le_trans (b := ∑ _ : Key, ∑ _ : Key, η * mass P.U)
  · refine sum_le_sum fun i _ => ?_
    rw [out.cm_symm]
    exact (g.cm_left ..).trans (sum_le_sum fun j _ => P.digit_low hη ne.symm j i)
  · simp [card_pin]; exact le_of_eq (by ring)

end Stock
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
