module

public import OAI.Combinatorics.Langlands.Crossing.OPlan
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A little shared slot carried on one leg

We use this for moving within a band of shifts and moving correspondingly
small index parts between legs.
-/

@[expose] public section
noncomputable section

namespace OAI.Combinatorics.Langlands.Crossing.Pack

open OPlan Finset

abbrev Pair (u : Bool → ℕ) := ∀ i, Fin (u i)

variable {W : Bool → Type*}

def term {u} (b : Bin W u) (j k : ∀ i, W i) (a d : Pair u) :=
  ∑ s, ∑ t, ∏ i, b.comp i s t (j i) (k i) (a i) (d i)

def error {u} (e : Error W u) (j k : ∀ i, W i) (a d : Pair u) :=
  ∏ i, e.comp i (j i) (k i) (a i) (d i)

theorem through_middle {u} (b : Bin W u) (j k : ∀ i, W i) (a d : Pair u) :
    term b j k a d =
      ∑ c : Pair b.m,
        (∑ s, ∏ i, b.first i s (if b.rev then k i else j i) (c i) (d i)) *
        (∑ t, ∏ i, b.second i t (if b.rev then j i else k i) (a i) (c i)) := by
  simp only [term,Bin.comp,Matrix.mul_apply,Fintype.prod_sum]
  simp_rw [sum_comm (t := (univ : Finset (Pair b.m)))]
  simp_rw [prod_mul_distrib,sum_mul,mul_sum]
  simp_rw [mul_comm (∏ _, b.second _ _ _ _ _)]

structure Bundle (S : Type) where
  base : Bool → ℕ
  pos (i : Bool) : 0 < base i

namespace Bundle

variable {S : Type} [Fintype S] (B : Bundle S)

/-- Dimensions with slots. -/
def dim : Bool → ℕ
  | false => Fintype.card S * B.base false
  | true => B.base true

theorem dim_pos (hs : 0 < Fintype.card S) : ∀ i, 0 < B.dim i
  | false => Nat.mul_pos hs (B.pos _)
  | true => B.pos _

def first : Fin (B.dim false) ≃ S × Fin (B.base false) :=
  (Fintype.equivFinOfCardEq (by simp [dim])).symm

def slot (a : Pair B.dim) := (B.first (a false)).1

def body : (i : Bool) → Fin (B.dim i) → Fin (B.base i)
  | false, x => (B.first x).2
  | true, x => x

def unpack : Pair B.dim ≃ S × Pair B.base where
  toFun a := (B.slot a,fun i => B.body i (a i))
  invFun p
    | false => B.first.symm (p.1,p.2 false)
    | true => p.2 true
  left_inv a := by
    funext i
    cases i
    · exact B.first.symm_apply_apply _
    · rfl
  right_inv p := by
    apply Prod.ext
    · exact (congrArg (fun p : S × Fin (B.base false) => p.1)
        (B.first.apply_symm_apply (p.1,p.2 false)))
    · funext i
      cases i
      · exact congrArg Prod.snd (B.first.apply_symm_apply _)
      · rfl

end Bundle

variable {S : Type}

abbrev Step (W : Bool → Type*) (B M : Bundle S) :=
  (i : Bool) → W i → S → S → Fin (B.base i) → Fin (M.base i) → ℚ

variable [Fintype S] {B M : Bundle S}

abbrev slack (S : Type) [Fintype S] := Fintype.card (S × S)

def pack (X : Step W B M) :
    (i : Bool) → Fin (slack S) → W i → Fin (B.dim i) → Fin (M.dim i) → ℚ
  | false, s, j, a, c =>
      let p := B.first a
      let q := M.first c
      if s = Fintype.equivFin _ (p.1,q.1) then X false j p.1 q.1 p.2 q.2 else 0
  | true, s, j, a, c =>
      let slots := (Fintype.equivFin (S × S)).symm s
      X true j slots.1 slots.2 a c

def amplitude (X : Step W B M) (j : ∀ i, W i) (a : Pair B.dim) (p : S × Pair M.base) :=
  ∏ i, X i (j i) (B.slot a) p.1 (B.body i (a i)) (p.2 i)

theorem pack_sum (X : Step W B M) (j : ∀ i, W i) (a : Pair B.dim) (c : Pair M.dim) :
    (∑ s, ∏ i, pack X i s (j i) (a i) (c i)) = amplitude X j a (M.unpack c) := by
  simp only [amplitude, Fintype.prod_bool, pack, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
    Equiv.symm_apply_apply]
  rfl

/-- The two steps are arbitrary matrices seeing the incident slots;
each step can be implemented using the slack. -/
def bin (hs : 0 < Fintype.card S) (r : Bool) (X Y : Step W B M) : Bin W B.dim where
  rev := r
  m := M.dim
  m_pos := M.dim_pos hs
  k := slack S
  k_pos := by simpa [slack] using Nat.mul_pos hs hs
  first i s j := Matrix.of (fun c a => pack (if r then Y else X) i s j a c)
  second i s j := Matrix.of (pack (if r then X else Y) i s j)

theorem bin_amp (hs : 0 < Fintype.card S) (r : Bool) (X Y : Step W B M)
    (j k : ∀ i, W i) (a d : Pair B.dim) :
    term (bin hs r X Y) j k a d =
      ∑ p, amplitude X j (if r then a else d) p * amplitude Y k (if r then d else a) p := by
  rw [through_middle, ← Equiv.sum_comp M.unpack]
  refine sum_congr rfl (fun c _ => ?_)
  cases r
  · exact congrArg₂ (· * ·) (pack_sum X j d c) (pack_sum Y k a c)
  · exact (congrArg₂ (· * ·) (pack_sum Y k d c) (pack_sum X j a c)).trans (mul_comm ..)

def termLeg (X Y : Step W B M) (j k : ∀ i, W i) (x y : Pair B.dim) (s : S) (i : Bool) :=
  ∑ c, X i (j i) (B.slot x) s (B.body i (x i)) c *
    Y i (k i) (B.slot y) s (B.body i (y i)) c

theorem term_bin (hs : 0 < Fintype.card S) (r : Bool) (X Y : Step W B M)
    (j k : ∀ i, W i) (a d : Pair B.dim) :
    term (bin hs r X Y) j k a d =
      ∑ s, ∏ i, termLeg X Y j k (if r then a else d) (if r then d else a) s i := by
  rw [bin_amp,Fintype.sum_prod_type]
  simp only [amplitude,termLeg,Fintype.prod_sum,prod_mul_distrib]

/-- Similarly an arbitrary kernel on each leg seeing both boundary slots;
now sum errors over all slot pairs separately. -/
abbrev Pieces (W : Bool → Type*) (B : Bundle S) :=
  S → S → (i : Bool) → W i → W i → Matrix (Fin (B.base i)) (Fin (B.base i)) ℚ

variable [DecidableEq S]

def pieceError (E : Pieces W B) (s : S × S) : Error W B.dim where
  comp
    | false,i,j => Matrix.of fun a d =>
        if s = ((B.first a).1,(B.first d).1)
        then E s.1 s.2 false i j (B.body false a) (B.body false d) else 0
    | true,i,j => E s.1 s.2 true i j

theorem error_sum (E : Pieces W B) (j k : ∀ i, W i) (a d : Pair B.dim) :
    ∑ s, error (pieceError E s) j k a d =
      ∏ i, E (B.slot a) (B.slot d) i (j i) (k i) (B.body i (a i)) (B.body i (d i)) := by
  simp only [error,Fintype.prod_bool,pieceError,Matrix.of_apply,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true]
  rfl

open Real

def Width {A : Type} (n : ℕ) (f : Matrix A A ℚ) :=
  ∃ (x y : A → Fin n → ℚ), ∀ a d, f a d = ∑ c, x a c * y d c

theorem piece_small (E : Pieces W B) (s : S × S) (loss : ℝ)
    {n : ℕ} (hn : 0 < n) (h : log n ≤ log (B.dim false) - loss)
    (hE : ∀ i j, Width n (E s.1 s.2 false i j)) :
    (pieceError E s).Small loss := by
  refine ⟨false,n,hn,h,?_⟩
  intro i j
  obtain ⟨x,y,hxy⟩ := hE i j
  refine ⟨Matrix.of (fun c d => if s.2 = (B.first d).1 then y (B.body false d) c else 0),
    Matrix.of (fun a c => if s.1 = (B.first a).1 then x (B.body false a) c else 0),?_⟩
  ext a d
  simp only [pieceError,Matrix.mul_apply,Matrix.of_apply,Prod.ext_iff,hxy]
  by_cases ha : s.1 = (B.first a).1
  · by_cases hd : s.2 = (B.first d).1 <;> simp [ha,hd]
  · simp [ha]

end OAI.Combinatorics.Langlands.Crossing.Pack
