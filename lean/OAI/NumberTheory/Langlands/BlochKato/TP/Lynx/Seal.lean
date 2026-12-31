module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Coat
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room
public import OAI.NumberTheory.Langlands.Tensor.Price
public import OAI.NumberTheory.Langlands.Tensor.Soft
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire

/-!
# Packing coupons by format

We work inside a room D on all of X whose prices on marked rational tensors
are known from p. Pack finite marked arrays of coupons in D. Here we collect
three operations on these arrays that cannot increase cost: merge, act and
mask; also the effect of multiplying by a rational tensor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price
open Tensor

variable {X I J : Type} {p : Tensor.Price X ℚ} {D : Room k (Set.univ : Set X)}

/-- Compatible marks for each finite format, exactly pricing rational tensors. -/
structure Seal (p : Tensor.Price X ℚ) (D : Room k (Set.univ : Set X)) where
  m {I : Type} [Finite I] (F : Format X I) : I → Mark X
  sep {I : Type} [Finite I] (F : Format X I) (z i j) :
    m F i z = m F j z ↔ F.eqAt z i j
  quote_eq {I : Type} [Fintype I] (F : Format X I) (a : I → ℚ) :
    D.h (∑ i, ofQ (a i) • D.toPre.mark (m F i)) = wexp (p.eval F a)

namespace Seal
variable (s : Seal p D)

/-- Packed coupon price. -/
@[no_expose] def cost [Finite I] (F : Format X I) (v : I → D.V) : ℝ :=
  D.h (∑ᶠ i, D.toPre.label (s.m F i) (v i))

lemma cost_nn [Finite I] (F : Format X I) (v : I → D.V) : 0 ≤ s.cost F v :=
  D.charge.nn _

variable [Fintype I] [Fintype J]

lemma cost_eq (F : Format X I) (v : I → D.V) :
    s.cost F v = D.h (∑ i, D.toPre.label (s.m F i) (v i)) := by
  rw [cost, finsum_eq_sum_of_fintype]

lemma single (F : Format X Unit) (v : Unit → D.V) :
    s.cost F v = D.h (v ()) := by
  rw [cost_eq, Fintype.sum_unique]
  exact D.charge.bill_eq (D.toPre.bill_label _ _)

lemma merge [DecidableEq J] {F : Format X I} {G : Format X J} {v : I → D.V} {w : J → D.V}
    (u : I → J)
    (hu : ∀ z i i', F.eqAt z i i' → G.eqAt z (u i) (u i'))
    (hw : ∀ j, w j = ∑ i, if u i = j then v i else 0) :
    s.cost G w ≤ s.cost F v := by
  have h : D.toPre.note (fun i => D.toPre.label (s.m G (u i)) (v i)) ≤
      D.toPre.note (fun i => D.toPre.label (s.m F i) (v i)) := by
    rw [Pre.note_label, Pre.note_label]
    refine Pre.Doc.mul_mono (D.toPre.note_mark_le ?_) le_rfl
    intro z i i'
    rw [s.sep, s.sep]
    exact hu z i i'
  rw [cost_eq, cost_eq]
  apply D.charge.bill_le
  apply Pre.bill_lin_le h
  intro _ _ _ f g e
  rw [map_sum, map_sum]
  simp_rw [hw, map_sum]
  rw [Finset.sum_comm]
  simp [apply_ite, e]

lemma act (F : Format X I) (v : I → D.V) (z : (Set.univ : Set X))
    (a : I → (D.S z).R) (ha : ∀ i j, F.eqAt z i j → a i = a j) :
    s.cost F (fun i => D.act z (a i) (v i)) ≤ s.cost F v := by
  rw [cost_eq, cost_eq]
  apply D.charge.bill_le
  apply Pre.bill_lin_le (D.toPre.note_label_act z (s.m F) v a
    (fun i j h => ha i j ((s.sep ..).mp h)))
  intro _ _ _ f g e
  simp only [map_sum, e]

lemma mask (F : Format X I) (v : I → D.V)
    (q : I → Prop) [DecidablePred q]
    (box : ∀ i, (∀ z, ∃ j, q j ∧ F.eqAt z i j) → q i) :
    s.cost F (fun i => if q i then v i else 0) ≤ s.cost F v := by
  let C := D.toPre
  let m := s.m F
  let test (z : (Set.univ : Set X)) n := ∃ j, q j ∧ n = m j z
  have ht (i) : q i ↔ ∀ z : (Set.univ : Set X), test z (m i z) := by
    refine ⟨fun h _ => ⟨i, h, rfl⟩, fun h => box i (fun z => ?_)⟩
    obtain ⟨j, hj, e⟩ := h ⟨z, trivial⟩
    exact ⟨j, hj, (s.sep ..).mp e⟩
  have h := C.note_mask m test q ht (fun i => C.label (m i) (v i))
  rw [C.note_duplicate] at h
  rw [cost_eq, cost_eq]
  apply D.charge.bill_le
  apply Pre.bill_lin_le h
  intro _ _ _ f g e
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [apply_ite, map_zero] using e i

lemma scalar (F : Format X I) (v : D.V) (a : I → ℚ) :
    s.cost F (fun i => ofQ (a i) • v) = wexp (p.eval F a) * D.h v := by
  rw [cost_eq, ← s.quote_eq]
  exact Eq.trans (congrArg D.h (by simp [Pre.label]))
    (D.charge.prod ..)

lemma product (F : Format X I) (G : Format X J) (v : I → D.V) (a : J → ℚ) :
    s.cost (F.prod G) (fun z => ofQ (a z.2) • v z.1) =
      s.cost F v * wexp (p.eval G a) := by
  let C := D.toPre
  let n := s.m (F.prod G)
  have h : C.note (fun z => C.label (n z) (v z.1)) =
      C.note (fun z : I × J =>
        C.t (C.label (s.m F z.1) (v z.1)) (C.mark (s.m G z.2))) := by
    rw [C.note_label, C.note_t, C.note_label, mul_right_comm _ (C.note _) (C.note (fun z : I × J =>
      C.mark (s.m G z.2))), ← C.note_mark_zip]
    congr 1
    exact C.note_mark_eq (by simp [n, Nat.pair_eq_pair, s.sep])
  rw [cost_eq, cost_eq, ← s.quote_eq]
  refine Eq.trans ?_ (D.charge.prod ..)
  apply D.charge.bill_eq
  apply Pre.bill_lin h
  intro _ _ _ f g e
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [map_sum, LinearMap.sum_apply, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    congrArg (ofQ (a j) • ·) (e (i, j))

end Seal

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
