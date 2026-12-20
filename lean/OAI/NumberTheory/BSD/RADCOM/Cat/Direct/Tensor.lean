module
public import Mathlib.Data.Fintype.Prod
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

/-! Tensor products with direct decompositions (flat rectangles). -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Finset (univ)
open Ob Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.FlatRects]
variable {X Y : C.Ob} {ι κ : Type*} {U : ι → C.Cut}

/-- A family contained in rectangles with independent first factors and common
host on the right is independent. -/
lemma _root_.Finset.SupIndep.tensorRight {s : Finset ι} (h : s.SupIndep U)
    (hU : ∀ i ∈ s, U i ≤ X.full) {A : ι → C.Cut}
    (hA : ∀ i ∈ s, A i ≤ U i * Y.full) :
    s.SupIndep A := by
  apply Finset.SupIndep.mono _ hA
  exact h.map_below (· * Y.full) (Finset.sup_le hU) (bot_mul_cut _)
    (fun _ _ _ _ => sup_mul_cut ..)
    (fun _ _ a b => inf_mul_cut a b le_rfl)

lemma _root_.Finset.SupIndep.tensorLeft {s : Finset ι} (h : s.SupIndep U)
    (hU : ∀ i ∈ s, U i ≤ X.full) {A : ι → C.Cut}
    (hA : ∀ i ∈ s, A i ≤ Y.full * U i) :
    s.SupIndep A := by
  apply Finset.SupIndep.mono _ hA
  exact h.map_below (Y.full * ·) (Finset.sup_le hU) (mul_bot_cut _)
    (fun _ _ _ _ => mul_sup_cut ..)
    (fun _ _ a b => mul_inf_cut le_rfl a b)

lemma _root_.Finset.SupIndep.tensor {s : Finset ι} {t : Finset κ} {V : κ → C.Cut}
    (hx : s.SupIndep U) (hy : t.SupIndep V)
    (hU : ∀ i ∈ s, U i ≤ X.full) (hV : ∀ j ∈ t, V j ≤ Y.full) :
    (s ×ˢ t).SupIndep (fun p => U p.1 * V p.2) :=
  Finset.SupIndep.product
    (hx.tensorRight hU (fun _ _ => Finset.sup_le fun j hj => mul_le_mul' le_rfl (hV j hj)))
    (hy.tensorLeft hV (fun _ _ => Finset.sup_le fun i hi => mul_le_mul' (hU i hi) le_rfl))

namespace Direct
variable [Fintype ι]

lemma tensorRight (h : Direct X U) (Y : C.Ob) :
    Direct (X * Y) (fun i => U i * Y.full) :=
  ⟨h.indep.tensorRight (fun i _ => h.le i) (fun _ _ => le_rfl), by
    rw [← finset_sup_mul, h.sup_eq, full_mul]⟩

lemma tensorLeft (h : Direct X U) (Y : C.Ob) :
    Direct (Y * X) (fun i => Y.full * U i) :=
  ⟨h.indep.tensorLeft (fun i _ => h.le i) (fun _ _ => le_rfl), by
    rw [← mul_finset_sup, h.sup_eq, full_mul]⟩

lemma tensor [Fintype κ] {V : κ → C.Cut}
    (h : Direct X U) (k : Direct Y V) :
    Direct (X * Y) (fun p : ι × κ => U p.1 * V p.2) := by
  constructor
  · simpa using h.indep.tensor k.indep (fun i _ => h.le i) (fun j _ => k.le j)
  · change (univ ×ˢ univ).sup _ = _
    rw [Finset.sup_product_left]
    simp only [← mul_finset_sup]
    rw [k.sup_eq, ← finset_sup_mul, h.sup_eq, full_mul]

end Direct
end OAI.NumberTheory.BSD.RADCOM.Sheet
