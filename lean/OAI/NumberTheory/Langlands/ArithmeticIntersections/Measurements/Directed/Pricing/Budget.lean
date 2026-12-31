module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Voucher
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Budgets through powering

Grade bookkeeping implies the budget assertion used to define
job players. This module will be used again for voucher grade validity.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C]

namespace LooseIso

variable (k : Kit C)

lemma shape_unit (s : Shape) : LooseIso k (s.unit C) := by
  induction s with
  | one | leaf => exact refl
  | pair _ _ h g =>
    exact (symm (k.free_lunit _)).trans (h.tensor g)

lemma shape_mul (s : Shape) (X Y : s.pos → C) : LooseIso k (s.mul X Y) := by
  induction s with
  | one => exact k.free_lunit _
  | leaf => exact refl
  | pair _ _ h g =>
    exact interchange.trans ((h _ _).tensor (g _ _))

lemma ports_batch (P : Ports C) (s : Shape) : LooseIso k (P.batch s) := by
  induction P using Ports.induction with
  | one => exact shape_unit k s
  | leaf => exact refl
  | pair _ _ h g => exact (h.tensor g).trans (shape_mul k s ..)

end LooseIso

namespace Bookkeeping

variable {k : Kit C} (g : Grade k) {X X' Y Y' A B : C} {n : ℕ}

lemma post {f : Mor X Y} {p : Mor Y A}
    (h : g.atN n f) (e : k.Free p) : g.atN n (f ≫ₐ p) :=
  g.seq h (g.free e)

lemma pre {f : Mor X Y} {p : Mor A X}
    (h : g.atN n f) (e : k.Free p) : g.atN n (p ≫ₐ f) := by
  simpa only [zero_add] using g.seq (g.free e) h

lemma tensor {f : Mor X Y} {p : Mor A B}
    (h : g.atN n f) (e : k.Free p) : g.atN n (f ⊗ₐ p) :=
  g.tensor h (g.free e)

lemma wl {f : Mor X Y} (h : g.atN n f) (A) : g.atN n (A ◁ₐ f) := by
  simpa only [zero_add] using g.tensor (g.free (k.free_id A)) h

lemma attach {f} {x : Jack .send X Y A} {y : Jack .take X' Y' B}
    (h : g.atN n f) (a : k.Free x) (b : k.Free y) :
    g.atN n (Jack.attach f x y) := by
  apply pre g _ (a.wr _)
  apply pre g _ (k.free_assoc ..).1
  apply wl
  apply pre g _ (k.free_braid ..).1
  exact post g (wl g h _) b

lemma finsum {L : Type} [Finite L] {f : L → Mor X Y}
    (h : ∀ l, g.atN n (f l)) :
    g.atN n (∑ᶠ l, f l) := by
  let := Fintype.ofFinite L
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_induction _ _ (fun _ _ => g.add) (g.zero ..) fun i _ => h i

lemma shape (s : Shape) (f : s.pos → Mor X Y) (h : ∀ i, g.atN 1 (f i)) :
    g.atN (Fintype.card s.pos) (s.map f) := by
  induction s with
  | one =>
    rw [Fintype.card_empty]
    exact g.free (k.free_id _)
  | leaf =>
    rw [Fintype.card_unit]
    exact h ()
  | pair _ _ a b =>
    rw [Fintype.card_sum]
    exact g.tensor (a _ (fun i => h (.inl i))) (b _ (fun i => h (.inr i)))

lemma powered {I : Type} {L : Type}
    (t : Timer I) (P Q : Ports C) (f : L → Mor P.obj Q.obj)
    (h : ∀ l, g.atN 1 (f l)) (i l) :
    g.atN (t.n i) (powEntries P Q (phase t i) f l) := by
  apply pre g _ (LooseIso.ports_batch ..).1
  apply post g _ (LooseIso.ports_batch ..).2
  simpa only [card_phase] using shape g (phase t i) (fun j => f (l j)) (fun _ => h _)

/-- Charging multiples of one cap is itself a grading. -/
private def paid (a : k.Cap) : Grade k where
  atN n _ _ := k.Pays (n • a)
  free h := h.pays _
  zero _ _ _ := k.pays_zero ..
  add := Kit.Pays.add
  seq h v := by
    rw [add_nsmul]
    exact h.seq v
  tensor h v := by
    rw [add_nsmul]
    exact h.tensor v

end Bookkeeping

lemma budget_powered {I : Type} {L : Type} [Finite L]
    (t : Timer I) (k : Kit C) (P Q : Ports C) (f : L → Mor P.obj Q.obj) :
    ∃ a, ∀ i l, k.Pays (t.n i • a) (powEntries P Q (phase t i) f l) := by
  obtain ⟨a,h⟩ := k.pays_all f
  have p : ∀ l, k.Pays ((1 : ℕ) • a) (f l) := by simpa only [one_smul]
  exact ⟨a,Bookkeeping.powered (Bookkeeping.paid a) t P Q f p⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
