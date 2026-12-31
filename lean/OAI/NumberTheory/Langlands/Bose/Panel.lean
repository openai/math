module

public import OAI.NumberTheory.Langlands.Bose.Roots.RootTap
import OAI.NumberTheory.Langlands.Tensor.Sheet.Product
import Mathlib.Data.Fintype.BigOperators

/-! # Finite panels of taps on integer linear forms -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor


structure Panel (E ι : Type) where
  J : Type
  [finite : Fintype J]
  L : J → ι → ℤ
  e : J → AffineEnd E

attribute [instance] Panel.finite

namespace Panel

variable {E K ι : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]

instance : Zero (Panel E ι) := ⟨⟨Empty, Empty.elim, Empty.elim⟩⟩
instance : Add (Panel E ι) := ⟨fun P Q =>
  ⟨P.J ⊕ Q.J, Sum.elim P.L Q.L, Sum.elim P.e Q.e⟩⟩

def Has (P : Panel E ι) (L : ι → ℤ) (e : AffineEnd E) : Prop :=
  ∃ j, P.L j = L ∧ P.e j = e

theorem has (P : Panel E ι) (j : P.J) : P.Has (P.L j) (P.e j) := ⟨j, rfl, rfl⟩

instance : Preorder (Panel E ι) where
  le P Q := ∀ ⦃L e⦄, P.Has L e → Q.Has L e
  le_refl _ _ _ := id
  le_trans _ _ _ h g _ _ a := g (h a)

variable {P Q : Panel E ι}

theorem le_iff : P ≤ Q ↔ ∀ j, Q.Has (P.L j) (P.e j) :=
  ⟨fun h j => h (P.has j), fun h => by rintro _ _ ⟨j, rfl, rfl⟩; exact h j⟩

@[simp] theorem has_add {L e} : (P+Q).Has L e ↔ P.Has L e ∨ Q.Has L e := Sum.exists

theorem le_add_left : P ≤ P+Q := fun _ _ h => has_add.mpr (.inl h)
theorem le_add_right : Q ≤ P+Q := fun _ _ h => has_add.mpr (.inr h)
theorem add_le {R} (h : P ≤ R) (g : Q ≤ R) : P+Q ≤ R :=
  fun _ _ a => (has_add.mp a).elim (fun b => h b) (fun b => g b)

variable [Fintype ι]

def dot (L : ι → ℤ) (y : ι → A) : A := ∑ i, L i • y i

theorem dot_add (L : ι → ℤ) (y z : ι → A) :
    dot L (fun i => y i + z i) = dot L y + dot L z := by
  simp [dot, smul_add, Finset.sum_add_distrib]

theorem map_dot {B} [CommRing B] {F : Type} [FunLike F A B] [RingHomClass F A B]
    (φ : F) (L : ι → ℤ) (y : ι → A) : φ (dot L y) = dot L (fun i => φ (y i)) := by
  simp [dot]

open Classical in
def coord (i : ι) (k : ι) : ℤ := if k = i then 1 else 0

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem dot_coord (i : ι) (y : ι → A) : dot (coord i) y = y i := by
  classical
  simp [dot, coord, ite_smul]

def sheet (P : Panel E ι) (b : ℝ) (y : ι → A) : Sheet E A :=
  ∏ j, tap b (P.e j) (dot (P.L j) y)

def fmt (P : Panel E ι) (b : ℝ) : SFormat E (P.J → ℕ) :=
  .pi fun j => .single (P.e j).1 fun n => n*((P.e j).2/b)

def entry (P : Panel E ι) (y : ι → A) (m : P.J → ℕ) :=
  ∏ j, dot (P.L j) y ^ m j

theorem sheet_eq (P : Panel E ι) (b) (y : ι → A) :
    P.sheet b y = .mk (P.fmt b) (P.entry y) :=
  Sheet.prod_mk ..

@[simp] theorem sheet_zero (b) (y : ι → A) : (0 : Panel E ι).sheet b y = 1 := by
  have : IsEmpty (0 : Panel E ι).J := inferInstanceAs (IsEmpty Empty)
  exact Fintype.prod_empty _

@[simp] theorem sheet_add (b) (y : ι → A) :
    (P+Q).sheet b y = P.sheet b y * Q.sheet b y :=
  Fintype.prod_sum_type _

theorem map_entry {B} [CommRing B] {F : Type} [FunLike F A B] [RingHomClass F A B]
    (φ : F) (P : Panel E ι) (y : ι → A) (m) :
    φ (P.entry y m) = P.entry (fun i => φ (y i)) m := by
  simp [entry, map_dot]

theorem sheet_map {B} [CommRing B] {F : Type} [FunLike F A B] [RingHomClass F A B]
    (P : Panel E ι) (b) (y : ι → A) (φ : F) :
    (P.sheet b y).map φ = P.sheet b (fun i => φ (y i)) := by
  simp [sheet_eq, map_entry]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Available (P : Panel E ι) (σ : Stage E K) (s : Back E K A)
    (x : Sheet E A) (y : ι → A) : Prop :=
  ∀ j, Taps σ s x (dot (P.L j) y) (P.e j)

variable {σ : Stage E K} {s : Back E K A} {x : Sheet E A} {y : ι → A}

theorem del (P : Panel E ι) (σ : Stage E K) (s : Back E K A) (y) :
    Under σ.p s 1 (P.sheet σ.b y) :=
  .del_finset_prod fun _ _ => σ.tap_del _ _ _

namespace Available

theorem zero : (0 : Panel E ι).Available σ s x y := fun j => Empty.elim j

theorem taps (h : P.Available σ s x y) {L e} (he : P.Has L e) :
    Taps σ s x (dot L y) e := by obtain ⟨j, rfl, rfl⟩ := he; exact h _

theorem self : P.Available σ s (P.sheet σ.b y) y :=
  fun _ => Free.of_mem (Finset.mem_univ _) (σ.tap_self _ _ _)

theorem free (h : P.Available σ s x y) :
    Free σ.p s x (P.sheet σ.b y) :=
  .finset_prod fun j _ => h j

theorem mono (h : Q.Available σ s x y) (le : P ≤ Q) : P.Available σ s x y :=
  fun _ => h.taps (le (P.has _))

theorem add (h : P.Available σ s x y) (g : Q.Available σ s x y) :
    (P+Q).Available σ s x y := Sum.forall.mpr ⟨h, g⟩

theorem right (h : P.Available σ s x y) (z : Sheet E A) : P.Available σ s (x*z) y :=
  fun _ => (h _).right z

theorem left (h : P.Available σ s x y) (z : Sheet E A) : P.Available σ s (z*x) y :=
  fun _ => (h _).left z

open MvPolynomial in
theorem lift (h : P.Available σ s x y) {κ} [Fintype κ] (R : Roots E κ) :
    P.Available σ (R.extend σ.b s) (x.map C) (fun i => C (y i)) := by
  intro j
  rw [← map_dot]
  exact R.taps_lift _ _ _ (h _)

end Available

end Panel

namespace Roots
open Panel MvPolynomial

variable {E K ι : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] [Fintype ι]

def coords (o : ι → AffineEnd E) : Panel E ι := ⟨ι, coord, o⟩

variable (R : Roots E ι)

def panel : Panel E ι := coords R.o

theorem panel_sheet (b) (y : ι → A) : R.panel.sheet b y = R.taps b y :=
  Finset.prod_congr rfl (fun i _ => congrArg _ (dot_coord i y))

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem panel_available {σ : Stage E K} {s : Back E K A} {x y} :
    R.panel.Available σ s x y ↔ ∀ i, Taps σ s x (y i) (R.o i) :=
  forall_congr' fun i => by
    change Taps _ _ _ (dot (coord i) y) _ ↔ _
    erw [dot_coord]; rfl

variable (σ : Stage E K)

def price (P : Panel E ι) : EReal := bill σ.p (R.base K σ.b) (P.sheet σ.b X)

theorem roots_avail (x : Sheet E (MvPolynomial ι K)) :
    R.panel.Available σ (R.base K σ.b) x X :=
  R.panel_available.mpr (R.base_taps σ _)

@[simp] theorem price_zero : R.price σ 0 = 0 := by rw [price, sheet_zero, bill_base_one]

theorem price_nonneg (P : Panel E ι) : 0 ≤ R.price σ P := by
  rw [← R.bill_base_one σ]
  exact (P.del σ _ X).le

theorem price_le {P Q : Panel E ι}
    (h : P.Available σ (R.base K σ.b) (Q.sheet σ.b X) X) :
    R.price σ P ≤ R.price σ Q :=
  (h.free.under (Q.del σ _ X)).le

theorem price_mono : Monotone (R.price σ) :=
  fun _ _ le => R.price_le σ (Available.self.mono le)

@[simp] theorem price_panel : R.price σ R.panel = 0 :=
  le_antisymm (by rw [← R.price_zero σ]; exact R.price_le σ (R.roots_avail σ _))
    (R.price_nonneg σ _)

@[simp] theorem price_add_panel (P : Panel E ι) : R.price σ (P + R.panel) = R.price σ P :=
  le_antisymm (R.price_le σ (Available.self.add (R.roots_avail σ _)))
    (R.price_mono σ le_add_left)

end Roots

end OAI.NumberTheory.Langlands.Bose
