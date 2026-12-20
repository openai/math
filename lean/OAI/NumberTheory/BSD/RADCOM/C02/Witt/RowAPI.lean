module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Rows

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
universe u

namespace Rows
variable {p : Nat.Primes} {D : Type} [AddCommGroup D]

def dir (l k : Rows p D) (t : ℝ) : ℝ :=
  Rows.len (l ++ k.shift t) - Rows.len (k.shift t)

/-- Depth matching. -/
def Covers (l k : Rows p D) : Prop :=
  ∀ r ∈ k, r.2 ≤ 0 ∨ ∃ b : ℝ, (r.1,b) ∈ l ∧ r.2 ≤ b

/-- Product on independent variables. -/
def prod {E : Type} [AddCommGroup E] (l : Rows p D) (k : Rows p E) :
    Rows p (D × E) :=
  l.comp (AddMonoidHom.fst D E) ++ k.comp (AddMonoidHom.snd D E)

lemma ker_nil : Rows.ker ([] : Rows p D) = ⊤ := by
  ext
  simp [mem_ker]

lemma ker_append (l k : Rows p D) :
    Rows.ker (l ++ k) = l.ker ⊓ k.ker := by
  ext
  simp only [Submodule.mem_inf, mem_ker, List.mem_append, or_imp, forall_and]

lemma ker_cons (r : Row p D) (a : ℝ) (l : Rows p D) :
    Rows.ker ((r,a) :: l) = r.ker a ⊓ l.ker := by
  ext
  simp [mem_ker]

end Rows

/-- Row laws. -/
class RowAPI : Prop where
  mk_sized {p : Nat.Primes} {D : Type} [AddCommGroup D] (l : Rows p D) : Sized l.ker ⊤
  ker_anti {p : Nat.Primes} {D : Type} [AddCommGroup D]
      (r : Row p D) {a b : ℝ} (h : a ≤ b) : r.ker b ≤ r.ker a
  ker_of_nonpos {p : Nat.Primes} {D : Type} [AddCommGroup D]
      (r : Row p D) {a : ℝ} (ha : a ≤ 0) : r.ker a = ⊤
  ker_cut {p : Nat.Primes} {D : Type} [AddCommGroup D]
      (r : Row p D) (a : ℝ) (k : ℕ) : r.ker a ≤ (r.cut k).ker a
  ker_comp {p : Nat.Primes} {D : Type} [AddCommGroup D] {E : Type} [AddCommGroup E]
      (l : Rows p D) (f : E →+ D) :
    (l.comp f).ker = l.ker.comap (ambMap p f)
  len_nil {p : Nat.Primes} {D : Type} [AddCommGroup D] : Rows.len ([] : Rows p D) = 0
  len_nonneg {p : Nat.Primes} {D : Type} [AddCommGroup D] (l : Rows p D) : 0 ≤ l.len
  len_anti {p : Nat.Primes} {D : Type} [AddCommGroup D]
      {l k : Rows p D} : l.ker ≤ k.ker → k.len ≤ l.len
  len_cons {p : Nat.Primes} {D : Type} [AddCommGroup D] (l : Rows p D) (r : Row p D) (a b : ℝ) :
    |Rows.len ((r,a) :: l) - Rows.len ((r,b) :: l)| ≤ r.k * |a-b|
  len_append {p : Nat.Primes} {D : Type} [AddCommGroup D] (l k : Rows p D) :
    Rows.len (l ++ k) + colength (l.ker ⊔ k.ker) = l.len + k.len
  len_comp_le {p : Nat.Primes} {D : Type} [AddCommGroup D] {E : Type} [AddCommGroup E]
      (l : Rows p D) (f : E →+ D) :
    (l.comp f).len ≤ l.len
  len_comp_equiv {p : Nat.Primes} {D : Type} [AddCommGroup D] {E : Type} [AddCommGroup E]
      (l : Rows p D) (f : E ≃+ D) :
    (l.comp f.toAddMonoidHom).len = l.len
  len_prod {p : Nat.Primes} {D : Type} [AddCommGroup D] {E : Type} [AddCommGroup E]
      (l : Rows p D) (k : Rows p E) :
    (l.prod k).len = l.len + k.len
  ker_full_le {p : Nat.Primes} {D : Type} [AddCommGroup D] [Finite D] (hD : Primary p D)
      (l : Rows p D) (a : ℝ) (ha : ∀ r ∈ l, r.2 ≤ a) :
    (Rows.full p D a).ker ≤ l.ker
  ker_shift {p : Nat.Primes} {D : Type} [AddCommGroup D] [Finite D] (hD : Primary p D)
      (l : Rows p D) {a : ℝ} (ha : Attain p a) :
    (l.shift a).ker = shift l.ker a
  len_full {p : Nat.Primes} {D : Type} [AddCommGroup D] [Finite D] (hD : Primary p D)
      (a : ℝ) :
    (Rows.full p D a).len = weight p D * max a 0
  len_shift {p : Nat.Primes} {D : Type} [AddCommGroup D] [Finite D] (hD : Primary p D)
      (l : Rows p D) {a : ℝ} (ha : 0 ≤ a) :
    (l.shift a).len = l.len + weight p D * a
  /-- Directed length is nonincreasing, Lipschitz. -/
  dir_step {p : Nat.Primes} {D : Type} [AddCommGroup D] [Finite D] (hD : Primary p D)
      (l k : Rows p D) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ l.dir k a - l.dir k b ∧
      l.dir k a - l.dir k b ≤ weight p D * (b-a)
  /-- Find equations for a lattice bounded by an attained depth. -/
  equations {p : Nat.Primes} {D : Type} [AddCommGroup D] [Finite D] (hD : Primary p D)
      (L : Lat p D) (hL : Tight L ⊤) {a : ℝ} (ha : Attain p a) (hb : shift ⊤ a ≤ L) :
    ∃ l, (Rows.uniform l a).ker = L

/-- Row forcing over a general Witt algebra. -/
class TransferAPI : Prop where
  force {p : Nat.Primes} {D : Type} [AddCommGroup D]
      {B : Type u} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
      {ι : Type} [Fintype ι]
      (l : Rows p D) (x : ι → D) (y : ι → W p B)
      (h : ∀ z ∈ l, W.Deep z.1.k z.2 (∑ i, y i * W.scalar B (z.1.val (x i))))
      (r : Row p D) (a : ℝ) (hr : l.ker ≤ r.ker a) :
    W.Deep r.k a (∑ i, y i * W.scalar B (r.val (x i)))
  one_digit {p : Nat.Primes} {D : Type} [AddCommGroup D]
      {B : Type u} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
      {ι : Type} [Fintype ι]
      (l : Rows p D) (x : ι → D) (y : ι → W p B)
      (h : ∀ z ∈ l, W.Deep z.1.k z.2 (∑ i, y i * W.scalar B (z.1.val (x i))))
      (r : Row p D) (a : ℝ) :
    W.Deep r.k (a - Rows.len ((r,a) :: l) + l.len) (∑ i, y i * W.scalar B (r.val (x i)))

namespace Rows

variable [RowAPI] {p : Nat.Primes} {D : Type} [AddCommGroup D]

lemma Covers.ker_le {l k : Rows p D} (h : Covers l k) : l.ker ≤ k.ker := by
  intro x hx
  rw [mem_ker] at hx ⊢
  intro r hr
  rcases h r hr with h0 | ⟨b,hb,hle⟩
  · rw [RowAPI.ker_of_nonpos _ h0]; trivial
  exact RowAPI.ker_anti _ hle (hx (r.1,b) hb)

lemma Covers.len_le {l k : Rows p D} (h : Covers l k) : k.len ≤ l.len :=
  RowAPI.len_anti h.ker_le

lemma ker_of_nonpos {l : Rows p D} (h : ∀ r ∈ l, r.2 ≤ 0) : l.ker = ⊤ := by
  have : Covers [] l := fun r hr => Or.inl (h r hr)
  exact top_unique (by simpa only [ker_nil] using this.ker_le)

lemma len_of_nonpos {l : Rows p D} (h : ∀ r ∈ l, r.2 ≤ 0) : l.len = 0 := by
  rw [← RowAPI.len_nil (p := p) (D := D), len, len, ker_nil, ker_of_nonpos h]
lemma dir_nonneg (l k : Rows p D) (t : ℝ) : 0 ≤ l.dir k t := by
  rw [dir, sub_nonneg]
  exact RowAPI.len_anti (by rw [ker_append]; exact inf_le_right)

lemma dir_eq (l k : Rows p D) (t : ℝ) :
    l.dir k t = l.len - colength (l.ker ⊔ (k.shift t).ker) := by
  rw [dir, sub_eq_sub_iff_add_eq_add]
  exact RowAPI.len_append ..

lemma ker_prod {E : Type} [AddCommGroup E] (l : Rows p D) (k : Rows p E) :
    (l.prod k).ker =
      l.ker.comap (ambMap p (AddMonoidHom.fst D E)) ⊓
      k.ker.comap (ambMap p (AddMonoidHom.snd D E)) := by
  rw [prod,ker_append, RowAPI.ker_comp, RowAPI.ker_comp]

section
variable [Finite D] (hD : Primary p D)
include hD

lemma dir_of_depth_le (l k : Rows p D) {t : ℝ} (ht : ∀ r ∈ l, r.2 ≤ t) :
    l.dir k t = 0 := by
  rw [dir_eq, shift, ker_append, sup_eq_left.mpr
    (le_trans inf_le_right (RowAPI.ker_full_le hD l t ht)), len, sub_self]

lemma len_le_of_covers_shift (l k : Rows p D) {t : ℝ} (ht : 0 ≤ t)
    (h : Covers (l.shift t) k) :
    k.len ≤ l.len + weight p D * t := by
  rw [← RowAPI.len_shift hD _ ht]
  exact h.len_le

end

end Rows
end OAI.NumberTheory.BSD.RADCOM.Witt
