module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Compile
public import OAI.NumberTheory.EllipticRank.XTR.Tape

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Lookup
open Equiv
open scoped Classical

open NSA
variable {A S X Y : Obj.{0}} {m n : ℕˢ}

/-- Word (highest index acts first). -/
@[internal] def hword (f : HFin n ⟶ᵢ HPerm X) : HPerm X :=
  ★(word f)

/-- Word for address. -/
@[internal] def hproduct (f : HFin n ⟶ᵢ A ⟶ᵢ HPerm X) (a : A) : HPerm X :=
  ★(word fun i => f i a)

@[internal] def hdirty (p : HPerm S) : HPerm (S ×ᵢ X) :=
  ★(dirty p)

@[internal] def hask (p : S ⟶ᵢ HPerm X) : HPerm (S ×ᵢ X) :=
  ★(ask p)

@[internal] def hpayload (p : HPerm X) : HPerm (S ×ᵢ X) :=
  ★(payload p)

def HPres (k : X ⟶ᵢ Y) (strong : Bit) (p : HPerm X) :=
  (∀ x y, k (p x) = k (p y) ↔ k x = k y) ∧
    (strong = std true → ∀ x, k (p x) = k x)

def HGate (k : X ⟶ᵢ Y) (strong : Bit) (f : A ⟶ᵢ HPerm (S ×ᵢ X)) :=
  (∃ g : HPerm S, ∀ a, f a = 1 ∨ f a = hdirty g) ∨
  (∃ q : S ⟶ᵢ HPerm X, (∀ s, HPres k strong (q s)) ∧ ∀ a, f a = hask q)

abbrev hlength (m n : ℕˢ) := (4*n) * ((m+1) * (m+1+m))

/-- Lift of compilation lemma. -/
theorem hlookup [ia : HFinite A] [is : HFinite S] [ix : HFinite X]
    (k : X ⟶ᵢ Y)
    (a : hcard A ≤ 2^m) (s : 2^(m*(m+1)) ∣ hcard S)
    (x : hcard X ≤ 2^n)
    (strong : Bit) (p : A ⟶ᵢ HPerm X) (ok : ∀ i, HPres k strong (p i)) :
    ∃ f : HFin (hlength m n) ⟶ᵢ A ⟶ᵢ HPerm (S ×ᵢ X),
      (∀ i, HGate k strong (f i)) ∧ ∀ i, hproduct f i = hpayload (p i) := by
  unfold HGate HPres
  unfold HPres at ok
  standardize with ia is ix a s x ok
  exact lookup k a s x strong p ok

/-- Suffix products for telescoping; g(i) = f(i) * g(i+1). -/
@[internal] def hsuffix (f : HFin n ⟶ᵢ HPerm X) (i : ℕˢ) : HPerm X :=
  ★(((List.ofFn f).drop i).prod)

lemma hsuffix_zero (f : HFin n ⟶ᵢ HPerm X) : hsuffix f 0 = hword f := by
  standardize; simp [word]

lemma hsuffix_end (f : HFin n ⟶ᵢ HPerm X) : hsuffix f n = 1 := by
  standardize
  rw [List.drop_eq_nil_of_le (by simp)]
  rfl

lemma hsuffix_mul (f : HFin n ⟶ᵢ HPerm X) (i) :
    hsuffix f (hval i) = f i * hsuffix f (hval i+1) := by
  standardize
  rw [List.drop_eq_getElem_cons (by simp)]
  rw [List.prod_cons,List.getElem_ofFn]; rfl
