module

public import OAI.NumberTheory.EffectiveVojta.Quotation
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TupleTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.ArithmeticTransfer

/-!
# Quotation commutes with data constructors

`ValidCode` constructs an event for each type built from naturals, integers,
Booleans, products and lists. The event gives compatibility with quotation
uniformly over valid codes. The proof uses Mathlib's encodings and transfer
of the pairing function at standard arguments.
-/

@[expose] public section
noncomputable section

open Encodable

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

variable {C : Type u} (α β : Type) [Primcodable α] [Primcodable β]
  [Nonempty α] [Nonempty β] [Named α] [Named β]

/-! ## Validity and matching -/

variable {α} in
/-- Internal encoding. -/
def codeNat (M : ManySortedModel C) (a : M.ty (.quote α)) : M.N :=
  M.fn (.quote α ⟶ₛ .nat) (tag% "encode") (fun _ => encode) a

variable (C) in
/-- Event that internal encoding works correctly on quotations. -/
class ValidCode where
  code_quote : Event fun M : ManySortedModel C =>
    ∀ x : α, M.codeNat (M.quote x) = M.raw (encode x)

variable {α} in
/-- Compatibility and validity together, at a given input. -/
structure QuoteMatch (M : ManySortedModel C) (x : α) (a : M.ty (.quote α)) : Prop where
  eq : M.quote x = a
  code : M.codeNat (M.quote x) = M.raw (encode x)

/-- Main reduction: it suffices to show that encoding matches. -/
def quoteMatch_of_code : Event fun M : ManySortedModel C =>
    ∀ (x : α) a, M.codeNat a = M.raw (encode x) → M.QuoteMatch x a := by
  at_generic M =>
    intro x a h
    have ha : M.quote x = a := by
      rw [quote_eq, ← h]
      transfer
      exact fun _ _ => decodeD_encode _
    exact ⟨ha, ha.symm ▸ h⟩

/-! ## Base cases -/

def quoteMatch_nat : Event fun M : ManySortedModel C =>
    ∀ n : ℕ, M.QuoteMatch n (n : M.N) := by
  at_generic M =>
    intro n
    apply here% (quoteMatch_of_code ℕ)
    rw [encode_nat]
    transfer
    exact fun _ _ => rfl

instance : ValidCode C ℕ :=
  ⟨quoteMatch_nat.mono fun _ h n => (h n).code⟩

def quote_nat : Event fun M : ManySortedModel C => ∀ n : ℕ, M.quote n = (n : M.N) :=
  quoteMatch_nat.mono fun _ h n => (h n).eq

def quoteMatch_int : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] (z : ℤ), M.QuoteMatch z (z : M.Z) := by
  at_generic M =>
    intro _ z
    apply here% (quoteMatch_of_code ℤ)
    rw [M.raw_eq]
    cases z with
    | ofNat n =>
      change M.codeNat (α := ℤ) ((n : ℤ) : M.Z) = ((2 * n : ℕ) : M.N)
      rw [Int.cast_natCast, Nat.cast_mul]
      transfer
      exact fun _ _ => rfl
    | negSucc n =>
      change M.codeNat (α := ℤ) ((Int.negSucc n : ℤ) : M.Z) = ((2 * n + 1 : ℕ) : M.N)
      rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      transfer
      exact fun _ _ => rfl

instance : ValidCode C ℤ where
  code_quote := ((basic C).and quoteMatch_int).mono fun _ h z => (@h.2 h.1 z).code

def quote_int : Event fun M : ManySortedModel C => ∀ [M.Basic] (z : ℤ), M.quote z = (z : M.Z) :=
  quoteMatch_int.mono fun _ h _ z => (h z).eq

def quoteMatch_bool : Event fun M : ManySortedModel C =>
    M.QuoteMatch true M.boolTrue ∧ M.QuoteMatch false M.boolFalse := by
  at_generic M =>
    constructor <;> apply here% (quoteMatch_of_code Bool) <;> transfer <;> exact fun _ => rfl

instance : ValidCode C Bool where
  code_quote := quoteMatch_bool.mono fun _ h =>
    fun | true => h.1.code | false => h.2.code

def quote_true : Event fun M : ManySortedModel C => M.quote true = M.boolTrue :=
  quoteMatch_bool.mono fun _ h => h.1.eq

def quote_false : Event fun M : ManySortedModel C => M.quote false = M.boolFalse :=
  quoteMatch_bool.mono fun _ h => h.2.eq

/-! ## Products and lists -/

/-- Key compatibility of the numeric pairing, via its piecewise polynomial
formula. -/
def raw_pair : Event fun M : ManySortedModel C =>
    ∀ x y, M.raw (Nat.pair x y) = M.fn (.nat ⟶ₛ .nat ⟶ₛ .nat)
      (tag% "Nat.pair") (fun _ => Nat.pair) (M.raw x) (M.raw y) := by
  at_generic M =>
    have := here% (basic C)
    intro x y
    rw [M.raw_eq, M.raw_eq, M.raw_eq, Nat.pair]
    split_ifs with h
    · rw [Nat.cast_add, Nat.cast_mul]
      have h' : (x : M.N) < y := Nat.cast_lt.mpr h
      revert h'
      transfer
      intros
      rw [Nat.pair, ite_eq_left ‹_›]
    · rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      have h' : ¬ (x : M.N) < y := Nat.cast_lt.not.mpr h
      revert h'
      transfer
      intros
      rw [Nat.pair, ite_eq_right ‹_›]

variable [ValidCode C α] [ValidCode C β]

def quoteMatch_prod : Event fun M : ManySortedModel C =>
    ∀ (x : α) (y : β), M.QuoteMatch (x, y) (M.pair (M.quote x) (M.quote y)) := by
  at_generic M =>
    intro x y
    apply here% (quoteMatch_of_code (α × β))
    rw [encode_prod_val, here% raw_pair, ← here% (ValidCode.code_quote (α := α)) x,
      ← here% (ValidCode.code_quote (α := β)) y]
    transfer
    exact fun _ => encode_prod_val

instance : ValidCode C (α × β) where
  code_quote := (quoteMatch_prod α β).mono fun _ h p => (h p.1 p.2).code

def quote_prod : Event fun M : ManySortedModel C =>
    ∀ (x : α) (y : β), M.quote (x, y) = M.pair (M.quote x) (M.quote y) :=
  (quoteMatch_prod α β).mono fun _ h x y => (h x y).eq

def quoteMatch_list : Event fun M : ManySortedModel C =>
    ∀ l : List α, M.QuoteMatch l (M.list (l.map M.quote)) := by
  at_generic M =>
    intro l
    induction l with
    | nil =>
      apply here% (quoteMatch_of_code (List α))
      rw [List.map_nil, list_nil, encode_list_nil]
      transfer
      exact fun _ => encode_list_nil
    | cons x l ih =>
      apply here% (quoteMatch_of_code (List α))
      rw [List.map_cons, list_cons, ← ih.eq, encode_list_cons, M.raw_succ,
        here% raw_pair, ← here% (ValidCode.code_quote (α := α)) x, ← ih.code]
      transfer
      exact fun _ => encode_list_cons

instance : ValidCode C (List α) where
  code_quote := (quoteMatch_list α).mono fun _ h l => (h l).code

def quote_list : Event fun M : ManySortedModel C =>
    ∀ l : List α, M.quote l = M.list (l.map M.quote) :=
  (quoteMatch_list α).mono fun _ h l => (h l).eq

def quote_nil : Event fun M : ManySortedModel C => M.quote ([] : List α) = M.lnil (A := .quote α) :=
  (quote_list α).mono fun M h => (h []).trans M.list_nil

def quote_cons : Event fun M : ManySortedModel C =>
    ∀ (x : α) (l : List α), M.quote (x :: l) = M.lcons (M.quote x) (M.quote l) :=
  (quote_list α).mono fun _ h x l => by rw [h, h, List.map_cons, list_cons]

def mem_quote : Event fun M : ManySortedModel C =>
    ∀ (x : M.ty (.quote α)) (l : List α), M.lmem x (M.quote l) ↔ ∃ y ∈ l, x = M.quote y := by
  event_upwards [quote_list α, mem_list (.quote α)] with M hq hm
  intro x l
  rw [hq, hm, List.mem_map]
  simp only [eq_comm (a := x)]

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
