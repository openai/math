module

public import OAI.Geometry.Langlands.EF.Assembly.Slot

/-!
# Local pressure: slot queries to a common dictionary

A slot costs trivalent volume essentially linear in its capacity (up to polynomial factors in `n`). It will make roughly capacity / h queries.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

variable (s : Scale)

/-- Already-gathered slot buffer. -/
abbrev Buffer (j : ℕ) := Fin (size s j) → Chunk s
abbrev Hand (j : ℕ) := (Bool × Meta s) × Buffer s j

def slab := s.h / (100 * s.n^6)
def rounds (j : ℕ) := 2 * cap s j / slab s + 1

abbrev Mark := BitVec (s.n^5)
abbrev Cell := Mark s × Mark s × Mark s × Bool

abbrev Note := (Bool × Bool) × Key s × (Fin (2 * slab s) → Cell s)

def Ask.hand {s} {j} (a : Ask s j) (file : File s) : Hand s j :=
  ((a.1, a.spec), fun p => a.buffer file p.val)

/-- Local goal interface. -/
structure Pressure where
  codec : Codec s
  query (j : Fin (classes s)) : Hand s j.val → Fin (rounds s j.val) → Note s
  volume (j) : TC (cap s j.val * s.n^200) (query j)
  response : Dict s → Note s → ℤ
  small (d k) : |response d k| ≤ 1
  correct (j : Fin (classes s)) (a : Ask s j.val) (ha : a.Valid) (d : Dict s) (file : File s) :
    (∏ᶠ q, response d (query j (a.hand file) q)) = a.eval codec d file

structure Specs : Prop where
  q : 0 < s.Q
  rows : 0 < s.P
  ink : 0 < ports s
  short : s.f ≤ s.b^80
  pkt : s.Q ∣ s.P * s.f
  lens : s.b^80 < 2^(s.n^5)
  pmark : s.P < 2^(s.n^5)
  imark : ports s < 2^(s.n^5)
  pace : ports s * (s.b^80+1) ≤ slab s
  pos : 0 < slab s
  thousand : 1000 ≤ s.n^6
  width : s.n^4 ≤ s.n^5
  width' : s.n^5 ≤ s.n^6
  fuel : 16 * (s.n^6 * 10^10)^10 ≤ s.n^200
  line (j : Fin (classes s)) : s.P * ports s ≤ cap s j.val
  headers (j : Fin (classes s)) : s.P * ports s * s.n^5 ≤ cap s j.val

  span (j : Fin (classes s)) : slab s ≤ cap s j.val
  fits (j : Fin (classes s)) : 16 * cap s j.val < 2^(s.n^6)
  qfit : s.Q < 2^(s.n^6)
  packet : s.P * s.f < 2^(s.n^6)
  frontfit : s.P * s.n^5 < 2^(s.n^6)

def LocalClaim : Prop := ∀ s', Specs s' → Nonempty (Pressure s')

end OAI.Geometry.Langlands.EF.Assembly.Slot

/-!
## Tagged-volume lookup goal

Aggregated graph substitutions to cover the two uses of lookup in the proof.
Pure tensor identities.
-/

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

namespace Bulk

variable {A B : Type} [Bits A] [Bits B]

/-- Tagged tensor, both volumes bounded by n. -/
def Tags (h n : ℕ) (T : A → ℤ) := HasTag h h n n T

/-- Functional substitution into tagged tensors. -/
def Switch (h n : ℕ) (f : A → B) :=
  ∀ (X : Type) [Bits X] {i : X → A}, Rewire i →
  ∀ {m} {T : X × B → ℤ}, Tags h m T → Tags h (m+n) (fun x => T (x, f (i x)))

def half (h : ℕ) := 2^(h-1)
def price (h : ℕ) := 10^5 * (h * 2^h)

def Claim : Prop :=
  ∀ h : ℕ, 1 ≤ h →
    Switch h (price h)
      (fun x : (BitVec h → BitVec h) × (Fin (half h) → BitVec h) =>
        fun i => x.1 (x.2 i))

end Bulk
end OAI.Geometry.Langlands.EF.Assembly.Slot

/-!
## Final worker parameters
-/

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

variable (s : Scale)

abbrev Calls := Σ t : Id s, Fin (size s t.1.val)
abbrev Cards := Σ t : Id s, Fin (rounds s t.1.val)
abbrev Table := Note s → Bool × Bool

def rolls := s.Q / s.h + 1
def perCost := ∑ᶠ t : Id s, cap s t.1.val * s.n^200

structure Finance : Prop where
  wide : 2 ≤ s.h
  note : width (Note s) ≤ s.h
  program : width (Requests s × Table s) ≤ width (Prog s)
  calls : Nat.card (Calls s) ≤ Bulk.half s.h
  cards : Nat.card (Cards s) ≤ rolls s * Bulk.half s.h
  budget : Nat.card (Cards s) + (rolls s * Bulk.price s.h +
    (perCost s + rolls s * Bulk.price s.h)) ≤ s.r * s.t^4

open Filter

def Plan : Prop :=
  ∀ L : ℕ, 100 ≤ L → ∀ᶠ n in atTop, Specs ⟨L,n⟩ ∧ Finance ⟨L,n⟩

end OAI.Geometry.Langlands.EF.Assembly.Slot
