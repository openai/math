module

public import OAI.Geometry.Langlands.EF.Page
public import OAI.Geometry.Langlands.EF.TagDefs
public import OAI.Geometry.Langlands.EF.Assembly.File
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Packed slots for Assembly

Internal Worker contract. Realize pure tensors evaluating packed slots via
tags + trivalent tensors.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

variable (s : Scale)

def classes : ℕ := 1 + 81 * s.n * s.L
def cap (j : ℕ) : ℕ := s.P * s.b^15 * 2^j
def size (j : ℕ) : ℕ := cap s j / s.Q
def count (j : ℕ) : ℕ := s.n * s.r / cap s j

/-- Slot ids (capacity class and ordinal within it). -/
abbrev Id := Σ j : Fin (classes s), Fin (count s j.val)

/-- Chunk demand of edge of width w. -/
def need (w : ℕ) : ℕ := (w + s.P * s.n^5) / s.Q + 1

inductive Mode
  | empty
  | packet
  | edge (w : ℕ)

/-- Chunk demand by mode. -/
def used : Mode → ℕ
  | .empty => 0
  | .packet => s.P * s.f / s.Q
  | .edge w => need s w

/-- Variable-width ports use a lossless codec, provided by Worker. -/
structure Codec where
  pkt : Row s × Fin s.f ≃ Fin (s.P * s.f / s.Q) × Fin s.Q
  decode (w : ℕ) (c : Fin (need s w) → Chunk s) : Option (Row s → RString s)
  lengths (w c x) : decode w c = some x → ∑ᶠ r, (x r).1.val = w
  lossless (w) (x : Row s → RString s) :
    (∑ᶠ r, (x r).1.val) = w → ∃! c, decode w c = some x

variable {s} in
def Codec.port (codec : Codec s) (c : ℕ → Chunk s) : Mode → Option (Row s → Cord)
  | .empty => some (fun _ => ⟨0, fun _ => false⟩)
  | .packet =>
    some (fun r => ⟨_, fun k => c (codec.pkt (r, k)).1.val (codec.pkt (r, k)).2⟩)
  | .edge w => (codec.decode w (fun i => c i.val)).map fun x r => ⟨(x r).1.val, (x r).2⟩

abbrev Meta := Key s × (Port s → Bool × BitVec (s.n^5) × Row s)

abbrev Ask (j : ℕ) := Bool × Meta s × (Fin (size s j) → BitVec s.h)
abbrev Requests := (t : Id s) → Ask s t.1.val

variable {s}

def Meta.mode (m : Meta s) (i : Port s) : Mode :=
  if (m.2 i).1 then .packet
  else if (m.2 i).2.1.toNat = 0 then .empty
  else .edge (m.2 i).2.1.toNat

def Meta.mask (m : Meta s) (i : Port s) : Row s := (m.2 i).2.2

def Meta.total (m : Meta s) : ℕ := ∑ᶠ i, used s (m.mode i)
def Meta.start (m : Meta s) (i : Port s) : ℕ :=
  ∑ᶠ h, if h < i then used s (m.mode h) else 0

namespace Ask

variable {j : ℕ}

def spec (a : Ask s j) : Meta s := a.2.1

def Valid (a : Ask s j) : Prop :=
  a.spec.total ≤ size s j ∧ ∀ i w, a.spec.mode i = .edge w → w ≤ s.P * s.b^80

def buffer (a : Ask s j) (file : File s) (p : ℕ) : Chunk s :=
  if h : p < size s j then
    let i := (a.2.2 ⟨p,h⟩).toNat
    if hi : i < G s then file ⟨i,hi⟩ else fun _ => false
  else fun _ => false

def port (a : Ask s j) (codec : Codec s) (file : File s) (i : Port s) :
    Option (Row s → Cord) :=
  codec.port (fun k => a.buffer file (a.spec.start i + k)) (a.spec.mode i)

def Checks (a : Ask s j) (codec : Codec s) (file : File s) : Prop :=
  (∀ i, a.port codec file i ≠ none) ∧ ∀ k ≥ a.spec.total, ∀ b, a.buffer file k b = false

open scoped Classical in
def eval (a : Ask s j) (codec : Codec s) (d : Dict s) (file : File s) : ℤ :=
  if !a.1 then 1
  else if a.Checks codec file then
    ∏ᶠ r, d.read a.spec.1 r (fun i =>
      ((a.port codec file i).getD (fun _ => ⟨0, fun _ => false⟩)) (r + a.spec.mask i))
  else 0

end Ask

/-- One worker handles the full list of slots in the tagged model. -/
structure Worker (s : Scale) where
  codec : Codec s
  run : File s × Prog s → ℤ
  tags : HasTag s.h s.h (s.r * s.t^4) (s.r * s.t^4) run
  simulation (d : Dict s) :
    ∃ f : Requests s → Prog s,
      Rewire f ∧
      ∀ q, (∀ t, (q t).Valid) →
        ∀ file, run (file, f q) = ∏ᶠ t, (q t).eval codec d file

open Filter

def Claim : Prop :=
  ∀ L : ℕ, 100 ≤ L → ∀ᶠ n in atTop, Nonempty (Worker ⟨L, n⟩)

end OAI.Geometry.Langlands.EF.Assembly.Slot
