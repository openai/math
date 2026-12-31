module

public import OAI.Geometry.Langlands.EF.World
public import OAI.Geometry.Langlands.EF.Cheap
public import OAI.Geometry.Langlands.EF.Obar
public import OAI.Geometry.Langlands.EF.DSLCore
public import OAI.Geometry.Langlands.EF.Word

/-!
# Two-step local currency kernel

Interface for Tag reduction.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.Geometry.Langlands.EF.Currency

/-- Fixed parameters, uniform for all debt coefficients. -/
structure Param (k Z : ℕ) where
  /-- Catalyst bits coefficient per endpoint and axis -/
  A : ℕ
  /-- Chain length -/
  H : ℕ
  /-- Bin metadata width -/
  B : ℕ
  /-- Jobs count width -/
  b : ℕ
  /-- Height and singleton coefficient -/
  M : ℕ
  /-- Job price coefficient -/
  δ : ℝ
  A_pos : 0 < A
  H_gt : 1 < H
  δ_pos : 0 < δ

namespace Param

variable {k Z : ℕ} (p : Param k Z)

section
variable (K v : ℕ)

abbrev Tok := BitVec (K + v.log2) × BitVec (K + v.log2) × BitVec p.B

abbrev Job (h : ℕ) :=
  BitVec (K + v.log2) × BitVec (K + v.log2) × BitVec p.B × (Fin (h+1) → BitVec p.b)

abbrev Port := BitVec (Z*v) × (Axis k → BitVec (p.A*v))

abbrev Msg := Fin (2^p.b) → BitVec v
end

def Valid (h : ℕ) : Prop := h = p.H ∨ h = 1

variable {p} {K v h : ℕ}

def demand (x : Bool → p.Port v) : ℤ :=
  iv ((x false).1 = (x true).1 ∧
    ∀ (b : Bool) (i : Fin k), (x b).2 (i, false) = (x b).2 (i, true))

/-- Incoming true, outgoing false; dummy zero ports for missing sides. -/
def nodePorts (x : Fin h → Bool → p.Port v) (i : Fin (h+1)) : p.Port v × p.Port v :=
  (Fin.cases 0 (fun j => x j true) i, Fin.lastCases 0 (fun j => x j false) i)

def tokOffset (t : p.Tok K v) : ℕ × ℕ := (t.1.toNat, t.2.1.toNat)
def jobOffset (j : p.Job K v h) : ℕ × ℕ := (j.1.toNat, j.2.1.toNat)

def count (j : p.Job K v h) (i : Fin (h+1)) : ℕ := (j.2.2.2 i).toNat
def sameBin (t : Fin h → p.Tok K v) : Prop := ∀ i i', (t i).2.2 = (t i').2.2

def cost (P : ℕ) (t : Fin h → p.Tok K v) (j : p.Job K v h) : ℝ :=
  4 * (k : ℝ) * p.A * h * v +
    p.δ * (3 * (h : ℝ) + (if h = 1 then (p.M : ℝ) else 0) -
      (∑ i, count j i : ℕ)) * v +
    (((∑ i, ((tokOffset (t i)).1 + (tokOffset (t i)).2)) +
      (jobOffset j).1 + (jobOffset j).2 : ℕ) : ℝ) / P

def bulk (x : (Fin h → Bool → p.Port v) → ℤ) :
    (Axis k → Fin h → Bool → BitVec (p.A*v)) → (Fin h → Bool → BitVec (Z*v)) → ℚ :=
  fun a t => x (fun i b => (t i b, fun z => a z i b))

def Active (j : p.Job K v h) (i : Fin (h+1)) (m : p.Msg v) : Prop :=
  ∀ a : Fin (2^p.b), count j i ≤ a.val → m a = 0

/-- The second phase path tensor for each setting; spoke factorization.
Vertices 0..h have ports of the incident arcs at that column.
In TV both settings are external ports; even for unmatched bins. -/
structure Path (p : Param k Z) (K v h : ℕ) where
  hub : (Fin h → p.Tok K v) → p.Job K v h → (Fin (h+1) → p.Msg v) → ℤ
  node (i : Fin (h+1)) : (Fin h → p.Tok K v) → p.Job K v h →
    (p.Port v × p.Port v) → p.Msg v → ℤ
  hub_tv : TV (K*v*(1 + v.log2)^K) (fun (t,j,m) => hub t j m)
  node_tv (i) : TV (K*v*(1 + v.log2)^K) (fun (t,j,x,m) => node i t j x m)
  hub_height (t j m) : (hub t j m).natAbs ≤ 2^(p.M*v)
  node_height (i t j x m) : (node i t j x m).natAbs ≤ 2^(p.M*v)
  hub_zero : ∀ {t j m}, hub t j m ≠ 0 → ∀ i, Active j i (m i)
  node_zero : ∀ {i t j x m}, node i t j x m ≠ 0 → Active j i m

def Path.tensor (a : Path p K v h) (t : Fin h → p.Tok K v)
    (j : p.Job K v h) (x : Fin h → Bool → p.Port v) : ℤ :=
  ∑ᶠ m, a.hub t j m * ∏ᶠ i, a.node i t j (nodePorts x i) (m i)

structure Stage (p : Param k Z) (P K v : ℕ) where
  arc : p.Tok K v → (Bool → p.Port v) → ℤ
  one (x) : Obar.Two (p.M*v) tokOffset (demand x) (fun t => arc t x)
  path : ∀ {h : ℕ}, p.Valid h → Path p K v h
  two {h : ℕ} (s : p.Valid h) (t : Fin h → p.Tok K v)
      (hb : sameBin t) (x : Fin h → Bool → p.Port v) :
    Obar.Two (p.M*v) jobOffset (∏ᶠ i, arc (t i) (x i))
      (fun j => (path s).tensor t j x)
  cheap {h : ℕ} (s : p.Valid h) (t : Fin h → p.Tok K v)
      (hb : sameBin t) (j) :
    CheapCtx (cost P t j) (bulk ((path s).tensor t j))

end Param

end OAI.Geometry.Langlands.EF.Currency

namespace OAI.Geometry.Langlands.EF

/-- Local substitution rules to reduce payload width, modulo cheap terms. -/
def CurrencyExists (k : ℕ) : Prop :=
  ∀ Z : ℕ, 0 < Z → ∃ p : Currency.Param k Z,
    ∀ P : ℕ, 0 < P → ∃ K, ∀ᶠ v in atTop, Nonempty (p.Stage P K v)

end OAI.Geometry.Langlands.EF
