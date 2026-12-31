module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Rules
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardBasic

/-!
# Unimodular rows

Two columns plus a scalar point form a prescription. Trace on wide wires
triggers the prescription; its letters yield a unimodular row of controlled
cost. Already before upgrade the unimodularity applies; after upgrade the cost
can be read using the `move` charge.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

open Spike Pad ED Poles
open scoped ArithmeticGeometry.Langlands.Script.Scalar

variable {P V : Type}

namespace Row

section

variable [Zero P] (p : P) (l : Lens V)

def src : Block P V := ⟨false, 0, 0, none⟩
def prism : Block P V := ⟨false, p, 0, some l⟩

def blocks : Fin 3 → Block P V :=
  Fin.cases src (fun _ => prism p l)

abbrev Index := Σ b, (blocks p l b).Index

def origin : Index p l := ⟨0, ()⟩

def bit : Bool → Fin 2
  | false => 0
  | true => 1

def flag (j : Bool) : Index p l := ⟨(bit j).succ, Sum.inl j⟩

open Classical in
def coeff (k : Index p l) : K0 :=
  (if origin p l = k then 1 else 0) -
    ∑ j, (if flag p l j = k then (1 : K0) else 0)

def query : Champ P V :=
  ⟨3, blocks p l, 1, fun _ => coeff p l, 0, origin p l⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem query_equation {R : Type} [AddCommGroup R] [Module K0 R]
    (x : Index p l → R) (i : Fin 1) :
    ∑ k, (query p l).eqn i k • x k = x (origin p l) - ∑ j, x (flag p l j) := by
  classical
  change ∑ k, coeff p l k • x k = _
  simp only [coeff, sub_smul, Finset.sum_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun k j => if flag p l j = k then x k else 0)]
  simp

end

variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData]

set_option backward.isDefEq.respectTransparency.types false in
theorem query_valid (p : P) (l : Lens V) (hl : l.Valid) : (query p l).Valid where
  block i := by
    change (blocks p l i).Valid
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact fun _ he => by cases he
    · exact fun _ he => (Option.some.inj he : l = _) ▸ hl
  scalar := rfl
  pole := by
    change src.pole (P := P) (V := V) = (fun _ => point 0)
    funext i
    simp [Block.pole, src]

def bool (b : Fin 2) : Bool := decide (b = 1)

omit [Division] [TorsionData] in
theorem bool_bit (j) : bool (bit j) = j := by cases j <;> rfl

variable [IsOrderedAddMonoid P] [AddCommGroup V] [Module Torsion.P V]

theorem query_triggered {s : Setup P V} (hs : s.env.Valid s.h)
    (e) (p : P) (hp : 0 ≤ p) (l : Lens V) (hl : l.Valid)
    (hw : 2 * l.cost s.h < width p) :
    s.Triggered e (query p l) := by
  let b := s.env.pair e
  have hb : b.Valid s.h := hs.pair _
  refine ⟨query_valid p l hl, ?_⟩
  intro ε hε
  obtain ⟨x,hx,hne⟩ := hb.rect.exists_ne (p := (src (V := V)).pad ε)
    (by simp [Block.pad, Block.pole, src, hε])
  have hle : (src (V := V)).pad ε ≤ (prism p l).pad ε :=
    add_le_add (by intro i; cases i <;> simp [Block.pole, src, prism, hp]) le_rfl
  have hw' : 2 * l.cost s.h < width ((prism p l).pad ε false) := by
    simpa [Block.pad, Block.pole, prism] using hw.trans (lt_add_of_pos_right _ hε)
  obtain ⟨y,hy,hyx⟩ := hb.line_trace _ hl hw' (b.grid.wire_mono hle hx)
  let z : (i : Fin 3) → (blocks p l i).Index → b.grid.Space :=
    Fin.cases (fun _ => x) (fun i => y (bool i))
  let w : Index p l → b.grid.Space := fun k => z k.1 k.2
  refine ⟨w, ⟨?_,?_⟩, hne⟩
  · change ∀ i, z i ∈ allowed _ _ ε (blocks p l i)
    exact Fin.cases hx (fun i => hy _)
  · intro i
    erw [query_equation]
    change x - ∑ j, y (bool (bit j)) (Sum.inl j) = 0
    simp only [bool_bit, hyx, sub_self]

end Row

open Row

public section

variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData] [IsOrderedAddMonoid P]
  [AddCommGroup V] [Module Torsion.P V]
  {R : Type} [CommRing R] [Algebra K0 R]
  {s : Setup P V} {I : Set ℕ} {r : Token P V → R}

namespace Rules

set_option backward.isDefEq.respectTransparency.types false in
theorem row (hr : Rules s I r) (hs : s.env.Valid s.h)
    (h0 : 0 ∈ I) (h1 : 1 ∈ I) (i : ℕ) (hi : i ∈ I)
    (p : P) (hp : 0 ≤ p) (l : Lens V) (hl : l.Valid)
    (hw : 2 * l.cost s.h < width p) :
    ∃ a : Bool → R, (∑ j, theta r i l (.inl j) * a j = 1) ∧
      ∀ j, ∃ f g k : Token P V,
        a j = r f * r g * r k ∧
        charge s.h f + charge s.h g + charge s.h k = poi i (p - strip (l.cost s.h)) := by
  obtain ⟨k,hk,hik⟩ : ∃ k ∈ I, i ≠ k := by
    rcases eq_or_ne i 0 with rfl|h
    · exact ⟨_,h1,by decide⟩
    · exact ⟨_,h0,h⟩
  let e : Bool ↪ ℕ :=
    ⟨Bool.rec i k, by rintro (_|_) (_|_) h; rfl; exact (hik h).elim; exact (hik h.symm).elim; rfl⟩
  let q := query p l
  have hv := hr.solve (by rintro (_|_); exact hi; exact hk) (query_triggered hs e p hp l hl hw)
  let z j := Token.z e q (bit j).succ
  let a (j) := r (.move i p) * r (z j) * r (.inv e q)
  refine ⟨a, ?_, fun j => ⟨_, _, _, rfl, ?_⟩⟩
  · have hsum : r (.x e q q.sel) = ∑ j, r (.x e q (flag p l j)) := by
      have h := hv.eqn (0 : Fin 1)
      rw [query_equation, sub_eq_zero] at h
      exact h
    calc
      _ = ∑ j, r (.x e q (flag p l j)) * r (.inv e q) := by
        apply Finset.sum_congr rfl
        intro j _
        have h : r (.x e q (flag p l j)) =
            r (.move i p) * theta r i l (.inl j) * r (z j) :=
          hv.block (bit j).succ (Sum.inl j)
        rw [h]
        dsimp only [a]
        ring
      _ = 1 := by rw [← Finset.sum_mul, ← hsum]; exact hv.inv
  · change poi i (offset p) + doublet e (zFee s.h (prism p l)) +
      doublet e (invFee q) = _
    have : doublet (P := P) e (invFee q) = 0 := by
      simp [doublet, invFee, q, query, show ((0,0):ℝ×ℝ)=0 from rfl]
    rw [this, add_zero]
    simp [doublet, zFee, prism, tax, show e false = i from rfl]
    rw [← map_add, ← strip_eq, map_sub, ← add_sub_assoc, offset_add_strip, map_sub]

theorem rows (hr : Rules s I r) (hs : s.env.Valid s.h)
    (h0 : 0 ∈ I) (h1 : 1 ∈ I) : Rows I r := by
  intro i hi l hl
  obtain ⟨t,ht⟩ := exists_gt (max 0 (2 * l.cost s.h))
  obtain ⟨ht0,ht⟩ := max_lt_iff.mp ht
  obtain ⟨a,ha,_⟩ := hr.row hs h0 h1 i hi (strip t)
    ((strip_nonneg ..).2 ht0.le) l hl (by simpa using ht)
  exact ⟨_,ha⟩
