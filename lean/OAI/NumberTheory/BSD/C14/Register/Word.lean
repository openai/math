module

public import OAI.NumberTheory.BSD.C14.Register.Union
public import OAI.NumberTheory.BSD.C14.Register.Address
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.ShaFiniteness.Flags.Gate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness Stage Obj

@[ext]
structure Register (A : AC) where
  b : A.Bundle
  neutral : b.Neutral
  pos : 0 < b.rank

/-- Support as a finite set of register addresses. -/
abbrev Sites (A : AC) := Finset (Addr (Register A))

variable {A : AC} [A.Tensor]

/-- A bit register with a compatible family of actions. We use
forward actions; correspondingly the dual *cut* is sent by the
same bundle isomorphism as the primal cut (via the inverse isomorphism
if viewed as an arrow in the opposite category).

All laws can be tested on the generic fiber; only **integral**
bundle isomorphisms are used. -/
structure Word (A : AC) [A.Tensor] where
  bit : A.Bundle
  neutral : bit.Neutral
  pos : 0 < bit.rank
  act (s : Finset ℕ) (g : Gate) (hg : g.On s) :
    AC.Bundle.tensor (fun _ : s => bit) ≅ᵦ AC.Bundle.tensor (fun _ : s => bit)
  act_one (s) : (act s 1 (Gate.on_one _)).fiber = .refl _
  act_mul (s : Finset ℕ) {g k} (hg : Gate.On g s) (hk : Gate.On k s) :
    (act s (g*k) (hg.mul hk)).fiber = (act s k hk).fiber.trans (act s g hg).fiber
  /-- An address permutation acts by reordering tensor factors. -/
  act_addr (s : Finset ℕ) {g} (hg : Gate.On g s)
      (e : Equiv.Perm s) (h : ∀ x i, g x (e i) = x i) :
    (act s g hg).fiber = tensorEquiv e (fun _ => bit.fiber)
  /-- Extension by spectators on the right. -/
  act_union {s t u : Finset ℕ} (d : Disjoint s t) (h : s ∪ t = u)
      {g} (hs : Gate.On g s) (hu : Gate.On g u) :
    ((act s g hs).fiber.tens (.refl _)).trans (tensorUnion (fun _ => bit.fiber) d h) =
      (tensorUnion (fun _ => bit.fiber) d h).trans (act u g hu).fiber

namespace Word
variable (w : Word A)

/-- Finite page of bit registers. -/
@[implicit_reducible] def page (s : Finset ℕ) : A.Bundle :=
  AC.Bundle.tensor (fun _ : s => w.bit)

/-- One register at an address. -/
@[implicit_reducible] def cell (a : Addr (Register A)) : A.Bundle :=
  a.color.elim w.bit Register.b

@[simp] theorem cell_bit (i) : w.cell (.bit i) = w.bit := rfl
@[simp] theorem cell_slot (R : Register A) (i) : w.cell (.slot R i) = R.b := rfl
@[simp] theorem cell_rename (r : Rename (Register A)) (a) :
    w.cell (r a) = w.cell a := rfl

theorem neutral_cell (a) : (w.cell a).Neutral := by
  rcases a with ⟨_ | R, _⟩
  · exact w.neutral
  · exact R.neutral

theorem pos_cell (a) : 0 < (w.cell a).rank := by
  rcases a with ⟨_ | R, _⟩
  · exact w.pos
  · exact R.pos

/-- Canonical tensor on a finite support, to be used for coordinates. -/
@[implicit_reducible] def base (S : Sites A) : A.Bundle :=
  AC.Bundle.tensor (fun a : S => w.cell a)

/-! We pin down the structural isomorphisms of coordinate changes on
the generic fiber; frames will certify their integrality as needed. -/

variable {S T U : Sites A}

/-- Structural isomorphism merging two blocks. -/
def merge (d : Disjoint S T) (h : S ∪ T = U) :
    (w.base S).fiber ⊗ₒ (w.base T).fiber ≅ₒ (w.base U).fiber :=
  tensorUnion (fun a => (w.cell a).fiber) d h

/-- Structural isomorphism for a single register. -/
def one (a) : (w.cell a).fiber ≅ₒ (w.base {a}).fiber :=
  (tensorOne (fun i : ({a} : Sites A) => (w.cell i).fiber)).symm

/-- Structural isomorphism for no registers. -/
def empty : A.G.unit ≅ₒ (w.base ∅).fiber :=
  (tensorEmpty (fun i : (∅ : Sites A) => (w.cell i).fiber)).symm

/-- Rename a support. -/
def mapEquiv (r : Rename (Register A)) (h : r.map S = T) : S ≃ T where
  toFun i := ⟨r i, by rw [← h]; exact Rename.apply_mem_map.mpr i.property⟩
  invFun i := ⟨r⁻¹ i, Rename.mem_map_iff.mp (by rw [h]; exact i.property)⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

omit [A.Tensor] in
@[simp] theorem coe_mapEquiv (r : Rename (Register A)) (h : r.map S = T) (i : S) :
    (mapEquiv r h i : Addr (Register A)) = r i := rfl

/-- Structural isomorphism for rename. -/
def reindex (r : Rename (Register A)) (h : r.map S = T) :
    (w.base S).fiber ≅ₒ (w.base T).fiber :=
  tensorEquiv (mapEquiv r h) (fun a => (w.cell a).fiber)

/-- Bit index to bit address. -/
def bitsEquiv (A : AC) (s : Finset ℕ) : s ≃ (bits s : Sites A) where
  toFun i := ⟨.bit i, bit_mem_bits.mpr i.property⟩
  invFun a := ⟨a.val.index, by
    obtain ⟨i, hi, he⟩ := mem_bits.mp a.property
    rw [← he]; exact hi⟩
  left_inv _ := rfl
  right_inv a := Subtype.ext (by
    obtain ⟨i, hi, he⟩ := mem_bits.mp a.property
    change Addr.bit a.val.index = a.val
    rw [← he]; rfl)

@[simp] theorem coe_bitsEquiv (A : AC) (s : Finset ℕ) (i : s) :
    (bitsEquiv A s i : Addr (Register A)) = .bit i := rfl

/-- Structural isomorphism for a page. -/
def pageIso (s : Finset ℕ) :
    (w.page s).fiber ≅ₒ (w.base (bits s)).fiber :=
  tensorEquiv (bitsEquiv A s) (fun a => (w.cell a).fiber)

end Word

end OAI.NumberTheory.BSD.C14
