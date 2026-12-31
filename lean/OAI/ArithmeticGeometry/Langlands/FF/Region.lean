module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Regions for the annulus rings

The parameter is `s>0`, normalized so the analytic value of `p` has norm
`1/p` and the Teichmüller lift raises norms to the power `s`.
Examples of regions are a single circle `circle s hs`, a closed annulus
`Icc a b ha hab`, the full open interval `all`, and `allPlus`
for functions extending to the infinite end.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.FF

/--
A nonempty interval in (0,∞), with optional "plus" condition imposing
extension to the infinite end. In that case the annulus ring may still
be evaluated on the given interval.
-/
@[ext] structure Region where
  carrier : Set ℝ
  plus : Prop := False
  nonempty : carrier.Nonempty
  pos' : ∀ s ∈ carrier, 0 < s
  ordConnected : carrier.OrdConnected

namespace Region

instance : Membership ℝ Region := ⟨fun I s => s ∈ I.carrier⟩

variable {I J K : Region} {s : ℝ}

lemma pos (I : Region) (hs : s ∈ I) : 0 < s := I.pos' s hs

instance : PartialOrder Region where
  le I J := I.carrier ⊆ J.carrier ∧ (I.plus → J.plus)
  le_refl _ := ⟨.rfl, id⟩
  le_trans _ _ _ h₁ h₂ := ⟨Set.Subset.trans h₁.1 h₂.1, h₂.2 ∘ h₁.2⟩
  le_antisymm _ _ h₁ h₂ := Region.ext (Set.Subset.antisymm h₁.1 h₂.1)
    (propext ⟨h₁.2, h₂.2⟩)

def all : Region where
  carrier := Set.Ioi 0
  nonempty := ⟨1, one_pos (α := ℝ)⟩
  pos' _ h := h
  ordConnected := Set.ordConnected_Ioi

def allPlus : Region := { all with plus := True }

lemma le_all (h : ¬ I.plus) : I ≤ all := ⟨fun _ hs => I.pos hs, h⟩
lemma le_allPlus (I : Region) : I ≤ allPlus := ⟨fun _ hs => I.pos hs, fun _ => trivial⟩

def Icc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : Region where
  carrier := Set.Icc a b
  nonempty := Set.nonempty_Icc.mpr hab
  pos' _ h := ha.trans_le h.1
  ordConnected := Set.ordConnected_Icc

abbrev circle (a : ℝ) (ha : 0 < a) : Region := Icc a a ha le_rfl

/-- The region consisting of the single radius 1. -/
abbrev unit : Region := circle 1 one_pos

def tail (b : ℝ) (hb : 0 < b) : Region where
  carrier := Set.Ioc 0 b
  nonempty := ⟨b, hb, le_rfl⟩
  pos' _ h := h.1
  ordConnected := Set.ordConnected_Ioc

def plusTail (a : ℝ) (ha : 0 < a) : Region where
  carrier := Set.Ici a
  plus := True
  nonempty := ⟨a, le_refl a⟩
  pos' _ h := ha.trans_le h
  ordConnected := Set.ordConnected_Ici

variable {a b : ℝ} {ha : 0 < a} {hb : 0 < b} {hab : a ≤ b}

@[simp] lemma mem_all : s ∈ all ↔ 0 < s := .rfl

@[simp] lemma mem_allPlus : s ∈ allPlus ↔ 0 < s := .rfl
@[simp] lemma mem_Icc : s ∈ Icc a b ha hab ↔ a ≤ s ∧ s ≤ b := .rfl
@[simp] lemma mem_circle : s ∈ circle a ha ↔ s = a := by
  rw [mem_Icc, and_comm, le_antisymm_iff.symm]
@[simp] lemma mem_unit : s ∈ unit ↔ s = 1 := mem_circle
@[simp] lemma mem_tail : s ∈ tail b hb ↔ 0 < s ∧ s ≤ b := .rfl
@[simp] lemma mem_plusTail : s ∈ plusTail a ha ↔ a ≤ s := .rfl

lemma icc_le (ha' : a ∈ I) (hb' : b ∈ I) : Icc a b ha hab ≤ I :=
  ⟨I.ordConnected.out ha' hb', False.elim⟩

lemma circle_le (ha' : a ∈ I) : circle a ha ≤ I := icc_le ha' ha'

lemma unit_le (h : (1 : ℝ) ∈ I) : unit ≤ I := circle_le h

/-- Regions controlled by two endpoints, with norm max at these. -/
class IsBounded (I : Region) : Prop where
  bounds :
    ∃ a ∈ I, ∃ b ∈ I, a ≤ b ∧ ∀ s ∈ I, a ≤ s ∧ (¬ I.plus → s ≤ b)

instance : IsBounded (Icc a b ha hab) :=
  ⟨a, ⟨le_rfl, hab⟩, b, ⟨hab, le_rfl⟩, hab, fun _ h => ⟨h.1, fun _ => h.2⟩⟩

instance : IsBounded (plusTail a ha) :=
  ⟨a, le_refl a, a, le_refl a, le_rfl, fun _ h => ⟨h, fun hn => (hn trivial).elim⟩⟩

/-- `Fits c I J` as a hypothesis to construct ring maps from `I` to `J`.
Each target radius corresponds to a source radius multiplied by `c`. -/
def Fits (c : ℝ) (I J : Region) : Prop :=
  (∀ s ∈ J, s * c ∈ I) ∧ (J.plus → I.plus)

@[simp] lemma fits_one : Fits 1 I J ↔ J ≤ I := by
  change _ ↔ ((∀ ⦃s⦄, s ∈ J → s ∈ I) ∧ _)
  simp only [Fits, mul_one]

lemma fits_all (ha : 0 < a) (h : ¬ J.plus) : Fits a all J :=
  ⟨fun _ hs => mul_pos (J.pos hs) ha, h⟩

lemma fits_allPlus (ha : 0 < a) : Fits a allPlus J :=
  ⟨fun _ hs => mul_pos (J.pos hs) ha, fun _ => trivial⟩

end Region
end OAI.ArithmeticGeometry.Langlands.FF
