module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Pairwise.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Studio
open scoped ENNReal

/-! ### Poles: disjointness in the ordered group -/

section

variable {P : Type} [AddCommGroup P] [Lattice P]

/-- Two nonnegative poles with zero meet. -/
def Off (a b : P) : Prop := a ⊓ b = 0

namespace Off

variable {a b c d : P}

theorem left (h : Off a b) : 0 ≤ a := h.ge.trans inf_le_left

theorem right (h : Off a b) : 0 ≤ b := h.ge.trans inf_le_right

theorem symm (h : Off a b) : Off b a := by rwa [Off, inf_comm]

theorem zero (h : 0 ≤ b) : Off 0 b := inf_eq_left.mpr h

theorem mono (h : Off a b) (hc : 0 ≤ c) (hca : c ≤ a) : Off c b := by
  exact le_antisymm ((inf_le_inf_right b hca).trans h.le) (le_inf hc h.right)

variable [IsOrderedAddMonoid P]

theorem add (ha : Off a b) (hc : Off c b) : Off (a + c) b := by
  have : (a + c) ⊓ b ≤ c :=
    calc
      _ ≤ (a + c) ⊓ (b + c) := inf_le_inf_left _ (le_add_of_nonneg_right hc.left)
      _ = c := by rw [← inf_add, show a ⊓ b = 0 from ha, zero_add]
  exact le_antisymm ((le_inf this inf_le_right).trans hc.le)
    (le_inf (add_nonneg ha.left hc.left) hc.right)

theorem abs_add (ha : Off |a| b) (hc : Off |c| b) : Off |a + c| b :=
  (ha.add hc).mono (abs_nonneg _) (abs_add_le ..)

theorem sum {ι : Type} {g : Finset ι} {f : ι → P} (hb : 0 ≤ b)
    (h : ∀ i ∈ g, Off (f i) b) : Off (∑ i ∈ g, f i) b := by
  classical
  induction g using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero hb
  | @insert i g hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Off

end

/-! ### Pole grids -/

section

/-- Disjoint marks. -/
structure Apart {P : Type} [Zero P] [Lattice P] (g : Finset P) : Prop where
  nonneg : ∀ m ∈ g, 0 ≤ m
  pairwise : (g : Set P).Pairwise fun m n ↦ m ⊓ n = 0

/-- Total compression imposed by the marks. -/
def whole {P : Type} [AddCommGroup P] (g : Finset P) : P := ∑ m ∈ g, m

namespace Apart

variable {P : Type} [AddCommGroup P] [Lattice P] {g : Finset P} {m n : P}

theorem off (h : Apart g) (hm : m ∈ g) (hn : n ∈ g) (hne : m ≠ n) :
    Off m n := h.pairwise hm hn hne

theorem singleton (hm : 0 ≤ m) : Apart {m} := by
  refine ⟨?_, ?_⟩
  · simpa
  · simp

theorem mono (h : Apart g) {k : Finset P} (hk : k ⊆ g) : Apart k :=
  ⟨fun _ hm ↦ h.nonneg _ (hk hm), fun _ hm _ hn ↦ h.off (hk hm) (hk hn)⟩

variable [IsOrderedAddMonoid P]

theorem whole_nonneg (h : Apart g) : 0 ≤ whole g := Finset.sum_nonneg h.nonneg

theorem le_whole (h : Apart g) (hm : m ∈ g) : m ≤ whole g :=
  Finset.single_le_sum (f := id) h.nonneg hm

omit [Lattice P] [IsOrderedAddMonoid P] in
theorem sub_whole [DecidableEq P] (hm : m ∈ g) : whole g - m = whole (g.erase m) :=
  sub_eq_iff_eq_add.mpr (Finset.sum_erase_add g id hm).symm

theorem rest (h : Apart g) (hm : m ∈ g) : Off (whole g - m) m := by
  classical
  rw [sub_whole hm]
  refine Off.sum (f := id) (h.nonneg _ hm) ?_
  intro n hn
  rw [Finset.mem_erase] at hn
  exact h.off hn.2 hm hn.1

theorem le_rest (h : Apart g) (hn : n ∈ g) (hm : m ∈ g) (hne : n ≠ m) :
    n ≤ whole g - m := by
  classical
  rw [sub_whole hm]
  exact (h.mono (Finset.erase_subset ..)).le_whole (Finset.mem_erase.mpr ⟨hne, hn⟩)

theorem insert [DecidableEq P] (h : Apart g) (hoff : Off (whole g) m) :
    Apart (insert m g) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hoff.right
    exact h.nonneg _ ha
  intro a ha' b hb hab
  rcases Finset.mem_insert.mp ha' with rfl | ha <;>
    rcases Finset.mem_insert.mp hb with rfl | hb
  · contradiction
  · exact (hoff.mono (h.nonneg _ hb) (h.le_whole hb)).symm
  · exact hoff.mono (h.nonneg _ ha) (h.le_whole ha)
  · exact h.off ha hb hab

end Apart

end

/-! ### Grid: stage input -/

section

/-- Geometry, fixed across all stages. -/
structure Space (P S : Type) [AddCommGroup P] [AddCommGroup S] where
  bed : Bed P S ℝ
  null : AddSubgroup S
  sep : S → S → Prop
  test : S → P → P → Prop

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable (s : Space P S)

namespace Space

def Null (d : Twist P S) : Prop := ∀ r, d.2 r ∈ s.null
def High (d : Twist P S) : Prop := s.Null d ∧ ∀ i, 0 ≤ s.bed.w d i
def vol (d : Twist P S) : ℝ := ∏ᶠ i, max (s.bed.w d i) 0 / s.bed.b i

def Effective (q : S) : Prop := 0 ≤ q ∧ q ∈ s.null

def price (g : Finset P) : ℝ := ∑ m ∈ g, s.bed.pole m

def Critical (x : ℕ) (d : Twist P S) (g : Finset P) : Prop :=
  Apart g ∧ s.price g = s.bed.w d x

/-- A vertical replacement at mark `m`: with small loss, gives a rectangle test. -/
structure Jaw (q : S) (ε : ℝ) (m a : P) : Prop where
  nonneg : 0 ≤ a
  mass : s.bed.pole a = s.bed.mass (turn q)
  test : ∃ b, 0 ≤ b ∧ b ≤ a ∧ s.bed.pole a ≤ s.bed.pole b + ε ∧ s.test q m b

structure OK : Prop where
  bed : s.bed.OK
  pos : ∀ i, 0 < s.bed.b i
  turn_mem {q} : q ∈ s.null → turn q ∈ s.null
  upper {q} : q ∈ s.null → ∃ u ∈ s.null, 0 ≤ u ∧ q ≤ u
  sep_turn {q r} : s.sep q r → s.sep (turn q) (turn r)
  /-- Fresh grids: simultaneously for finitely many effective seams, at any total price,
  with any precision, off any obstacle. -/
  grids (f : Finset S) (hf : ∀ q ∈ f, s.Effective q)
      (w : ℝ) (hw : 0 ≤ w) (ε : ℝ) (hε : 0 < ε) (obstacle : P) (hobs : 0 ≤ obstacle) :
    ∃ g : Finset P, Apart g ∧ s.price g = w ∧ ∀ m ∈ g, m ⊓ obstacle = 0 ∧
      ∃ a : S → P, (∀ q ∈ f, s.Jaw q ε m (a q) ∧ a q ⊓ obstacle = 0) ∧
        ∀ q ∈ f, ∀ r ∈ f, s.sep q r → a q ⊓ a r = 0

end Space

/-- Signed stage input over a Point. -/
structure Model (s : Space P S) (E : Point) where
  V : Type
  [add : AddCommGroup V]
  [moduleV : Module E.R V]
  W : Twist P S → Submodule E.R V
  c : ℝ

attribute [instance] Model.add Model.moduleV

variable {s} {E : Point}

namespace Model

/-- Besides lengths, we ask for two elementary stage exactness properties (in use,
also follow from length arguments with Stone): vanishing at zero, and unary CRT sup.
The general mark meet entails unary CRT inf. -/
structure OK (M : Model s E) : Prop where
  space : s.OK
  nonneg : 0 ≤ M.c
  length {d} : s.High d → E.length (M.W d) = ENNReal.ofReal (M.c * s.vol d)
  vanish {d i} : s.High d → s.bed.w d i = 0 → M.W d = ⊥
  mono {d e} : s.Null d → s.Null e → d ≤ e → M.W d ≤ M.W e
  meet {d e x m} : s.Null d → s.Null e → d ≤ e → 0 ≤ m →
    (e.1 x - d.1 x) ⊓ m = 0 → M.W d ⊓ M.W (e - mark x m) ≤ M.W (d - mark x m)
  crt {d x m p} : 0 ≤ m → 0 ≤ p → m ⊓ p = 0 → s.High (d - mark x (m + p)) →
    M.W d ≤ M.W (d - mark x m) ⊔ M.W (d - mark x p)
  test {d q m a x y} : x ≠ y → s.Null d → s.Effective q → 0 ≤ m → 0 ≤ a →
    s.test q m a →
    M.W (d - seam x y q) ≤ M.W (d - mark x m) ⊔ M.W (d - mark y a)

end Model

end

/-! ### Unary read data, stage level -/

section

/-- Source menu for an output row of a unary read.
None means ask for zero there. -/
structure Card (I P : Type) where
  marks : Finset P
  src : P → Option I

def Card.pick {I P Z : Type} (C : Card I P) (m : P) (fallback : Z) (z : I → Z) : Z :=
  (C.src m).elim fallback z

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : Type} {s : Space P S} {E : Point}

/-- Agreement of unary poles on the mark. -/
def Agree (x : ℕ) (m : P) (d e : Twist P S) : Prop := |d.1 x - e.1 x| ⊓ m = 0

/-- Equal off the axis. -/
def Parallel (x : ℕ) (d e : Twist P S) : Prop :=
  (∀ i ≠ x, d.1 i = e.1 i) ∧ d.2 = e.2

/-- Unary common upper. -/
def blend (x : ℕ) (e d : Twist P S) : Twist P S :=
  e + mark x ((d.1 x - e.1 x) ⊔ 0)

/-- Card valid at one stage: marks form a critical grid, and each assigned source
twist differs only on the axis, by an increment off this mark. -/
def Space.Valid (s : Space P S) (x : ℕ) (d : I → Twist P S) (e : Twist P S)
    (C : Card I P) : Prop :=
  s.Critical x e C.marks ∧
    ∀ m ∈ C.marks, Parallel x (C.pick m e d) e ∧ Agree x m (C.pick m e d) e

/-- Output reads correctly (W membership of source/target asked separately).
At mark `m`, compare the output with the assigned input (or zero) after raising
both to common upper. -/
def Model.Read (M : Model s E) (x : ℕ) (d : I → Twist P S) (e : Twist P S)
    (C : Card I P) (z : I → M.V) (w : M.V) : Prop :=
  ∀ m ∈ C.marks,
    w - C.pick m 0 z ∈ M.W (blend x e (C.pick m e d) - mark x m)

namespace Model

/-- Values equal modulo this kernel have the same observation at the mark. -/
def ker (M : Model s E) (x : ℕ) (m : P) (d : Twist P S) : Submodule E.R M.V :=
  ⨆ v, ⨆ (_ : s.Null v ∧ Agree x m v d), M.W (v - mark x m)

def Echo (M : Model s E) {I : Type} (x : ℕ) (e : Twist P S) (C : Card I P)
    (z : I → M.V) (w : M.V) : Prop :=
  ∀ m ∈ C.marks, w - C.pick m 0 z ∈ M.ker x m e

end Model

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
