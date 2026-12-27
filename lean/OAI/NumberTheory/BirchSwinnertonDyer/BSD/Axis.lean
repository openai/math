module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Block
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Refinement

/-- Axes outside z. -/
abbrev Axis (z : ℝ) := {x : ℝ // x ≠ z}

def incl (z : ℝ) : Axis z ↪ ℝ :=
  Function.Embedding.subtype _

@[simp] theorem incl_apply {z : ℝ} (x : Axis z) : incl z x = x := rfl

/-- Extend the axis index type to include z at the beginning. -/
def adjoinZ (I : Type) : I ↪ WithBot I :=
  ⟨_, WithBot.coe_injective⟩

@[simp] theorem adjoinZ_apply {I : Type} (x : I) : adjoinZ I x = (x : WithBot I) := rfl

/-- Map enlarged axis index sets. -/
def adjoinMap {I J : Type} (e : I ↪ J) : WithBot I ↪ WithBot J :=
  ⟨_, WithBot.map_injective e.injective⟩

@[simp] theorem adjoinMap_bot {I J : Type} (e : I ↪ J) : adjoinMap e ⊥ = ⊥ := rfl
@[simp] theorem adjoinMap_coe {I J : Type} (e : I ↪ J) (i : I) :
    adjoinMap e i = (e i : WithBot J) := rfl

end BSD.P3.Refinement

namespace BSD.P2.AxBlock
open P3.Refinement

variable {z : ℝ} {I J : Type} (B : AxBlock (Axis z) I)

def ord : AxBlock ℝ I := B.map (incl z)

@[simp] theorem ord_k (i : I) : B.ord.k i = B.k i := rfl
theorem ord_s : B.ord.s = incl z '' B.s := rfl
@[simp] theorem notMem_ord_s : z ∉ B.ord.s := by
  rintro ⟨x, _, h⟩
  exact x.property h

/-- Adjoin axis z, with corresponding support. -/
def reserve : AxBlock ℝ (WithBot I) where
  k := ⟨WithBot.recBotCoe z B.ord.k, by
    intro i j
    cases i <;> cases j <;> intro h
    · rfl
    · exact ((B.k _).property h.symm).elim
    · exact ((B.k _).property h).elim
    · exact congrArg _ (B.ord.k.injective h)⟩
  s := insert z B.ord.s
  mem i := by
    cases i
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (B.ord.mem _)

@[simp] theorem reserve_bot : B.reserve.k ⊥ = z := rfl
@[simp] theorem reserve_coe (i : I) : B.reserve.k i = B.k i := rfl
theorem reserve_s : B.reserve.s = insert z B.ord.s := rfl

theorem ord_sub_reserve : B.ord.Sub (adjoinZ I) B.reserve :=
  ⟨Set.subset_insert _ _, fun _ => rfl⟩

variable {B} {B' : AxBlock (Axis z) J} {e : I ↪ J}

theorem Sub.ord (h : B.Sub e B') : B.ord.Sub e B'.ord :=
  h.map _

theorem disjoint_ord (h : Disjoint B.s B'.s) :
    Disjoint B.ord.s B'.ord.s :=
  disjoint_map _ h

theorem disjoint_reserve_ord (h : Disjoint B.s B'.s) :
    Disjoint B.reserve.s B'.ord.s := by
  rw [B.reserve_s]
  exact Set.disjoint_insert_left.mpr ⟨B'.notMem_ord_s, disjoint_ord h⟩

theorem Sub.reserve (h : B.Sub e B') : B.reserve.Sub (adjoinMap e) B'.reserve where
  subset := Set.insert_subset_insert h.ord.subset
  eq i := by
    cases i
    · rfl
    · exact h.ord.eq _

end BSD.P2.AxBlock

end OAI.NumberTheory.BirchSwinnertonDyer
