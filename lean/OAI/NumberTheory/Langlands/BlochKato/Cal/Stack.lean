module

public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Stacks of marker blocks

For joint/overlapping applications of a covariance chart, the input coordinate
set should be flexible. Instead of nested sigma-types, keep an arbitrary
(small) type `ι` with a decoration `S : Stack E ι`. It partitions the coordinates
into blocks; each block is shaped like `E k` for some *kind* `k`.

In applications `ι` is finite and the shapes are nonempty.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

variable {κ : Type} {E : κ → Type} {ι ι' ι'' : Type}

/-- One block of coordinates. -/
structure Block {κ : Type} (E : κ → Type) (ι : Type) where
  kind : κ
  emb : E kind ↪ ι

/-- A covering by disjoint blocks. -/
structure Stack {κ : Type} (E : κ → Type) (ι : Type) where
  blocks : Set (Block E ι)
  uniq : ∀ {a b}, a ∈ blocks → b ∈ blocks → ∀ {x y}, a.emb x = b.emb y → a = b
  cover : ∀ i, ∃ a ∈ blocks, ∃ x, a.emb x = i

namespace Block

/-- Include into a larger coordinate set. -/
def push (a : Block E ι) (e : ι ↪ ι') : Block E ι' := ⟨a.kind, a.emb.trans e⟩

@[simp] theorem push_refl (a : Block E ι) : a.push (.refl _) = a := rfl

theorem push_trans (a : Block E ι) (e : ι ↪ ι') (f : ι' ↪ ι'') :
    a.push (e.trans f) = (a.push e).push f := rfl

theorem kind_push (a : Block E ι) (e : ι ↪ ι') : (a.push e).kind = a.kind := rfl

theorem emb_push (a : Block E ι) (e : ι ↪ ι') :
    (a.push e).emb = a.emb.trans e := rfl

@[simp] theorem push_inj (e : ι ↪ ι') (a b : Block E ι) :
    a.push e = b.push e ↔ a = b := by
  refine ⟨?_, by rintro rfl; rfl⟩
  rcases a with ⟨k, f⟩
  rcases b with ⟨l, g⟩
  simp only [push, mk.injEq]
  rintro ⟨rfl, h⟩
  have : f = g := Function.Embedding.ext fun x ↦ e.injective
    (congrArg (fun h ↦ (h : E k ↪ ι') x) (eq_of_heq h))
  exact ⟨rfl, heq_of_eq this⟩

end Block

namespace Stack

instance : Membership (Block E ι) (Stack E ι) := ⟨fun S a ↦ a ∈ S.blocks⟩

variable {S T : Stack E ι}

@[ext] theorem ext (h : ∀ a, a ∈ S ↔ a ∈ T) : S = T := by
  have : S.blocks = T.blocks := Set.ext h
  cases S; cases T
  congr

/-- For checking equality of stacks, it's enough to check membership one-way. -/
theorem eq_of_subset [∀ k, Nonempty (E k)] (h : ∀ a ∈ S, a ∈ T) : S = T := by
  refine ext fun b ↦ ⟨h b, fun hb ↦ ?_⟩
  obtain ⟨a, ha, _, he⟩ := S.cover (b.emb (Classical.ofNonempty))
  exact (T.uniq (h a ha) hb he) ▸ ha

/-- Singleton stack. -/
def single (E : κ → Type) (k : κ) : Stack E (E k) where
  blocks := {a | a = ⟨k, .refl _⟩}
  uniq := by rintro _ _ rfl rfl _ _ _; rfl
  cover i := ⟨_, rfl, i, rfl⟩

@[simp] theorem mem_single (k : κ) (a : Block E (E k)) :
    a ∈ single E k ↔ a = ⟨k, .refl _⟩ := Iff.rfl

/-- Empty stack. -/
def nil (E : κ → Type) (ι : Type) [IsEmpty ι] : Stack E ι where
  blocks := ∅
  uniq := by intro _ _ h; cases h
  cover := isEmptyElim

@[simp] theorem notMem_nil [IsEmpty ι] (a : Block E ι) : a ∉ nil E ι := fun h ↦ h

/-- Sum of stacks. -/
def sum (S : Stack E ι) (T : Stack E ι') : Stack E (ι ⊕ ι') where
  blocks := {c | (∃ a ∈ S, a.push .inl = c) ∨ (∃ b ∈ T, b.push .inr = c)}
  uniq := by
    rintro _ _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) _ _ e
    · rw [S.uniq ha hb (Sum.inl.inj e)]
    · cases e
    · cases e
    · rw [T.uniq ha hb (Sum.inr.inj e)]
  cover
    | .inl i => by
      obtain ⟨a, h, x, rfl⟩ := S.cover i
      exact ⟨_, Or.inl ⟨a, h, rfl⟩, x, rfl⟩
    | .inr i => by
      obtain ⟨a, h, x, rfl⟩ := T.cover i
      exact ⟨_, Or.inr ⟨a, h, rfl⟩, x, rfl⟩

theorem mem_sum {T : Stack E ι'} {c : Block E (ι ⊕ ι')} :
    c ∈ S.sum T ↔ (∃ a ∈ S, a.push .inl = c) ∨ (∃ b ∈ T, b.push .inr = c) := Iff.rfl

theorem mem_sum_inl {T : Stack E ι'} {a : Block E ι} (h : a ∈ S) :
    a.push .inl ∈ S.sum T := Or.inl ⟨a, h, rfl⟩

theorem mem_sum_inr {T : Stack E ι'} {b : Block E ι'} (h : b ∈ T) :
    b.push .inr ∈ S.sum T := Or.inr ⟨b, h, rfl⟩

/-- Reindex coordinates along a bijection. -/
def reindex (S : Stack E ι) (e : ι ≃ ι') : Stack E ι' where
  blocks := {b | ∃ a ∈ S, a.push e.toEmbedding = b}
  uniq := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ _ _ h
    rw [S.uniq ha hb (e.injective h)]
  cover i := by
    obtain ⟨j, rfl⟩ := e.surjective i
    obtain ⟨a, h, x, rfl⟩ := S.cover j
    exact ⟨_, ⟨a, h, rfl⟩, x, rfl⟩

theorem mem_reindex {e : ι ≃ ι'} {b : Block E ι'} :
    b ∈ S.reindex e ↔ ∃ a ∈ S, a.push e.toEmbedding = b := Iff.rfl

@[simp] theorem push_mem_reindex {e : ι ≃ ι'} {a : Block E ι} :
    a.push e.toEmbedding ∈ S.reindex e ↔ a ∈ S := by
  simp [mem_reindex]

@[simp] theorem reindex_refl (S : Stack E ι) : S.reindex (.refl ι) = S := by
  ext
  simp [mem_reindex]

theorem reindex_trans (S : Stack E ι) (e : ι ≃ ι') (f : ι' ≃ ι'') :
    S.reindex (e.trans f) = (S.reindex e).reindex f := by
  ext
  simp [mem_reindex]
  rfl

/-- Dependent sum of stacks. -/
def sigma {κ' : Type} {I : κ' → Type} (S : ∀ k, Stack E (I k)) : Stack E (Σ k, I k) where
  blocks := {b | ∃ k, ∃ a ∈ S k, a.push (.sigmaMk k) = b}
  uniq := by
    rintro _ _ ⟨k, a, ha, rfl⟩ ⟨l, b, hb, rfl⟩ _ _ h
    obtain ⟨rfl, H⟩ := Sigma.mk.inj h
    rw [(S k).uniq ha hb (eq_of_heq H)]
  cover := by
    rintro ⟨k, i⟩
    obtain ⟨a, h, x, rfl⟩ := (S k).cover i
    exact ⟨_, ⟨k, a, h, rfl⟩, x, rfl⟩

theorem mem_sigma {κ' : Type} {I : κ' → Type} {S : ∀ k, Stack E (I k)} {b} :
    b ∈ sigma S ↔ ∃ k, ∃ a ∈ S k, a.push (.sigmaMk k) = b := Iff.rfl

/-- Slot of the stack. -/
structure Slot (S : Stack E ι) extends Block E ι where
  mem : toBlock ∈ S

theorem slot_uniq {a b : S.Slot} {x y} (h : a.emb x = b.emb y) : a = b := by
  have := S.uniq a.mem b.mem h
  cases a; cases b; congr

/-- Index by slot and within-block index. -/
def coord (S : Stack E ι) : (Σ a : S.Slot, E a.kind) ≃ ι :=
  Equiv.ofBijective (fun z ↦ z.1.emb z.2) (by
    constructor
    · rintro ⟨a, x⟩ ⟨b, y⟩ e
      change a.emb x = b.emb y at e
      obtain rfl := slot_uniq e
      rw [a.emb.injective e]
    · intro i
      obtain ⟨a, h, x, rfl⟩ := S.cover i
      exact ⟨⟨⟨a, h⟩, x⟩, rfl⟩)

@[simp] theorem coord_apply (S : Stack E ι) (z) :
    S.coord z = z.1.emb z.2 := rfl

instance [Finite ι] [∀ k, Nonempty (E k)] : Finite S.Slot :=
  Finite.of_injective (fun a ↦ a.emb Classical.ofNonempty) fun _ _ h ↦ slot_uniq h

end Stack

end OAI.NumberTheory.Langlands.BlochKato.Cal
