module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Tape

/-! Private metadata records: table indexing and scratch placement. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable (c : Scale)

/-- Bits per word. -/
@[oom_hint] def word := c.p ^ ⌜128⌝

/-- Word of private metadata. -/
@[oom_inline] abbrev Word := Bits (word c)

/-- Depth band for a file (chunk count per page). -/
@[oom_hint] def strip := c.T ^ 2 / c.p ^ 13

/-- One metadata word per lane packed into a chunk. -/
structure Offset (Y : Type) where
  bit : (Y × Fin (word c)) ↪ Fin c.q

/-- One chunk location per base within a depth band. -/
structure Placement (B : Type) where
  loc : B ↪ c.Inner
  start : ℕ
  assign b : depth (loc b) ∈ Ico start (start + strip c)

variable {c : Scale} {B Y : Type}

/-- Allocate lane words given room. -/
def offset [Finite Y] (small : Nat.card Y ≤ c.q / word c) : Offset c Y := by
  letI := Fintype.ofFinite Y
  exact ⟨(Function.Embedding.nonempty_of_card_le (by oom)).some⟩

lemma placement [Finite B] (start : ℕ) (h : start + strip c ≤ c.innerFill)
    (small : Nat.card B ≤ c.pageCount * strip c) :
    ∃ p : Placement c B, p.start = start := by
  let := Fintype.ofFinite B
  obtain ⟨e⟩ : Nonempty (B ↪ c.Page × Fin (strip c)) :=
    Function.Embedding.nonempty_of_card_le (by oom)
  let k (b : B) := start + (e b).2.val
  let loc (b : B) : c.Inner := ((e b).1, ⟨k b, by unfold k; omega⟩)
  have inj : Function.Injective loc := by
    intro a b eq
    simp only [loc, Prod.mk.injEq, Fin.mk.injEq, k, Nat.add_left_cancel_iff] at eq
    exact e.injective (Prod.ext eq.1 (Fin.ext eq.2))
  refine ⟨⟨⟨loc, inj⟩, start, fun b => ?_⟩, rfl⟩
  change k b ∈ _
  rw [mem_Ico]
  unfold k
  omega

/-- Read word at lane. -/
def Offset.see (o : Offset c Y) (x : Bits c.q) (y : Y) : Word c :=
  fun b => x (o.bit (y, b))

lemma Offset.read (o : Offset c Y) (i : c.Size) (y : Y) :
    Read (fun x => o.see (x i) y) (fun _ => word c) :=
  (Read.array (fun b => Read.bit i (o.bit (y, b)))).le (by simp)

namespace Placement

variable (p : Placement c B)

/-- Per-page cost of using these locations once. -/
lemma charge [Fintype B] (a : c.Page) : (∑ b, if (p.loc b).1 = a then 1 else 0) ≤ strip c := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  apply le_trans (card_le_card_of_injOn (fun b => depth (p.loc b))
      (fun b _ => p.assign b) ?_)
  · simp
  · intro b hb b' hb' eq
    exact p.loc.injective (Prod.ext ((mem_filter.mp hb).2.trans
      (mem_filter.mp hb').2.symm) (Fin.ext eq))

variable [Finite B] [Finite Y] (o : Offset c Y)

/-- Tape for an entire file. -/
def tape : Tape c (B × Y → Word c) where
  I := (B × Y) × Fin (word c)
  loc := {
    toFun i := (p.loc i.1.1, o.bit (i.1.2, i.2))
    inj' := by
      rintro ⟨⟨b, y⟩, i⟩ ⟨⟨d, z⟩, j⟩ h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl }
  project := Equiv.curry ..

lemma before : (p.tape o).Before (p.start + strip c) :=
  fun i => (mem_Ico.mp (p.assign i.1.1)).2

lemma after : (p.tape o).After p.start :=
  fun i => (mem_Ico.mp (p.assign i.1.1)).1

lemma get (u) (b y) : (p.tape o).get u (b, y) = o.see (u (p.loc b)) y := rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press.Placement
