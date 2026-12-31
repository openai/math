module

public import Mathlib.Order.Fin.Basic

/-!
# Packet induction indices

At stage `s`, the first `s.size - 1` high legs have their own axes and the tail is a
single packet. This runs from one packet through fully separated (`agree`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

/-- Number of high packets currently in use. -/
@[ext] structure Stage (N : ℕ) where
  size : ℕ
  pos : 0 < size
  bound : size ≤ N

namespace Stage

variable {N : ℕ} (s : Stage N)

/-- High axis. -/
abbrev Packet := Fin s.size

/-- Generic axes; `none` is the low axis. -/
abbrev Axis := Option s.Packet

/-- Last packet. -/
def tail : s.Packet := ⟨s.size - 1, by have := s.pos; omega⟩

/-- Packet of a high leg. -/
def pack (i : Fin N) : s.Packet :=
  ⟨min i.val s.tail.val, by omega⟩

/-- Initial leg in a packet. -/
def head (j : s.Packet) : Fin N :=
  ⟨j.val, lt_of_lt_of_le j.isLt s.bound⟩

theorem pack_mono : Monotone s.pack := by
  intro i j h
  simp only [pack, Fin.le_def]
  omega

@[simp] theorem pack_head (j : s.Packet) : s.pack (s.head j) = j := by
  simp only [pack, head, tail]
  exact Fin.ext (min_eq_left (by omega))

theorem pack_surjective : Function.Surjective s.pack :=
  fun _ => ⟨_, s.pack_head _⟩

/-- Endpoints of the packet chain. -/
abbrev first (h : 0 < N) : Stage N := ⟨1, Nat.one_pos, h⟩

abbrev last (h : 0 < N) : Stage N := ⟨N, h, le_rfl⟩

theorem pack_first (h : 0 < N) (i : Fin N) : (first h).pack i = (first h).tail :=
  Subsingleton.elim (α := Fin 1) _ _

theorem pack_last (h : 0 < N) (i : Fin N) : (last h).pack i = i :=
  (last h).pack_head i

/-- Child: split off the initial leg of the last packet, leaving the rest as a new packet. -/
abbrev next (h : s.size < N) : Stage N := ⟨s.size + 1, Nat.succ_pos _, h⟩

/-- Merge the last two packets in a child. -/
def merge (j : Fin (s.size + 1)) : s.Packet :=
  ⟨min j.val s.tail.val, by omega⟩

@[simp] theorem merge_castSucc (j : s.Packet) : s.merge j.castSucc = j :=
  s.pack_head j

@[simp] theorem merge_last : s.merge (Fin.last s.size) = s.tail :=
  Fin.ext (min_eq_right s.tail.isLt.le)

theorem merge_pack (h : s.size < N) (i : Fin N) :
    s.merge ((s.next h).pack i) = s.pack i := by
  apply Fin.ext
  change min (min i.val (s.size + 1 - 1)) s.tail.val = min i.val s.tail.val
  omega

/-- Induction over the chain of packets. -/
@[elab_as_elim]
theorem induction {motive : Stage N → Prop} (hN : 0 < N) (s : Stage N)
    (first : motive (first hN))
    (step : ∀ s h, motive s → motive (s.next h)) : motive s := by
  cases s with
  | mk k pos bound =>
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact first
      | succ k =>
        let s : Stage N := ⟨k+1, by omega, by omega⟩
        exact step s bound (ih _ _)

end Stage
end OAI.NumberTheory.Langlands.ArithmeticShtukas
