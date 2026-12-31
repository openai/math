module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack
public import Mathlib.Data.Finsupp.Single

/-!
# Keys for packet coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Pack

variable (p : Pack)

def key (i : ℕ) : Key := (Finsupp.single p.wire i, 0)

@[simp] theorem fst_key (i : ℕ) : (p.key i).1 = Finsupp.single p.wire i := rfl
@[simp] theorem snd_key (i : ℕ) : (p.key i).2 = 0 := rfl
@[simp] theorem key_zero : p.key 0 = 0 := Prod.ext (Finsupp.single_zero _) rfl

theorem key_injective : Function.Injective p.key := by
  intro i j h
  simpa only [fst_key, Finsupp.single_eq_same] using congrArg (fun k => k.1 p.wire) h

def keys : Finset Key :=
  (Finset.range p.width).map ⟨p.key, p.key_injective⟩

@[simp] theorem card_keys : p.keys.card = p.width := by
  rw [keys, Finset.card_map, Finset.card_range]

theorem mem_keys {k : Key} : k ∈ p.keys ↔ ∃ i < p.width, p.key i = k := by
  rw [keys, Finset.mem_map]
  simp only [Finset.mem_range, Function.Embedding.coeFn_mk]

@[simp] theorem key_mem_keys (i : ℕ) : p.key i ∈ p.keys ↔ i < p.width := by
  simp [mem_keys, p.key_injective.eq_iff]

@[simp] theorem zero_mem_keys : (0 : Key) ∈ p.keys := by
  rw [← p.key_zero, key_mem_keys]
  exact p.width_pos

theorem snd_of_mem_keys {k : Key} (h : k ∈ p.keys) : k.2 = 0 := by
  obtain ⟨_, _, rfl⟩ := (mem_keys p).mp h
  rfl

end Pack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
