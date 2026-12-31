module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# EF Shrink: sparse families of choices

Padding irregular families (event occurrences; digit sites) to one symbol
per slot, suitable for planner steps. Invalid symbols totalize, while validity
is checked slot by slot.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

structure Bins (E S : Type) (q : ℕ) where
  slot : E → S
  inj : Function.Injective slot
  count : E → ℕ
  pos (e) : 0 < count e
  le (e) : count e ≤ q + 1

namespace Bins

variable {E S T : Type} {q : ℕ}
variable (B : Bins E S q)

/-- Pad any data to the slot set. -/
def pad (off : T) (f : E → T) : S → T :=
  Function.extend B.slot f (fun _ => off)

theorem pad_slot (off : T) (f : E → T) (e) :
    B.pad off f (B.slot e) = f e := B.inj.extend_apply ..

theorem pad_off (off : T) (f : E → T) {s} (h : s ∉ Set.range B.slot) :
    B.pad off f s = off := Function.extend_apply' _ _ _ h

theorem pad_prop (P : T → Prop) {off : T} {f : E → T}
    (h0 : P off) (hf : ∀ e, P (f e)) (s) : P (B.pad off f s) := by
  by_cases h : s ∈ Set.range B.slot
  · obtain ⟨e, rfl⟩ := h
    rw [B.pad_slot]
    exact hf e
  · rw [B.pad_off _ _ h]
    exact h0

theorem sum_pad [Fintype E] [Fintype S] [AddCommMonoid T] (f : E → T) :
    ∑ s, B.pad 0 f s = ∑ e, f e := by
  symm
  exact Fintype.sum_of_injective _ B.inj _ _
    (fun _ h => B.pad_off _ _ h) (fun e => (B.pad_slot ..).symm)

variable {E' S' : Type}

theorem pad_eq (B' : Bins E' S' q) (off : T) (f : E → T) (f' : E' → T)
    {s s'} (hit : s ∈ Set.range B.slot ↔ s' ∈ Set.range B'.slot)
    (eq : ∀ e e', B.slot e = s → B'.slot e' = s' → f e = f' e') :
    B.pad off f s = B'.pad off f' s' := by
  by_cases h : s ∈ Set.range B.slot
  · obtain ⟨e', rfl⟩ := hit.mp h
    obtain ⟨e, rfl⟩ := h
    rw [pad_slot, pad_slot, eq e e' rfl rfl]
  · rw [B.pad_off _ _ h, B'.pad_off _ _ (mt hit.mpr h)]

abbrev Choices := ∀ e, Fin (B.count e)

/-- Totalized symbol value by reduction mod count. -/
def decode (raw : S → Fin (q+1)) : B.Choices :=
  fun e => ⟨(raw (B.slot e)).val % B.count e, Nat.mod_lt _ (B.pos e)⟩

def encode (x : B.Choices) : S → Fin (q+1) :=
  B.pad 0 (fun e => (x e).castLE (B.le e))

def bound := B.pad 1 B.count

def Valid (raw : S → Fin (q+1)) : Prop :=
  ∀ s, (raw s).val < B.bound s

theorem encode_slot (x : B.Choices) (e) :
    (B.encode x (B.slot e)).val = (x e).val := by
  rw [encode, pad_slot]
  rfl

theorem decode_encode (x : B.Choices) : B.decode (B.encode x) = x := by
  funext e
  apply Fin.ext
  change (B.encode x (B.slot e)).val % _ = _
  rw [encode_slot, Nat.mod_eq_of_lt (x e).isLt]

theorem encode_inj : Function.Injective B.encode :=
  Function.LeftInverse.injective B.decode_encode

theorem bound_pos (s) : 0 < B.bound s :=
  B.pad_prop (fun n => 0 < n) Nat.one_pos B.pos s

theorem encode_decode_val (raw s) :
    (B.encode (B.decode raw) s).val = (raw s).val % B.bound s := by
  by_cases h : s ∈ Set.range B.slot
  · obtain ⟨e, rfl⟩ := h
    rw [encode_slot, bound, pad_slot]
    rfl
  · rw [encode, B.pad_off _ _ h, bound, B.pad_off _ _ h, Nat.mod_one]
    rfl

theorem encode_decode {raw} (h : B.Valid raw) : B.encode (B.decode raw) = raw := by
  funext s
  apply Fin.ext
  rw [encode_decode_val, Nat.mod_eq_of_lt (h s)]

theorem valid_encode (x : B.Choices) : B.Valid (B.encode x) := by
  intro s
  have h := B.encode_decode_val (B.encode x) s
  rw [decode_encode] at h
  rw [h]
  exact Nat.mod_lt _ (B.bound_pos s)

theorem decode_eq (B' : Bins E' S' q)
    {raw : S → Fin (q+1)} {raw' : S' → Fin (q+1)} {e e'}
    (hc : B.count e = B'.count e') (hv : raw (B.slot e) = raw' (B'.slot e')) :
    (B.decode raw e).val = (B'.decode raw' e').val := by
  change _ % B.count e = _ % B'.count e'
  rw [hc, hv]

end Bins
end Motion

end OAI.Geometry.Langlands.EF.Shrink
