module

public import OAI.NumberTheory.Langlands.Piece
public import OAI.NumberTheory.Langlands.Tube
import Mathlib.Tactic.Linarith

/-!
# Bounded lattices

Elementwise realization for bounded lattices on a formal bundle `B`.
A bounded lattice is the preimage of a `Piece` by some `Tube.eval`.
Its image by any `Tube.eval` is a `Piece`. In particular all window
comparisons on bounded pieces of Tube are admissible.

For residues at the common depth `t`, `read` (image) and
`load` (preimage) identify pieces with the sub-poset of BL above
a scalar shift of the base. In particular `BL` is a lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tau C]
variable {B : FB C}

def IsBL (s : Tube B → Prop) : Prop :=
  ∃ (t : ℝ) (S : Piece B), ∀ x, s x ↔ Tube.eval t x ∈ S

structure BL (B : FB C) where
  has : Tube B → Prop
  isBL : IsBL has

namespace BL

instance : Membership (Tube B) (BL B) := ⟨has⟩

def load (t : ℝ) (S : Piece B) : BL B :=
  ⟨_, t, S, fun _ => Iff.rfl⟩

def base (B : FB C) : BL B :=
  load 0 ⊥

@[ext]
theorem ext {L M : BL B} (h : ∀ x, x ∈ L ↔ x ∈ M) : L = M := by
  cases L; cases M
  congr
  exact funext fun x => propext (h x)

variable {L M : BL B} {S T : Piece B} {s t : ℝ} {x : Tube B}

instance : PartialOrder (BL B) where
  le L M := ∀ ⦃x⦄, x ∈ L → x ∈ M
  le_refl _ := fun _ h => h
  le_trans _ _ _ f g := fun _ h => g (f h)
  le_antisymm _ _ f g := ext fun _ => ⟨fun h => f h, fun h => g h⟩

@[simp] theorem mem_load : x ∈ load t S ↔ Tube.eval t x ∈ S := Iff.rfl

theorem mem_base : x ∈ base B ↔ Tube.eval 0 x = 0 :=
  Piece.mem_bot

theorem exists_load (L : BL B) : ∃ t S, L = load t S :=
  let ⟨t, S, e⟩ := L.isBL; ⟨t, S, ext e⟩

theorem load_le_load : load t S ≤ load t T ↔ S ≤ T := by
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := Tube.eval_surjective t x
    exact fun hy => h (mem_load.mpr hy)
  · exact fun h _ hx => h hx

theorem load_raise (hst : s ≤ t) (S : Piece B) :
    load t (Piece.raise (t-s) S) = load s S :=
  ext fun x => by simp [Tube.compat x hst]

theorem exists_load_ge (L : BL B) (t : ℝ) :
    ∃ u ≥ t, ∃ S, L = load u S := by
  obtain ⟨s, S, rfl⟩ := L.exists_load
  exact ⟨max s t, le_max_right .., _, (load_raise (le_max_left ..) S).symm⟩

theorem exists_pair (L M : BL B) :
    ∃ t S T, L = load t S ∧ M = load t T := by
  obtain ⟨s, S, rfl⟩ := L.exists_load
  obtain ⟨t, h, T, rfl⟩ := M.exists_load_ge s
  exact ⟨_, _, _, (load_raise h S).symm, rfl⟩

@[simp] theorem zero_mem (L : BL B) : 0 ∈ L := by
  obtain ⟨_, _, rfl⟩ := L.exists_load
  simp

theorem add_mem (L : BL B) {x y} (hx : x ∈ L) (hy : y ∈ L) : x + y ∈ L := by
  obtain ⟨_, S, rfl⟩ := L.exists_load
  rw [mem_load, map_add]
  exact S.add_mem hx hy

theorem neg_mem (L : BL B) {x} (hx : x ∈ L) : -x ∈ L := by
  obtain ⟨_, S, rfl⟩ := L.exists_load
  rw [mem_load, map_neg]
  exact S.neg_mem hx

theorem sub_mem (L : BL B) {x y} (hx : x ∈ L) (hy : y ∈ L) : x - y ∈ L := by
  rw [sub_eq_add_neg]
  exact L.add_mem hx (L.neg_mem hy)

theorem isBL_sup (L M : BL B) :
    IsBL (fun x => ∃ y ∈ L, ∃ z ∈ M, y + z = x) := by
  obtain ⟨t, S, T, rfl, rfl⟩ := L.exists_pair M
  refine ⟨t, S ⊔ T, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨_, hy, _, hz, (map_add (Tube.eval t) y z).symm⟩
  · rintro ⟨y, hy, z, hz, h⟩
    obtain ⟨w, rfl⟩ := Tube.eval_surjective t y
    refine ⟨w, hy, x-w, ?_, add_sub_cancel _ _⟩
    rw [mem_load, map_sub, ← h, add_sub_cancel_left]
    exact hz

theorem isBL_inf (L M : BL B) : IsBL (fun x => x ∈ L ∧ x ∈ M) := by
  obtain ⟨t, S, T, rfl, rfl⟩ := L.exists_pair M
  exact ⟨t, S ⊓ T, fun _ => Iff.rfl⟩

instance : Lattice (BL B) where
  sup S T := ⟨_, S.isBL_sup T⟩
  inf S T := ⟨_, S.isBL_inf T⟩
  le_sup_left _ T := fun x h => ⟨x, h, _, T.zero_mem, add_zero x⟩
  le_sup_right S _ := fun x h => ⟨_, S.zero_mem, x, h, zero_add x⟩
  inf_le_left _ _ := fun _ h => h.1
  inf_le_right _ _ := fun _ h => h.2
  le_inf _ _ _ f g := fun _ h => ⟨f h, g h⟩
  sup_le _ _ U f g := by
    rintro _ ⟨_, hx, _, hy, rfl⟩
    exact U.add_mem (f hx) (g hy)

theorem mem_sup : x ∈ L ⊔ M ↔ ∃ y ∈ L, ∃ z ∈ M, y + z = x := Iff.rfl
@[simp] theorem mem_inf : x ∈ L ⊓ M ↔ x ∈ L ∧ x ∈ M := Iff.rfl

/-- Scalar shift (up by t). -/
def move (L : BL B) (t : ℝ) : BL B where
  has x := Tube.move (-t) x ∈ L
  isBL := by
    obtain ⟨s, S, rfl⟩ := L.exists_load
    exact ⟨s + -t, S, fun _ => Iff.rfl⟩

theorem mem_move : x ∈ move L t ↔ Tube.move (-t) x ∈ L := Iff.rfl

theorem move_load (S : Piece B) (s t : ℝ) :
    move (load s S) t = load (s-t) S := rfl

theorem mem_move_base : x ∈ move (base B) t ↔ Tube.eval (-t) x = 0 := by
  rw [mem_move, mem_base, Tube.eval_move, zero_add]

@[simp] theorem move_zero (L : BL B) : move L 0 = L :=
  ext fun x => by simp [mem_move]

@[simp] theorem move_move (L : BL B) (s t : ℝ) : move (move L s) t = move L (s+t) :=
  ext fun x => by rw [mem_move, mem_move, mem_move, Tube.move_move, neg_add]

@[simp] theorem move_mem_move (L : BL B) (t : ℝ) (x : Tube B) :
    Tube.move t x ∈ move L t ↔ x ∈ L := by simp [mem_move]

theorem move_mono (h : L ≤ M) (hst : s ≤ t) : move L s ≤ move M t := by
  have hs : move L s ≤ move M s := fun _ hx => h hx
  refine hs.trans ?_
  obtain ⟨a, S, rfl⟩ := M.exists_load
  rw [move_load, move_load]
  intro x hx
  rw [mem_load, ← Tube.compat x (show a - t ≤ a - s by linarith)]
  exact S.lower_mem _ hx

theorem move_le_move : move L t ≤ move M t ↔ L ≤ M :=
  ⟨fun h => by simpa using move_mono h (le_refl (-t)), fun h => move_mono h le_rfl⟩

theorem move_base_neg (B : FB C) (t : ℝ) :
    move (base B) (-t) = load t ⊥ :=
  ext fun x => by simp [mem_move_base]

theorem load_cap (B : FB C) (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    load t (Piece.cap B d) = move (base B) (d-t) := by
  ext x
  rw [mem_load, Piece.mem_cap, mem_move_base,
    ← Tube.compat x (show -(d-t) ≤ t by linarith), show t - -(d-t) = d by linarith]

theorem exists_lower (L : BL B) : ∃ t, move (base B) t ≤ L := by
  obtain ⟨t, _, rfl⟩ := L.exists_load
  exact ⟨-t, by rw [move_base_neg, load_le_load]; exact bot_le⟩

theorem exists_upper (L : BL B) : ∃ t, L ≤ move (base B) t := by
  obtain ⟨t, S, rfl⟩ := L.exists_load
  obtain ⟨a, h⟩ := S.exists_le_cap
  refine ⟨max a 0 - t, ?_⟩
  rw [← load_cap B t (le_max_right ..), load_le_load]
  exact h.trans (Piece.cap_mono (le_max_left ..))

theorem exists_le_move (L M : BL B) : ∃ t, L ≤ move M t := by
  obtain ⟨a, h⟩ := L.exists_upper
  obtain ⟨b, k⟩ := M.exists_lower
  exact ⟨a-b, h.trans (by simpa [add_sub_cancel] using move_mono k (le_refl (a-b)))⟩

/-- Lattice residues through depth t. -/
def read (L : BL B) (t : ℝ) : Piece B where
  has y := ∃ x ∈ L, Tube.eval t x = y
  isPiece := by
    obtain ⟨u, h, S, rfl⟩ := L.exists_load_ge t
    refine (Piece.lower (u-t) S).isPiece.congr fun _ => ?_
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := Tube.eval_surjective u y
      exact ⟨x, hy, (Tube.compat x h).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, Tube.compat x h⟩

theorem mem_read {y : Pole B} : y ∈ read L t ↔ ∃ x ∈ L, Tube.eval t x = y := Iff.rfl

theorem read_le : read L t ≤ S ↔ L ≤ load t S := by
  constructor
  · exact fun h x hx => h ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h hx

@[simp] theorem read_load (t : ℝ) (S : Piece B) : read (load t S) t = S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · obtain ⟨x, rfl⟩ := Tube.eval_surjective t y
    exact fun hx => ⟨x, hx, rfl⟩

theorem load_read (h : move (base B) (-t) ≤ L) : load t (read L t) = L := by
  refine le_antisymm ?_ (read_le.mp le_rfl)
  rintro x ⟨y, hy, e⟩
  have hx : x - y ∈ move (base B) (-t) := by
    simp [mem_move_base, e]
  simpa using L.add_mem (h hx) hy

def loadIso (B : FB C) (t : ℝ) :
    Piece B ≃o Set.Ici (move (base B) (-t)) where
  toFun S := ⟨load t S, by
    change move _ _ ≤ _
    rw [move_base_neg, load_le_load]
    exact bot_le⟩
  invFun L := read L t
  left_inv := read_load t
  right_inv L := Subtype.ext (load_read L.property)
  map_rel_iff' := load_le_load

end BL
end OAI.NumberTheory.Langlands
