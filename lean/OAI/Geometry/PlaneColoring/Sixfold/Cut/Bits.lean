module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.MarkerSummaries
public import OAI.Geometry.PlaneColoring.Sixfold.Cut.ColorPermutationNetwork
public import OAI.Geometry.PlaneColoring.Sixfold.WheelSymmetry

/-!
# Symmetries on packed and unpacked data

Layout of `Sy`, little endian:

* bit 0: reverse orientation
* bits 1–3: rotation amount (`rho`), applied **after** reversal
* bits 4–14: permutation switch network

The transformation sends a world to a world and acts on words and angles
compatibly. There is also a packed action on words, marks and supplies, for
efficient certificate checking in symmetry rules.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold.Cut

open Words
open Switch

namespace Sy

variable (s : Sy)

def rev : Bool := s.getLsbD 0
def turn : BitVec 3 := s.extractLsb' 1 3
def offset : Hex := s.turn.toNat

def angle (θ : ℝ) := (if s.rev then -θ else θ) + s.offset.val

def side (t : Bool) : Bool := if s.rev then !t else t

def world (W : World) : World :=
  (if s.rev then W.reflect else W).relabel s.perm

def wordPerm : Equiv.Perm Word :=
  ((if s.rev then mirror else Equiv.refl _).trans (rho s.offset)).trans (rename s.perm)

/-- Destination-to-source map on slots. -/
def source : Equiv.Perm Hex :=
  (Equiv.addRight s.offset).trans (if s.rev then Equiv.neg _ else Equiv.refl _)

lemma source_apply (k) : s.source k = if s.rev then -(k + s.offset) else k + s.offset := by
  cases h : s.rev <;> simp [source,h]

lemma wordPerm_apply (w k) : (s.wordPerm w) k = (w (s.source k)).image s.perm := by
  cases h : s.rev <;> simp [wordPerm, source_apply, h]

lemma plot (W θ w) :
    (s.world W).plot (s.angle θ) (s.wordPerm w) ↔ W.plot θ w := by
  rw [world, angle, wordPerm, Equiv.trans_apply, Equiv.trans_apply, World.plot_relabel,
    World.plot_add_hex]
  cases s.rev <;> simp [World.plot_reflect]

lemma cl (W θ t w) :
    s.wordPerm w ∈ (s.world W).plot.cl (s.angle θ) (s.side t) ↔ w ∈ W.plot.cl θ t := by
  rw [world, angle, wordPerm, Equiv.trans_apply, Equiv.trans_apply, World.cl_relabel,
    World.cl_add_hex, side]
  cases s.rev <;> simp [World.cl_reflect]

lemma ord (W θ) :
    (s.world W).ord (s.angle θ) ↔ W.ord θ := by
  rw [world, angle, World.ord_relabel, World.ord_add_hex]
  cases s.rev <;> simp [World.ord_reflect]

lemma actual (W w) :
    s.wordPerm w ∈ (s.world W).actual ↔ w ∈ W.actual := by
  cases h : s.rev <;> simp [world, wordPerm, h, World.actual_relabel,
    World.actual_rho, World.actual_reflect]

private lemma compl_image (p : Palette) (σ : Equiv.Perm Color) :
    (p.image σ)ᶜ = pᶜ.image σ := by
  ext a; obtain ⟨a,rfl⟩ := σ.surjective a; simp

lemma residue (w) (p : Palette) :
    p.image s.perm ∈ residue (s.wordPerm w) ↔ p ∈ residue w := by
  cases h : s.rev <;> simp [wordPerm, h, residue_rename, residue_rho, residue_mirror]

lemma wordPerm_rho (k w) :
    s.wordPerm (rho k w) = rho (if s.rev then -k else k) (s.wordPerm w) := by
  funext i
  simp only [rho_apply, wordPerm_apply, source_apply]
  cases s.rev <;> simp [add_assoc, add_comm, add_left_comm]

lemma angle_surjective : Function.Surjective s.angle := by
  intro t
  by_cases h : s.rev = true
  · exact ⟨s.offset.val - t, by rw [angle, ite_eq_left h]; abel⟩
  · exact ⟨t - s.offset.val, by rw [angle, ite_eq_right h]; abel⟩

/-! ### Packed action -/

end Sy

variable {n : Nat}

/-- Rotate by a static offset (see also `turnBy`). -/
def rot (k : Hex) (x : Slots n) := slots (fun i => slot x (i+k))

@[simp] lemma slot_rot (k) (x : Slots n) (i) :
    slot (rot k x) i = slot x (i+k) := by simp [rot]

lemma rot_raw (k w) : rot k (raw w) = raw (rho k w) := by
  apply slots_ext; simp

def turnStep (b : Bool) (k : Hex) (x : Slots n) :=
  if b then rot k x else x

lemma slot_turnStep (b k) (x : Slots n) (i) :
    slot (turnStep b k x) i = slot x (i + if b then k else 0) := by
  cases b <;> simp [turnStep]

/-- Rotate by a dynamic offset. -/
def turnBy (k : BitVec 3) (x : Slots n) :=
  let x := turnStep (k.getLsbD 0) 1 x
  let x := turnStep (k.getLsbD 1) 2 x
  turnStep (k.getLsbD 2) 4 x

lemma slot_turnBy (k) (x : Slots n) (i) :
    slot (turnBy k x) i = slot x (i + (k.toNat : Hex)) := by
  simp only [turnBy, slot_turnStep, add_assoc]
  congr 2
  revert k; decide +kernel

lemma turnBy_eq (k) (x : Slots n) : turnBy k x = rot k.toNat x := by
  apply slots_ext; simp [slot_turnBy]

namespace Sy

variable (s : Sy)

def reorient (x : Slots n) : Slots n :=
  let x := if s.rev then slots (fun i => slot x (-i)) else x
  turnBy s.turn x

lemma slot_reorient (x : Slots n) (i) :
    slot (s.reorient x) i = slot x (s.source i) := by
  cases h : s.rev <;> simp [reorient, slot_turnBy, source_apply, offset, h]

def moveWord (x : Raw) : Raw := recolorWord s (s.reorient x)
def moveMark (x : Mark) : Mark := recolorMark s x
def moveSupply (x : Supply) : Supply := recolorSupply s (s.reorient x)

lemma bit_moveMark (x) (p : Palette) :
    bit (s.moveMark x) (p.image s.perm) ↔ bit x p := by
  rw [moveMark, bit_recolorMark]

lemma bit_moveSupply (x k) (p : Palette) :
    bit (slot (s.moveSupply x) k) (p.image s.perm) ↔ bit (slot x (s.source k)) p := by
  rw [moveSupply, bit_recolorSupply, slot_reorient]

lemma moveWord_raw (w) : s.moveWord (raw w) = raw (s.wordPerm w) := by
  apply slots_ext
  intro k
  apply paletteOf_injective
  rw [slot_raw, paletteOf_mask, wordPerm_apply]
  ext c
  obtain ⟨c,rfl⟩ := s.perm.surjective c
  rw [mem_paletteOf, moveWord, get_recolorWord, slot_reorient, slot_raw,
    Palette.getLsbD_mask]
  simp

lemma moveWord_injective : Function.Injective s.moveWord := by
  intro x y
  obtain ⟨x,rfl⟩ := raw.surjective x
  obtain ⟨y,rfl⟩ := raw.surjective y
  simp [moveWord_raw]

private lemma paletteSurj : Function.Surjective (fun p : Palette => p.image s.perm) := by
  intro p
  refine ⟨p.image s.perm.symm, ?_⟩
  ext; simp

lemma moveMark_mark (x) : s.moveMark (mark x) = mark (s.moveWord x) := by
  obtain ⟨w,rfl⟩ := raw.surjective x
  rw [moveWord_raw]
  apply mark_ext
  intro p
  obtain ⟨p,rfl⟩ := s.paletteSurj p
  rw [bit_moveMark, bit_mark, bit_mark, compl_image, residue]
  simp only [wordPerm_apply, Finset.image_inj s.perm.injective]
  exact or_congr (s.source.surjective.exists) .rfl

lemma moveMark_worldMark (W) : s.moveMark (worldMark W) = worldMark (s.world W) := by
  apply mark_ext
  intro p
  obtain ⟨p,rfl⟩ := s.paletteSurj p
  rw [bit_moveMark, bit_worldMark, bit_worldMark, compl_image, world,
    World.letters_relabel, World.r_relabel]
  cases s.rev <;> simp [World.letters_reflect, World.r_reflect]

private lemma missing_image (p q : Palette) (σ : Equiv.Perm Color) :
    (∃ a, p = {a} ∧ a ∉ q) ↔ (∃ b, p.image σ = {b} ∧ b ∉ q.image σ) := by
  refine σ.exists_congr fun a => ?_
  rw [← Finset.image_singleton, Finset.image_inj σ.injective]
  simp

lemma moveSupply_supply (x) : s.moveSupply (supply x) = supply (s.moveWord x) := by
  obtain ⟨w,rfl⟩ := raw.surjective x
  rw [moveWord_raw]
  apply slots_ext
  intro k
  apply mark_ext
  intro p
  obtain ⟨p,rfl⟩ := s.paletteSurj p
  rw [bit_moveSupply, bit_supply, bit_supply, wordPerm_apply, Finset.image_inj s.perm.injective]
  exact or_congr .rfl (missing_image ..)

lemma sub_moveMark (x y) : sub (s.moveMark x) (s.moveMark y) ↔ sub x y := by
  rw [sub_mark, sub_mark, s.paletteSurj.forall]
  simp only [bit_moveMark]

lemma disj_moveMark (x y) : disj (s.moveMark x) (s.moveMark y) ↔ disj x y := by
  rw [disj_mark, disj_mark, s.paletteSurj.forall]
  simp only [bit_moveMark]

lemma sub_moveSupply (x y) : sub (s.moveSupply x) (s.moveSupply y) ↔ sub x y := by
  rw [sub_slots, sub_slots]
  refine s.source.forall_congr fun k => ?_
  rw [sub_mark, sub_mark, s.paletteSurj.forall]
  simp only [bit_moveSupply]

lemma disj_moveSupply (x y) : disj (s.moveSupply x) (s.moveSupply y) ↔ disj x y := by
  rw [disj_slots, disj_slots]
  refine s.source.forall_congr fun k => ?_
  rw [disj_mark, disj_mark, s.paletteSurj.forall]
  simp only [bit_moveSupply]
