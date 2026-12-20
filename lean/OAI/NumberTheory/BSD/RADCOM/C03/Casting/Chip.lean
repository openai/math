module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Tile

/-!
# Cuts of tiles

Chips are indicator tiles. They form a bounded lattice and embed as
literal subspaces. They carry images/preimages under wires; the
zero-height chips are closed under images, in particular column
graphs have zero height. Packing and piece calculus.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {P : Type} {ν : P → ℝ}

@[ext]
structure Chip (S : Stage ν) (A : S.F) (ι : Type) [Fintype ι] where
  tile : Tile S.X A ι
  ind (h) : IsInd (tile.row h)

namespace Chip

variable {S : Stage ν} {A : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

lemma tile_injective : Function.Injective (tile : Chip S A ι → _) := fun _ _ => Chip.ext

instance [IsEmpty ι] : Subsingleton (Chip S A ι) :=
  ⟨fun _ _ => Chip.ext (Subsingleton.elim ..)⟩

instance : LE (Chip S A ι) := ⟨fun x y => x.tile ≤ y.tile⟩
instance : LT (Chip S A ι) := ⟨fun x y => x.tile < y.tile⟩
instance : Min (Chip S A ι) :=
  ⟨fun x y => ⟨x.tile ⊓ y.tile, fun h => (x.ind h).inf (y.ind h)⟩⟩
instance : Max (Chip S A ι) :=
  ⟨fun x y => ⟨x.tile ⊔ y.tile, fun h => (x.ind h).sup (y.ind h)⟩⟩

instance : Lattice (Chip S A ι) :=
  Function.Injective.lattice tile tile_injective Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : BoundedOrder (Chip S A ι) where
  bot := ⟨0, fun _ => isInd_zero⟩
  top := ⟨Tile.flat 1, fun _ => isInd_one⟩
  bot_le x h := (x.ind h).1
  le_top x h := (x.ind h).2.1

@[simp] lemma tile_bot : (⊥ : Chip S A ι).tile = 0 := rfl
@[simp] lemma tile_top : (⊤ : Chip S A ι).tile = Tile.flat 1 := rfl
@[simp] lemma tile_sup (x y : Chip S A ι) : (x ⊔ y).tile = x.tile ⊔ y.tile := rfl
@[simp] lemma tile_inf (x y : Chip S A ι) : (x ⊓ y).tile = x.tile ⊓ y.tile := rfl
@[simp] lemma tile_le (x y : Chip S A ι) : x.tile ≤ y.tile ↔ x ≤ y := Iff.rfl

def pane (x : Chip S A ι) (h) : SlotPane S.X A Band.unit (tray ι h) :=
  ⟨x.tile.row h, (x.ind h).cap⟩

lemma pane_injective (h) : Function.Injective (fun x : Chip S A ι => x.pane h) :=
  fun _ _ e => Chip.ext (Tile.ext_row h (congrArg Pane.val e))

lemma pane_bot (h) : (⊥ : Chip S A ι).pane h = ⊥ :=
  Pane.ext anchor_zero.symm

def Clean (x : Chip S A ι) := ∀ h, S.h (x.tile.row h) = 0

lemma clean_top : (⊤ : Chip S A ι).Clean := fun _ => S.h_anchor 1

lemma clean_bot : (⊥ : Chip S A ι).Clean := fun _ => S.h_zero

abbrev Part (e : ι → κ) (x : Chip S A ι) (y : Chip S A κ) :=
  Tile.Part e x.tile y.tile

variable [Polished S.X]

/-- Fix the unit-window model. -/
def model (S : Stage ν) [Polished S.X] (A : S.F) :=
  mirror S.X A Band.unit

open scoped Classical in
def read (x : Chip S A ι) : (model S A).Space ι :=
  if h : Nonempty ι then (model S A).read (x.pane h) else ⊥

lemma read_eq (x : Chip S A ι) (h) : x.read = (model S A).read (x.pane h) :=
  dite_eq_left h

lemma read_le (x y : Chip S A ι) : x.read ≤ y.read ↔ x ≤ y := by
  cases isEmpty_or_nonempty ι with
  | inl _ => rw [Subsingleton.elim x y]; simp
  | inr h =>
    rw [read_eq x h, read_eq y h, (model S A).read_le]
    exact ⟨fun k _ => k, fun k => k h⟩

lemma read_injective : Function.Injective (read : Chip S A ι → _) :=
  fun _ _ h => le_antisymm ((read_le ..).mp h.le) ((read_le ..).mp h.ge)

lemma read_bot : (⊥ : Chip S A ι).read = ⊥ := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact Subsingleton.elim ..
  | inr h => rw [read_eq _ h, pane_bot, (model S A).read_bot]

lemma read_top : (⊤ : Chip S A ι).read = ⊤ := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact Subsingleton.elim ..
  | inr h =>
    rw [read_eq _ h]
    exact (model S A).read_top _

lemma read_inf (x y : Chip S A ι) : (x ⊓ y).read = x.read ⊓ y.read := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact Subsingleton.elim ..
  | inr h =>
    simp only [fun z => read_eq z h]
    exact (model S A).read_inf (x.pane h) (y.pane h)

lemma read_sup (x y : Chip S A ι) : (x ⊔ y).read = x.read ⊔ y.read := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact Subsingleton.elim ..
  | inr h =>
    simp only [fun z => read_eq z h]
    exact (model S A).read_sup (x.pane h) (y.pane h)

lemma part_iff (e : ι → κ) (x : Chip S A ι) (y : Chip S A κ) :
    Part e x y ↔ (model S A).Slice e x.read y.read := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact iff_of_true (fun h => isEmptyElim h.some) ((model S A).slice_empty ..)
  | inr h =>
    rw [read_eq x h, read_eq y (h.map e)]
    refine Iff.trans ?_ (Row.piece_iff (model S A) _ (x.pane h) (y.pane (h.map e)))
    exact ⟨fun a => a h, fun a _ => a⟩

lemma Part.inf {e : ι → κ} {x x' : Chip S A ι} {y y'}
    (h : Part e x y) (k : Part e x' y') : Part e (x ⊓ x') (y ⊓ y') := by
  rw [part_iff] at *
  rw [read_inf, read_inf]
  exact h.inf k

lemma Part.sup {e : ι → κ} {x x' : Chip S A ι} {y y'}
    (h : Part e x y) (k : Part e x' y') : Part e (x ⊔ x') (y ⊔ y') := by
  rw [part_iff] at *
  rw [read_sup, read_sup]
  exact h.sup k

lemma test {y z : Chip S A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x x' : Chip S A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x' z ∧ x ≤ x') : y ≤ z := by
  rw [← tile_le]
  apply Tile.test
  intro j
  obtain ⟨_,_,_,x,x',a,b,c,d⟩ := h j
  exact ⟨_,_,_,x.tile,x'.tile,a,b,c,d⟩

lemma test_eq {y z : Chip S A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x : Chip S A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x z) : y = z := by
  apply tile_injective
  apply Tile.test_eq
  intro j
  obtain ⟨_,_,_,x,a,b,c⟩ := h j
  exact ⟨_,_,_,x.tile,a,b,c⟩

def ofRow (h : Nonempty ι) (x : Row S.X A (tray ι h)) (hx : IsInd x) : Chip S A ι :=
  ⟨⟨fun _ => x, fun _ => ⟨_,_,hx.cap⟩⟩, fun _ => hx⟩

lemma read_ofPane (h : Nonempty ι) (x : SlotPane S.X A Band.unit (tray ι h)) (hx : IsInd x.val) :
    (ofRow h x.val hx).read = (model S A).read x :=
  read_eq (ofRow h x.val hx) h

omit [Polished S.X] in
lemma clean_ofPane (h : Nonempty ι) (x : SlotPane S.X A Band.unit (tray ι h)) (hx : IsInd x.val)
    (c : S.h x.val = 0) : (ofRow h x.val hx).Clean := fun _ => c

variable [Cell.ExactTheory]

-- Specify both slot types when using model operations push and pull:
-- omitting these can make elaboration expensive.
theorem exists_map (f : Wire A ι κ) (x : Chip S A ι) :
    ∃ y : Chip S A κ, y.read = x.read.map ((model S A).play f) ∧
      (x.Clean → y.Clean) := by
  rcases isEmpty_or_nonempty κ with h|h
  · exact ⟨⊥, Subsingleton.elim .., fun _ => clean_bot⟩
  rcases isEmpty_or_nonempty ι with k|k
  · exact ⟨⊥, by rw [read_bot, Subsingleton.elim x.read ⊥, Submodule.map_bot],
      fun _ => clean_bot⟩
  let m := model S A
  let y := m.push (I := tray _ k) (J := tray _ h) f (x.pane k)
  have iy : IsInd y.val :=
    (ind_invariant S.X).push m (I := tray _ k) (J := tray _ h) f (x.pane k) (x.ind k)
  refine ⟨ofRow h y.val iy, ?_, fun cx => clean_ofPane h y iy
    ((clean_invariant S _).push m (I := tray _ k) (J := tray _ h) f (x.pane k) (cx k))⟩
  rewrite [read_ofPane h y iy, read_eq _ k]
  exact m.read_push (I := tray _ k) (J := tray _ h) f (x.pane k)

theorem exists_comap (f : Wire A ι κ) (y : Chip S A κ) :
    ∃ x : Chip S A ι, x.read = y.read.comap ((model S A).play f) := by
  rcases isEmpty_or_nonempty ι with k|k
  · exact ⟨⊥, Subsingleton.elim ..⟩
  rcases isEmpty_or_nonempty κ with h|h
  · exact ⟨⊤, by rw [read_top, Subsingleton.elim y.read ⊤, Submodule.comap_top]⟩
  let m := model S A
  let x := m.pull (J := tray _ h) (I := tray _ k) f (y.pane h)
  have ix : IsInd x.val :=
    (ind_invariant S.X).pull m (J := tray _ h) (I := tray _ k) f (y.pane h) (y.ind h)
  refine ⟨ofRow k x.val ix, ?_⟩
  rewrite [read_ofPane k x ix, read_eq _ h]
  exact m.read_pull (J := tray _ h) (I := tray _ k) f (y.pane h)

def map (f : Wire A ι κ) (x : Chip S A ι) := (exists_map f x).choose

def comap (f : Wire A ι κ) (y : Chip S A κ) := (exists_comap f y).choose

lemma read_map (f : Wire A ι κ) (x : Chip S A ι) :
    (map f x).read = x.read.map ((model S A).play f) := (exists_map f x).choose_spec.1

lemma Clean.map {x : Chip S A ι} (cx : x.Clean) (f : Wire A ι κ) :
    (Chip.map f x).Clean := (exists_map f x).choose_spec.2 cx

lemma read_comap (f : Wire A ι κ) (y : Chip S A κ) :
    (comap f y).read = y.read.comap ((model S A).play f) := (exists_comap f y).choose_spec

lemma Part.map {e : ι → κ} {x : Chip S A ι} {y} (p : Part e x y)
    {f : τ → υ} (hf : Function.Injective f)
    {a : Wire A ι τ} {b : Wire A κ υ} (s : Wire.Section e f a b) :
    Part f (map a x) (map b y) := by
  rw [part_iff, read_map, read_map]
  exact ((part_iff ..).mp p).map hf s

lemma pane_map (f : Wire A ι κ) (x : Chip S A ι) (hi : Nonempty ι) (hk : Nonempty κ) :
    (map f x).pane hk = (model S A).push (I := tray _ hi) (J := tray _ hk) f (x.pane hi) := by
  apply (model S A).injective
  rw [(model S A).read_push, ← read_eq, read_map, read_eq x hi]

lemma tile_line (σ : ι ≃ κ) (g : ι → (A ⟶ᵍ A)) (x : Chip S A ι) :
    (map (Wire.line σ g) x).tile = Tile.act σ g x.tile := by
  ext h
  rw [Tile.row_act]
  have k := h.map σ.symm
  change ((map (Wire.line σ g) x).pane h).val =
    Row.deco (I := tray _ k) (J := tray _ h) σ g ▷ᵍ (x.pane k).val
  rw [pane_map _ x k h]
  exact Row.push_line_val (I := tray _ k) (J := tray _ h) (model S A) σ g (x.pane k)

lemma tile_fwd (σ : ι ≃ κ) (x : Chip S A ι) :
    (map (Wire.fwd A σ) x).tile = Tile.perm σ x.tile :=
  tile_line σ (fun _ => S.F.id A) x

lemma map_mul (g : Wire A κ τ) (f : Wire A ι κ) (x : Chip S A ι) :
    map (g * f) x = map g (map f x) := by
  apply read_injective
  rw [read_map, read_map, read_map, (model S A).play_mul, Submodule.map_comp]

lemma gc (f : Wire A ι κ) : GaloisConnection (map (S := S) f) (comap f) := by
  intro x y
  rw [← read_le, ← read_le, read_map, read_comap, Submodule.map_le_iff_le_comap]

lemma map_one [DecidableEq ι] (x : Chip S A ι) :
    map (1 : Wire A ι ι) x = x := by
  apply read_injective
  rw [read_map, (model S A).play_one, Submodule.map_id]

lemma map_zero (x : Chip S A ι) :
    map (0 : Wire A ι κ) x = ⊥ := by
  apply read_injective
  simp [read_map, read_bot]

lemma map_sub_le (f g : Wire A ι κ) (x : Chip S A ι) :
    map (f - g) x ≤ map f x ⊔ map g x := by
  rw [← read_le, read_sup, read_map, read_map, read_map, map_sub]
  rintro _ ⟨v,hv,rfl⟩
  rw [LinearMap.sub_apply]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨v,hv,rfl⟩)
    (Submodule.mem_sup_right ⟨v,hv,rfl⟩)

variable {D : Type*} {I : D → Type} [∀ p, Fintype (I p)] {e : ∀ p, I p → κ}

def pack (he : Divides e) (x : ∀ p, Chip S A (I p)) : Chip S A κ :=
  he.live.sup (fun p => map (Wire.fwd A (e p)) (x p))

omit [Cell.ExactTheory] in
lemma read_fsup (s : Finset D) (x : D → Chip S A κ) :
    (s.sup x).read = s.sup (fun i => (x i).read) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [read_bot]
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, read_sup, ih]

lemma part_pack (he : Divides e) (x : ∀ p, Chip S A (I p)) (p) :
    Part (e p) (x p) (pack he x) := by
  rw [part_iff, pack, read_fsup]
  simp only [read_map]
  exact (model S A).slice_pack he (fun p => (x p).read) p

end Chip
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
