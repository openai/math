module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Binary
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Basic

/-!
# Grid formats

## Rows

For compression layouts, indices (cells, arcs etc.) have the form
"row × lane". Each row tracks many parallel entries indexed by lanes.
Maps on indices should respect lane translations, so they can be
described with one row address and one displacement per row.
We use right-associated products ending in the lane factor.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Dim.Compress

/-- Coordinates giving X ≃ (row type) × L. Instances for right-associated
products ·×···×L (at least one factor besides L). -/
class Rows (L X : Type) where
  Row : Type
  getRow : X → Row
  getLane : X → L
  pair : Row → L → X
  getRow_pair : ∀ r u, getRow (pair r u) = r
  getLane_pair : ∀ r u, getLane (pair r u) = u
  getEq : ∀ x, pair (getRow x) (getLane x) = x

namespace Rows
variable {L X Y Z : Type}


section
variable (L) [Rows L X]
def row : X → Row L X := getRow
def lane : X → L := getLane

@[simp] lemma row_pair (r : Row L X) (u : L) : row L (pair r u) = r := getRow_pair ..
@[simp] lemma lane_pair (r : Row L X) (u : L) : lane L (pair r u) = u := getLane_pair ..
@[simp] lemma pair_eq (x : X) : pair (row L x) (lane L x) = x := getEq x

def split : X ≃ Row L X × L where
  toFun x := (row L x, lane L x)
  invFun r := pair r.1 r.2
  left_inv := pair_eq L
  right_inv r := by simp

lemma ext {x y : X} (hr : row L x = row L y) (hl : lane L x = lane L y) : x = y := by
  simpa only [pair_eq] using congrArg₂ pair hr hl

variable {L}
def shift [Add L] (x : X) (u : L) : X := pair (row L x) (lane L x + u)

section
variable [Add L]

@[simp] lemma row_shift (x : X) (u : L) : row L (shift x u) = row L x := row_pair ..
@[simp] lemma lane_shift (x : X) (u : L) :
    lane L (shift x u) = lane L x + u := lane_pair ..
lemma shift_pair (r : Row L X) (u v : L) :
    shift (pair r u) v = pair r (u+v) := by simp [shift]
end

variable (L)
@[simp] lemma shift_zero [AddZeroClass L] (x : X) : shift x (0 : L) = x := by simp [shift]
variable {L}
lemma shift_add [AddSemigroup L] (x : X) (u v : L) :
    shift x (u+v) = shift (shift x u) v := by simp [shift, add_assoc]
end

instance pairRows : Rows L (X × L) where
  Row := X
  getRow := Prod.fst
  getLane := Prod.snd
  pair := Prod.mk
  getRow_pair _ _ := rfl
  getLane_pair _ _ := rfl
  getEq _ := rfl

instance (priority := low) prodRows [Rows L Y] : Rows L (X × Y) where
  Row := X × Row L Y
  getRow p := (p.1, row L p.2)
  getLane p := lane L p.2
  pair r u := (r.1, pair r.2 u)
  getRow_pair r u := Prod.ext rfl (row_pair L r.2 u)
  getLane_pair r u := lane_pair L r.2 u
  getEq p := Prod.ext rfl (pair_eq L p.2)

lemma shift_end [Add L] (p : X × L) (u : L) : shift p u = (p.1,p.2+u) := rfl
lemma shift_prod [Rows L Y] [Add L] (p : X × Y) (u : L) :
    shift p u = (p.1, shift p.2 u) := rfl

instance sumRows [Rows L X] [Rows L Y] : Rows L (X ⊕ Y) where
  Row := Row L X ⊕ Row L Y
  getRow := Sum.map (row L) (row L)
  getLane := Sum.elim (lane L) (lane L)
  pair r u := Sum.map (pair · u) (pair · u) r
  getRow_pair r u := by cases r <;> simp
  getLane_pair r u := by cases r <;> simp
  getEq s := by cases s <;> simp

section
variable [Rows L X] [Rows L Y] [Add L]

@[simp] lemma shift_inl (x : X) (u : L) :
    shift (Sum.inl x : X ⊕ Y) u = Sum.inl (shift x u) := rfl
@[simp] lemma shift_inr (y : Y) (u : L) :
    shift (Sum.inr y : X ⊕ Y) u = Sum.inr (shift y u) := rfl
end

lemma card_split (L X : Type) [Rows L X] [Fintype L] [Fintype X] [Fintype (Row L X)] :
    Fintype.card X = Fintype.card (Row L X) * Fintype.card L :=
  (Fintype.card_congr (split L)).trans (by simp)
end Rows
open Rows
variable {L X Y Z : Type}

def ShiftEq (L : Type) [Add L] [Rows L X] [Rows L Y] (f : X → Y) : Prop :=
  ∀ x (u : L), f (shift x u) = shift (f x) u

namespace ShiftEq
variable [Rows L X] [Rows L Y] [Rows L Z]

section
variable [Add L]

lemma comp {f : X → Y} {g : Y → Z} (hg : ShiftEq L g) (hf : ShiftEq L f) :
    ShiftEq L (g ∘ f) := fun x u => by rw [Function.comp_apply, hf, hg, Function.comp_apply]

lemma symm {f : X ≃ Y} (hf : ShiftEq L f) : ShiftEq L f.symm := by
  intro y u
  apply f.injective
  rw [hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
end
end ShiftEq

namespace Rows
variable (L) [Rows L X] [Rows L Y] [Rows L Z]

section
variable [Zero L]
def rowMap (f : X → Y) (r : Row L X) : Row L Y := row L (f (pair r 0))
def displ (f : X → Y) (r : Row L X) : L := lane L (f (pair r 0))
end

variable {L} [AddGroup L]

lemma apply_pair {f : X → Y} (hf : ShiftEq L f) (r : Row L X) (u : L) :
    f (pair r u) = pair (rowMap L f r) (displ L f r + u) := by
  simpa only [shift_pair, zero_add] using! hf (pair r 0) u

lemma apply_eq {f : X → Y} (hf : ShiftEq L f) (x : X) :
    f x = pair (rowMap L f (row L x)) (displ L f (row L x) + lane L x) := by
  simpa only [pair_eq] using apply_pair hf (row L x) (lane L x)

lemma rowMap_row {f : X → Y} (hf : ShiftEq L f) (x : X) :
    rowMap L f (row L x) = row L (f x) := by rw [apply_eq hf x, row_pair]

def preimage (f : X → Y) (r : Row L X) (y : Y) : X :=
  pair r (-displ L f r + lane L y)

@[simp] lemma row_preimage (f : X → Y) (r : Row L X) (y : Y) :
    row L (preimage f r y) = r := row_pair ..

lemma preimage_apply {f : X → Y} (hf : ShiftEq L f) (x : X) :
    preimage f (row L x) (f x) = x := by
  unfold preimage; rw [apply_eq hf x, lane_pair, neg_add_cancel_left, pair_eq]

lemma apply_preimage {f : X → Y} (hf : ShiftEq L f) (r : Row L X) (y : Y)
    (h : rowMap L f r = row L y) : f (preimage f r y) = y := by
  unfold preimage
  rw [apply_pair hf, h, add_neg_cancel_left, pair_eq]

lemma shiftEq_preimage (f : X → Y) (r : Row L X) :
    ShiftEq L (preimage f r) := by
  intro y u
  unfold preimage
  rw [shift_pair, lane_shift, add_assoc]

def fiberEquiv {f : X → Y} (hf : ShiftEq L f) (y : Y) :
    {x // f x = y} ≃ {r // rowMap L f r = row L y} where
  toFun x := ⟨row L x.1, by rw [rowMap_row hf, x.2]⟩
  invFun r := ⟨preimage f r.1 y, apply_preimage hf _ _ r.2⟩
  left_inv x := Subtype.ext (show preimage f _ y = _ from
    (congrArg (preimage f (row L x.1)) x.2.symm).trans (preimage_apply hf _))
  right_inv r := Subtype.ext (row_preimage ..)

def rowEquiv (f : X ≃ Y) (hf : ShiftEq L f) :
    Row L X ≃ Row L Y where
  toFun := rowMap L f
  invFun := rowMap L f.symm
  left_inv r := by
    change rowMap _ _ (row L (f (pair r 0))) = r
    rw [rowMap_row hf.symm, Equiv.symm_apply_apply, row_pair]
  right_inv r := by
    change rowMap _ _ (row L (f.symm (pair r 0))) = r
    rw [rowMap_row hf, Equiv.apply_symm_apply, row_pair]
end Rows

end BSD.Flat.Dim.Compress

namespace BSD.Flat.Dim.Compress
/-!
## Grid formats

Regular directed multigraphs on cell addresses, with colors acting by
permutations respecting lane translations. A frame or state fixes
the cell space (shape); the graph itself can vary.

We use bit lanes in two components ("high"/"low"). A row is
a coset for the low lanes. Layout moves preserve low translations;
the next shape will typically have fewer high bits.
-/

/-- Stage parameters: base vertex set, lane bit dimensions (q low + h high),
and number of colors (positive).
All formats in one acceleration have same q. -/
structure Shape (q : ℕ) where
  B : Type
  [finite : Fintype B]
  [nonempty : Nonempty B]
  h : ℕ
  d : ℕ
  dpos : 0 < d

attribute [instance] Shape.finite Shape.nonempty

variable {q : ℕ}
namespace Shape
variable (S : Shape q)
abbrev Lane := Binary S.h × Binary q
abbrev Cell := S.B × S.Lane
abbrev Arc := Fin S.d × S.Cell
abbrev Inc := Bool × S.Arc
abbrev Bank := S.Cell ⊕ S.Arc
abbrev Slot := Bool × Fin S.d

def n := Fintype.card S.Cell
def a := Fintype.card S.Arc

theorem n_eq : S.n = Fintype.card S.B * (2^S.h * 2^q) := by
  simp [n, Cell, Lane]
theorem a_eq : S.a = S.d * S.n := by
  unfold a Arc; rw [Fintype.card_prod, Fintype.card_fin]; rfl

theorem n_pos : 0 < S.n := Fintype.card_pos
theorem a_pos : 0 < S.a := S.a_eq.symm ▸ Nat.mul_pos S.dpos S.n_pos
end Shape
variable {S : Shape q}
open Rows

/-- Regular graph on a given shape. `step c` follows color c from a cell. -/
structure Grid (S : Shape q) where
  step : Fin S.d → Equiv.Perm S.Cell
  respects : ∀ c, ShiftEq S.Lane (step c)
  diff : ∀ c v, (step c v).1 ≠ v.1

namespace Grid
variable (g : Grid S)

/-! Lane decomposition -/

def base (c : Fin S.d) : Equiv.Perm S.B :=
  rowEquiv (L := S.Lane) (g.step c) (g.respects c)
def offset (c : Fin S.d) (b : S.B) : S.Lane := displ S.Lane (g.step c) b

@[simp] theorem fst_step (c : Fin S.d) (v : S.Cell) :
    (g.step c v).1 = g.base c v.1 := (rowMap_row (g.respects c) v).symm
theorem step_eq (c : Fin S.d) (v : S.Cell) :
    g.step c v = (g.base c v.1, g.offset c v.1 + v.2) :=
  apply_eq (g.respects c) v

@[simp] theorem fst_back (c : Fin S.d) (v : S.Cell) :
    ((g.step c).symm v).1 = (g.base c).symm v.1 :=
  (rowMap_row (g.respects c).symm v).symm

theorem base_diff (c : Fin S.d) (b : S.B) : g.base c b ≠ b := g.diff c (b, 0)


theorem shift_low (c : Fin S.d) : ShiftEq (Binary q) (g.step c) := by
  intro v u
  have h : ∀ v : S.Cell, shift v u = shift v ((0,u) : S.Lane) := by
    intro v
    rcases v with ⟨b,h,r⟩
    change (_, h, _) = (_, h + 0, _)
    rw [add_zero]; rfl
  rw [h, h, g.respects c]

section
variable (f : Fin S.d → Equiv.Perm S.B) (d : Fin S.d → S.B → S.Lane)

def ofBase (hf : ∀ c b, f c b ≠ b) : Grid S where
  step c := {
    toFun := fun v => (f c v.1, d c v.1 + v.2)
    invFun := fun v => ((f c).symm v.1, -d c ((f c).symm v.1) + v.2)
    left_inv := by intro v; simp
    right_inv := by intro v; simp
  }
  respects := by
    intro c v u
    change (_, d c v.1 + (v.2+u)) = (_, (d c v.1 + v.2) + u)
    rw [add_assoc]; rfl
  diff c v := hf c _

variable (hf : ∀ c b, f c b ≠ b)
@[simp] lemma ofBase_step (c : Fin S.d) (v : S.Cell) :
    (ofBase f d hf).step c v = (f c v.1, d c v.1 + v.2) := rfl
@[simp] lemma ofBase_base (c : Fin S.d) :
    (ofBase f d hf).base c = f c := Equiv.ext fun _ => rfl
@[simp] lemma ofBase_offset (c : Fin S.d) (b : S.B) :
    (ofBase f d hf).offset c b = d c b := add_zero _
end

/-! Incidence API -/

def place (i : S.Inc) : S.Cell :=
  if i.1 then g.step i.2.1 i.2.2 else i.2.2

@[simp] lemma place_src (e : S.Arc) : g.place (false,e) = e.2 := rfl
@[simp] lemma place_tgt (e : S.Arc) : g.place (true,e) = g.step e.1 e.2 := rfl

lemma place_ne (e : S.Arc) : g.place (true,e) ≠ g.place (false,e) :=
  mt (congrArg Prod.fst) (g.diff e.1 e.2)

lemma shift_place : ShiftEq (Binary q) g.place := by
  rintro ⟨_ | _,e⟩ u
  · rfl
  · exact g.shift_low e.1 e.2 u

/-- Lookup incidence at vertex. -/
def inc (s : S.Slot) (v : S.Cell) : S.Inc :=
  (s.1, s.2, if s.1 then (g.step s.2).symm v else v)

def slot (i : S.Inc) : S.Slot := (i.1,i.2.1)

@[simp] lemma slot_inc (s : S.Slot) (v : S.Cell) : slot (g.inc s v) = s := rfl

@[simp] lemma place_inc (s : S.Slot) (v : S.Cell) : g.place (g.inc s v) = v := by
  rcases s with ⟨_ | _,c⟩ <;> simp [inc]

@[simp] lemma inc_slot_place (i : S.Inc) : g.inc (slot i) (g.place i) = i := by
  rcases i with ⟨_ | _,c,v⟩ <;> simp [inc, slot]

def slotEquiv : S.Inc ≃ S.Slot × S.Cell where
  toFun i := (slot i, g.place i)
  invFun p := g.inc p.1 p.2
  left_inv := g.inc_slot_place
  right_inv p := by simp

lemma shift_slotEquiv : ShiftEq (Binary q) g.slotEquiv :=
  fun i u => Prod.ext rfl (g.shift_place i u)

lemma shift_inc (s : S.Slot) : ShiftEq (Binary q) (g.inc s) :=
  fun v u => g.shift_slotEquiv.symm (s,v) u

/-- A bank of wires, either local or routed on an arc, has a source
and target like an arc. -/
def endAt (b : Bool) : S.Bank → S.Cell :=
  Sum.elim id (fun e => g.place (b,e))

@[simp] lemma endAt_local (b : Bool) (v : S.Cell) :
    g.endAt b (.inl v) = v := rfl

@[simp] lemma endAt_arc (b : Bool) (e : S.Arc) :
    g.endAt b (.inr e) = g.place (b,e) := rfl

lemma shift_endAt (b : Bool) : ShiftEq (Binary q) (g.endAt b) := by
  rintro (v|e) u
  · rfl
  · exact g.shift_place (b,e) u

end Grid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
