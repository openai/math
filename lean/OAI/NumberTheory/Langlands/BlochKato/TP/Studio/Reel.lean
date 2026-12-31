module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Growth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

/-- A row array. -/
abbrev RowSeq (I : ℕ → Type) (A : Type) := ∀ n, I n → A

/-- The germ of a row array. -/
abbrev Rows {epochIndex : Unit} [epoch : Epoch epochIndex] (I : ℕ → Type) (A : Type) :=
  uf.Germ (fun n => I n → A)

-- We make the epoch parameter of these classes instance-implicit also
-- in the projections, aiding inference .

/-- Coordinate structure: injection into germs of arrays. -/
class Reel {epochIndex : Unit} [epoch : Epoch epochIndex]
    (X : Type) (I : outParam (ℕ → Type)) (A : outParam Type) where
  rows [epoch] : X → Rows I A
  rows_injective [epoch] : Function.Injective rows

export Reel (rows rows_injective)

class ReelOrd {epochIndex : Unit} [epoch : Epoch epochIndex]
    (X : Type) (I : ℕ → Type) (A : Type) [Reel X I A] [LE X] [LE A] : Prop where
  rows_le [epoch] {x y : X} : rows x ≤ rows y ↔ x ≤ y

class ReelAdd {epochIndex : Unit} [epoch : Epoch epochIndex]
    (X : Type) (I : ℕ → Type) (A : Type) [Reel X I A]
    [AddCommGroup X] [AddCommGroup A] : Prop where
  rows_add [epoch] (x y : X) : rows (x + y) = rows x + rows y

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {I : ℕ → Type} {A X : Type} [Reel X I A] {x y : X} {f g : RowSeq I A}

/-- Default representatives. -/
def reps (x : X) : RowSeq I A := (rows x).rep

/-- The assertion that `f` represents `x`. -/
def Draw (x : X) (f : RowSeq I A) : Prop := rows x = uf.cls f

lemma draw (x : X) : Draw x (reps x) := (rows x).eq_cls_rep

lemma Draw.rows_eq (h : Draw x f) : rows x = uf.cls f := h

lemma Draw.iff (h : Draw x f) : Draw x g ↔ ∀ᶠ n in uf.f, ∀ i, f n i = g n i := by
  simp only [Draw, h.rows_eq, uf.cls_eq, funext_iff]

lemma draw_iff : Draw x f ↔ ∀ᶠ n in uf.f, ∀ i, reps x n i = f n i :=
  (draw x).iff

lemma Draw.eventually (h : Draw x f) : ∀ᶠ n in uf.f, ∀ i, reps x n i = f n i :=
  draw_iff.mp h

lemma Draw.eq (hx : Draw x f) (hy : Draw y g) :
    x = y ↔ ∀ᶠ n in uf.f, ∀ i, f n i = g n i := by
  simp only [← rows_injective.eq_iff (a := x), hx.rows_eq, hy.rows_eq, uf.cls_eq, funext_iff]

/-- Marker for the `ultra` tactic's row normal form. -/
def reel (_h : Draw x f) : X := x

namespace Slices

@[scoped ultra_rule]
lemma fallback (x : X) : x = reel (draw x) := rfl

@[scoped ultra_rule]
lemma row_eq (hx : Draw x f) : rows (reel hx) = uf.cls f := hx

@[scoped ultra_rule]
lemma draw_iff (hx : Draw x f) : Draw (reel hx) g ↔ ∀ᶠ n in uf.f, ∀ i, f n i = g n i :=
  hx.iff

@[scoped ultra_rule]
lemma eq_iff (hx : Draw x f) (hy : Draw y g) :
    reel hx = reel hy ↔ ∀ᶠ n in uf.f, ∀ i, f n i = g n i := hx.eq hy

end Slices

section
variable [LE X] [LE A] [ReelOrd X I A]

lemma Draw.le (hx : Draw x f) (hy : Draw y g) :
    x ≤ y ↔ ∀ᶠ n in uf.f, ∀ i, f n i ≤ g n i := by
  rw [← ReelOrd.rows_le (I := I) (A := A), hx.rows_eq, hy.rows_eq]
  rfl

namespace Slices
@[scoped ultra_rule]
lemma le_iff (hx : Draw x f) (hy : Draw y g) :
    reel hx ≤ reel hy ↔ ∀ᶠ n in uf.f, ∀ i, f n i ≤ g n i := hx.le hy
end Slices
end

section

variable [AddCommGroup X] [AddCommGroup A] [ReelAdd X I A]

/-- Additive extension. -/
def rowsAdd : X →+ Rows I A :=
  AddMonoidHom.mk' rows ReelAdd.rows_add

@[simp] lemma rowsAdd_apply (x : X) : rowsAdd x = rows x := rfl

lemma draw_zero : Draw (0 : X) (fun _ _ => 0) :=
  map_zero (rowsAdd (X := X))

namespace Draw

lemma add (hx : Draw x f) (hy : Draw y g) :
    Draw (x + y) (fun n i => f n i + g n i) := by
  rw [Draw, ReelAdd.rows_add, hx.rows_eq, hy.rows_eq]
  rfl

lemma neg (hx : Draw x f) : Draw (-x) (fun n i => -f n i) := by
  rw [Draw, ← rowsAdd_apply, map_neg, rowsAdd_apply, hx.rows_eq]; rfl

lemma sub (hx : Draw x f) (hy : Draw y g) :
    Draw (x - y) (fun n i => f n i - g n i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma sum {B : Type*} {x : B → X} {f : B → RowSeq I A} (s : Finset B)
    (h : ∀ b, Draw (x b) (f b)) : Draw (∑ b ∈ s, x b) (fun n i => ∑ b ∈ s, f b n i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using draw_zero
  | @insert b s hb ih => simpa [hb] using (h b).add ih

end Draw

namespace Slices

@[scoped ultra_rule]
lemma reel_add (hx : Draw x f) (hy : Draw y g) : reel hx + reel hy = reel (hx.add hy) := rfl

@[scoped ultra_rule]
lemma reel_zero : (0 : X) = reel draw_zero := rfl

@[scoped ultra_rule]
lemma reel_neg (hx : Draw x f) : -reel hx = reel hx.neg := rfl

@[scoped ultra_rule]
lemma reel_sub (hx : Draw x f) (hy : Draw y g) : reel hx - reel hy = reel (hx.sub hy) := rfl

@[scoped ultra_rule]
lemma reel_sum {B : Type*} {x : B → X} {f : B → RowSeq I A} (s : Finset B)
    (h : ∀ b, Draw (x b) (f b)) : ∑ b ∈ s, reel (h b) = reel (Draw.sum s h) := rfl

end Slices

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
