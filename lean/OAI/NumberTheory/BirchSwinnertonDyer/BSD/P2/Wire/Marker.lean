module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reference

/-!
# Reading the reference law

Combine pin depths with a family of jet flags at a top on a wire.
Invalid pin markers read zero, as for the literal section model.
`Wire.Displays` means reading yields the reference law (times the factor).
The reference function itself uses *normalised* lengths; the wire may
be scaled by a factor r (e.g. product of the widths).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire
open _root_.CategoryTheory CategoryTheory SharedCat

universe v u

variable {ι κ : Type}
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
variable (W : Wire C) (P : ι → Pencil) (p : Pole)
variable (j : ∀ i, (P i).Point → Score (Subobject (W.obj p)))

open Classical in
def mark : Marker P → Score (Subobject (W.obj p))
  | .pin d => if d.IsPin ∧ 0 < d then W.depth p d else 0
  | .jet i x => j i x

@[simp] lemma mark_jet (i x) : W.mark P p j (.jet i x) = j i x := rfl

lemma mark_pin_of_neg {d} (h : ¬(d.IsPin ∧ 0 < d)) : W.mark P p j (.pin d) = 0 := by
  rw [mark, _root_.ite_eq_right h]

@[simp] lemma mark_pin {d : Pole} (hd : d.IsPin) :
    W.mark P p j (.pin d) = W.depth p d := by
  rw [mark]
  split
  · rfl
  · rename_i h; exact (W.depth_of_not_pos _ (fun h' => h ⟨hd,h'⟩)).symm

lemma mark_bounded (hj : ∀ i x, (j i x).Bounded) (m) : (W.mark P p j m).Bounded := by
  cases m with
  | pin d =>
    rw [mark]
    split
    · exact W.depth_bounded ..
    · exact .zero
  | jet i x => exact hj ..

lemma mark_map {Q : κ → Pencil} (f : κ → ι) (h : ∀ i, Q i = P (f i)) (m) :
    W.mark P p j (m.map f h) =
      W.mark Q p (fun i x => j (f i) (h i ▸ x)) m := by
  cases m <;> rfl

/-- Reading yields the reference law (up to scale r). -/
def Displays (u : Factorial) (a : ι → ℚ) (r : ℝ) : Prop :=
  ∀ (e : Term (Marker P)) t, size ((e.eval (W.mark P p j)).level t) =
    r * reference u P a p.width e t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire
