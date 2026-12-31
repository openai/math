module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Frame.Width
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Basis boxes

A cardinality bound for a finite-box channel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

namespace Frame
variable {O : Type} [CommRing O] {b : Frame O} {n : ℕ}


/-- Zero-based letter box. -/
abbrev Letter (b : Frame O) (n : ℕ) : Type := {x : O // b.InBox n x}

def equiv (b : Frame O) (n : ℕ) : (b.Index → Fin n) ≃ b.Letter n where
  toFun f := ⟨b.coord.symm (fun i => (f i : ℕ)), by
    intro i; simp⟩
  invFun x i := ⟨(b.coord x.val i).toNat, by have := x.property i; omega⟩
  left_inv _ := by funext i; simp
  right_inv x := by
    apply Subtype.ext
    apply b.coord.injective
    funext i
    simp [(x.property i).1]

instance (b : Frame O) (n : ℕ) : Fintype (b.Letter n) := by
  classical
  exact Fintype.ofEquiv _ (b.equiv n)

lemma card_letter (b : Frame O) (n : ℕ) :
    Fintype.card (b.Letter n) = n ^ Fintype.card b.Index := by
  classical
  rw [← Fintype.card_congr (b.equiv n)]
  simp

lemma log_card_letter (b : Frame O) (n : ℕ) :
    Real.log (Fintype.card (b.Letter n)) = Fintype.card b.Index * Real.log n := by
  rw [b.card_letter, Nat.cast_pow, Real.log_pow]

def repeatDigit (b : Frame O) (k : ℤ) : O := b.coord.symm (fun _ => k)
@[simp] lemma coord_repeat (b : Frame O) (k : ℤ) (i) :
    b.coord (b.repeatDigit k) i = k := by simp [repeatDigit]

lemma small_translate (x : O) :
    b.Small (x - b.repeatDigit n) n ↔ b.InBox (2*n+1) x := by
  simp only [Small, InBox, map_sub, Pi.sub_apply, coord_repeat]
  refine forall_congr' fun i => ?_
  norm_cast; rw [abs_le]; omega

lemma Small.toBox {x : O} (h : b.Small x n) : b.InBox (2*n+1) (x + b.repeatDigit n) := by
  rwa [← small_translate, add_sub_cancel_right]

namespace InBox
variable {m : ℕ} {x y : O}

lemma zero (hn : 0 < n) : b.InBox n 0 := fun _ => by simpa

lemma mono (hx : b.InBox n x) (hn : n ≤ m) : b.InBox m x := by
  intro i; have := hx i; omega

lemma add (hx : b.InBox n x) (hy : b.InBox m y) : b.InBox (n+m) (x+y) := by
  intro i; rw [map_add, Pi.add_apply]
  have := hx i; have := hy i; omega

lemma small (hx : b.InBox n x) : b.Small x n := by
  intro i; have := hx i
  norm_cast; rw [abs_le]; omega

end InBox

instance [NeZero n] : Inhabited (b.Letter n) := ⟨⟨0,.zero (NeZero.pos n)⟩⟩

end Frame

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
