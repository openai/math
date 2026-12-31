module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Slots

/-!
# Joining arrays along the slot wiring

The join is a bijection whenever the slice lengths add. It is
defined elsewhere as well as a wiring (repeat the first input).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Slot

open Filter

variable {A B : Type*} {n : ℕ}

open Classical in
def read (d : Slice) :
    Slot d.total n → Slot d.lhs n ⊕ Slot d.rhs n :=
  if ok : d.OK n then (combine d ok).symm
  else fun _ => Sum.inl (0, fun _ => false)

def join (d : Slice) (x : Slot d.lhs n → A) (y : Slot d.rhs n → A) (k : Slot d.total n) : A :=
  Sum.elim x y (read d k)

theorem join_map (d : Slice) (f : A → B) (x : Slot d.lhs n → A) (y) :
    (fun k => f (join d x y k)) = join d (fun k => f (x k)) (fun k => f (y k)) := by
  funext k; unfold join; cases read d k <;> rfl

theorem join_pair (d : Slice) (x : Slot d.lhs n → A) (y) (z : Slot d.lhs n → B) (w) :
    join d (fun k => (x k, z k)) (fun k => (y k, w k)) =
      fun k => (join d x y k, join d z w k) := by
  funext k; unfold join; cases read d k <;> rfl

theorem join_ok (d : Slice) (ok : d.OK n) (x : Slot d.lhs n → A) (y k) :
    join d x y (combine d ok k) = Sum.elim x y k := by
  simp [join, read, ok]

def joinEquiv (d : Slice) (ok : d.OK n) :
    (Slot d.lhs n → A) × (Slot d.rhs n → A) ≃ (Slot d.total n → A) where
  toFun p := join d p.1 p.2
  invFun z := (fun k => z (combine d ok (.inl k)), fun k => z (combine d ok (.inr k)))
  left_inv p := by simp [join_ok]
  right_inv z := by
    funext k
    obtain ⟨k,rfl⟩ := (combine d ok).surjective k
    dsimp only
    rw [join_ok]
    cases k <;> rfl

def flipArr (i : Axis) (t : Time) (x : Slot t n → A) (k : Slot t n) : A :=
  x (flip i t n k)

theorem flipArr_half (i : Axis) (t : Time) (ok : (Slice.half i t).OK n)
    (x y : Slot t.half n → A) :
    flipArr i t (join (.half i t) x y) = join (.half i t) y x := by
  funext k
  obtain ⟨k,rfl⟩ := (combine _ ok).surjective k
  rw [flipArr, flip_half, join_ok, join_ok]
  cases k <;> rfl

theorem flipArr_join (i : Axis) (d : Slice) (h : d.axis ≠ some i) :
    ∀ᶠ n in atTop, ∀ (A : Type) (x : Slot d.lhs n → A) y,
      flipArr i d.total (join d x y) = join d (flipArr i _ x) (flipArr i _ y) := by
  filter_upwards [d.eventually_OK, flip_combine i d h] with n ok hc A x y
  funext k
  obtain ⟨k,rfl⟩ := (combine d ok).surjective k
  rw [flipArr, hc, join_ok, join_ok]
  cases k <;> rfl

theorem flipArr_flipArr (i : Axis) (t : Time) (x : Slot t n → A) :
    flipArr i t (flipArr i t x) = x := by
  funext k
  exact congrArg x ((flip i t n).symm_apply_apply k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Slot
