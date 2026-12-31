module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Front
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Construct
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Constructing fronts
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open Offset Filter

variable {P : PrimePlaces R} {s : Spindle R} {r : ℝ}
  {B C D : Box 0.54} {p q : Nat.Primes} {u v w : ℝ}

theorem exists_front (h : s.BoxValid P r) (hp : P.Valid) (hs : s.TailSharp P) :
    ∃ f : Front s, f.Good P r := by
  have ex (B w) :
      ∃ (V : R.Bundle) (l : Bool → (a : ℝ) → Mor (s.tail B (w+a)).obj V.obj),
        (Frame.mk (fun a => s.tail B (w+a)) (fun i a b => s.step B (prime i) (w+a) (w+b))
          V l).Good (places P) ∧
        ∀ v, B.mass < v → R.deg V.obj = R.deg (s.tail B v).obj - r * B.moment * (w-v) := by
    obtain ⟨d,hd⟩ := h.tail_degree B
    have eq : ∀ᶠ a in atTop, R.deg (s.tail B (w+a)).obj =
        d - r * B.moment * w - r * B.moment * a := by
      filter_upwards [large w B.mass] with a ha
      rw [hd _ ha]; ring
    refine (fun hx => ?_) (exists_frame (U := fun a => s.tail B (w+a))
      (s := fun i a b => s.step B (prime i) (w+a) (w+b))
      (cp hp) (hp.coprime trivial trivial Offset.ne.symm) ?_ ?_ ?_ eq)
    · obtain ⟨V,l,hV,hd'⟩ := hx
      refine ⟨V,l,hV,fun v hv => ?_⟩
      rw [hd', hd _ hv]; ring
    · exact (large w B.mass).mono fun a ha b c hb hc i =>
        h.step_tr _ ha (add_le_add_right hb _) (add_le_add_right hc _)
    · exact (large w B.mass).mono fun a ha b c t hb hc he i j =>
        h.step_sq _ _ ha (add_le_add_right hb _) (add_le_add_right hc _) (by linarith only [he])
    · filter_upwards [large_prop w (hs.sharp B (prime false)),
        large_prop w (hs.sharp B (prime true))] with a ha hb b le i
      cases i
      · exact ha _ (add_le_add_right le _)
      · exact hb _ (add_le_add_right le _)
  choose S l h1 h2 using ex
  exact ⟨⟨S,l⟩, h, hp, hs, h1, fun B w {v} => h2 B w v⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
