module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Tack.Fork
public import OAI.NumberTheory.Langlands.GradeDefs
import OAI.NumberTheory.Langlands.EN.Grade

/-!
# Removing a passive factor by grading
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Tack

open Lab EN

variable {k : LabelKit} {a b c ab ac t : Lab k} {G : Geo k}
variable (j : Tack a b ab)

/-- Grade toward the quotient b; return the kernel state. -/
def trim (x : State G ab) : State G a :=
  (grade (push j.swap.gate x)).2

lemma push_swap_merge (x : State G a) (y) :
    push j.swap.gate (j.merge x y) = y ⊗ₑ x := by
  rw [← j.merge_swap, push_merge]

lemma trim_merge (x : State G a) (y) : j.trim (j.merge x y) = x := by
  rw [trim, push_swap_merge, grade_tens]

lemma dist_trim_le (x y : State G ab) : dist (j.trim x) (j.trim y) ≤ dist x y :=
  (dist_grade_snd_le ..).trans_eq (dist_push ..)


lemma Square.trim [Split G] {s : Tack a b ab} {u : Tack ab c t}
    {v : Tack a c ac} {w : Tack ac b t}
    (h : Square s u v w) (x : State G ab) (y : State G c) :
    w.trim (u.merge x y) = v.merge (s.trim x) y := by
  have eq : push w.swap.gate (u.merge x y) =
      push ((Gate.prodUnit b).prod v.gate.symm)
        (push (Gate.shuffle b a k.unit c)
          (push s.swap.gate x ⊗ₑ ((0 : State G k.unit) ⊗ₑ y))) := by
    apply tile_injective w.swap.gate.surjective
    simp only [tile_push, w.swap.gate.symm_apply_apply, tile_merge,tile_tens]
    change _ = tile (fun i => s.gate.symm (v.l (w.l i),w.r i)) x *
      (1 * tile (fun i => v.r (w.l i)) y)
    have f (i) : s.gate.symm (v.l (w.l i),w.r i) = u.l i := by
      rw [← h.one, ← h.two]
      exact s.gate.symm_apply_apply _
    simp only [f, ← h.three, one_mul]
  rw [Tack.trim,eq,grade_push_prod,grade_shuffle,grade_tens]
  rfl

/-- Retain a meter when removing b. -/
abbrev retain (c : Lab k) : Tack (a.prod c) b (ab.prod c) :=
  ⟨((j.swap.gate.prod (Gate.refl c)).trans (Gate.assoc ..)).trans (Gate.swap ..)⟩

lemma square_retain (c : Lab k) :
    Square j (prod ab c) (prod a c) (j.retain c) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

lemma retain_merge (x : State G a) (y : State G b) (z : State G c) :
    (j.retain c).merge (x ⊗ₑ z) y = j.merge x y ⊗ₑ z := by
  simpa only [merge_prod] using ((j.square_retain c).merge x y z).symm

lemma retain_trim [Split G] (x : State G ab) (z : State G c) :
    (j.retain c).trim (x ⊗ₑ z) = j.trim x ⊗ₑ z := by
  simpa only [merge_prod] using (j.square_retain c).trim x z

end OAI.NumberTheory.Langlands.BlochKato.SR.Tack
