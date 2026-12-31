module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam.Separate
public import Mathlib.Tactic.Abel

/-!
# Light: marked kernel transport

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Beam

variable {P D C L : Type} [AddCommGroup P] [Lattice P] [AddCommGroup C]
  [CompleteLattice L]
variable {l : Beam P D C L} {A B : P} {d : C} {F : D}

variable {e : C} {H : P}

namespace Valid
variable (hl : l.Valid)
include hl

-- Plus versions.
theorem u_add (d) (A) : l.u (d+l.x A) = l.u d + l.mass A :=
  sub_eq_iff_eq_add.mp ((hl.u_x _ A).symm.trans (congrArg l.u (add_sub_cancel_right d _)))

theorem v_add (d) (A) : l.v (d+l.x A) = l.v d := by
  simpa using (hl.v_x (d+l.x A) A).symm

theorem f_add (d) (A) : l.f (d+l.x A) = l.f d := by
  simpa using (hl.f_x (d+l.x A) A).symm

theorem v_add_y (d) (A) : l.v (d+l.y A) = l.v d + l.mass A := hl.swap.u_add ..
theorem u_add_y (d) (A) : l.u (d+l.y A) = l.u d := hl.swap.v_add ..
theorem f_add_y (d) (A) : l.f (d+l.y A) = l.f d := hl.swap.f_add ..

theorem grow (ha : 0 ≤ A) (d) : l.w d ≤ l.w (d+l.x A) := by
  simpa using hl.shrink ha (d+l.x A)

theorem grow_y (ha : 0 ≤ A) (d) : l.w d ≤ l.w (d+l.y A) := hl.swap.grow ha d

theorem marked_grow (g : l.Good F) (hb : 0 ≤ B) (d) :
    l.marked F A d ≤ l.marked F A (d+l.x B) := by
  simpa using hl.marked_x g A hb (d+l.x B)

theorem marked_grow_y (g : l.Good F) (hb : 0 ≤ B) (d) :
    l.marked F A d ≤ l.marked F A (d+l.y B) := by
  simpa using hl.marked_y g A hb (d+l.y B)

variable [IsModularLattice L]

theorem stable_add (g : l.Good F) (hh : A ⊓ H = 0) (h : l.Apart F A B)
    (t : l.High F (d-l.x A)) : l.Stable F A d (d+l.x H+l.y B) := by
  have tx : l.High F (d+l.x H-l.x H-l.x A) := by rwa [add_sub_cancel_right]
  have sx := hl.stable_x g hh tx
  rw [add_sub_cancel_right] at sx
  rw [sub_right_comm] at tx
  have sy := hl.stable_y (d:=d+l.x H+l.y B) g (posL hh) h
  rw [add_sub_cancel_right] at sy
  exact sx.trans (sy (hl.high_x (posR hh) tx))

/-- Transport while raising base (even paid at mark). -/
theorem transport (g : l.Good F) (hh : A ⊓ H = 0) (h : l.Apart F A B)
    (t : l.High F (e-l.x A)) (i : l.w d ≤ l.w e)
    (j : ∀ c, l.marked F A (d+c) ≤ l.marked F A (e+c)) :
    l.w d ⊓ l.marked F A (d+l.x H+l.y B) ≤ l.marked F A e := by
  rw [←(hl.stable_add g hh h t).reflects,add_assoc,add_assoc]
  exact inf_le_inf i (j _)


end Valid
end Beam
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
