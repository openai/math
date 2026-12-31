module

public import Mathlib.Tactic.Ring

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam.Basic

/-!
# Light: unary splitting

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Beam

variable {P D C L : Type} [AddCommGroup P] [Lattice P] [AddCommGroup C]
  [CompleteLattice L]
variable {l : Beam P D C L} {A B : P} {d : C} {F : D}

namespace Valid
variable (hl : l.Valid)
include hl

theorem w_sup (h : A ⊓ B = 0) (t : 0 ≤ l.u (d - l.x A - l.x B)) :
    l.w (d - l.x A) ⊔ l.w (d - l.x B) = l.w d := by
  apply hl.eq (hl.small_sup (hl.small_w _) (hl.small_w _)) (hl.small_w d)
    (sup_le (hl.shrink (posL h) _) (hl.shrink (posR h) _))
  have hu := hl.valuation (hl.small_w (d-l.x A)) (hl.small_w (d-l.x B))
  rw [hl.meet h] at hu
  rw [hl.len_w, eq_sub_of_add_eq hu]
  simp only [hl.u_x] at t
  have hA := hl.mass_nonneg (posL h)
  have hB := hl.mass_nonneg (posR h)
  simp only [hl.len_w,hl.u_x,hl.v_x,hl.f_x]
  rw [max_eq_left t,max_eq_left (by linarith : 0 ≤ l.u d - l.mass A),
    max_eq_left (by linarith : 0 ≤ l.u d - l.mass B),max_eq_left (by linarith : 0 ≤ l.u d)]
  exact le_of_eq (by ring)

theorem z_sup (g : l.Good F) (h : A ⊓ B = 0) (t : l.High F (d - l.x A - l.x B)) :
    l.z F (d - l.x A) ⊔ l.z F (d - l.x B) = l.z F d := by
  apply hl.eq (hl.small_sup (hl.small_z g _) (hl.small_z g _)) (hl.small_z g d)
    (sup_le (hl.z_down g (posL h) _) (hl.z_down g (posR h) _))
  have hu := hl.valuation (hl.small_z g (d-l.x A)) (hl.small_z g (d-l.x B))
  have ht : l.z F (d-l.x A) ⊓ l.z F (d-l.x B) = l.z F (d-l.x A-l.x B) := by
    rw [←hl.pull g (posR h) (d-l.x A), ←hl.meet h, ←hl.pull g (posL h), ←hl.pull g (posR h)]
    rw [inf_inf_inf_comm, inf_idem, ← inf_assoc, inf_eq_left.mpr inf_le_left]
  rw [ht] at hu
  have ta := hl.high_x (posR h) t
  have tb := hl.high_x (d:=d-l.x B) (posL h) (by rwa [sub_right_comm])
  rw [eq_sub_of_add_eq hu, hl.len_z g t, hl.len_z g ta, hl.len_z g tb,
    hl.len_z g (hl.high_x (posL h) ta)]
  simp only [hl.u_x,hl.v_x,hl.f_x]
  exact le_of_eq (by ring)

theorem small_marked (g : l.Good F) (A d) : l.Small (l.marked F A d) :=
  hl.small_sup (hl.small_z g _) (hl.small_w _)

theorem marked_le (g : l.Good F) (ha : 0 ≤ A) (d) : l.marked F A d ≤ l.w d :=
  sup_le (hl.z_le g d) (hl.shrink ha d)

theorem marked_len (g : l.Good F) (ha : 0 ≤ A) (t : l.High F (d - l.x A)) :
    l.len (l.w d) - l.len (l.marked F A d) = l.mass A * l.ν F * l.f d := by
  have h := hl.valuation (hl.small_z g d) (hl.small_w (d - l.x A))
  rw [inf_comm, hl.pull g ha] at h
  have t' := hl.high_x ha t
  rw [marked, eq_sub_of_add_eq h, hl.len_z g t, hl.len_z g t',
    hl.len_w' t.nonneg.1 t.nonneg.2, hl.len_w' t'.nonneg.1 t'.nonneg.2,
    hl.u_x,hl.v_x,hl.f_x]
  ring

theorem marked_x (g : l.Good F) (A) (hb : 0 ≤ B) (d) :
    l.marked F A (d - l.x B) ≤ l.marked F A d :=
  sup_le_sup (hl.z_down g hb d) (by rw [sub_right_comm]; exact hl.shrink hb _)

theorem marked_y (g : l.Good F) (A) (hb : 0 ≤ B) (d) :
    l.marked F A (d - l.y B) ≤ l.marked F A d :=
  sup_le_sup (hl.swap.z_down g hb d) (by rw [sub_right_comm]; exact hl.swap.shrink hb _)

end Valid

/-- Increasing rectangle cost induces bijection on marked slots (as identities of kernels). -/
structure Stable (l : Beam P D C L) (F : D) (A : P) (c d : C) : Prop where
  fill : l.w c ⊔ l.marked F A d = l.w d
  reflects : l.w c ⊓ l.marked F A d = l.marked F A c

omit [Lattice P] in
theorem Stable.trans {c e : C} (h : l.Stable F A c d) (i : l.Stable F A d e) :
    l.Stable F A c e where
  fill := by
    rw [← i.fill,← h.fill, sup_assoc,
      sup_eq_right.mpr ((i.reflects.ge).trans inf_le_right)]
  reflects := by
    rw [← h.reflects,← i.reflects,← inf_assoc,
      inf_eq_left.mpr ((show l.w c ≤ _ from le_sup_left).trans h.fill.le)]

namespace Valid
variable (hl : l.Valid)
include hl

theorem stable {c : C} (g : l.Good F) (ha : 0 ≤ A)
    (tc : l.High F (c - l.x A)) (td : l.High F (d - l.x A)) (hf : l.f c = l.f d)
    (mono : l.marked F A c ≤ l.marked F A d)
    (fill : l.w c ⊔ l.marked F A d = l.w d) : l.Stable F A c d := by
  refine ⟨fill, Eq.symm ?_⟩
  apply hl.eq (hl.small_marked g A c) (hl.small_inf (hl.small_w c) (hl.small_marked g A d))
    (le_inf (hl.marked_le g ha c) mono)
  have h := hl.valuation (hl.small_w c) (hl.small_marked g A d)
  have i := hl.marked_len g ha tc
  rw [fill] at h
  rw [hf] at i
  linarith only [hl.marked_len g ha td,h,i]

theorem stable_x (g : l.Good F) (h : A ⊓ B = 0)
    (t : l.High F (d - l.x B - l.x A)) : l.Stable F A (d - l.x B) d := by
  have ha := posL h
  have hb := posR h
  have ts := t
  rw [sub_right_comm] at ts
  apply hl.stable g ha t (hl.high_x hb ts) (hl.f_x d B) (hl.marked_x g A hb d)
  rw [marked,sup_comm, sup_assoc, hl.w_sup h ts.nonneg.1, sup_eq_right.mpr (hl.z_le g d)]

/-- CRT in the seam sections along disjoint x-decreases: meet. -/
theorem seam_inf (g : l.Good F) (h : A ⊓ B = 0) (t : l.High F (d - l.x B - l.x A)) :
    l.w (d - l.x B) ⊓ (l.z F d ⊔ l.w (d - l.x A)) =
      l.z F (d - l.x B) ⊔ l.w (d - l.x B - l.x A) :=
  (hl.stable_x g h t).reflects

end Valid
end Beam
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
