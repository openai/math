module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Generate
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Regular
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.PP
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Pull

/-!
# Increments of term lengths over a larger axes set

A degree is defined by varying the widths, so we want regularity of
length as a function of width. Here we prepare the mixed differences
argument. Terms stay natural under walls. For walls on rays independent
modulo base axes, the carrier grids have extra room: we get mono for
a wall and pullback for two transverse walls, even on mixed directions.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor] {W : World T C}
  {s t r : Finset ℕ} {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T}
variable {l : Lane C} {c d q : Carrier C} {f g : Ev C.Arr}
variable {u v : Ev C.Cut}

variable [C.Linear KB] [C.Length] [hW : W.Good]
include hW
variable [T.BasicLaws] [C.Compatible KB] [C.Biexact]

open Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Typing

variable {p q : Wall ℤ}

theorem Term.wall_le (hu : Term W s c u) (h : W.Test s t F A)
    (hp : W.Step t p) (g : W.Room s t (insert p F)) (hn : p ∉ F) :
    len (u t F A) ≤ len (u t F (A+p.wt)) := by
  have on := hu.valid.d_on h hp
  rwₒ [← (hu.valid.mono_d h hp g hn).len_map]
  exact len_mono (hu.wall h hp)

/-- Mixed-wall square in extra room. -/
theorem Carrier.Valid.pull (hc : c.Valid W s) (h : W.Test s t F A)
    (hp : W.Step t p) (hq : W.Step t q)
    (g : W.Room s t (insert p F)) (j : W.Room s t (insert q (insert p F)))
    (hn : p ∉ F) (hm : q ∉ insert p F) :
    let Z := c.grid W t
    IsPullback (Z.d F p A) (Z.d F q A)
      (Z.d F q (A+p.wt)) (Z.d F p (A+q.wt)) :=
  (hc.cuts_room h.above).pull (hc.regular_room h.above).toLaws (W.room_closed ..)
    h.room g j h.valid hp hq hn hm

/-- Mixed-wall inequality on a matrix kernel. -/
theorem Kernel.wall_mixed (hu : Kernel W s c u) (h : W.Test s t F A)
    (hp : W.Step t p) (hq : W.Step t q)
    (g : W.Room s t (insert p F)) (j : W.Room s t (insert q (insert p F)))
    (hn : p ∉ F) (hm : q ∉ insert p F) :
    len (u t F (A+p.wt)) + len (u t F (A+q.wt)) ≤
      len (u t F A) + len (u t F (A+p.wt+q.wt)) := by
  have hc := hu.valid
  have a := h.add_wt hp
  have b := h.add_wt hq
  have x := hc.d_on a hq
  have y := hc.d_on b hp
  refine pull_le (hc.pull h hp hq g j hn hm) (by wt) (by wt) ?_
    (hu.term.wall a hq) (by rw [add_right_comm]; exact hu.term.wall b hp)
  obtain ⟨d, _, hf, e⟩ := hu
  have u₁ := hc.d_on h hp
  have u₂ := hc.d_on h hq
  have v₁ := hf.tgt.d_on h hp
  rw [e a, e b, e h]
  exact (kernel_joint_pre (hf.tgt.pull h hp hq g j hn hm)
    (hf.comm_d h hp) (hf.comm_d h hq) (by wt) (by wt) (by wt)).le


variable {P Q : HMat ℕ}

/-- Monotonicity under generated increments. -/
theorem Term.gen_le (hu : Term W s c u) (h : W.Test s t ∅ A)
    (gp : Generates W.k t (World.rows s) P) :
    len (u t ∅ A) ≤ len (u t ∅ (A+P)) := by
  induction gp generalizing A with
  | zero => rw [add_zero]
  | add a _ e f =>
    rw [← add_assoc]
    exact (e h).trans (f (h.add a.valid))
  | @ray v x r hv hx =>
    let p : Wall ℤ := ⟨v,0,x⟩
    have hp : W.Step t p := ⟨r,trivial,hx.le⟩
    rw [show x • v.sq = p.wt from rfl]
    exact hu.wall_le h hp (by simpa using World.Room.one h.above.sub hp hx hv) (by simp)

namespace Kernel

private theorem diff (hu : Kernel W s c u) (h : W.Test s t ∅ A)
    (hp : W.Step t p) (g : W.Room s t ({p}))
    (gq : Generates W.k t (World.rows s ⊔ p.v.rowSpace) Q) :
    len (u t ∅ (A+p.wt)) - len (u t ∅ A) ≤
      len (u t ∅ (A+Q+p.wt)) - len (u t ∅ (A+Q)) := by
  induction gq generalizing A with
  | zero => rw [add_zero]
  | add a _ e f =>
    rw [← add_assoc A]
    exact (e h).trans (f (h.add a.valid))
  | @ray v x r hv hx =>
    let q : Wall ℤ := ⟨v,0,x⟩
    have hq : W.Step t q := ⟨r,trivial,hx.le⟩
    obtain ⟨j,n⟩ := g.second hq hx hv
    rw [show x • v.sq = q.wt from rfl, add_right_comm A]
    linear_combination hu.wall_mixed h hp hq (by simpa) (by simpa) (by simp) (by simpa using n)

private theorem diff' (hu : Kernel W s c u) (h : W.Test s t ∅ A)
    (gp : Generates W.k t (World.rows s) P) (gq : Rich W.k s t Q) :
    len (u t ∅ (A+Q)) - len (u t ∅ A) ≤
      len (u t ∅ (A+P+Q)) - len (u t ∅ (A+P)) := by
  induction gp generalizing A with
  | zero => rw [add_zero]
  | add a _ e f =>
    rw [← add_assoc A]
    exact (e h).trans (f (h.add a.valid))
  | @ray v x r hv hx =>
    let p : Wall ℤ := ⟨v,0,x⟩
    have hp : W.Step t p := ⟨r,trivial,hx.le⟩
    rw [show x • v.sq = p.wt from rfl, add_right_comm A]
    linear_combination hu.diff h hp (.one h.above.sub hp hx hv) (gq v)

/-- Nonnegative mixed differences for rich increments. -/
theorem rich_mixed (hu : Kernel W s c u) (h : W.Test s t ∅ A)
    (gp : Rich W.k s t P) (gq : Rich W.k s t Q) :
    len (u t ∅ (A+P)) + len (u t ∅ (A+Q)) ≤ len (u t ∅ A) + len (u t ∅ (A+P+Q)) := by
  linear_combination hu.diff' h gp.base gq

end Kernel
end OAI.NumberTheory.BSD.RADCOM.C05.Post
