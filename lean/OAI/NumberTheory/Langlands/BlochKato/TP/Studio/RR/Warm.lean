module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Cavity
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Kinetic
import Mathlib.Tactic.Linarith

/-!
Positive use of Kinetic: upper bound after quotient by augmented faces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR


variable {P : Type*} [AddCommGroup P]
  {e : Chair} {D S C B : Box P} {x y z : P}

def grid (e : Chair) (C : Box P) (x y : P) :=
  e.pack C (C e.i + x) (C e.j + y)

theorem grid_i (e : Chair) (C : Box P) (x y) : grid e C x y e.i = C e.i + x := pack_i ..
theorem grid_j (e : Chair) (C : Box P) (x y) : grid e C x y e.j = C e.j + y := pack_j ..
theorem grid_out : Out e (grid e C x y) C := out_pack

theorem grid_switchL :
    put (grid e C x y) e.i (C e.i+z) = grid e C z y := pack_puti ..
theorem grid_switchR :
    put (grid e C x y) e.j (C e.j+z) = grid e C x z := pack_putj ..

theorem cut_put (C : Box P) (i z) : cut C i z = put C i (C i-z) := by
  rw [put,sub_sub_cancel]

theorem grid_cutL (e : Chair) (C : Box P) (x y z) :
    cut (grid e C (x+z) y) e.i z = grid e C x y := by
  rw [cut_put,grid_i, ← add_assoc, add_sub_cancel_right, grid_switchL]
theorem grid_cutR (e : Chair) (C : Box P) (x y z) :
    cut (grid e C x (y+z)) e.j z = grid e C x y := by
  rw [cut_put,grid_j, ← add_assoc, add_sub_cancel_right, grid_switchR]

variable [Fuel P] {t : Weight}

theorem grid_wL (t : Weight) (e : Chair) (C : Box P) (x y) :
    (t.atBox (grid e C x y)).w e.i = (t.atBox C).w e.i + mass x := by
  rw [Weight.atBox_w, Weight.atBox_w, grid_i, map_add, add_assoc]
theorem grid_wR (t : Weight) (e : Chair) (C : Box P) (x y) :
    (t.atBox (grid e C x y)).w e.j = (t.atBox C).w e.j + mass y := by
  rw [Weight.atBox_w, Weight.atBox_w, grid_j, map_add, add_assoc]

theorem grid_vol (oc : Out e C S)
    (i : 0 ≤ (t.atBox C).w e.i + mass x) (j : 0 ≤ (t.atBox C).w e.j + mass y) :
    (t.atBox (grid e C x y)).vol =
      ((t.atBox C).w e.i + mass x) * ((t.atBox C).w e.j + mass y) * (t.atBox S).coeff e.list := by
  rw [Weight.vol_two _ e.ne,grid_wL,grid_wR,max_eq_left i,max_eq_left j,
    ← t.atBox_congr ((grid_out (x:=x) (y:=y)).trans oc)]
  rfl

variable [Lattice P] [Banks P]

/-- Thin or left bounded meeting two cuts. -/
def Tagged (e : Chair) (D : Box P) (test : P → P → Prop) (B : Box P) :=
  Thin e D B ∨ ∃ x y, Left x ∧ Left y ∧ test x y ∧
    bank false (B e.i) ≤ bank false (D e.i) + x ∧
    bank false (B e.j) ≤ bank false (D e.j) + y

def Base (e : Chair) (D C : Box P) :=
  ∀ k ∈ e.list, Side true (C k - D k)

theorem Base.left (h : Base e D C) {k} (hk : k ∈ e.list) :
    bank false (C k) = bank false (D k) := by
  have m : bank false (C k - D k) = 0 := (h k hk).other
  rwa [map_sub,sub_eq_zero] at m

def Level (t : Weight) (e : Chair) (C : Box P) :=
  ∀ k ∈ e.list, (t.atBox C).w k = 0

private theorem get_right (t : Weight) (D : Box P) (k)
    (nn : 0 ≤ debt t k (D k)) :
    ∃ p, Side true (p - D k) ∧ t.w k + mass p = 0 := by
  obtain ⟨p,h,e⟩ := get_side (P := P) true nn
  exact ⟨D k+p,by rwa [add_sub_cancel_left],by rw [map_add,e,debt]; abel⟩

theorem get_level (low : Low t e D) (S) :
    ∃ C, Out e C S ∧ Base e D C ∧ Level t e C := by
  obtain ⟨x,a,h⟩ := get_right _ _ _ (low _ e.hi)
  obtain ⟨y,b,k⟩ := get_right _ _ _ (low _ e.hj)
  refine ⟨e.pack S x y, out_pack, fun l hl => ?_, fun l hl => ?_⟩
  · rcases Chair.cases hl with rfl|rfl
    · rwa [pack_i]
    · rwa [pack_j]
  · rw [Weight.atBox_w]
    rcases Chair.cases hl with rfl|rfl
    · rwa [pack_i]
    · rwa [pack_j]

variable [IsOrderedAddMonoid P]

theorem Base.wide (h : Base e D C) {k} (hk : k ∈ e.list) (nn : 0 ≤ (t.atBox C).w k)
    (lx : Left x) (d : debt t k (D k) ≤ mass x) :
    Wide t k (D k) (C k+x) := by
  have r := h k hk
  refine ⟨(sub_nonneg.mp r.nn).trans (le_add_of_nonneg_right lx.nn), fun s => ?_⟩
  rw [add_comm (C k), add_sub_assoc]
  cases s
  · rwa [bank_add_first lx r]
  · rw [bank_add_second lx r,debt,map_sub]
    rw [Weight.atBox_w] at nn; linarith

theorem Base.grid_wide (h : Base e D C) (ni : 0 ≤ (t.atBox C).w e.i)
    (nj : 0 ≤ (t.atBox C).w e.j)
    (lx : Left x) (ly : Left y)
    (a : debt t e.i (D e.i) ≤ mass x) (b : debt t e.j (D e.j) ≤ mass y) :
    Wide2 t e D (grid e C x y) := by
  intro k hk
  rcases Chair.cases hk with rfl|rfl
  · rw [grid_i]; exact h.wide e.hi ni lx a
  rw [grid_j]; exact h.wide e.hj nj ly b

open Pebble

namespace Rect

variable [Flowing P] {E : Point} {A F : Type}
    [AddCommGroup A] [Module E.R A] [AddCommGroup F] [Module E.R F]
    [Clear E A] [Clear E F]
    {W : Box P → Pebble E A} {f : A →ₗ[E.R] F}
    (h : Rect t W)

include h

omit [Banks P] in
theorem joinL (ni : 0 ≤ (t.atBox C).w e.i) (d : Apart x z) :
    W (grid e C (x+z) y) = W (grid e C x y) ⊔ W (grid e C z y) := by
  have u := h.crt (B := grid e C (x+z) y) (i := e.i)
    d.symm (by rw [grid_wL,map_add]; linarith)
  rw [grid_cutL,add_comm x z,grid_cutL,add_comm z x] at u
  exact u.symm

omit [Banks P] in
theorem joinR (nj : 0 ≤ (t.atBox C).w e.j) (d : Apart y z) :
    W (grid e C x (y+z)) = W (grid e C x y) ⊔ W (grid e C x z) := by
  have u := h.crt (B := grid e C x (y+z)) (i := e.j)
    d.symm (by rw [grid_wR,map_add]; linarith)
  rw [grid_cutR,add_comm y z,grid_cutR,add_comm z y] at u
  exact u.symm

theorem warm {a b : ℝ} {test : P → P → Prop}
    (fa : Fires test a) (fb : Fires (Function.swap test) b)
    (low : Low t e D)
    (zero : ∀ U, Out e U S → Tagged e D test U → send f (W U) = ⊥)
    (out : Out e B S) :
    rk (send f (W B)) ≤ max (debt t e.i (D e.i)-a) 0 * max (debt t e.j (D e.j)-b) 0 *
      (t.atBox S).coeff e.list := by
  obtain ⟨C,oc,base,l⟩ := get_level low S
  have ni := (l _ e.hi).ge
  have nj := (l _ e.hj).ge
  let g x y := send f (W (grid e C x y))
  have kills : Kills W f e D S := fun o u => zero _ o (.inl u)
  have k : Kinetic test (debt t e.i (D e.i)) (debt t e.j (D e.j))
      ((t.atBox S).coeff e.list) g rk := by
    unfold g
    constructor
    · exact rk_mono
    · intro x y z _ _ _ d
      rw [h.joinL ni d, send_sup]
    · intro x y z _ _ _ d
      rw [h.joinR nj d, send_sup]
      exact ⟨rfl, (le_add_of_nonneg_right (rk_nn _)).trans_eq (rk_sup_add_rk_inf ..)⟩
    · intro x y z _ _ lz fit
      rw [← grid_switchL (x := x) (z := z)]
      exact h.reduce kills e.hi (grid_out.trans oc) (base.wide e.hi ni lz fit)
    · intro x y z _ _ lz fit
      rw [← grid_switchR (y := y) (z := z)]
      exact h.reduce kills e.hj (grid_out.trans oc) (base.wide e.hj nj lz fit)
    · intro x y lx ly
      apply (send_rk_le ..).trans
      rw [h.len,grid_vol oc (add_nonneg ni (money lx.nn)) (add_nonneg nj (money ly.nn)),
        l _ e.hi,l _ e.hj,zero_add,zero_add]
    · intro x y _ _ lx ly _ _ xy
      apply le_trans _ bot_le
      exact (zero _ (grid_out.trans oc) (.inr ⟨x,y,lx,ly,xy,
        by rw [grid_i,map_add,base.left e.hi,lx.own],
        by rw [grid_j,map_add,base.left e.hj,ly.own]⟩)).le
  obtain ⟨x,lx,ex⟩ := get_side (P := P) false (low _ e.hi)
  obtain ⟨y,ly,ey⟩ := get_side (P := P) false (low _ e.hj)
  exact (rk_mono (h.onto kills (base.grid_wide ni nj lx ly ex.ge ey.ge)
    (grid_out.trans oc) out)).trans (k.bound fa fb lx ly)

end Rect
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
