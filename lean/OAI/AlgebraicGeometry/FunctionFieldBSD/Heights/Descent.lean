module

public import Mathlib.GroupTheory.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.RingTheory.Finiteness.Defs

/-! Quadratic Northcott criterion. -/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

variable (h : X →+ Y →+ ℚ) (f : X →+ Y)

def qHt (x : X) : ℚ := h x (f x)

namespace qHt

lemma nsmul (n : ℕ) (x : X) : qHt h f (n • x) = (n : ℚ)^2 * qHt h f x := by
  unfold qHt
  rw [map_nsmul f, map_nsmul h, AddMonoidHom.nsmul_apply, map_nsmul]
  simp only [nsmul_eq_mul]
  ring

lemma sub_le (x y : X) (pos : ∀ a, 0 ≤ qHt h f a) :
    qHt h f (x-y) ≤ 2 * qHt h f x + 2 * qHt h f y := by
  have p := pos (x+y)
  simp only [qHt, map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply] at p ⊢
  linarith

variable {Z : Type*} [AddCommGroup Z]

lemma nonneg_map (g : Z →+ X) (nc : Northcott (fun z => qHt h f (g z))) (z : Z) :
    0 ≤ qHt h f (g z) := by
  obtain ⟨v,-,min⟩ := Northcott.exists_min_image (fun a => qHt h f (g a)) _ Set.univ_nonempty
  refine le_trans ?_ (min z trivial)
  have t := min ((2 : ℕ) • v) trivial
  rw [map_nsmul,nsmul] at t
  norm_num at t
  linarith

lemma of_cofinite (g : Z →+ X) (fin : Finite (X ⧸ g.range))
    (nc : Northcott (fun z => qHt h f (g z))) :
    Northcott (qHt h f) := by
  have pos (x : X) : 0 ≤ qHt h f x := by
    have p : 0 < g.range.index := Nat.card_pos
    obtain ⟨z,hz⟩ := g.range.nsmul_index_mem x
    have t := nonneg_map h f g nc z
    rw [hz,nsmul] at t
    exact nonneg_of_mul_nonneg_right t (pow_pos (by exact_mod_cast p) _)
  constructor
  intro b
  choose y hy using fun c : X ⧸ g.range => QuotientAddGroup.mk_surjective c
  apply (Set.finite_iUnion fun c =>
    (nc.finite_le (2 * b + 2 * qHt h f (y c))).image (fun z => g z + y c)).subset
  intro x hx
  let c : X ⧸ g.range := x
  obtain ⟨z,hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (show (x : X ⧸ g.range) = ↑(y c) from (hy c).symm)
  refine Set.mem_iUnion.mpr ⟨c,z,?_,(eq_sub_iff_add_eq.mp hz)⟩
  dsimp
  rw [hz]
  exact (sub_le h f _ _ pos).trans
      (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) le_rfl)

lemma kernel (nc : Northcott (qHt h f)) (x : X) (hx : h x = 0) :
    IsOfFinAddOrder x := by
  have : Finite h.ker := (nc.finite_le 0).subset (t := (h.ker : Set X)) fun a ha => by
    have e : h a = 0 := ha
    simp [qHt, e]
  exact h.ker.subtype.isOfFinAddOrder (isOfFinAddOrder_of_finite (⟨x,hx⟩ : h.ker))

lemma finite (nc : Northcott (qHt h f))
    (weak : ∃ n : ℕ, 2 ≤ n ∧ Finite (X ⧸ (nsmulAddMonoidHom (α := X) n).range)) :
    Module.Finite ℤ X := by
  let r (x : X) : ℝ := qHt h f x
  have : Northcott r := by
    constructor
    intro b
    obtain ⟨b,hb⟩ := exists_rat_gt b
    exact (nc.finite_le b).subset fun x hx => Rat.cast_le.mp (le_trans hx hb.le)
  obtain ⟨n,hn,fin⟩ := weak
  refine Module.Finite.iff_addGroup_fg.mpr (AddCommGroup.fg_of_descent
    (h := r) (a := 2) (b := (n : ℝ)^2) (c := fun g => 2 * r g) (c₀ := 0)
    (by norm_num) ?_ (AddSubgroup.finiteIndex_iff_finite_quotient.mpr fin) ?_ ?_)
  · have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · intro g x
    have t := sub_le h f (g+x) g (nonneg_map h f (.id X) nc)
    rw [add_sub_cancel_left] at t
    unfold r
    exact_mod_cast t
  · intro x
    simp [r,nsmul]

end qHt
end OAI.AlgebraicGeometry.FunctionFieldBSD
