module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tri
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.TidyMeet
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Subgroup.Order

/-!
# Length scaling inherited by triangles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace RadAux

variable {E : Point} {M N : Type} [AddCommGroup M] [Module E.R M]
variable [AddCommGroup N] [Module E.R N]

theorem compact_tri (s : E.Stone M) {X Y : ℝ → AddSubgroup M}
    (hx : ∀ i, E.Compact (X i : Set M)) (hy : ∀ i, E.Compact (Y i : Set M)) (t : ℝ) :
    E.Compact (↑(tri X Y t) : Set M) :=
  s.inter (s.inter (hx _) (hy _))
    (s.compact_iInf_add fun i => s.compact_iInf_add fun j =>
      s.compact_iInf_add fun _ => s.compact_iInf_add fun _ =>
        s.compact_iInf_add fun _ => s.compact_sup_add (hx i) (hy j))

structure Chain (E : Point) [Module E.R M] (X : ℝ → AddSubgroup M) : Prop where
  tidy (i) : E.Tidy (X i)
  anti : Antitone X

variable {X Y : ℝ → AddSubgroup M} {X' Y' : ℝ → AddSubgroup N}
variable {a b t : ℝ}

theorem Chain.tri_tidy (hx : Chain E X) (hy : Chain E Y) (t : ℝ) :
    E.Tidy (tri X Y t) :=
  (hx.tidy 0).of_le tri_le_left (compact_tri (hx.tidy 0).stone
    (fun i => (hx.tidy i).compact) (fun i => (hy.tidy i).compact) t)

structure Scale (E : Point) [Module E.R M] [Module E.R N] (a b : ℝ)
    (A : AddSubgroup M) (B : AddSubgroup N) : Prop where
  left : E.Tidy A
  right : E.Tidy B
  eq : a * E.dime A = b * E.dime B

theorem Scale.sup {A C : AddSubgroup M} {B D : AddSubgroup N}
    (h : Scale E a b A B) (k : Scale E a b C D)
    (l : Scale E a b (A ⊓ C) (B ⊓ D)) :
    Scale E a b (A ⊔ C) (B ⊔ D) where
  left := h.left.sup k.left
  right := h.right.sup k.right
  eq := by
    linear_combination a * (h.left.valuation k.left) - b * (h.right.valuation k.right)
      + h.eq + k.eq - l.eq

private theorem limit_le {ι : Type} [Nonempty ι] {f : ι → AddSubgroup N} {C : AddSubgroup N}
    (hf : ∀ i, E.Tidy (f i)) (m : Directed (· ≥ ·) f)
    (hc : E.Tidy C) (le : (⨅ i, f i) ≤ C)
    (hb : 0 ≤ b) (g : ∀ i, a ≤ b * E.dime (f i)) : a ≤ b * E.dime C := by
  rcases hb.eq_or_lt with k|k
  · obtain ⟨i⟩ : Nonempty ι := inferInstance
    simpa [← k] using g i
  apply (div_le_iff₀' k).mp
  exact (Point.le_dime_iInf hf m fun i => (div_le_iff₀' k).mpr (g i)).trans (hc.dime_le le)

variable (hx : Chain E X) (hy : Chain E Y)
  (hx' : Chain E X') (hy' : Chain E Y')
  (ha : 0 ≤ a) (hb : 0 ≤ b)
  (h : ∀ i j, a * E.dime (X i ⊓ Y j) = b * E.dime (X' i ⊓ Y' j))

include hx hy hx' hy' ha hb h

private theorem slack {u} (hu : u < t) :
    a * E.dime (tri X Y t) ≤ b * E.dime (tri X' Y' u) := by
  obtain ⟨c,d,p,h₁,_,_,h₂⟩ := tri_sandwich (Scale E a b) Scale.sup
    hx.anti hy.anti hx'.anti hy'.anti
    (fun i j _ _ => ⟨(hx.tidy i).inf (hy.tidy j), (hx'.tidy i).inf (hy'.tidy j), h i j⟩) hu
  refine (mul_le_mul_of_nonneg_left (p.left.dime_le h₁) ha).trans (p.eq.le.trans ?_)
  exact mul_le_mul_of_nonneg_left ((hx'.tri_tidy hy' u).dime_le h₂) hb

private theorem le_scale :
    a * E.dime (tri X Y t) ≤ b * E.dime (tri X' Y' t) := by
  let f (u : Set.Iio t) := tri X' Y' u.val
  have m : Antitone f := fun _ _ e => antitone_tri _ _ e
  have le : (⨅ u, f u) ≤ tri X' Y' t :=
    le_tri_of_slack fun u e => iInf_le f ⟨u,e⟩
  exact limit_le (f := f) (fun u => hx'.tri_tidy hy' u.val) m.directed_ge
    (hx'.tri_tidy hy' t) le hb fun u => slack hx hy hx' hy' ha hb h u.prop

theorem scale_tri :
    a * E.dime (tri X Y t) = b * E.dime (tri X' Y' t) :=
  le_antisymm (le_scale hx hy hx' hy' ha hb h)
    (le_scale hx' hy' hx hy hb ha fun i j => (h i j).symm)

end RadAux
end OAI.NumberTheory.Langlands.BlochKato.TP
