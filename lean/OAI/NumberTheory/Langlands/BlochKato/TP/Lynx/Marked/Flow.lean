module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Marked.Sticker
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Rates

/-!
# Pricing local wiring

For a represented operator algebra A, the sticker price is monotone under wires.
Here we give the key argument, with a multiplicative cost term for an ancillary array.
This term will be at most one.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price
open Tensor

variable {X I J : Type} {p : Tensor.Price X ℚ} {D : Room k (Set.univ : Set X)}

open scoped Ac

namespace Marked
variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [QLinear C]
variable {x y : X} {w : ℝ} (m : Marked C w D x y) (s : Seal p D)

open Peak
open scoped Classical

variable {R A : Type} [Ring A] [Algebra ℚ A]
variable {F : Table X I} {G : Table X J} {f : I → A} {g : J → A} {δ : ℝ}
  (u : Wire x y F f G g δ R)

-- Use the index set I × R × J. Tensor the input array with a coefficient array
-- (broadcast along J).

private abbrev ancillary := (Format.single (α := R) u.site).prod G.fmt
private abbrev joint := F.fmt.prod (ancillary u)

-- Keep only those (i,r,j) with i selected by j,r. This mask is a rectangle
-- by locality of the menu and pick operations.
private def keep (z : I × R × J) : Prop :=
  z.2.1 ∈ u.menu z.2.2 ∧ z.1 = u.pick z.2.2 z.2.1

private lemma box (z) (h : ∀ t, ∃ z', keep u z' ∧ (joint u).eqAt t z z') :
    keep u z := by
  have hm : z.2.1 ∈ u.menu z.2.2 := by
    obtain ⟨z', hk, e⟩ := h u.site
    rw [u.local_menu _ _ e.2.2, (Format.single_eqAt ..).mp e.2.1 rfl]
    exact hk.1
  refine ⟨hm, F.fmt.sep fun t => ?_⟩
  obtain ⟨z', hk, e⟩ := h t
  apply (F.fmt.equiv t).trans e.1
  rw [hk.2]
  exact (F.fmt.equiv t).symm (u.local_pick _ _ _ _ hm hk.1 t e.2.2
    ((Format.single_eqAt ..).mp e.2.1))

variable {Z : C} (ρ : A →+* Mor Z Z)

/-- After endpoint actions at both sides of each arrow. -/
private def term (z : I × R × J) : Mor Z Z :=
  ρ (u.right z.2.1) ≫ₐ (u.coeff z.2.1 • ρ (f z.1)) ≫ₐ ρ (u.left z.2.1)

variable [Fintype I] [Fintype J] [Fintype R]

omit [Tensor C] [Abel C] [Measured C] in
private lemma formula (j) :
    ρ (g j) = ∑ z : I × R × J, if z.2.2 = j then (if keep u z then term u ρ z else 0) else 0 := by
  simp only [u.signal j, map_sum, map_rat_smul, map_mul]
  simp [Fintype.sum_prod_type_right, keep, ite_and, term]
  rfl

public lemma wire_le_mul :
    m.sticker s G.fmt (fun j => ρ (g j)) ≤
      m.sticker s F.fmt (fun i => ρ (f i)) *
      wexp (p.eval ((Format.single u.site).prod G.fmt) (fun z => u.coeff z.1)) := by
  rw [← m.product]
  -- Merge, mask, endpoint actions; read backwards.
  refine le_trans (m.merge s (F := joint u) (fun z => z.2.2)
    (fun _ _ _ e => e.2.2) (formula u ρ)) ?_
  refine le_trans (m.mask s _ _ _ (box u)) ?_
  unfold term
  refine le_trans (m.pre s _ _ _ ?right) ?_
  case right =>
    intro z z' e
    by_cases h : u.site = y
    · rw [(Format.single_eqAt ..).mp e.2.1 h.symm]
    · rw [u.right_one h, u.right_one h]
  refine m.post s _ _ _ ?_
  intro z z' e
  by_cases h : u.site = x
  · rw [(Format.single_eqAt ..).mp e.2.1 h.symm]
  · rw [u.left_one h, u.left_one h]

end Marked
end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
