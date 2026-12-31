module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.BoardTensor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.ScriptPoles
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ScalarPres
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.PigmentAF
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Board column laws via slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED Poles
open scoped Scalar

variable {α P V : Type} [AddCommGroup P] [Lattice P]
variable {C : Ac.{0}} [Abel C]

private theorem shadow_rep {Y : C} (γ : Pigment V Y) (l : Lens V)
    (hs : l.shadow (γ l) = ⊤) (x : El Y) :
    ∃ y : Bool → l.Index → El Y, (∀ j, γ.col l (y j)) ∧ (∑ j, y j (.inl j)) = x := by
  have hx : x ∈ l.shadow (γ l) := hs.symm ▸ (show x ∈ (⊤ : Sb Y) from trivial)
  rw [Lens.shadow, Sb.mem_sup] at hx
  simp only [Mor.mem_push] at hx
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, he⟩ := hx
  let a : Bool → _ | false => u | true => v
  refine ⟨fun j i => bipro.proj (fun _ => Y) i (a j), fun j => ?_, ?_⟩
  · rw [Pigment.col, bipro.tuple_eta]
    cases j
    · exact hu
    · exact hv
  · rw [Fintype.sum_bool, add_comm]
    exact he

namespace Board

open CategoryTheory.Langlands

variable (b : Board C α P V)

abbrev dye (k : α) (p : α → P) : Pigment V (b.grid.obj p) := fun l => b.lane k l p

def DyeInc : Prop :=
  ∀ k {p q} (h : p ≤ q), (b.dye k q).pull (b.grid.inc h) = b.dye k p

variable [Module ℝ P] [Poles P]

private theorem price [Finite α] [DecidableEq α]
    (p : α → P) (k : α) (s : ℝ) :
    vol (p - axial k (strip s)) =
      max (width (p k) - s) 0 * vol (Function.update p k (H P)) := by
  cases nonempty_fintype α
  rw [vol_split _ k, vol_split _ k]
  rw [Pi.sub_apply, axial_self, map_sub, width_strip, Function.update_self, width_H,
    max_eq_left zero_le_one, one_mul]
  refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
  have h := (Finset.mem_erase.mp hi).1
  rw [Function.update_of_ne h, Pi.sub_apply, axial_of_ne h, sub_zero]

variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]
variable [Scalar C] [Measured C] [Tensor C] [TensorMeasured C] [TensorScalar C]
variable {b} {m : α → Panel C P V} {h : V → ℝ}

theorem Peel.good (hp : b.Peel m) (hm : ∀ k, (m k).Valid h) (hr : b.grid.Rect)
    [DecidableEq α] (k : α) (p : α → P) :
    (b.dye k p).Good h (width (p k)) (vol (Function.update p k (H P))) := by
  obtain ⟨S, v, hv⟩ := hp k p
  have hsize := (len C).iso (v.frame (H P))
  rw [(tRight_scales S).len_mul, (hm k).size, width_H, max_eq_left zero_le_one,
    mul_one, hr.length] at hsize
  have hcol := ((hm k).good (p k)).colVia (tRight S) (v.frame _) (tRight_scales _)
    (Scalar.pres_tRight _)
  have hv' (x) :
      (fun l => (tRight S).colVia (v.frame x) ((m k).ink x l)) =
        b.dye k (Function.update p k x) := funext (hv x)
  rw [hv', one_mul, hsize, Function.update_eq_self] at hcol
  exact hcol

theorem Peel.valid [Finite α] (hp : b.Peel m) (hm : ∀ k, (m k).Valid h) (hr : b.grid.Rect)
    (hi : b.DyeInc) : b.Valid h := by
  classical
  exact
    { rect := hr
      col_inc := by
        intro k l hl p q h x
        have he := (b.dye k q).pull_col (b.grid.inc h) l x
        rw [hi] at he
        exact he.symm
      rank := by
        intro k l hl p
        rw [price]
        exact (hp.good hm hr k p).rank l hl
      detect := fun k l hl p => (hp.good hm hr k p).detect l hl
      trace := fun k l hl p hd => shadow_rep (b.dye k p) l ((hp.good hm hr k p).span l hl hd)
      vanish := fun k p => (hp.good hm hr k p).vanish
      hit := by intro k p _ _ _ ls hs l; exact (hp.good hm hr k p).hit ls l hs }

end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
