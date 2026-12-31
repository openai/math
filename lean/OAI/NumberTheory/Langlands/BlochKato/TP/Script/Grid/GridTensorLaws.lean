module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridView
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridMeet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.ScriptPoles
public import OAI.NumberTheory.Langlands.TensorMeasured
import Mathlib.Data.Fintype.BigOperators
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Tensor grid intersections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac


namespace Grid

open CategoryTheory.Langlands

variable {C D : Ac.{0}} [Abel C] [Abel D]
variable {P α : Type}

section
variable [Lattice P] [Nonempty P]

theorem Meet.map {g : Grid C P} (hg : g.Meet) (F : AF C D) (h : F.Exact) :
    (g.map F h).Meet := by
  rw [meet_iff]
  intro p q r hp hq
  unfold Grid.map
  dsimp only
  rw [← h.sub_range, ← h.sub_range, ← h.sub_inf, hg.range_inf, h.sub_range]

theorem tensor_meet [Tensor C] [TensorExact C]
    (s : Shape) (e : s.pos ≃ α) (g : α → Grid C P)
    (hg : ∀ i, (g i).Meet) :
    (tensor s e g).Meet := by
  rw [meet_iff]
  intro p q r hp hq
  unfold tensor
  dsimp only
  rw [Shape.range_map, Shape.range_map, ← Shape.box_inf, Shape.range_map]
  exact congrArg (fun x => s.box x)
    (funext fun i => (hg (e i)).range_inf (hp (e i)) (hq (e i)))

end

variable [Tensor C] [Measured C] [TensorMeasured C]

theorem shape_len (s : Shape) (f : s.pos → C) :
    len C (s.eval f) = ∏ i, len C (f i) := by
  induction s with
  | one =>
    change len C (tUnit C) = ∏ i : Empty, _
    simp
  | leaf =>
    change len C (f ()) = ∏ i : Unit, _
    simp
  | pair s t h k =>
    rw [Shape.eval_pair, len_tObj, h, k]
    exact (Fintype.prod_sum_type (fun i => len C (f i))).symm

open Poles

theorem len_tensor_obj [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
    (s : Shape) (e : s.pos ≃ α) (g : α → Grid C P)
    (hg : ∀ i p, len C ((g i).obj p) = max (width p) 0)
    (p : α → P) :
    len C ((tensor s e g).obj p) = vol p := by
  let : Fintype α := Fintype.ofEquiv _ e
  dsimp only [tensor]
  rw [shape_len, vol_eq_prod]
  simp only [hg]
  exact e.prod_comp (fun i => max (width (p i)) 0)

end Grid
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
