module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.System
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Boxes

/-!
# The resolution in a display model

Everything through the abstract rendering conclusion of Image.
The desk implementation result (with projection onto sector)
is obtained by modeling the display calculus.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

namespace Boxes

variable {N H d : ℕ}

private def device (F : Table (Fin H)) : Device H :=
  fun D k s b => close ((box F).see s b D k)

variable {F : Table (Fin H)}

private lemma pick_dev {f : Fine N H} (stage : f.layout.Stage N d F)
    {s : Finset ℕ} (l : s.card ≤ N) (D k b x z w) :
    pick D w (device F D k s b x z) =
      pick D w ((box F).see s b D k w x z) :=
  ((result stage l b).1 D k).close_pick ..

private lemma exact_dev {f : Fine N H} (stage : f.layout.Stage N d F) (D k) :
    Exact N (W N N) (device F D k) where
  kernel l b := ((result stage l b).1 D k).close_kernel
  empty b x z := by
    apply separate
    intro w
    rw [pick_dev stage (by simp),empty stage]
    rfl
  symmetry h l eq := by
    funext z
    apply separate
    intro w
    rw [pick_dev stage h,pick_dev stage l,Tile.see,Tile.see,eq]
  step {s} l i hi b x z := by
    apply separate
    intro w
    rw [map_sum,pick_dev stage ((Layout.Arena.less hi).le.trans l)]
    simp_rw [pick_dev stage l]
    rw [← map_sum]
    apply congrArg
    have eq := congrArg (fun u : Loom => u D k w x z) (step_box F f.pos hi b)
    simpa only [drop,Finset.sum_apply] using eq
  loc {s v a e b x z} l pos row ne i hi := by
    obtain ⟨w,hw⟩ : ∃ w, pick D w ((box F).see s b D k w x z) ≠ 0 := by
      by_contra! all
      exact ne (separate D fun w => by rw [pick_dev stage l,all,map_zero])
    have eq := (((result stage l b).1 D k).pure w row.left row.right).stamp_eq hw
    rw [← Finset.sum_mul, ← add_mul,row.total,one_mul] at eq
    exact near (c := ⟨D,k,w,v,pos,eq⟩) stage row l hi
      (fun h => hw ((congrArg _ h).trans (map_zero _)))

private lemma image_dev {f : Fine N H} (stage : f.layout.Stage N d F) :
    Image N (W N N) (d+N*2) (device F) where
  exact := exact_dev stage
  render l b := by
    intro _ _ _ hall _ _ hx hz
    exact hall.ops.eqv ((result stage l b).2 hall hx hz)
      (.of_forall fun _ _ _ _ _ => pick_dev stage l ..)

end Boxes

theorem resolve (N : ℕ) (hn : 2 ≤ N) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ᶠ H in atTop, 0 < H ∧ ∃ K : Device H, Image N C d K := by
  refine ⟨_, Layout.depth N N + N*2, W_nn N N, ?_⟩
  filter_upwards [eventually_fine hn] with H f
  obtain ⟨F,stage⟩ := f.layout.stage N le_rfl
  exact ⟨f.pos, _, Boxes.image_dev stage⟩

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
