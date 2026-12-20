module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCat
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-!
# Reading separation witnesses on a grid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil AR OAI.NumberTheory.ShaFiniteness

lemma eps_pos (p : ℕ) : 0 < eps p := by unfold eps; positivity

lemma eps_le_one (p : ℕ) : eps p ≤ 1 := by
  simpa only [div_one] using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num)
    (show 1 ≤ (p : ℝ) + 1 from le_add_of_nonneg_left (by positivity))

lemma mesh_pos (p : ℕ) : 0 < mesh p := div_pos (eps_pos _) (by norm_num)

/-- Score grid [−20,20] of spacing `mesh p`. -/
def grid (p : ℕ) : Levels :=
  Levels.uniform (steps p) (-20) (mesh p) (mesh_pos _)

lemma grid_jump (p : ℕ) (i) : (grid p).jump i = mesh p :=
  Levels.uniform_jump ..

lemma grid_lo (p : ℕ) : (grid p).lo = -20 := Levels.uniform_lo ..

lemma grid_hi (p : ℕ) : (grid p).hi = 20 := by
  rw [grid, Levels.uniform_hi, steps_eq, mesh, eps]
  push_cast
  field_simp
  ring

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]
  {g : Levels} {x y : X} {δ : ℝ}

private lemma pair_exp (step : ∀ i, g.jump i = δ)
    (hx : g.Supports x) (hy : g.Supports y) :
    pair x y = g.lo * len y + δ * g.lo * (∑ i, len (g.sample x i)) +
      δ ^ 2 * ∑ i, ∑ j, len (g.sample x i ⊓ g.sample y j) := by
  rw [hx.pair_eq]
  simp_rw [pair_comm _ y, hy.pair_ind_eq, step,
    inf_comm (cut y _), ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold Levels.sample
  ring

/-- Squared distance from cut intersections on a common uniform grid. -/
lemma distSq_sample (step : ∀ i, g.jump i = δ)
    (hx : g.Supports x) (hy : g.Supports y) :
    distSq δ (g.sample x) (g.sample y) = dist x y ^ 2 := by
  have e : dist x y ^ 2 = pair x x + pair y y - pair x y - pair y x := by
    rw [pair_self, pair_self, pair_comm y x]
    unfold pair
    ring
  rw [e, pair_exp step hx hx, pair_exp step hy hy, pair_exp step hx hy, pair_exp step hy hx]
  simp only [distSq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

lemma distSq_eq (step : ∀ i, g.jump i = δ)
    {a b : Fin g.n → Obj X} (ha : Antitone a) (hb : Antitone b) :
    distSq δ a b = dist (g.flag a) (g.flag b) ^ 2 := by
  rw [← distSq_sample step (g.supports_flag _) (g.supports_flag _)]
  have e : g.sample (g.flag a) = a := funext (g.cut_flag ha)
  have f : g.sample (g.flag b) = b := funext (g.cut_flag hb)
  rw [e, f]

end OAI.NumberTheory.BSD.RADCOM.Sep
