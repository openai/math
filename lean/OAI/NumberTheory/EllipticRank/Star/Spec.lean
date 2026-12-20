module

public import OAI.NumberTheory.EllipticRank.Star.Scene
public import OAI.NumberTheory.RankCircuits.Sharp.Tripods
public import OAI.NumberTheory.RankCircuits.Scene.Prices

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

open OAI.NumberTheory.RankCircuits

/-- Goal of Star construction. -/
def Goal : Prop := scene.ModularPrices

def tip (i : ℕ) (r : Ray) : Grove := Finsupp.single i (Hub.ray r 1)

@[simp] theorem branch_one (i : ℕ) (r s : Ray) : branch i r s 1 = tip i r := by
  norm_num [branch, Hub.line, tip]

@[simp] theorem branch_neg_one (i : ℕ) (r s : Ray) : branch i r s (-1) = tip i s := by
  norm_num [branch, Hub.line, tip]

@[simp] theorem branch_zero (i : ℕ) (r s : Ray) : branch i r s 0 = 0 := by simp [branch]

def tripodsOn (e : Sharp.Axis ↪ ℕ) : Sharp.Tripods scene where
  ray i := tip (e i)
  line i r s h := ⟨⟨_, flat_branch (e i) h⟩, branch_one _ _ _, branch_neg_one _ _ _⟩
  pair i j hij r s r' s' h h' := by
    have p := (flat_branch (e i) h).prod (flat_branch (e j) h')
      (on_branch _ _ _) (on_branch _ _ _)
      (Set.disjoint_singleton.mpr (e.injective.ne hij))
    let E := WithLp 2 (ℝ × ℝ)
    let a : scene.Apt E := ⟨_, p⟩
    let x : E := WithLp.toLp _ (1,0)
    let y : E := WithLp.toLp _ (0,1)
    have hx : x ≠ 0 := fun g => one_ne_zero (congrArg WithLp.fst g : (1:ℝ) = 0)
    have hy : y ≠ 0 := fun g => one_ne_zero (congrArg WithLp.snd g : (1:ℝ) = 0)
    refine ⟨Spectrum.Frame.ofApt a, x, y, hx, hy, ?_⟩
    change a.y x = tip (e i) r ∧ a.y (-x) = tip (e i) s ∧
      a.y y = tip (e j) r' ∧ a.y (-y) = tip (e j) s'
    simp [a, x, y, E, zero_overlay, overlay_zero]

def tripods : Sharp.Tripods scene := tripodsOn ⟨Fin.val, Fin.val_injective⟩

end OAI.NumberTheory.EllipticRank.Star
