module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthTilesPaths
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Codec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Concert -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Broadcast

-- internal

/-!
# Shared tile theorem (Outer.2)

The retained part `Codec.R` is built from
seam analysis and synthesis via a sharp tile mask. Its two main
features:

* reproduces the needed high frequency data on the relevant domain
  up to negligible errors;
* in products interleaved with true wave steps, admits long path estimates
  (growth/tail).

The tolerance exponent for perturbing the true steps is uniform; in
particular it does not use the particular carrier scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
public section
noncomputable section

def tileDelta : ℝ := /-impl-/ Wave.Semi.δ
def tileCost : ℝ := /-impl-/ 30000000
def tileSmooth : ℕ := /-impl-/ 10
def tileA (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (l : Lane) : ℝ := /-impl-/
  Tiles.guardCost n + Tiles.tolerance l n 0

theorem tileDelta_pos : 0 < tileDelta := /-impl-/ by
  unfold tileDelta Wave.Semi.δ; positivity

theorem tileCost_pos : 0 < tileCost := /-impl-/ by
  unfold tileCost; positivity

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {k : Scale} {s : ℋ (Setup ι)} {n : ℕ} {l : Lane} {sharp : Bool}

/-- From mild coefficients and the ray hypothesis, construct a codec
with both seam properties (`GoodCodec`) and estimates on products
interleaved with actual short propagations, even with perturbations
(`Admissible`). The products work on any time window of length
at most W log k for fixed W. -/
theorem tiles (hn : 2 ≤ n) (hs : Mild k tileDelta s) (hr : Rays k s l sharp) :
    ∃ c : ℋ (Codec ι), GoodCodec k s n tileCost c ∧
      (∀ (times : ℋ (Set ℝ)) (G : ℋ (Medium ι)),
        Admissible k n tileSmooth (tileA ι n l) s.base times G →
          ∀ W : ℝ, 0 < W → SendBound k n l times G tileCost W c) ∧
      (sharp = true → ∀ (times : ℋ (Set ℝ)) (G : ℋ (Medium ι)),
        (∀ A : ℝ, Admissible k n tileSmooth A s.base times G) →
          ∀ W : ℝ, 0 < W → SendTail k n times G tileCost W c) := /-impl-/ by
  obtain ⟨F, good, rules⟩ := hr
  obtain ⟨ready, r, sound, priced⟩ := Tiles.broadcast hn hs good
  have pos : 0 < n := lt_of_lt_of_le (by decide) hn
  have big : 20000000 < tileCost := by unfold tileCost; norm_num
  have windows (W : ℝ) (hW : 0 < W) : Tiles.WindowRules k n s F l sharp W :=
    ⟨ready, rules W hW⟩
  have nn (L : ℝ) (hl : 0 ≤ L) : 0 ≤ Tiles.tolerance l n L := by
    unfold Tiles.tolerance Tiles.premium
    have := l.nonneg
    positivity
  refine ⟨_, sound.codec pos big, ?_, ?_⟩
  · intro times G ha W hW
    exact Tiles.sendBound pos sound (windows W hW)
      (priced (nn 0 le_rfl) ha) big
  · intro eq times G ha W hW
    subst sharp
    exact Tiles.sendTail pos sound (windows W hW)
      (fun _ le => priced (nn _ le) (ha _)) big

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
