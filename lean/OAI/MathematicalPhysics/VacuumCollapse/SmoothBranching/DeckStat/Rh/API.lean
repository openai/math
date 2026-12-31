module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Disk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Program

/-!
# Weld for the statistical rendering (Rh)

Plan the weld before evolving either deck:
given

1. effective setups, and
2. valid disk programs for tracing a rendering through the
   two disks (one choice of the seam offset),

return programs for evolving the two decks from welded data.
We require the disk programs to work frequently for the rendering;
the new programs will do so too. No independence between the decks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar Filter Ultra Stat Stat.Rf Stat.Rf.F Ri

class Bridge : Prop where
  weld [Freq] [Later] {P : Hy Plan} {f : Hy (ℝ → Setup)} {δ ℓ : Hy ℝ}
    {zone : Hy (Set (V 4))} {g : Hy Met} {b : Hy Glow} {d : Disk}
    (hP : Std 2 P) (hf : Std 2 f) (hδ : Std 2 δ)
    (h : ∀ n : ℕ, Ev (Setup.Family f n P δ zone g b))
    (hℓ : Ev (|ℓ| ≤ δ)) (hd : d.Valid P ℓ g b)
    (actual : Family (Dice → Met)) (Z : Set (Family Dice))
    (freq : ∃ᶠ (ω : Family Dice) in odds, @ω ∈ Z ∧ d.Live P ℓ zone ω (actual ω)) :
    ∃ a : Side → Program, (∀ i, (a i).Good ((f ℓ).slab i)) ∧
      ∃ᶠ (ω : Family Dice) in odds, @ω ∈ Z ∧
        ∃ w : Hy Weld,
          (∀ n : ℕ, Ev (w.Good n P ℓ (f ℓ) zone (actual ω))) ∧
          ∀ i, (a i).Play ((f ℓ).slab i) ω (w.compile P (f ℓ) i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
