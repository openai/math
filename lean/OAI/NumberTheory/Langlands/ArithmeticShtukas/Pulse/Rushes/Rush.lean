module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Celluloid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.HitAPI

/-!
# Rushes: like `HitAPI`, for celluloid
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open ArithmeticIntersections Meters Arith

class Rushes : Prop where
  produce [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {s : Mixed.Spindle B.R}
      {d : Mixed.Flow B s} {N : Sky finiteKit B.R} {G : GLift N}
      {M : Sky.Screen B N (Physical.script T)} :
      s.Valid B.pal Set.univ 1 → d.Good T → G.Good →
      ∀ {w}, 0 < w → M.Valid Set.univ Physical.rate w →
        Marking.Joint (d.marking T ⊔ M.mark G Physical.stencil) →
          ∀ E, (∃ n, E = T.K n) →
            ∀ {hor : Region N}, Horizontal B N E hor →
              RushAPI B N E T (meter M) hor w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
