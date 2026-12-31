module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Production
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.Base.PalettesBase

/-!
# Pulse transfer output, using a simultaneous physical system and mixed tape
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse



open ArithmeticIntersections Meters Arith

class HitAPI : Prop where
  produce [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {s : Mixed.Spindle B.R}
      {d : Mixed.Flow B s} {N : Sky finiteKit B.R} {G : GLift N}
      {M : Sky.Screen B N (Physical.script T)} :
      s.Valid B.pal Set.univ 1 → d.Good T → G.Good →
      ∀ {w}, 0 < w → M.Valid Set.univ Physical.rate w →
        Marking.Joint (d.marking T ⊔ M.mark G Physical.stencil) →
          ∀ E, (∃ n, E = T.K n) → Production M E w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
