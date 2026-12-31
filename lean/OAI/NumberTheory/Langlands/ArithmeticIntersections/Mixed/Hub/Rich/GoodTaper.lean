module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowTrial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Fulfills
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Children
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LevelLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Taper gives affine ramp targets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Hub.Rich

variable {R : Arith} {A : Palettes R} {K : Set GField} {w : ℝ}
  {F : GField} {u : Taper} {r : Request F} {p : Nat.Primes} {x : Hub R}

theorem good_taper (hx : x.Rich A K 1 w) (hF : F ∈ K) (hu : u.Fits r p w) :
    (x.taper p r u).Good where
  anti k h := (hx.level_antitone hF hu k h).antitoneOn _
  affine := by
    refine ⟨-(u.b + u.c*r.A.mass + r.b*r.area), fun k h s hs ↦ ?_⟩
    change rk (x.level ..) = u.mass r (1/2) + _
    rw [hx.rk_level hF hu k h hs.1, hu.mass_of_le_one hs.2, hu.mass_of_le_one (by norm_num)]
    ring

end Hub.Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
