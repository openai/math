module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PersistenceSky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PhysCoherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GoodPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunCorrect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunFired

/-! # Physical system from a lifted geometry -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen

open Arith Persistence EN

variable {K : LabelKit} {B : Base} [HaveSun] [Full B.R] {N : Sky K B.R}

private theorem shot_regular {T : Meters.Script K} (M : Screen B N T)
    (G : GLift N) [G.Good] (p i h) :
    (G.horizon (B.prime p)).Regular (((M.run G 1).casting p).shot i h) := by
  have := G.blue
  rw [casting]
  exact ⟨(M.prime p).shot i h, Good.reg_sun _ _, rfl⟩

variable {A : RateAtlas K} {T : Meters.Script finiteKit}

theorem Valid.system_of_paste {M : Screen B N (T.multi A)}
    {r} (h : M.Valid Set.univ r 1) (G : GLift N) [G.Good]
    {r' : Lab finiteKit → ℝ} (hr : ∀ w L, r (A w L) = w * r' L)
    (hp : ∀ w p, ((G.pull (A w)).horizon (B.prime p)).Paste) :
    (M.system G).Valid r' := by
  have := G.blue
  have wone (w : PosReal) : w.val = (1 : PosReal).val * w.val := (one_mul _).symm
  exact {
    fired w := (h.slot w (hr w)).fired (G.pull _) 1 (wone w)
    correct w := (h.slot w (hr w)).run_correct (G.pull _) 1 (wone w)
    level w := (h.slot w (hr w)).level (G.pull _) 1 (wone w)
    coherent := h.coherent G
    states w p := (G.pull (A w)).horizon_valid _
    paste := hp
    line w p := (G.pull (A w)).solar_line 1 (B.prime p)
    sample w p i := ⟨(M.slot w).sample i, (h.slot w (hr w)).reg (Set.mem_univ _) i, rfl⟩
    shot w := (M.slot w).shot_regular (G.pull (A w))
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen
