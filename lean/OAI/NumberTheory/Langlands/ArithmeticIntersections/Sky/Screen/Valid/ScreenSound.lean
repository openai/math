module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.Screen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.MarkSound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunFired
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunCorrect

/-! # Tameness of lifted markings -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid
open Arith Selection Meters

theorem soundAt [HaveSun] {K : LabelKit} {B : Base} [Full B.R]
    {N : Sky K B.R} {T : Script K} {M : Screen B N T}
    {E r} {m : ℝ} (h : M.Valid E r m) (hm : 0 < m)
    (G : GLift N) [G.Good]
    {d : Stencil T.samples} (hd : d.Valid T) (ha : ∀ p S, Antitone (d p S))
    {p : Nat.Primes} (hp : p ∈ E) :
    Marking.SoundAt (M.mark G d) p :=
  Marking.soundAt_join_family (fun t =>
    let k : PosReal := ⟨t.val * m,mul_pos t.2 hm⟩
    Run.soundAt (h.fired G t (k := k) rfl) (h.run_correct G t rfl) hp hd ha)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid
