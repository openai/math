module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdinaryMark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Models
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.StrongStencil
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunFired
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunCorrect

/-! # Registered model motions in a Gaussian lift -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid
open Meters Arith Digit

variable [HaveSun] {B : Base} [Full B.R] {E : Set Nat.Primes} {w : ℝ}
    {p : Nat.Primes} {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

lemma register {K : LabelKit} {T : Script K} {N : Sky K B.R}
    {M : Screen B N T} {r} (h : M.Valid E r w) (hw : 0 < w)
    (G : GLift N) [G.Good] (t : PosReal)
    {d : Stencil T.samples} (hd : d.Valid T) (hp : p ∈ E)
    (hV : S.Domain V) {A} {x : Tilt p (Cp p) → T.samples.Draw p A}
    (hx : x ∈ d p S V A) :
    Marking.Registers (M.mark G d) S V
      (fun z => ((M.run G t).dabLoc (x z))) := by
  let k : PosReal := ⟨t.val * w,mul_pos t.2 hw⟩
  exact (Selection.Run.register (h.fired G t (k := k) rfl)
    (h.run_correct G t rfl) hp hd hV hx).mono (le_iSup (fun t => (M.run G t).mark d) t p)

lemma physical_register [ShellAPI] {T : PlaceTower} {N : Sky finiteKit B.R}
    {M : Screen B N (Physical.script T)}
    (h : M.Valid E Physical.rate w) (hw : 0 < w)
    (G : GLift N) [G.Good] (t : PosReal)
    (hp : p ∈ E) (hV : S.Domain V)
    {D : ALab finiteKit} [PPower p D] {u : Tilt p (Cp p) → DShell p D}
    (hu : MovesOn S V u) :
    Marking.Registers (M.mark G Physical.stencil) S V
      (fun z => G.loc t _ ((M.physModel p (B.prime p)).read D (u z))) := by
  have := G.blue
  change Marking.Registers _ _ _ (fun z => G.loc t _ (N.res _ _))
  simp only [Grouped.res_self]
  exact register h hw G t (Physical.stencil_valid T) hp hV (Physical.Motion.mk D u hu)

lemma ordinary_register [Digit.API]
    {o : OrdFrame} {Y : Shots o.kit} {d : Ordinary.Extra o Y}
    {N : Sky o.kit B.R} {M : Screen B N (Ordinary.script o Y d)}
    (h : M.Valid E o.labScale.rate w) (hw : 0 < w)
    (G : GLift N) [G.Good] (t : PosReal)
    (hp : p ∈ E) (hV : S.Domain V)
    {D : o.replica} [∀ i, PPower p (D.seq i)]
    {u : Tilt p (Cp p) → OShell p (fun i => D.seq i)}
    (hu : WideMovesOn o.digitScale S V u) (quiet : Quiet o.digitScale V u) :
    Marking.Registers (M.mark G (Ordinary.strong o)) S V
      (fun z => G.loc t _ ((M.ordModel p (B.prime p)).read D (u z))) := by
  have := G.blue
  change Marking.Registers _ _ _ (fun z => G.loc t _ (N.res _ _))
  simp only [Grouped.res_self]
  exact register h hw G t (Ordinary.strong_valid o _ _) hp hV (Ordinary.MotionPlus.mk D u hu quiet)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid
