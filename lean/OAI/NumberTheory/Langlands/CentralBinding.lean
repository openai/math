module

public import OAI.NumberTheory.Langlands.BlochKato.CentralParam
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Acquire
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
import OAI.NumberTheory.Langlands.Param.FactorTwist

/-!
# Central parameter bound to the compact field mask
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.centralParam
open GlobalLanglandsGroup GaloisReciprocity

variable [PeriodRings] (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    [Weak K] [LiftAPI K]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {X : FRep (QpBar ℓ) (AbsGal F)}

lemma dual_simple (ι : QpBar ℓ ≃+* ℂ) (h : X.Geometric) (s : X.Simple) :
    (centralParam K e ι X).dual.Simple := by
  rw [centralParam,Param.dual_dual,Param.simple_twist]
  exact (Weak.lift K e ι h).simple_iff.mpr s

lemma dual_char (h : X.Geometric) (w : X.HasWeight ι (-1)) (z : ZF K e) :
    (centralParam K e ι X).dual.char z = (aut K e ι X).char (1,z.2) := by
  have t := (Weak.lift K e ι h).timeTrivial w
  push_cast at t
  rw [centralParam,Param.dual_dual,t z.1 z.2,Param.char_twist,
    show HasTime.time ((1,z.2) : ZF K e) = 0 from rfl]
  simp

end OAI.NumberTheory.Langlands.BlochKato.centralParam

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open GlobalLanglandsGroup
variable [PeriodRings] (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [HasLoc K] [Weak K] [LiftAPI K] [Acquire K]

lemma matched_aut {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {X : FRep (QpBar ℓ) (AbsGal F)}
    (h : X.Geometric) (s : X.Simple) {w : ℤ} (wt : X.HasWeight ι w) :
    Reel.Matched ι (-w) (fieldMask.view e X) (fieldMask.compact e (aut K e ι X)) :=
  have l := Weak.lift K e ι h
  Acquire.matched h s wt l.satake (l.simple_iff.mpr s) (l.timeTrivial wt)

end OAI.NumberTheory.Langlands.GaloisReciprocity
