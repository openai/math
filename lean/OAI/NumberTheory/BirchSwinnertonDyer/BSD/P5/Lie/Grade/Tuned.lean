module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Voice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Panel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtReal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Cut.TwistImpl

/-!
# Arithmetic Tate coordinates

Tate at base by Lie. Its positive twists by mixed external products:
tensor the already-arithmetic frames on disjoint supports and apply
the shift isomorphism.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open _root_.CategoryTheory CategoryTheory Module Common P4 Log Lambda Graph P6 P6.SampleFrames Cut P6.SampleSeed
open scoped _root_.Matrix ComplexConjugate

variable {C : Context} (P : Pool C)

lemma lie_tuned (Y : GS ℚ) [Y.IsSplitSemiAV] {ι : Type} [Fintype ι] (b : Basis ι ℚ Y.Lie) :
    Tuned (P.lieFrame Y b) := by
  refine ⟨⟨(P.lie Y.emptyMotive).onBasis b, fun v i => ?_⟩⟩
  cases v with
  | none => exact P.lie_col_toReal Y.emptyMotive _
  | some p =>
    exact (P.lie_col_basis_toFinite _ _ _ _).trans (P.finLie_col_basis _ _ _ _).symm

variable [HighOn]

lemma toLie_bridge : Nonempty (Bridge (panel P tate 0).frame
    (P.lieFrame (GS.Gm ℚ) frames.tateBase.gen) (Equiv.refl _)) := by
  refine ⟨⟨(Raw.baseChange C.R.W.aAQ).mapIso (asIso (toLie P)), ?_⟩⟩
  rintro (_|p) ⟨⟩
  · exact toLie_arch P
  · exact toLie_fin P p

lemma tate_zero : Tuned (panel P tate 0).frame := by
  obtain ⟨b⟩ := toLie_bridge P
  exact (lie_tuned P _ frames.tateBase.gen).along (e := Equiv.refl _) ⟨b.iso.symm,b.inv_col⟩

theorem tate_tuned (n) : Tuned (panel P tate n).frame := by
  induction n with
  | zero => exact tate_zero P
  | succ n ih =>
    obtain ⟨Q,h⟩ := Pool.exists_disjoint C P.countable_supp
    obtain ⟨b⟩ := turn_bridge Q P h tate n
    exact (Tuned.tensor _ _ _ (tate_zero Q) ih).along b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
