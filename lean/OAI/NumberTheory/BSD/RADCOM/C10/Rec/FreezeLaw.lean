module

public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Law

/-! # Positive return and freeze interfaces -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- Bring templates back from positive offset, preserving rank functions
and inclusions. -/
class Kit.PosReturn (s : Kit) : Prop where
  reset {Ω : Samples} {D C : Type} [Finite D] [Finite C] {a : D → C}
    (S : Stage s Ω a) {Z : HMat D} (hZ : Z.PosDef) :
    ∃ (T : Stage s Ω a) (e : S.Ext T) (r : S.Tpl → T.Tpl),
      Monotone r ∧ (∀ U, r U ≤ e.lift U) ∧
      ∀ V, 0 ≤ V → ∀ U, T.ρ V (r U) = S.ρ (Z + V) U

/-- Freeze a finite secant to reach a strong degree bound. -/
class Kit.Freeze (s : Kit) : Prop where
  freeze {Ω : Samples} {D C : Type} [Finite D] [Finite C] [Nonempty D] {a : D → C}
    (S : Stage s Ω a) (U : S.Tpl) {t L δ : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (h : -t * L ≤ S.ρ (t • 1) U - S.ρ 0 U) (hδ : 0 < δ) :
    ∃ (T : Stage s Ω a) (e : S.Ext T) (V : T.Tpl) (Q : HMat D),
      T.Strong 0 V Q ∧ -L - δ ≤ Q.tr ∧ T.dist 0 V (e.lift U) ≤ t * L

end OAI.NumberTheory.BSD.RADCOM.C10
