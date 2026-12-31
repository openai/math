module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Coordinate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Strict
public import OAI.NumberTheory.Langlands.AG.QC.Line.BaseChange

/-!
# Transport of line coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG

variable {k l : Type} [Field k] [Field l]

variable {X : Space l} {ι : Type}

/-- A coordinate tuple in a frame and basis. -/
def Tuple (L : QC.Line X) {R} (x : X.obj R) (u : ι → R) : Prop :=
  ∃ (b : Module.Basis ι l L.sheaf.Sec) (e : L.Frame x), vec e b = u

lemma tuple_baseChange (σ : l ≃+* k) (L : QC.Line X) {R}
    (x : X.baseChange σ.toRingHom R) (u : ι → R) :
    Tuple (L.baseChange σ.toRingHom) x u ↔ Tuple L x u := by
  constructor
  · rintro ⟨b, e, rfl⟩
    obtain ⟨c, hc⟩ := (basisBC σ L.sheaf).2 b
    refine ⟨c, ⟨e.coeffL⟩, funext fun i => ?_⟩
    unfold vec
    erw [hc i]
    rfl
  · rintro ⟨b, e, rfl⟩
    obtain ⟨c, hc⟩ := (basisBC σ L.sheaf).1 b
    refine ⟨c, ⟨e.coeffL⟩, funext fun i => ?_⟩
    unfold vec
    erw [hc i]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
