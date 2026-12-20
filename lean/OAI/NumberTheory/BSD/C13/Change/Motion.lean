module

public import OAI.NumberTheory.BSD.C13.Change.Dance
public import OAI.NumberTheory.BSD.C13.Change.Weight
public import OAI.NumberTheory.BSD.C06.LexCut.Width
import OAI.NumberTheory.BSD.C13.Frame.Good

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC (Geo)
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.C13

variable {E : Geo} {J : Scope} {S : Split J} {A : AC} [A.Tensor]
variable {F G : BLex (widthChart E J) A} {ℓ l : Width →ₗ[ℝ] ℝ}

/-- Commutes on marker-positive widths. -/
def Flows (S : Split J) (P : A.Point) (F G : BLex (widthChart E J) A)
    (g : ∀ W, P.obj (F.eval W) ⟶ₒ P.obj (G.eval W)) : Prop :=
  ∀ ⦃U V⦄, S.pos U → S.pos V → ∀ s,
    Sq (g U) (g V) (P.map (F.act U V s)) (P.map (G.act U V s))

structure Dancer (E : Geo) (S : Split J) (A : AC) where
  F : BLex (widthChart E J) A
  ℓ : Width →ₗ[ℝ] ℝ
  w : Weighed S F ℓ

@[implicit_reducible]
def dance (E : Geo) (S : Split J) (A : AC) [A.Tensor] : Dance S A where
  Index := Dancer E S A
  obj i := i.F.eval
  charge i := i.ℓ
  Flow i j P := Flows S P i.F j.F
  Compatible i x := ∃ X : i.F.gen.Cut, x = X.eval

class Motion : Prop where
  ready (E : Geo) {J : Scope} (S : Split J) (A : AC) [A.Tensor] :
    (dance E S A).Ready

abbrev Weighed.i (w : Weighed S F ℓ) : (dance E S A).Index := ⟨F, ℓ, w⟩

theorem centerLaw [Motion] : CenterLaw where
  run {E _ A _ S F ℓ} w {a p R} ha hp hR := by
    let i := w.i
    have h := Motion.ready E S A
    have r := h.rank i ha hp hR
    refine ⟨r, r.trans (Eq.symm ?_), (h.mass_center i ha hp hR).trans (w.mass_diag ha hR).symm,
      h.bound i ha hp hR⟩
    simpa only [S.center_zero] using! h.rank i ha S.centers_zero hR

end OAI.NumberTheory.BSD.C13
