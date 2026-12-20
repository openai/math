module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.AdicCoord
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleChern

/-!
# Chern compatibility with the untwisted cycle package
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open Deep OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {k : Type} [CommRing k] {ℓ : ℕ} [Fact ℓ.Prime]
  (z : EtBasis ℓ k) {X : SchFT k}

lemma expZ_c1 (L : X.X.Line) :
    expZ z X.π 2 (etaleZ.c1 z X L) =
    c1Z (.of_base X.π z.invertible) (X.X.pic L) :=
  ATower.Lim.ext fun n => exp_c1 ((z.atLevel n).sp.pull X.π) L

lemma expQ_c1 (L : X.X.Line) :
    expQ z X.π 2 (etaleQ.c1 z X L) =
    c1Q (.of_base X.π z.invertible) (X.X.pic L) := by
  rw [← toQ_c1Z, ← expZ_c1 z, ← expQ_toRat]
  rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
