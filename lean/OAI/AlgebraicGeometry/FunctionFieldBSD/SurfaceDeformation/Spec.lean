module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Shape
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Dilation
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Pair
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Etale

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace DeformationData

variable {k : Type} [Field k] {d : ℕ} {U : Panel k d}

/-- Lattice generation and transport properties for geometric deformation. -/
structure Sufficient (D : DeformationData U) (n : ℕ) : Prop where
  lattice (z : KummerRoot.On n (Sp k)) (α : D.S.F.pair.H (ZMod n) 2)
      (r : ℕ) (hr : r.Coprime n) :
    ∃ v : Fin D.rank → Fin n,
      D.scalar • D.S.F.pair.π (ZMod n) 2 α =
        (z.pull D.S.π).c1 ((∏ i, D.line i ^ (v i).val) ^ r)
  transport (α : U.F.pair.H (ZMod n) 2)
    (zero : ∀ (C : SchFT k) (f : C.X ⟶ U.X), f ≫ U.π = C.π →
      IsProjective C.π → Smooth C.π → IsIntegral C.X → Order.krullDim C.X = 1 →
      Et.pullH (ZMod n) f 2 (U.F.pair.π (ZMod n) 2 α) = 0) :
    ∃ (L : Dilation k d) (T : L.Travel D.A D.path D.cost) (w : L.F.pair.H (ZMod n) 2),
      (BFlag.mapPair D.flag).pull (ZMod n) 2
        ((BFlag.mapPair T.φ.flag_fiber).pull (ZMod n) 2 w) = α

end DeformationData

end OAI.AlgebraicGeometry.FunctionFieldBSD
