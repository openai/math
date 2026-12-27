module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonalize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Marker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.TensorCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Gauss

universe w

variable {ι : Type}

structure JetPackage (u : Factorial) (P : ι → Pencil) (a : ι → ℚ) where
  C : TensorCat.{w}
  gaussian : Gaussian C
  W : Wire C
  J : W.Jets P
  lengths : W.HasLengths 1
  compat : Wire.JetsCompat J
  displays (p) : W.Displays P p (J p) u a 1
  sharp : W.square.IsSharp 1

variable [Fintype ι]

structure TilePackage (u : Factorial) (P : ι → Pencil) where
  C : TensorCat.{w}
  gaussian : Gaussian C
  T : Panel P C
  diag : T.Diagonalized
  displays (a : ι → ℚ) (ha : ∀ i, 0 < a i) (p) :
    (T.wire a).Displays P p (T.jet (p,a)) u a (Rectangle.factor a)
  sharp (a : ι → ℚ) (ha : ∀ i, 0 < a i) :
    (T.wire a).square.IsSharp (Rectangle.factor a * Rectangle.factor a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
