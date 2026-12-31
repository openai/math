module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post
public import OAI.NumberTheory.Langlands.Mover

/-!
# Relations with spectators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post

variable {I : Type} {R S : Arith} {W : Ac} [Tensor W]

/-- Tensor with a wired spectator. -/
abbrev withWire (F : TFun W R.B) (X : I → R.Bundle) (P : I → W) :=
  fun i => (X i).tensor (F.bundle (P i))

/-- Relations on products. -/
abbrev WithRel (F : TFun W R.B) (X Y : I → R.Bundle) (P Q : I → W) :=
  RelSeq (withWire F X P) (withWire F Y Q)

variable {F : TFun W R.B} {G : TFun W S.B}
variable {j : I → AddMap R S} (M : ∀ i, (j i).Mover F G)
variable {X Y : I → R.Bundle} {P Q : I → W}

/-- Carry a relation through, moving spectators out. -/
def rotate (r : WithRel F X Y P Q) :
    WithRel G (bundles j X) (bundles j Y) P Q :=
  fun i => (M i).rotate (X i) (Y i) (P i) (Q i) (r i)

/-- Liftability after moving spectators out. -/
abbrev RotateLiftable (U : UFrame I) (r : WithRel F X Y P Q) : Prop :=
  Arith.Liftable U (withWire G (bundles j X) P) (withWire G (bundles j Y) Q) (rotate M r)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post
