module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs

/-!
# Limiting graded cuts

Interpolation consumes this interface rather than the details of Grading + Transport.
From sequences of cuts on copies of initial objects `X n`, a `GrLim` makes cuts on the
same number of copies of `W`. We need preservation of lengths and of forward incidence
under scalar matrices. (Not preservation of intersections, images, or kernels.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open Filter
open scoped Topology

variable {C : ℕ → Stage} {D : Stage}

structure GrLim (X : ∀ n, (C n).Obj) (W : D.Obj) where
  cut {ι : Type} [Finite ι] (a : ∀ n, ((C n).copies ι (X n)).Cut) : (D.copies ι W).Cut

namespace GrLim

variable {X : ∀ n, (C n).Obj} {W : D.Obj} (G : GrLim X W)

structure Good {K : Type*} [Semiring K] (u : Ultrafilter ℕ)
    (k₀ : ∀ n, (C n).Scalars K) (k : D.Scalars K) : Prop where
  tendsto_len {ι : Type} [Finite ι] (a : ∀ n, ((C n).copies ι (X n)).Cut) :
    Tendsto (fun n => len (a n)) u (𝓝 (len (G.cut a)))
  top (ι : Type) [Finite ι] : G.cut (ι := ι) (fun _ => ⊤) = ⊤
  matrix {ι κ : Type} [Finite ι] [Finite κ] (M : Matrix κ ι K)
      {a : ∀ n, ((C n).copies ι (X n)).Cut} {b : ∀ n, ((C n).copies κ (X n)).Cut} :
    (∀ n, ((X n).matrix ((k₀ n).map _) M).map (a n) ≤ b n) →
      (W.matrix (k.map _) M).map (G.cut a) ≤ G.cut b

def Stable (e : W.End) : Prop :=
  ∀ {ι : Type} [Finite ι] (a : ∀ n, ((C n).copies ι (X n)).Cut),
    (Hom.piMap (fun _ : ι => e)).map (G.cut a) ≤ G.cut a

end BSD.C11.GrLim
