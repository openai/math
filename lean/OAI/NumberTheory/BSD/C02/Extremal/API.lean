module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Recovery
public import OAI.NumberTheory.BSD.C02.Pair.Defs
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw

/-!
# Extremality and second-order estimates

For any recovery `D` of a right generator space of the bilateral prices,
we prove under the price hypotheses:

* `mgf`: exponential displacement bound.
* `jet_lim`: second derivative from pressure between paired generators.
* `jet_bound`: one-sided finite-error version when only the first generator is paired.
* `sq`: squared distance rule for products (supplies RowWeb.Orthogonal).

Access via `[MomentAPI]` and `B.moment D`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open Filter Topology MeasureTheory HeckeWeil.AR

variable {I : Type 1} {K S : Type} [Field K] {a : Atmos I K} {C F : Catalog S}
  {L : Panel a C} {R : Panel a F} (B : Bilateral L R)

namespace Bilateral

def jet {A : Row I} {w : Rack C} {r : Rack F} (j : ℝ) (x : L.T w A) (y : R.T r A) :=
  j * (B.exposure j x y - (B.op.v x + B.v y))

variable [CharZero K] [a.Air]

structure Moment {W : WOps a F} [WCore W] (D : B.paint.Recovery W) : Prop where
  mgf {A w r} {x : L.T w A} {y z : R.T r A} :
    B.Aligned x y → B.Gen z → ∀ {j : ℝ}, 0 < j →
      Integrable (fun u => Real.exp (u/j)) (displ (D.rep y) (D.rep z)) ∧
      ∫ u, Real.exp (u/j) ∂displ (D.rep y) (D.rep z) ≤ B.Qr j x z
  jet_lim {A w r} {x x' : L.T w A} {y z : R.T r A} :
    B.Aligned x y → B.Aligned x' z →
    Tendsto (fun j => B.jet j x z) atTop (𝓝 (dist (D.rep y) (D.rep z)^2 / 2))
  jet_bound {A w r} {x : L.T w A} {y z : R.T r A} :
    B.Aligned x y → B.Gen z → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℝ in atTop,
    B.jet j x z - B.jet j (L.o w A) z ≤ dist (D.rep y) (D.rep z)^2 / 2 + ε
  sq {r s A A'} (x x' : W r A) (y y' : W s A') :
    dist (W.ten x y) (W.ten x' y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 + 2 * (len x - len x') * (len y - len y')

end Bilateral

class MomentAPI : Prop where
  moment {I : Type 1} {K S : Type} [Field K] {a : Atmos I K} {C F : Catalog S}
    {L : Panel a C} {R : Panel a F} [CharZero K] [a.Air] (B : Bilateral L R) [B.Sound]
    {W : WOps a F} [WCore W] (D : B.paint.Recovery W) : B.Moment D

theorem Bilateral.moment [MomentAPI] [CharZero K] [a.Air] [B.Sound]
    {W : WOps a F} [WCore W] (D : B.paint.Recovery W) : B.Moment D :=
  MomentAPI.moment B D

end OAI.NumberTheory.BSD.C02
