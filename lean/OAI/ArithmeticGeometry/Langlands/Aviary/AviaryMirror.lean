module

public import OAI.ArithmeticGeometry.Langlands.Aviary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalComparison

/-!
# Identification with a specific mirror; calibration on wires

Mirror data:

* C and D the two raw local window models (e.g. at the two arithmetic places);
* an anti-equivalence between them;
* reduction on B (bundles), respectively B.op, to formal bundles (F, G);
* an identification on windows of reduction falling under that anti-equivalence.

This already gives a specific star product (`Mirror.star`) from D, with
transported tensorator (δ). Here we compare ANY star-product package with it:
the comparison arrow χ on a pair of reductions at any width is exactly

* first apply the tensorator on reduction (of F),
* then δ,
* then the product identification to go to the given star.

The last step can be viewed as the freedom of gauge if we did NOT
require a specific mirror construction of the star product in statements.
For arithmetic mirror images, with matching places and depth parameters,
this lets us read opposite tensor operations literally as the ones coming
from the other arithmetic side (including reduction on wires).
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Aviary

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac
open Mor Depths Nightfall

variable {C D B : Ac}
variable [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
variable [Abel D] [TauDepth D] [Measured D] [LocalCore D] [SemTensor D] [TailTensor D]
variable [Tensor B]
variable {F : TFun B (FB C)} {G : TFun B.op (FB D)} {r : AF C D.op} (s : Mirror F G r)

@[instance_reducible] def matched : Choice C :=
  ⟨s.star, s.windowTensor⟩

@[instance_reducible] def δ (d : ℝ) (A A' : B) :
    IsoA (red F d (A ⊗ₒ A')) ((matched s).obj (red F d A) (red F d A')) :=
  s.delta d A A'

/-- δ in this formula corresponds under the mirror to G's tensorator
(`Mirror.rel_delta`); F's and G's tensorators use reduction at width d.
For uniqueness and monoidal compatibility on the nose with these arrows
(no unrecorded natural automorphism/gauge), see `Link` results. -/
def Calibrated (p : Choice C) : Prop :=
  Embeds C ∧ ∃ l : Link (matched s) p, ∀ (d : ℝ) (A A' : B),
    p.cmp d (red F d A) (red F d A') =
      ((red F d).mul A A').hom ≫ₐ
      (δ s d A A').hom ≫ₐ
      (l.α (red F d A) (red F d A')).hom

private theorem matched_cmp (d : ℝ) (A A' : B) :
    (matched s).cmp d (red F d A) (red F d A') =
      ((red F d).mul A A').hom ≫ₐ (δ s d A A').hom := by
  let := s.star
  have e := (s.horizon.dawn d).square
    (Horizon.red_killed F d A) (Horizon.red_killed F d A') (aid _) (aid _)
  rw [tMap_aid, aid_seq, sMap_aid, seq_aid] at e
  exact e

theorem calibrated (p : Choice C) : Calibrated s p := by
  have H : Embeds C := by
    intro d Y hy
    let := s.star
    obtain ⟨A, i, hi⟩ := s.horizon.embed d Y hy
    exact ⟨F A, i, hi⟩
  obtain ⟨l⟩ := linked H (matched s) p
  refine ⟨H, l, fun d A A' => ?_⟩
  rw [← l.square (Horizon.red_killed F d A) (Horizon.red_killed F d A'),
    matched_cmp, seq_assoc]

open ArithmeticIntersections Arith

/-- In particular for the raw arithmetic window operations, with wire
window identification by `windowFlip`. -/
theorem arithmetic {R S : Arith} [SlopeTensor R] [SlopeTensor S] [EvalSimplex]
    {r : Reversal R S} {v : R.Place} {w : S.Place} [v.Central] [w.Central]
    (h : r.Reflects v w) (t : h.Agrees) (p : Choice v.Tors) :
    Calibrated (h.mirror t) p :=
  calibrated ..

end OAI.ArithmeticGeometry.Langlands.Aviary
