module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Substitution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Board.PriceDisk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Faces

/-!
# Additional predicates used in disk results

* determinant equality for all capturing nuclear tests;
* strong fiber values at points of finite approximate limit;
* agreement with the formal Pro calculation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal

namespace Disk

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ}

/-- Supplement to disk formulas.

In `completion` one computes on formal simplex complexes by doing
the realization in Pro instead; thus faces and cochain products taken
there as well. If we have a paired model then the resulting cohomology
(for the projector piece) is isomorphic to a constant object, given
by the cohomology of the model in the original realization.
This works more generally, not just for disk growth. -/
structure Extras (D : Dock B) : Prop where
  width : B.WidthRule
  atom_mean {f : ℂ → ℝ} {μ : Mass} {p : ℂ} {L : ℝ}
    (hf : Curvature f μ) (ha : Near p f L) :
    μ.val {p} = 0 ∧ ExpMean f p L
  completion (Y : Test ⥤ D.Obj) (e : Y ⟶ Y) (Q : Pair D) (m : Models Y e Q)
    (C : Type 1) [LargeCategory C] [Abelian C] [HasLimits C]
    (H : D.Obj ⥤ C) [H.Additive] :
    let J : C ⥤ Pro C := Ind.yoneda.rightOp
    ∃ _ : Abelian (Pro C),
      (∃ c : Cube Y (H ⋙ J), Nonempty (c.Map c e)) ∧
      ∀ (c : Cube Y (H ⋙ J)) (p : c.Map c e) (q : Q.Reading H) (n : ℤ),
        Nonempty (image (HomologicalComplex.homologyMap p.map n) ≅ J.obj (q.chain.homology n))

end Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
