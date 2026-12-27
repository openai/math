module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.TrioExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Reps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common CategoryTheory
open scoped TensorProduct
namespace Coord

variable {V W X : CRep ℚ_[p] (Gp p)}
  (c : Coord V) (d : Coord W) (e : Coord X)
  (f : V ⟶ W) (g : W ⟶ X)
  {R S : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S]

@[no_expose]
noncomputable def rep (f : V ⟶ W) (a w : R) : Trio.Hom (c.cube a w) (d.cube a w) := by
  exact c.cord d f a w

@[no_expose]
noncomputable def repVert (f : V ⟶ W) (w : R) :
    c.coker w (Band.core p) →ₗ[R] d.coker w (Band.core p) := by
  exact c.cordVert d f w

lemma proj_rep (a w : R) (x) :
    d.proj a w ((c.rep d f a w).h1 x) = c.repVert d f w (c.proj a w x) := by
  exact c.proj_cord d f a w x

lemma rep_id (a w : R) : c.rep c (𝟙 V) a w = Trio.id _ := by
  exact c.cord_id a w

lemma rep_comp (a w : R) : c.rep e (f ≫ g) a w = (d.rep e g a w).comp (c.rep d f a w) := by
  exact c.cord_comp d e f g a w

lemma cubeMap_rep (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {a a' w w'} (ha : σ a = a') (hw : σ w = w') :
    (d.cubeMap σ hσ ha hw).comp (c.rep d f a w) =
      (c.rep d f a' w').comp (c.cubeMap σ hσ ha hw) := by
  exact c.cubeMap_cord d f σ hσ ha hw

variable [IsModuleTopology ℚ_[p] V] [IsModuleTopology ℚ_[p] W] [IsModuleTopology ℚ_[p] X]
  [CompleteSpace R]
omit [IsModuleTopology ℚ_[p] X] [CompleteSpace R] in
-- uniform hypotheses on spaces.
lemma rep_ses [IsModuleTopology ℚ_[p] X] [CompleteSpace R]
    (hf : Function.Injective f.hom) (h : Function.Exact f.hom g.hom)
    (hg : Function.Surjective g.hom) (a w : R) :
    Trio.Ses (c.rep d f a w) (d.rep e g a w) := by
  exact c.cord_ses d e f g hf h hg a w

lemma rep_exp (a : R) (r : R) (x) :
    (c.rep d f a 0).h1 (c.exp a (r ⊗ₜ x)) = d.exp a (r ⊗ₜ DR.map (base p) f x) := by
  exact c.cord_exp d f a r x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
