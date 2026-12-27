module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Live
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Result

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common Band

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V] (c : Coord V)
  {R S : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S] [CompleteSpace S]

/-- Comparison to étale family. -/
@[no_expose]
noncomputable def et_map (w : R) (hw : ‖w‖ < 1) :
    Trio.Hom (c.cube 1 w) (c.et w hw).liveTrio := by
  exact c.comparison w hw

lemma et_map_quasi (w : R) (hw : ‖w‖ < 1) : (c.et_map w hw).Quasi := by
  exact c.comparison_quasi w hw

lemma et_map_natural (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {w : R} {w' : S} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) (hs : σ w = w') :
    (c.etMap σ hσ hw hw' hs).comp (c.et_map w hw) =
      (c.et_map w' hw').comp (c.cubeMap σ hσ (map_one σ) hs) := by
  exact c.comparison_natural σ hσ hw hw' hs

def etEquiv (w : R) (hw : ‖w‖ < 1) :
    (c.cube 1 w).H1 ≃ₗ[R] (c.et w hw).liveTrio.H1 :=
  LinearEquiv.ofBijective _ (c.et_map_quasi w hw).bij1

lemma etEquiv_apply (w : R) (hw : ‖w‖ < 1) (x) :
    c.etEquiv w hw x = (c.et_map w hw).h1 x := rfl

def etProj (w : R) (hw : ‖w‖ < 1) :
    (c.et w hw).liveTrio.H1 →ₗ[R] c.coker w (core p) :=
  (c.proj _ _).comp (c.etEquiv w hw).symm.toLinearMap

lemma et_bound [NormOneClass R] (hc : c.Integral) (w : R) (hw : ‖w‖ < 1)
    (η : ℝ) (hη : 1 < η) (hv : Function.Bijective (c.v w (pt Band.c)))
    (hb : ∀ x, ‖x‖ ≤ η * ‖c.v w (pt Band.c) x‖) :
    (∀ x, ‖x‖ ≤ η^2 * ‖(c.et w hw).liveTrio.d0 x‖) ∧
    (∀ y, ∃ x, (c.et w hw).liveTrio.d1 x = y ∧ ‖x‖ ≤ η^2 * ‖y‖) ∧
    (∀ x, ∃ y, c.etProj w hw ((c.et w hw).liveTrio.q1 x) = c.qv w (core p) y ∧
      ‖y‖ ≤ η^2 * ‖x‖) ∧
    (∀ y, ∃ x, c.etProj w hw ((c.et w hw).liveTrio.q1 x) = c.qv w (core p) y ∧
      ‖x‖ ≤ η^2 * ‖y‖) := by
  exact c.et_bound_impl hc w hw (c.etEquiv w hw) (c.etEquiv_apply w hw) η hη hv hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
