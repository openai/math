module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.DegreeEstimates
public import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeProjective
import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeBezout
import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeHypersurface
import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeCut

/-!
# Degree estimates

Instantiates `Family.DegreeEstimates` as required for assemblies.

* For validation of the Hilbert polynomial definition and exact floor
  degree from the statement, see
  `OAI.AlgebraicGeometry.ZilberPink.AG.DegreeProjective`, lemmas
  `Degree.projHilbertPoly_spec`,
  `Degree.projHilbertPoly_unique`,
  `Degree.projDegree_cast` (and `Degree.projHilbertPoly_dim` for an
  irreducible set).
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Degree

instance : Family.DegreeEstimates where
  deg := deg
  bezout {I} := by
    rintro _ s d hd ⟨p,h,e⟩
    simpa only [univ_inter, deg_univ, one_mul, dimZ_univ_pi_complex] using
      intersect (zi_univ_pi_complex I) zc_univ hd p h e
  cut := by
    intro I _ s hs hc
    refine ⟨{p | p.totalDegree ≤ deg s ∧ ∀ x ∈ s, MvPolynomial.aeval x p = 0},
      fun _ h => h.1, Set.ext fun x => ⟨fun hx _ h => h.2 x hx, fun hx => ?_⟩⟩
    by_contra n
    obtain ⟨p,hp,h,g⟩ := separate hs hc n
    exact g (hx p ⟨hp,h⟩)
  section_le := by
    rintro I _ s t hs hc ⟨p,h,e⟩
    simpa using intersect hs hc le_rfl p h e
  projection f hs _ := by rw [deg_zcl]; exact projection hs f
  slice_eq h := deg_slice h
  proj_pos := projDegree_pos

end OAI.AlgebraicGeometry.ZilberPink.AG
