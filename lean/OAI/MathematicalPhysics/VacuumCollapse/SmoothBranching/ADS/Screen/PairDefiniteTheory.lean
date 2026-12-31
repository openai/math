module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Palette

/-!
# Definiteness of the wall pairing

For the reflecting proof, ADS qscreen (Green reciprocity) and qpre
(pulse responses). The invariant mean in the pairing need not be
positive-definite on general fields, but it is on our fields of
finite interaction order in phase. On wall palettes we have a
quantitative bound and can test arcs by pairing.

The API here is proved separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

public section

open ZoomCalc Echo Wave Wave.Lab

variable [Request] [Design] [Block] [Loom]

class PairDefiniteTheory : Prop where
  definite {f : WallTen} {r : ℝ} :
    PerW f → RegularZ r (Function.uncurry f) Set.univ →
    (∀ x, Phase.Spectral (fun θ => f θ x)) →
    pairW f f = 0 → f = 0

  price {P : Plan} {k : ℝ} {f : WallTen} {v : ℝ} :
    P.Valid k → P.Face k f → Price v (pairW f f) →
    ∀ θ x, Price (v / 2 - 16 * k) (f θ x)

  /-- Test for pointwise arcs by pairing with fields on the same path. -/
  arc {P : Plan} {k : ℝ} {f : K → WallTen} {v : ℝ} :
    P.Valid k → (∀ t ∈ delta, P.Face k (f t)) →
    (∀ t ∈ delta, ∀ θ x, Price v (f t θ x)) →
    (∀ s ∈ delta, Arc (fun t => pairW (f s) (f t))) →
    ∀ θ x, Arc (fun t => f t θ x)

theorem PairDefiniteTheory.definite_face [PairDefiniteTheory]
    {P : Plan} {k : ℝ} {f : WallTen} (hf : P.Face k f)
    (h : pairW f f = 0) : f = 0 :=
  definite hf.perW hf.regularZ (fun x => ⟨_, hf.order x⟩) h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
