import OAI.Geometry.ExoticSphere.Annulus.DisjointFamilies
import OAI.Geometry.ExoticSphere.PageCuts.SeparatingDiagrams
import OAI.Geometry.Skein.FramedCurve.Pushforward
import OAI.Geometry.Skein.PerfectActionComparison

/-!
Compression relative to a framed sample gives full faithfulness on the corresponding sector.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Decomposition Manifold.Collars.InteriorCuts Skein.EnhancedSewing Skein.PhasedTangle
  Skein.FramedCurve
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.FramedFamily Skein.Cylinder

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

namespace AdmitsCollarMotion

variable {M N : Manifold.Collars.OrientedManifold 3} {i : Manifold.Collars.OrientedEmbedding M N}
    {w : Frame M.toOpenManifold} {v : Frame N.toOpenManifold}

def Stays (w : Frame M.toOpenManifold) (k : Manifold.Collars.OrientedEmbedding M M) :=
  ∃ f : ℝ → Manifold.Collars.OrientedEmbedding M M, f 0 = .refl _ ∧ f 1 = k ∧
    PlacementFamily R unitInterval f ∧ ∀ t, pullFrame M.toOpenManifold (f t).f w = w

open scoped _root_.Topology in
private lemma fixed (k : Manifold.Collars.OrientedEmbedding M M) (h : ∀ x ∈ Skein.TangleCategory.support w,
      k.f =ᶠ[𝓝 x] id) :
    pullFrame _ k.f w = w := by
  funext x
  by_cases hx : x ∈ Skein.TangleCategory.support w
  · rw [pullFrame_germ w (h x hx), pullFrame_id]
  have z : k.f x ∉ Skein.TangleCategory.support w := fun a => hx ((k.inj (h _ a).eq_of_nhds) ▸ a)
  exact (zero_of_off ((placeHere k x).supp_iff.not.mpr z)).trans (zero_of_off hx).symm

lemma inverse (h : AdmitsCollarMotion i (Skein.TangleCategory.support w)) (a : PushesFrame i w v) :
    ∃ j : Manifold.Collars.OrientedEmbedding N M, pullFrame _ j.f w = v ∧ Stays w (i.comp j) ∧
      Stays v (j.comp i) := by
  obtain ⟨f, o, c, m, r, q⟩ := h
  have vf (t) : pullFrame _ (f t).f v = v := by
    apply fixed
    rw [a.supp_eq]
    rintro _ ⟨x, hx, rfl⟩; exact q t x hx
  have fw : PlacementFamily R unitInterval f := fun z _ =>
    (smoothAt_of_global (A := R.prod N.toOpenManifold) (B := N.toOpenManifold) c z).smoothGermWithin
  let j := pull (f 1) i (fun x => r (mem_range_self x))
  have eq : i.f ∘ j.f = (f 1).f := funext fun _ => pull_val ..
  refine ⟨j, ?_, ?_, f, Manifold.Collars.OrientedEmbedding.ext_fun o,
      Manifold.Collars.OrientedEmbedding.ext_fun eq.symm, fw, vf⟩
  · funext x
    rw [← a.back', (placeHere _ _).smoothAt.pullFrame_comp (placeHere _ _).smoothAt, eq, vf]
  let g (t : ℝ) := pull (i.comp (f t)) i (fun x => m t (mem_range_self x))
  have comm (t x) : i.f ((g t).f x) = (f t).f (i.f x) := pull_val ..
  refine ⟨g, Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => i.inj ?_),
    Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => i.inj ?_), ?_, ?_⟩
  · rw [comm, o]; rfl
  · exact (comm _ _).trans (congrFun eq.symm _)
  · apply PlacementFamily.of_then _ (.const i)
    erw [show (fun t => (g t).comp i) = fun t => i.comp (f t) from
      funext fun t => Manifold.Collars.OrientedEmbedding.ext_fun (funext (comm t))]
    exact (PlacementFamily.const i).thenP fw
  intro t
  apply fixed
  intro x hx
  filter_upwards [i.embedding.continuous.continuousAt.eventually (q t x hx)] with y hy
  exact i.inj ((comm t y).trans hy)

end AdmitsCollarMotion
end PageCuts

end

end OAI.Geometry.ExoticSphere
