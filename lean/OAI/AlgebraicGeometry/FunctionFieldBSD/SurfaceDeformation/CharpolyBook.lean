module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Charpoly
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushRank
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection
public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

open Polynomial in
private lemma eigen_eval {R S M : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] {σ : R →+* S}
    (f : Module.End R M) (g : M →ₛₗ[σ] S) (u : S)
    (h : ∀ m, g (f m) = u * g m) (P : R[X]) (m : M) :
    g (aeval f P m) = P.eval₂ σ u * g m := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C, eval₂_C]; exact g.map_smulₛₗ _ _
  | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, eval₂_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, eval₂_mul, eval₂_X,
      map_mul, aeval_X, Module.End.mul_apply, h, ih, mul_assoc]

variable {S X : Scheme.{0}} {p : X ⟶ S} {d : ℕ}

lemma IsCover.rank_fwd [LocallyOfFinitePresentation p] (h : IsCover d p) :
    (X.𝒪.self.fwd p).VBOfRank d := by
  have := h.finite
  have := h.flat
  simpa using X.𝒪.vbOfRank_self.fwd p h.rank

/-- Cayley-Hamilton for a section of a line on a finite cover. -/
theorem IsCover.book [LocallyOfFinitePresentation p] (h : IsCover d p)
    {L : S.Line} {u} (hu : (p.lineMap L).Reg u) :
    ∃ P, Book d L P ∧ P.eval₂ p.rawMap u = 0 := by
  let g := X.𝒪.self.counit p
  have hg : g.IsPush := X.𝒪.self.isPush_counit p
  let w := g.postcomp (X.𝒪.self.smulMap u hu)
  let f := (hg.twist L).lift w
  obtain ⟨P,hP,e⟩ := charpoly_book f h.rank_fwd
  refine ⟨P,hP,funext fun x => ?_⟩
  change (stalkRaw x) (P.eval₂ p.rawMap u) = 0
  rw [Polynomial.hom_eval₂]
  change P.eval₂ ((p.map𝒪 x).comp (stalkRaw (p x))) (u x) = 0
  obtain ⟨s,hs⟩ := hg.bijective_sections.2 (1 : X.𝒪.Sections)
  have es : g x (s (p x) ()) = (1 : X.𝒪 x) :=
    congrArg (fun t : X.𝒪.Sections => t x ()) hs
  have eg := eigen_eval (endo f (p x)) (g x) (u x)
    ((hg.twist L).lift_apply w x) (P.map (stalkRaw (p x))) (s (p x) ())
  rw [Polynomial.eval₂_map, es, mul_one, e, LinearMap.zero_apply, map_zero] at eg
  exact eg.symm

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
