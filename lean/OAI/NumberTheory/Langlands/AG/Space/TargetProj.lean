module

import OAI.NumberTheory.Langlands.AG.Affine

public import OAI.NumberTheory.Langlands.AG.RelativeProp

/-! Perfection over a perfect base -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Space.perfection

open Langlands

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Y X' Y' : Space k} {f : X ⟶ Y}

variable [PerfectLocal p Y] [Zariski Y]

lemma lateral {a : X' ⟶ X} {b : X' ⟶ Y'} {g : Y' ⟶ Y}
    [PerfectLocal p Y'] [Zariski Y'] (s : IsPullback a b f g) :
    IsPullback (a.perfection p) (proj p X') (proj p X) a := by
  have : IsPerfect p Y := PerfectLocal.isPerfect _
  have : IsPerfect p Y' := PerfectLocal.isPerfect _
  refine .of_bot ?_ (a.perfection_proj p) s
  rw [← Hom.perfection_proj, ← Hom.perfection_proj]
  exact (s.perfection p).paste_vert (.of_vert_isIso ⟨g.perfection_proj p⟩)

lemma lateral_affine [TargetLocal (k := k) Affine] (r : Representable f) :
    Affine (proj p X) := by
  have := r.relZariski.dom
  refine TargetLocal.mk_local (relZariski _) fun A x => ?_
  apply ((PerfectLocal.zarEquiv (p := p)).surj (f.app x)).mono
  rintro B φ ⟨z,e⟩
  have s := pb.isPullback f (ofPoint z)
  have i := r s
  have h : ofPoint (X.map φ x) ≫ f = Spec.map (core.proj p B) ≫ ofPoint z := by
    erw [← ofPoint_map,ofPoint_comp]
    congr 1
    exact ((f.naturality φ x).trans e.symm)
  exact BaseStable.factor Affine (lateral p s) (affine_proj p _)
    (pb.isPullback ..) (s.lift _ _ h) (s.lift_fst ..)

end OAI.NumberTheory.Langlands.AG.Space.perfection
