import OAI.Geometry.ExoticSphere.Annulus.DisjointFamilies
import OAI.Geometry.ExoticSphere.Annulus.PlateComparison
import OAI.Geometry.Skein.PerfectActionComparison

/-!
Compatible fully faithful comparisons preserve the degree bounds on maps between two objects.
-/

/-! ## Transporting the test through `Skein.TangleOperad` -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Decomposition Skein.EnhancedSewing Annulus.BandDuality Annulus.ParallelCores.PlanarLines

variable {S T U : Morita.BundledCategory}

abbrev DetectsClasses (f : S ⥤ₕ T) (x y : S) : Prop :=
  BarComparison (f.mapCohomology (x := x) (y := y))

namespace DetectsClasses
variable {f : S ⥤ₕ T} {x y x' y' : S}

lemma of_equivalent (h : DetectsClasses f x y) {g : S ⥤ₕ T}
    (p : Morita.BundledCategory.CohomologyNatIso f g) :
    DetectsClasses g x y :=
  h.transport _ (.id _) ((p.app x).transportHom (p.app y))
    bijective_id (Morita.CohomologyIso.transportHom_bijective ..)
      (fun a => (p.naturality a).transportHom.symm)

lemma post (f : S ⥤ₕ T) (g : T ⥤ₕ U) (ff : g.underlying.FullyFaithful) (x y : S) :
    DetectsClasses f x y ↔ DetectsClasses (g.after f) x y :=
  barComparison_iff _ _ (.id _) g.mapCohomology bijective_id (ff _ _) (g.after_h f)

lemma pre (f : S ⥤ₕ T) (ff : f.underlying.FullyFaithful) (g : T ⥤ₕ U) (x y : S) :
    DetectsClasses (g.after f) x y ↔ DetectsClasses g (f.obj x) (f.obj y) :=
  barComparison_iff _ _ f.mapCohomology (.id _) (ff _ _) bijective_id
    (fun a => (g.after_h f a).symm)

private abbrev extend (p : S.Retract x x') (q : S.Retract y y') :
    Morita.CohomologyMap (S.homComplex x y) (S.homComplex x' y') :=
  (Morita.CohomologyMap.atLeft (S.underlying.compPair ..) q.deg_inl).comp
    (Morita.CohomologyMap.atRight (S.underlying.compPair ..) p.deg_out)

private abbrev retractClass (p : S.Retract x x') (q : S.Retract y y') :
    Morita.CohomologyMap (S.homComplex x' y') (S.homComplex x y) :=
  (Morita.CohomologyMap.atLeft (S.underlying.compPair ..) q.deg_out).comp
    (Morita.CohomologyMap.atRight (S.underlying.compPair ..) p.deg_inl)

private lemma cancel (p : S.Retract x x') (q : S.Retract y y') (a) :
    retractClass p q (extend p q a) = a := by
  change q.out ⋄ ((q.inl ⋄ (a ⋄ p.out)) ⋄ p.inl) = a
  rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc, p.id, Morita.cohomComp_id,
      ← Morita.cohomComp_assoc, q.id, Morita.id_cohomComp]

lemma retract (h : DetectsClasses f x' y') (p : S.Retract x x') (q : S.Retract y y') :
    DetectsClasses f x y where
  bounded := by
    intro d a g n
    refine h.bounded ((extend (p.map f) (q.map f)).map_degree g) ?_
    intro e; apply n; rw [← cancel (p.map f) (q.map f) a, e, map_zero]
  gap := by
    constructor
    · intro d hd a g e
      have z : extend p q a = 0 := by
        apply h.gap.inj hd ((extend p q).map_degree g)
        change f.mapCohomology (q.inl ⋄ (a ⋄ p.out)) = 0
        rw [f.h_mul, f.h_mul, e]
        simp
      rw [← cancel p q a, z, map_zero]
    · intro d hd a g
      obtain ⟨b, l, r⟩ := h.gap.surj hd ((extend (p.map f) (q.map f)).map_degree g)
      refine ⟨retractClass p q b, (retractClass p q).map_degree l, ?_⟩
      change f.mapCohomology (q.out ⋄ (b ⋄ p.inl)) = _
      rw [f.h_mul, f.h_mul, r]
      exact cancel (p.map f) (q.map f) a

lemma of_isomorphic (h : DetectsClasses f x y) (p : S.Isomorphic x x') (q : S.Isomorphic y y') :
    DetectsClasses f x' y' :=
  h.retract p.symm.some.retract q.symm.some.retract

section
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {F : Skein.TangleOperad.PerfectAction H R}
  {P : F.action.OperadLaws}

lemma extendOne (c : F.Comparison P) {h : PhaseMode} {s t : PhasedSite h} (p : UnaryOp s t)
    (a b : PhasedTangle s)
    (e : BarComparison ((R.one p).mapCohomology (i := a) (i' := b))) :
    DetectsClasses (P.inducedFunctorOne p) (F.action.objectOfBasedTangle a)
      (F.action.objectOfBasedTangle b) :=
  let f : (R.C s).bundled ⥤ₕ (R.C t).bundled := ⟨_, R.one p⟩
  (pre (H.hull (R.C s)).inclusionFunctor (H.hull (R.C s)).fullyFaithful
      (P.inducedFunctorOne p) a b).mp
    (of_equivalent ((post f (H.hull (R.C t)).inclusionFunctor (H.hull (R.C t)).fullyFaithful a b).mp
          e) (c.compareUnary p).symm)

lemma twoSidedComparison (c : F.Comparison P) (iso : PlateComparisonCriterion R)
    (D : TwoSidedComparison) (w : Bool → PhasedTangle (closedSite .bare D.source.ambient))
    (hw : ∀ ν, (w ν).tangle.w = (D.source.links ν).w) :
    DetectsClasses (P.into .bare D.source.ambient.withoutBoundary D.target.ambient.withoutBoundary
        D.embed.embed)
      (F.action.objectOfBasedTangle (w false)) (F.action.objectOfBasedTangle (w true)) := by
  unfold Skein.TangleOperad.OperadLaws.into
  rw [DisjointPlacements.single_op R.emptyBoundaryOps]
  exact extendOne c _ _ _ (iso D w hw)

end

variable {F : Skein.TangleOperad} {h : PhaseMode} {X Y : Manifold.Collars.CollaredPiece 2}

abbrev ambientChamber (Z : Manifold.Collars.CollaredPiece 2) := Z.inside.withoutBoundary

abbrev identityPlacement (F : Skein.TangleOperad) (h : PhaseMode)
    (Z : Manifold.Collars.CollaredPiece 2) :=
  F.into h Z (ambientChamber Z) (.refl _)

private lemma identityPlacement_ff (P : F.OperadLaws) (h : PhaseMode)
    (Z : Manifold.Collars.CollaredPiece 2) :
    (P.into h Z (ambientChamber Z) (.refl _)).underlying.FullyFaithful :=
  (P.into_equiv h Z (ambientChamber Z) (.refl _) ⟨.refl _, .refl _, .refl _⟩).1

lemma placement_detects (P : F.OperadLaws) (i : Manifold.Collars.OrientedEmbedding X.inside
      Y.inside) (u v : F.nil h X)
    (e : DetectsClasses (P.into h (ambientChamber X) (ambientChamber Y) i)
      (identityPlacement F h X u) (identityPlacement F h X v)) :
    DetectsClasses (P.into h X Y i) u v :=
  have l : DetectsClasses (P.into h X (ambientChamber Y) i) u v :=
    of_equivalent ((pre _ (identityPlacement_ff P h X) (P.into h (ambientChamber X)
            (ambientChamber Y) i) u v).mpr e)
      (P.into_seq h X (ambientChamber X) (ambientChamber Y) (.refl _) i).symm
  (post (P.into h X Y i) _ (identityPlacement_ff P h Y) u v).mpr
    (l.of_equivalent (P.into_seq h X Y (ambientChamber Y) i (.refl _)))

variable {I : Type} [Finite I] {M : I → Manifold.Collars.CollaredPiece 2}

abbrev extendFamily (v : DisjointPlacements M X) := v.post (ambientChamber X) (.refl _)

lemma dry (P : F.OperadLaws) (v : DisjointPlacements M X)
    (i : Manifold.Collars.OrientedEmbedding X.inside Y.inside)
    (w : Bool → ∀ t, PhasedTangle (nil h (M t))) (z : Bool → ∀ t, F.nil h (M t))
    (matchup : ∀ ν t, (F.nil h (M t)).Isomorphic (F.objectOfBasedTangle (w ν t)) (z ν t))
    (e : DetectsClasses (P.into h (ambientChamber X) (ambientChamber Y) i)
      (F.objectOfBasedTangle ((extendFamily v).wire (w false))) (F.objectOfBasedTangle ((extendFamily v).wire (w true)))) :
    DetectsClasses (P.into h X Y i)
      (v.on F h (z false)) (v.on F h (z true)) :=
  have g (ν) : (F.nil h (ambientChamber X)).Isomorphic
      (F.objectOfBasedTangle ((extendFamily v).wire (w ν))) (identityPlacement F h X
          (v.on F h (z ν))) :=
    ((extendFamily v).actual P (w ν)).symm.trans
      (((extendFamily v).preserves_equivalence P (matchup ν)).trans
        ((v.then_into P h (ambientChamber X) (.refl _)).isomorphic (z ν)))
  placement_detects P i _ _ (e.of_isomorphic (g false) (g true))

end DetectsClasses
end PageCuts

end

end OAI.Geometry.ExoticSphere
