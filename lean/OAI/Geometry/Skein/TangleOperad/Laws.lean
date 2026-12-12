import OAI.CategoryTheory.BigradedDG.Morita.MultivariableFunctors
import OAI.Geometry.Skein.TangleOperad

/-!
Tangle assignments with unary and binary insertion laws and a generation condition.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.BigradedDG.Morita
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Multimap

structure CategoryTheory.BigradedDG.Morita.BundledCategory.Multimap.Binary
    {S : Bool → Morita.BundledCategory} {U : Morita.BundledCategory} {f}
    (s : Morita.BundledCategory.Multimap S U f) where
  arrow : Morita.QuasiFunctor ((S false).underlying ⊠ (S true).underlying) U.underlying (fun x => f (both x.1 x.2))
  arrow_h {x y x' y'}
    (a : (S false).cohomology x x') (b : (S true).cohomology y y') (h : HomologicalZero a ∨ HomologicalZero b) :
    arrow.mapCohomology₂ a b = s.map (x := both x y) (y := both x' y') (both a b)

abbrev CategoryTheory.BigradedDG.Morita.BundledCategory.Multimap.Binary.bi
    {S : Bool → Morita.BundledCategory} {U : Morita.BundledCategory} {f}
    {s : Morita.BundledCategory.Multimap S U f} (b : s.Binary) : Morita.BundledCategory.Bifunctor
      (S false) (S true) U :=
  ⟨_, b.arrow⟩

namespace Geometry.Skein.TangleOperad

structure OperadLaws (F : TangleOperad) where
  generates {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Color h M) :
    (F.category i).Generates (F.objectOfTangle i)

  onMorphisms {h : PhaseMode} {I : Type} [Finite I]
    {M : I → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ t, Color h (M t)) (k : Color h N) (p : Insertion (fun t => (i t).background) k.background) :
    Morita.BundledCategory.GradedMultimap (fun t => F.category (i t)) (F.category k) (F.insertion i k p)

  binary {h : PhaseMode} {M : Bool → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ t, Color h (M t)) (k : Color h N) (p : Insertion (fun t => (i t).background) k.background) :
    (onMorphisms i k p).toMultimap.Binary

  compatible_objects {h : PhaseMode} {I : Type} [Finite I]
    {M : I → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ t, Color h (M t)) (k : Color h N) (p : Insertion (fun t => (i t).background) k.background)
    (a : ∀ t, DecoratedTangle (i t).background) :
    (F.category k).Isomorphic (F.insertion i k p (fun t => F.objectOfTangle (i t) (a t))) (F.objectOfTangle k (p.insert a))

  unit {h : PhaseMode} {I : Type} [Finite I] [Subsingleton I]
    {M : I → Manifold.Collars.CollaredPiece 2}
    (i : ∀ t, Color h (M t)) (t : I) :
    PartialNatIso (onMorphisms i (i t) (.unit _ t)).toMultimap (.proj _ t)

  subst {h : PhaseMode} {I : Type} [Finite I]
    {M : I → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ t, Color h (M t)) (k : Color h N) (p : Insertion (fun t => (i t).background) k.background)
    {K : Type} [Finite K] {L : K → Manifold.Collars.CollaredPiece 2} (j : ∀ t, Color h (L t))
    {J : I → Type} [∀ t, Finite (J t)] {r : ∀ t, J t → K} (hr : InputPartition r)
    (q : ∀ t, Insertion (fun u => (j (r t u)).background) (i t).background) :
    PartialNatIso (onMorphisms j k (p.subst _ hr q)).toMultimap
      ((onMorphisms i k p).toMultimap.subst (T := fun t => F.category (j t)) r
        (fun t => (onMorphisms (fun u => j (r t u)) (i t) (q t)).toMultimap))

  forget_compatible {I : Type} [Finite I]
    {M : I → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ t, Color .lifted (M t)) (k : Color .lifted N) (p : Insertion (fun t => (i t).background) k.background) :
    PartialNatIso ((onMorphisms i k p).toMultimap.post (F.forgetPhase k))
      ((onMorphisms (fun t => (i t).forgetPhase) k.forgetPhase p.forget).toMultimap.pre (fun t => F.forgetPhase (i t)))

  erase_actual {M : Manifold.Collars.CollaredPiece 2} (i : Color .lifted M) (a : DecoratedTangle i.background) :
    (F.category i.forgetPhase).Isomorphic ((F.forgetPhase i).obj (F.objectOfTangle i a)) (F.objectOfTangle i.forgetPhase a.forget)

  path {h : PhaseMode} {I : Type} [Finite I]
    {M : I → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ t, Color h (M t)) (k : Color h N)
    (p : unitInterval → Insertion (fun t => (i t).background) k.background)
    (hp : InsertionFamily FramedFamily.R (s := unitInterval) p) :
    PartialNatIso (onMorphisms i k (p 0)).toMultimap (onMorphisms i k (p 1)).toMultimap

  compatible_paths {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Color h M)
    (a : unitInterval → DecoratedTangle i.background) (ha : DecoratedTangleFamily FramedFamily.R (s := unitInterval) a) :
    (F.category i).Isomorphic (F.objectOfTangle i (a 0)) (F.objectOfTangle i (a 1))

namespace OperadLaws

variable {F : TangleOperad} (P : OperadLaws F) {h : PhaseMode}
  {M N L : Manifold.Collars.CollaredPiece 2}

abbrev one (i : Color h M) (k : Color h N) (p : Unary i.background k.background) :
    F.category i ⥤ₕ F.category k :=
  (P.onMorphisms (fun _ => i) k p).unary

lemma one_h (i : Color h M) (k : Color h N) (p : Unary i.background k.background)
    {x y} (a : (F.category i).cohomology x y) :
    (P.one i k p).mapCohomology a =
      (P.onMorphisms (fun _ => i) k p).map (x := fun _ => x) (y := fun _ => y) (fun _ => a) :=
  Morita.BundledCategory.GradedMultimap.unary_h _ _

def unit_one (i : Color h M) :
    Morita.BundledCategory.CohomologyNatIso (P.one i i (.unit _ ())) (F.category i).identity where
  app x := (P.unit (fun _ => i) ()).app (fun _ => x)
  naturality {x y} a := by
    rw [one_h, Morita.BundledCategory.identity_h]
    exact (P.unit (fun _ => i) ()).square (x := fun _ => x) (y := fun _ => y)
      (fun _ => a) (fun _ _ _ _ => rfl)

private lemma one_split : InputPartition (fun _ : Unit => fun u : Unit => u) :=
  ⟨by rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ _; rfl, fun _ => ⟨⟨(), ()⟩, rfl⟩⟩

abbrev insertFamily {a : Background h M} {b : Background h N} {c : Background h L}
    (p : Unary b c) (q : Unary a b) : Unary a c :=
  p.subst _ one_split (fun _ => q)

def insertFamily_unary (j : Color h M) (i : Color h N) (k : Color h L)
    (p : Unary i.background k.background) (q : Unary j.background i.background) :
    Morita.BundledCategory.CohomologyNatIso (P.one j k (insertFamily p q))
      ((P.one i k p).after (P.one j i q)) where
  app x := (P.subst (fun _ => i) k p (fun _ => j) one_split (fun _ => q)).app (fun _ => x)
  naturality {x y} a := by
    rw [Morita.BundledCategory.QuasiFunctor.after_h, one_h, one_h, one_h]
    exact (P.subst (fun _ => i) k p (fun _ => j) one_split (fun _ => q)).square
      (x := fun _ => x) (y := fun _ => y) (fun _ => a) (fun _ _ _ _ => rfl)

def erase_one (i : Color .lifted M) (k : Color .lifted N) (p : Unary i.background k.background) :
    Morita.BundledCategory.CohomologyNatIso ((F.forgetPhase k).after (P.one i k p))
      ((P.one i.forgetPhase k.forgetPhase p.forget).after (F.forgetPhase i)) where
  app x := (P.forget_compatible (fun _ => i) k p).app (fun _ => x)
  naturality {x y} a := by
    rw [Morita.BundledCategory.QuasiFunctor.after_h, Morita.BundledCategory.QuasiFunctor.after_h,
        one_h, one_h]
    exact (P.forget_compatible (fun _ => i) k p).square
      (x := fun _ => x) (y := fun _ => y) (fun _ => a) (fun _ _ _ _ => rfl)

def path_one (i : Color h M) (k : Color h N)
    (p : unitInterval → Unary i.background k.background)
    (hp : InsertionFamily FramedFamily.R (s := unitInterval) p) :
    Morita.BundledCategory.CohomologyNatIso (P.one i k (p 0)) (P.one i k (p 1)) :=
  (P.path (fun _ => i) k p hp).focus (.single _)

variable {B : Bool → Manifold.Collars.CollaredPiece 2}
  (i : ∀ t, Color h (B t)) (k : Color h N) (p : Insertion (fun t => (i t).background) k.background)

abbrev two :
    Morita.BundledCategory.Bifunctor (F.category (i false)) (F.category (i true)) (F.category k) :=
  (P.binary i k p).bi

lemma two_h {x y x' y'}
    (a : (F.category (i false)).cohomology x x') (b : (F.category (i true)).cohomology y y')
      (h : HomologicalZero a ∨ HomologicalZero b) :
    (P.two i k p).mapCohomology₂ a b =
      (P.onMorphisms i k p).map (x := both x y) (y := both x' y') (both a b) :=
  (P.binary i k p).arrow_h a b h

end OperadLaws
end Geometry.Skein.TangleOperad

end

end OAI

namespace OAI.Geometry.Skein.TangleOperad.OperadLaws

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open EnhancedSewing PhasedTangle

structure Full {F : TangleOperad} (P : F.OperadLaws) : Prop where
  ff_one {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2}
    (i : Color h M) (k : Color h N) (p : Unary i.background k.background)
    (cover : Function.Surjective (p.placements ()).f) :
    (P.one i k p).underlying.FullyFaithful
  ff_two {h : PhaseMode} {M : Bool → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ t, Color h (M t)) (k : Color h N) (p : Insertion (fun t => (i t).background) k.background)
    (cover : ∀ z, ∃ t, z ∈ Set.range (p.placements t).f) :
    (P.two i k p).underlying.FullyFaithful
  gen {h : PhaseMode} {I : Type} [Finite I] {M : I → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ t, Color h (M t)) (k : Color h N) (p : Insertion (fun t => (i t).background) k.background)
    (occ : ∀ t, Nonempty (DecoratedTangle (i t).background))
    (cover : ∀ z, ∃ t, z ∈ Set.range (p.placements t).f) :
    (F.category k).Generates (F.insertion i k p)
  scalar {h : PhaseMode} {N : Manifold.Collars.CollaredPiece 2}
    (k : Color h N) (a : DecoratedTangle k.background) (empty : IsEmpty N.inside.X) :
    Function.Bijective (fun t : ℂ => t • (F.category k).one (F.objectOfTangle k a))

end

end OAI.Geometry.Skein.TangleOperad.OperadLaws
