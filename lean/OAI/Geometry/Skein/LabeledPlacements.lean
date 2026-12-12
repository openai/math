import OAI.Geometry.ExoticSphere.Annulus.EndomorphismClasses

/-!
Matching labels and placing components to realize unary and binary tangle operations.
-/

namespace OAI.Geometry.Skein.TangleOperad

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Function EnhancedSewing PhasedTangle ExoticSphere.Annulus.BandDuality
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

private lemma card_fiber {A : Type*} [DecidableEq A] (a : A) {I : Type*} [Fintype I] (f : I → A) :
    Fintype.card {i // f i = a} =
      Multiset.countAddMonoidHom a (∑ i, ({f i} : Multiset A)) := by
  rw [map_sum]
  change _ = ∑ i, Multiset.count a {f i}
  simp_rw [Multiset.count_singleton, eq_comm (a := a)]
  rw [Finset.sum_boole, Fintype.card_subtype, Nat.cast_id]

private lemma match_multiset {A I J : Type*} [Fintype I] [Fintype J] {f : I → A} {g : J → A}
    (eq : (∑ i, ({f i} : Multiset A)) = ∑ j, {g j}) :
    ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  classical
  let e (a) : {i // f i = a} ≃ {j // g j = a} :=
    Fintype.equivOfCardEq (by rw [card_fiber, eq, ← card_fiber])
  exact ⟨.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map _ _).symm⟩

abbrev LabeledPlacements (F : TangleOperad) (h : PhaseMode)
    (N : Manifold.Collars.CollaredPiece 2) :=
  Multiset (Σ M : Manifold.Collars.CollaredPiece 2, Manifold.Collars.OrientedEmbedding M.inside
      N.inside × (F.nil h M).EndClass)

variable {F : TangleOperad} {h : PhaseMode} {L M N : Manifold.Collars.CollaredPiece 2}

namespace LabeledPlacements

def point (N : Manifold.Collars.CollaredPiece 2) (e : Manifold.Collars.OrientedEmbedding M.inside
      N.inside) (t : (F.nil h M).EndClass) :
    F.LabeledPlacements h N := {⟨M, e, t⟩}

def send (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    F.LabeledPlacements h M →+ F.LabeledPlacements h N :=
  Multiset.mapAddMonoidHom fun ⟨X, f, t⟩ => ⟨X, f.comp e, t⟩

lemma send_point (e : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (f : Manifold.Collars.OrientedEmbedding L.inside M.inside)
    (t : (F.nil h L).EndClass) :
    (send (N := N) e) (point M f t) = point N (f.comp e) t :=
  Multiset.map_singleton _ _

end LabeledPlacements
open LabeledPlacements

def RealizesInsertion (P : F.OperadLaws) (t : (F.nil h N).EndClass) (s : F.LabeledPlacements h N) :=
  ∃ (I : Type) (_ : Fintype I) (S : I → Manifold.Collars.CollaredPiece 2)
    (v : DisjointPlacements S N)
    (x : ∀ i, (F.nil h (S i)).EndClass),
    v.actOnClasses P h x = t ∧ (∑ i, point N (v.e i) (x i)) = s

variable {P : F.OperadLaws}

namespace RealizesInsertion

lemma det {t u : (F.nil h N).EndClass} {s r}
    (y : RealizesInsertion P t s) (z : RealizesInsertion P u r) (eq : s = r) : t = u := by
  obtain ⟨I, fi, S, v, x, rfl, rfl⟩ := y
  obtain ⟨J, fj, S', v', x', rfl, rfl⟩ := z
  obtain ⟨f, e⟩ := match_multiset eq
  have h : S = fun i => S' (f i) := funext fun i => congrArg Sigma.fst (e i)
  subst S
  replace e := fun i => sigma_mk_injective (e i)
  have hw : v = v'.reindex f f.injective := DisjointPlacements.ext fun i =>
    congrArg Manifold.Collars.OrientedEmbedding.f (congrArg Prod.fst (e i))
  have hx : x = fun i => x' (f i) := funext fun i => congrArg Prod.snd (e i)
  subst v; subst x
  exact (DisjointPlacements.actOnClasses_equiv P f v' x').symm

variable (P)

lemma single (t : (F.nil h M).EndClass) : RealizesInsertion P t (point M (.refl _) t) :=
  ⟨Unit, inferInstance, fun _ => M, .single (.refl _), fun _ => t,
    DisjointPlacements.actOnClasses_unit _ () _ rfl _, Fintype.sum_unique _⟩

lemma rest (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) :
    RealizesInsertion P ((F.nil h M).idClass (F.objectOfBasedTangle emptyTangle)) 0 :=
  ⟨Empty, inferInstance, Empty.elim, ⟨fun i => i.elim, fun i => i.elim⟩, _,
    DisjointPlacements.actOnClasses_vacuum _ P, by simp⟩

variable {P}

lemma arrange {I : Type} [Fintype I] {S : I → Manifold.Collars.CollaredPiece 2}
    (v : DisjointPlacements S N)
    {x : ∀ i, (F.nil h (S i)).EndClass} {s : ∀ i, F.LabeledPlacements h (S i)}
    (hs : ∀ i, RealizesInsertion P (x i) (s i)) :
    RealizesInsertion P (v.actOnClasses P h x) (∑ i, (send (N := N) (v.e i)) (s i)) := by
  choose J fj T w y tone score using hs
  have split : InputPartition (@Sigma.mk I J) := Function.bijective_id
  refine ⟨Σ i, J i, inferInstance, fun z => T z.1 z.2,
    v.subst split w, fun z => y z.1 z.2, ?_, ?_⟩
  · rw [DisjointPlacements.actOnClasses_subst]
    exact congrArg _ (funext tone)
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← score i, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [DisjointPlacements.e_subst, send_point]

lemma unaryClass (B : EmptyBoundaryOps) (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    {t} {s : F.LabeledPlacements h M} (p : RealizesInsertion P t s) :
    RealizesInsertion P ((P.unaryClass B h M N e).mapEndClass t) ((send e) s) := by
  rw [← DisjointPlacements.actOnClasses_single]
  have z :=
    arrange (S := fun _ => M) (N := N) (.single e) (x := fun _ => t) (s := fun _ => s) (fun _ => p)
  rw [Fintype.sum_unique] at z
  exact z

lemma binaryClass (B : EmptyBoundaryOps) (L M N : Manifold.Collars.CollaredPiece 2)
    (e : TangleCategory.SplitPlace L.inside M.inside N.inside)
    {t u} {s : F.LabeledPlacements h L} {r : F.LabeledPlacements h M} (p : RealizesInsertion P t s)
      (q : RealizesInsertion P u r) :
    RealizesInsertion P ((P.binaryClass B h L M N e).mapEndClass₂ t u) (send e.l s +
        send e.r r) := by
  rw [← DisjointPlacements.actOnClasses_binary P B (both L M) e (both t u)]
  have z := arrange (.binary (both L M) e) (x := both t u) (s := both s r) (both p q)
  rw [Fintype.sum_bool, add_comm] at z
  exact z

end RealizesInsertion

end

end OAI.Geometry.Skein.TangleOperad
