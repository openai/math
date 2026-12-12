import OAI.Geometry.Skein.Cylinder.DisjointPlacements
import OAI.Geometry.Skein.TangleOperad.Laws

/-!
Disjoint embeddings act on band labels compatibly with isotopy, composition and partition into
subfamilies.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.BandDuality

open Set Function Skein.EnhancedSewing Skein.PhasedTangle Skein.Cylinder

variable {I J : Type}

def DisjointPlacements (M : I → Manifold.Collars.CollaredPiece 2)
    (N : Manifold.Collars.CollaredPiece 2) :=
  Skein.Cylinder.DisjointPlacements (fun i => (M i).inside) N.inside

namespace DisjointPlacements

variable {M : I → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
  {h : PhaseMode} (v : BandDuality.DisjointPlacements M N)

abbrev embeddings := show Skein.Cylinder.DisjointPlacements (fun i => (M i).inside) N.inside from v

abbrev e := v.embeddings.e

lemma apart : Pairwise (fun i j => Disjoint (range (v.e i).f) (range (v.e j).f)) :=
  v.embeddings.disjointImages

lemma ext {v w : BandDuality.DisjointPlacements M N} (eq : ∀ i, (v.e i).f = (w.e i).f) : v = w := by
  cases v; cases w; congr
  exact funext fun i => Manifold.Collars.OrientedEmbedding.ext_fun (eq i)

def seed (h : PhaseMode) : InsertionSample (fun i => site (nil h (M i))) (site (nil h N)) :=
  ⟨v.e, v.apart, fun _ => decoratedTangle emptyTangle, decoratedTangle emptyTangle, fun _ => rfl⟩

variable [Finite I]

abbrev op (h : PhaseMode) := (v.seed h).insertion

lemma action_vacuum :
    (v.op h).insert (fun _ => decoratedTangle emptyTangle) = decoratedTangle emptyTangle :=
  (v.seed h).insert_inputs

lemma op_eq (p : Insertion (fun i => site (nil h (M i))) (site (nil h N)))
    (ee : ∀ i, (v.e i).f = (p.placements i).f)
    (foggy : p.insert (fun _ => decoratedTangle emptyTangle) = decoratedTangle emptyTangle) :
    v.op h = p :=
  Insertion.insertionSample_ext (funext fun i => Manifold.Collars.OrientedEmbedding.ext_fun (ee i))
    (fun _ => decoratedTangle emptyTangle)
    (v.action_vacuum.trans foggy.symm)

def wire (x : ∀ i, PhasedTangle (nil h (M i))) : PhasedTangle (nil h N) :=
  basedTangle _ ((v.op h).insert (fun i => decoratedTangle (x i)))

lemma preserves_vacuum : v.wire (h := h) (fun _ => emptyTangle) = emptyTangle :=
  congrArg (basedTangle _) v.action_vacuum

lemma forget_op : (v.op h).forget = v.op .bare := by
  symm
  refine v.op_eq _ (fun _ => rfl) ?_
  exact ((v.op h).forget_decoratedTangle (fun _ => decoratedTangle emptyTangle)).trans
    (congrArg DecoratedTangle.forget v.action_vacuum)

lemma wide {k} {B : Manifold.Gluing.OpenManifold k} {s : Set B.X}
    {v : B.X → BandDuality.DisjointPlacements M N}
    (wide : ∀ i, PlacementFamily B s (fun p => (v p).e i)) :
    InsertionFamilyOn B s (fun p => (v p).op h) := by
  refine InsertionSmooth.familyOn wide (fun _ _ => decoratedTangle emptyTangle)
    (fun _ => .const _) ?_
  simp_rw [DisjointPlacements.action_vacuum]
  exact .const _

abbrev «on» (F : Skein.TangleOperad) (h : PhaseMode) : (∀ i, F.nil h (M i)) → F.nil h N :=
  F.insertion (fun _ => Skein.TangleOperad.Color.empty _ _) (.empty _ _) (v.op h)

abbrev perfectMap {F : Skein.TangleOperad} (P : F.OperadLaws) (h : PhaseMode) :=
  P.onMorphisms (fun _ => Skein.TangleOperad.Color.empty _ _) (.empty _ _) (v.op h)

variable {F : Skein.TangleOperad}

lemma preserves_equivalence (P : F.OperadLaws) {x y : ∀ i, F.nil h (M i)}
    (hx : ∀ i, (F.nil h (M i)).Isomorphic (x i) (y i)) :
    (F.nil h N).Isomorphic (v.on F h x) (v.on F h y) :=
  (v.perfectMap P h).isomorphic hx

lemma actual (P : F.OperadLaws) (x : ∀ i, PhasedTangle (nil h (M i))) :
    (F.nil h N).Isomorphic (v.on F h (fun i => F.objectOfBasedTangle (x i)))
      (F.objectOfBasedTangle (v.wire x)) :=
  P.compatible_objects (fun _ => .empty _ _) (.empty _ _) (v.op h) (fun i => decoratedTangle (x i))

lemma erase (P : F.OperadLaws) (x : ∀ i, F.nil .lifted (M i)) :
    (F.nil .bare N).Isomorphic ((F.forgetPhase (.empty _ _)).obj (v.on F .lifted x))
      (v.on F .bare (fun i => (F.forgetPhase (.empty _ _)).obj (x i))) := by
  unfold «on»
  rw [← v.forget_op (h := .lifted)]
  exact (P.forget_compatible (fun _ => .empty _ _) (.empty _ _) (v.op _)).isomorphic x

abbrev Through (v : unitInterval → BandDuality.DisjointPlacements M N) : Prop :=
  ∀ r : ℝ → unitInterval, Retracts r → ∀ i,
    PlacementFamily Skein.FramedFamily.R unitInterval (fun p => (v (r p)).e i)

lemma invariant_of_isotopy (P : F.OperadLaws) (v : unitInterval →
      BandDuality.DisjointPlacements M N)
    (wide : Through v) (x : ∀ i, F.nil h (M i)) :
    (F.nil h N).Isomorphic ((v 0).on F h x) ((v 1).on F h x) :=
  (P.path (fun _ => .empty _ _) (.empty _ _) (fun t => (v t).op h)
    (fun r hr => DisjointPlacements.wide (wide r hr))).isomorphic x

section Subst
variable {K : I → Type} [∀ i, Finite (K i)]
variable {L : J → Manifold.Collars.CollaredPiece 2} {r : ∀ i, K i → J} (hr : InputPartition r)
  (w : ∀ i, BandDuality.DisjointPlacements (fun t => L (r i t)) (M i))

def subst : BandDuality.DisjointPlacements L N :=
  let p := (v.op .bare).subst (fun j => site (nil _ (L j))) hr (fun i => (w i).op .bare)
  ⟨p.placements, p.disjoint_ranges⟩

lemma e_subst (i t) :
    (v.subst hr w).e (r i t) = ((w i).e t).comp (v.e i) :=
  Insertion.placements_subst (v.op .bare) (fun j => site (nil _ (L j))) hr
    (fun i => (w i).op .bare) i t

lemma subst_eq (z : BandDuality.DisjointPlacements L N)
    (eq : ∀ i t, (v.e i).f ∘ ((w i).e t).f = (z.e (r i t)).f) :
    v.subst hr w = z := by
  refine ext (fun j => ?_)
  obtain ⟨i, t, rfl⟩ := hr.cover j
  rw [e_subst]
  exact eq i t

variable [Finite J]

lemma op_subst :
    (v.subst hr w).op h = (v.op h).subst (fun j => site (nil _ (L j))) hr
      (fun i => (w i).op h) := by
  apply op_eq
  · intro j
    obtain ⟨i, t, rfl⟩ := hr.cover j
    rw [e_subst, Insertion.placements_subst]
    rfl
  · change (v.op h).insert (fun i => ((w i).op h).insert (fun _ => decoratedTangle emptyTangle)) =
      decoratedTangle emptyTangle
    simp_rw [DisjointPlacements.action_vacuum]

lemma wire_subst (x : ∀ j, PhasedTangle (nil h (L j))) :
    (v.subst hr w).wire x = v.wire (fun i => (w i).wire (fun t => x (r i t))) := by
  unfold wire
  rw [op_subst]
  rfl

lemma on_subst (P : F.OperadLaws) (x : ∀ j, F.nil h (L j)) :
    (F.nil h N).Isomorphic ((v.subst hr w).on F h x)
      (v.on F h (fun i => (w i).on F h (fun t => x (r i t)))) := by
  unfold «on»
  rw [op_subst]
  exact (P.subst (fun _ => .empty _ _) (.empty _ _) (v.op h)
    (fun j => .empty _ (L j)) hr (fun i => (w i).op h)).isomorphic x

end Subst

lemma op_unit [Subsingleton I] (i : I) (v : BandDuality.DisjointPlacements M (M i))
    (hi : (v.e i).f = id) :
    v.op h = .unit (fun t => site (nil h (M t))) i :=
  v.op_eq _ (fun j => by cases Subsingleton.elim i j; exact hi) rfl

lemma on_unit [Subsingleton I] (P : F.OperadLaws) (i : I) (v : BandDuality.DisjointPlacements M
      (M i))
    (hi : (v.e i).f = id) (x : ∀ i, F.nil h (M i)) :
    (F.nil h (M i)).Isomorphic (v.on F h x) (x i) := by
  unfold «on»
  rw [op_unit i v hi]
  exact (P.unit (fun _ => .empty _ _) i).isomorphic x

lemma on_vacuum (P : F.OperadLaws) :
    (F.nil h N).Isomorphic (v.on F h (fun _ => F.objectOfBasedTangle emptyTangle))
      (F.objectOfBasedTangle emptyTangle) := by
  simpa only [preserves_vacuum] using v.actual (h := h) P (fun _ => emptyTangle)

lemma on_empty [IsEmpty I] (P : F.OperadLaws) (x : ∀ i, F.nil h (M i)) :
    (F.nil h N).Isomorphic (v.on F h x) (F.objectOfBasedTangle emptyTangle) :=
  (v.preserves_equivalence P (fun i => isEmptyElim i)).trans (v.on_vacuum P)

section

variable (f : J → I)

omit [Finite I] in
lemma fiber_splitter : InputPartition (fun i => @Subtype.val _ (fun j => f j = i)) :=
  (Equiv.sigmaFiberEquiv f).bijective

def reindex (hf : Injective f) : BandDuality.DisjointPlacements (fun j => M (f j)) N :=
  ⟨fun j => v.e (f j), fun _ _ h => v.apart (hf.ne h)⟩

variable [Finite J]

lemma on_reindex (P : F.OperadLaws) (hf : Injective f)
    (x : ∀ i, F.nil h (M i))
    (foggy : ∀ i ∉ range f, (F.nil h (M i)).Isomorphic (x i) (F.objectOfBasedTangle emptyTangle)) :
    (F.nil h N).Isomorphic (v.on F h x) ((v.reindex f hf).on F h (fun j => x (f j))) := by
  have sing (i : I) : Subsingleton {j // f j = i} :=
    ⟨fun a b => Subtype.ext (hf (a.prop.trans b.prop.symm))⟩
  let w (i : I) : BandDuality.DisjointPlacements (fun j : {j // f j = i} => M (f j.1)) (M i) :=
    ⟨fun j => Eq.rec (motive := fun b _ => Manifold.Collars.OrientedEmbedding (M (f j.1)).inside (M b).inside)
          (Manifold.Collars.OrientedEmbedding.refl _) j.prop,
      fun _ _ ne => (ne (Subsingleton.elim ..)).elim⟩
  rw [← v.subst_eq (fiber_splitter f) w (v.reindex f hf) (by rintro i ⟨j, rfl⟩; rfl)]
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.trans
    (v.preserves_equivalence P ?_) (v.on_subst _ _ P _).symm
  intro i
  by_cases hi : i ∈ range f
  · obtain ⟨j, rfl⟩ := hi
    exact (on_unit P (M := fun k : {k // f k = f j} => M (f k.1)) ⟨j, rfl⟩ (w _) rfl
      (fun t => x (f t.1))).symm
  · have : IsEmpty {j // f j = i} := ⟨fun j => hi ⟨_, j.prop⟩⟩
    exact (foggy _ hi).trans ((w _).on_empty P _).symm

end

section

variable {A : Manifold.Collars.CollaredPiece 2}

def single (e : Manifold.Collars.OrientedEmbedding A.inside N.inside) :
    BandDuality.DisjointPlacements (fun _ : Unit => A) N := Skein.Cylinder.DisjointPlacements.single
      e

lemma single_op (D : EmptyBoundaryOps) (e : Manifold.Collars.OrientedEmbedding A.inside N.inside) :
    (single e).op h = phasedUnary (D.one h A N e) := by
  apply op_eq
  · intro i; rw [show (phasedUnary (D.one h A N e)).placements i = _ from (D.unary_supported ..).1]
    rfl
  · exact congrArg decoratedTangle (D.unary_empty ..)

end

variable {D : Bool → Manifold.Collars.CollaredPiece 2}

def binary (D : Bool → Manifold.Collars.CollaredPiece 2)
    (e : Skein.TangleCategory.SplitPlace (D false).inside (D true).inside N.inside) :
    BandDuality.DisjointPlacements D N :=
  ⟨both e.l e.r, by
    rintro (_|_) (_|_) ne
    · exact (ne rfl).elim
    · exact e.disjointRanges
    · exact e.disjointRanges.symm
    · exact (ne rfl).elim⟩

variable {X : {A : Manifold.Collars.CollaredPiece 2} → Skein.TangleOperad.Color h A → Type}
  {s : ∀ i, Skein.TangleOperad.Color h (M i)} {k : Skein.TangleOperad.Color h N}
  {M' : I → Manifold.Collars.CollaredPiece 2} {s' : ∀ i, Skein.TangleOperad.Color h (M' i)}

private abbrev Post (N : Manifold.Collars.CollaredPiece 2)
    (X : {A : Manifold.Collars.CollaredPiece 2} → Skein.TangleOperad.Color h A → Type) :=
  Σ (A : Manifold.Collars.CollaredPiece 2) (s : Skein.TangleOperad.Color h A),
    Manifold.Collars.OrientedEmbedding A.inside N.inside × DecoratedTangle s.background × X s

omit [Finite I] in
private lemma compare
    (g : ∀ {M : I → Manifold.Collars.CollaredPiece 2} (s : ∀ i, Skein.TangleOperad.Color h (M i)),
      Insertion (fun i => (s i).background) k.background → (∀ i, X (s i)) → X k)
    (p : Insertion (fun i => (s i).background) k.background)
      (p' : Insertion (fun i => (s' i).background) k.background)
    (a : ∀ i, DecoratedTangle (s i).background) (a' : ∀ i, DecoratedTangle (s' i).background)
    (x : ∀ i, X (s i)) (x' : ∀ i, X (s' i))
    (e : ∀ i, (⟨_, _, p.placements i, a i, x i⟩ : Post N X) = ⟨_, _, p'.placements i, a' i, x' i⟩)
    (hit : p.insert a = p'.insert a') :
    g s p x = g s' p' x' := by
  cases show M = M' from funext (fun i => congrArg Sigma.fst (e i))
  replace e := fun i => sigma_mk_injective (e i)
  cases show s = s' from funext (fun i => congrArg Sigma.fst (e i))
  replace e := fun i => sigma_mk_injective (e i)
  cases show a = a' from funext (fun i => congrArg (fun t => t.2.1) (e i))
  cases show x = x' from funext (fun i => congrArg (fun t => t.2.2) (e i))
  cases Insertion.insertionSample_ext (funext (fun i => congrArg Prod.fst (e i))) a hit
  rfl

variable (B : EmptyBoundaryOps) (D : Bool → Manifold.Collars.CollaredPiece 2)
  (e : Skein.TangleCategory.SplitPlace (D false).inside (D true).inside N.inside)

private abbrev binaryIndex (D : Bool → Manifold.Collars.CollaredPiece 2) (h : PhaseMode)
    (i : Bool) :=
  Skein.TangleOperad.Color.ofBoundary (pairAt (nil h (D false)) (nil h (D true)) i)

private lemma binary_both
    (g : ∀ {M : Bool → Manifold.Collars.CollaredPiece 2} (s : ∀ i, Skein.TangleOperad.Color h
          (M i)),
      Insertion (fun i => (s i).background) (site (nil h N)) → (∀ i, X (s i)) → X (.empty h N))
    (x : ∀ i, X (.empty h (D i))) :
    g (fun _ => .empty _ _) ((binary D e).op h) x =
      g (binaryIndex D h) (phasedBinary (B.binaryOp _ _ _ _ e)) (both (x false) (x true)) := by
  refine compare (k := Skein.TangleOperad.Color.empty h N) @g _ _
    (fun _ => decoratedTangle emptyTangle)
    (both (decoratedTangle emptyTangle) (decoratedTangle emptyTangle)) _ _ ?_ ?_
  · rintro (_|_)
    · rw [show (phasedBinary _).placements false = _ from (B.binary_supported ..).1]; rfl
    · rw [show (phasedBinary _).placements true = _ from (B.binary_supported ..).2.1]; rfl
  · rw [action_vacuum]; exact (congrArg decoratedTangle (B.binary_empty ..)).symm

lemma wire_binary (x : ∀ i, PhasedTangle (nil h (D i))) :
    (binary D e).wire x = (B.binaryOp _ _ _ _ e).obj (x false) (x true) :=
  congrArg (basedTangle (nil h N))
    (binary_both (X := fun s => DecoratedTangle s.background) B D e (fun _ => Insertion.insert)
      (fun i => decoratedTangle (x i)))

end DisjointPlacements
end Annulus.BandDuality

end

end OAI.Geometry.ExoticSphere
