import OAI.CategoryTheory.DG.TensorStable
import OAI.Geometry.Skein.Cylinder.Reconstruction
import OAI.Geometry.Skein.SpatialAlgebra.ActionOnObjects

/-!
Spatial operations act on actual tangles and respect motion and horizontal composition.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  EnhancedSewing PhasedTangle
open scoped OAI.CategoryTheory.DG.Multimap

variable {h : PhaseMode} {F : GlobalDiagram h}
variable {I K : Type} [Finite I] [Finite K]
variable {B : I → Manifold.Collars.CollaredPiece 2} {M N : Manifold.Collars.CollaredPiece 2}
  {R : K → Manifold.Collars.CollaredPiece 2}
variable {u : ∀ i, Background h (B i)} {c : Background h M} {d : Background h N}

namespace IsLocal

variable (s : IsLocal F)

def insertionMultimap (m : Insertion u c) :
    Multimap (fun i => (actual F (u i)).indexed) (actual F c).indexed :=
  ((s.algebra.action (constantFamilyOperationFamily Topology.Prism.unit m)).pre
    (fun i => strict (toVertexFiber F (u i)))).post (inv (strict (toVertexFiber F c)))

theorem insertionMultimap_sq (m : Insertion u c) :
    (s.insertionMultimap m).CommSquare (s.algebra.action (constantFamilyOperationFamily Topology.Prism.unit
          m))
      (fun i => strict (toVertexFiber F (u i))) (strict (toVertexFiber F c)) := by
  apply Multimap.CommSquare.of_eval
  intro D x
  unfold insertionMultimap
  rw [Multimap.post_eval, ← D.map_comp, IsIso.inv_hom_id, D.map_id, Multimap.pre_eval]

theorem insertionMultimap_obj (m : Insertion u c) (x : ∀ i, DecoratedTangle (u i)) :
    (s.insertionMultimap m).obj x = m.insert x := by
  apply (ofObject_bijective c).injective
  exact ((s.insertionMultimap_sq m).eval MarkedDG.objectLabels x).trans (s.algebra.action_obj ..)

theorem insertionMultimap_push (f : PhasedTangle.Unary c d) :
    (s.insertionMultimap f).unary = strict (push F f) := by
  rw [← cancel_mono (strict (toVertexFiber F d))]
  refine (s.insertionMultimap_sq f).unary.trans ?_
  change _ ≫ s.algebra.unary (vertexUnary f) = _
  rw [s.unary, ← strict_comp, ← strict_comp, push_enter]

theorem insertionMultimap_pair {T : Bool → Manifold.Collars.CollaredPiece 2} {v : ∀ i, Background h (T i)}
    (f : Insertion v c) :
    (s.insertionMultimap f).binary = s.pair f := by
  rw [← cancel_mono (strict (toVertexFiber F c))]
  refine (s.insertionMultimap_sq f).binary.trans ?_
  change _ ≫ s.algebra.binaryAction (binaryAtVertex f) = _
  rw [s.binaryAction, pair_enter]

theorem insertionMultimap_unit [Subsingleton I] (u : ∀ i, Background h (B i)) (i : I) :
    s.insertionMultimap (.unit u i) = .var _ i := by
  apply Multimap.ext_eval
  intro D x
  apply D.map_injective (strict (toVertexFiber F (u i)))
  rw [(s.insertionMultimap_sq (.unit u i)).eval]
  change (s.algebra.action (.unit (fun j => vertex (u j)) i)).eval _ _ = _
  rw [s.algebra.action_unit, Multimap.var_eval, Multimap.var_eval]

theorem insertionMultimap_subst (m : Insertion u c) (v : ∀ k, Background h (R k))
    {L : I → Type} [∀ i, Finite (L i)] {r : ∀ i, L i → K}
    (hr : InputPartition r) (w : ∀ i, Insertion (fun j => v (r i j)) (u i)) :
    s.insertionMultimap (m.subst v hr w) =
      (s.insertionMultimap m).subst r (fun i => s.insertionMultimap (w i)) hr := by
  apply Multimap.ext_eval
  intro D x
  apply D.map_injective (strict (toVertexFiber F c))
  rw [(s.insertionMultimap_sq _).eval, Multimap.subst_eval, (s.insertionMultimap_sq m).eval]
  change (s.algebra.action ((constantFamilyOperationFamily Topology.Prism.unit m).subst
    (fun k => vertex (v k)) hr (fun i => constantFamilyOperationFamily Topology.Prism.unit (w i)))).eval _ _ = _
  rw [s.algebra.action_subst, Multimap.subst_eval]
  congr 1
  funext i
  exact ((s.insertionMultimap_sq (w i)).eval D (fun j => x (r i j))).symm

variable {P : Topology.Prism}

theorem insertionMultimap_sample {a : I → Color (allSignatures h) P} {b : Color (allSignatures h) P}
    (m : OperationFamily a b) (p : P) :
    (s.algebra.action m).CommSquare (s.insertionMultimap (m.op p))
      (fun i => strict (SpatialAlgebra.sample F (a i) p))
        (strict (SpatialAlgebra.sample F b p)) := by
  apply Multimap.CommSquare.of_eval
  intro D x
  apply D.map_injective (strict (toVertexFiber F (b.signature p)))
  rw [← D.map_comp, ← strict_comp, sample_enter, (s.insertionMultimap_sq _).eval]
  refine ((s.algebra.action_pull m (Topology.Prism.const Topology.Prism.unit p)).eval D x).trans ?_
  congr 1
  funext i
  rw [← D.map_comp, ← strict_comp, sample_enter]; rfl

end IsLocal

theorem ForgetPhase.insertionMultimap_sq {G : GlobalDiagram .bare} (e : ForgetPhase F G) (s : IsLocal F)
    (t : IsLocal G)
    (m : Insertion u c) :
    (s.insertionMultimap m).CommSquare (t.insertionMultimap m.forget)
      (fun i => strict (e.forgetPhase (u i))) (strict (e.forgetPhase c)) := by
  apply Multimap.CommSquare.of_eval
  intro D x
  apply D.map_injective (strict (toVertexFiber G c.forget))
  rw [← D.map_comp, ← strict_comp, e.forgetPhase_enter, strict_comp, D.map_comp,
    (s.insertionMultimap_sq _).eval, (e.action_sq s t _).eval, (t.insertionMultimap_sq _).eval]
  congr 1
  funext i
  rw [← D.map_comp, ← strict_comp, ← D.map_comp, ← strict_comp, e.forgetPhase_enter]

namespace IsLocal

theorem action_active
    (s : IsLocal F)
    {D : ∀ {A B : MarkedDG}, (A ⟶ B) → Prop} (k : DKInvariant D)
    (x : Index (allSignatures h)) (e : I ≃ x.Pos)
    {y : Color (allSignatures h) x.cell} (m : OperationFamily (fun i => x.colors (e i)) y) :
    D (s.algebra.action m).hom ↔ D (strict ((SpatialAlgebra.labelledDiagram F).map
          (active_operationArrow x e m))) := by
  rw [k.square (s.action_sq m) (fun _ => dk_of_iso _) (dk_of_iso _),
      OperadAction.pack s.strong x e m,
    Multimap.post_hom, k.pre (dk_of_iso _)]
  rfl

end IsLocal

lemma operationArrow_covers (x : Index (allSignatures h)) (e : I ≃ x.Pos)
    {y : Color (allSignatures h) x.cell} (m : OperationFamily (fun i => x.colors (e i)) y)
      (p : x.cell)
    (occ : ∀ i, Nonempty (DecoratedTangle ((x.colors (e i)).signature p)))
    (full : ∀ z, ∃ i, z ∈ Set.range ((m.op p).placements i).f) :
    Covers (operationArrow x e m) p where
  occupied j := by
    obtain ⟨i, rfl⟩ := e.surjective j
    exact occ i
  total _ z := by
    obtain ⟨i, zi⟩ := full z
    refine ⟨⟨e i, i, rfl⟩, ?_⟩
    exact (congrArg (fun l => z ∈ Set.range l.embedding.f)
      (m.leg_operation x.colors e e.injective p i)).mpr zi

theorem CoverGeneratedLocal.action (g : CoverGeneratedLocal F) (s : IsLocal F)
    {P : Topology.Prism} {a : I → Color (allSignatures h) P} {b : Color (allSignatures h) P}
    (m : OperationFamily a b) (p : P)
    (occ : ∀ i, Nonempty (DecoratedTangle ((a i).signature p)))
    (full : ∀ z, ∃ i, z ∈ Set.range ((m.op p).placements i).f) :
    DKEquivalence (s.algebra.action m).hom := by
  induction a using OperadAction.enumerate with
  | step d e =>
    exact (s.action_active dk_invariant (Index.atCell d) e m).mpr
      ((dk_strict _).mpr (g.labelledDiagram s _ (operationArrow_covers (Index.atCell d) e m p occ full)))

theorem CoverGeneratedLocal.insertionMultimap (g : CoverGeneratedLocal F) (s : IsLocal F)
    (m : Insertion u c) (occ : ∀ i, Nonempty (DecoratedTangle (u i)))
    (full : ∀ z, ∃ i, z ∈ Set.range (m.placements i).f) :
    DKEquivalence (s.insertionMultimap m).hom :=
  (dk_invariant.square (s.insertionMultimap_sq m) (fun _ => dk_of_iso _) (dk_of_iso _)).mpr
    (g.action s _ Topology.Prism.unit.point occ full)

namespace IsLocal

variable (s : IsLocal F)

theorem insertionMultimap_post (m : Insertion u c) (f : PhasedTangle.Unary c d)
    (hr : InputPartition (fun (_ : Unit) (i : I) => i)) :
    s.insertionMultimap (f.subst u hr (fun _ => m)) =
      (s.insertionMultimap m).post (strict (push F f)) := by
  rw [s.insertionMultimap_subst, ← s.insertionMultimap_push]
  apply Multimap.ext_eval
  intros
  rw [Multimap.subst_eval, Multimap.post_eval, Multimap.unary_eval]

/-- Componentwise unary precomposition. -/
theorem insertionMultimap_pre (m : Insertion u c) {T : I → Manifold.Collars.CollaredPiece 2}
    {v : ∀ i, Background h (T i)}
    (f : ∀ i, PhasedTangle.Unary (v i) (u i))
    (hr : InputPartition (fun (i : I) (_ : Unit) => i)) :
    s.insertionMultimap (m.subst v hr f) =
      (s.insertionMultimap m).pre (fun i => strict (push F (f i))) := by
  rw [s.insertionMultimap_subst]
  apply Multimap.ext_eval
  intros
  simp only [Multimap.subst_eval, Multimap.pre_eval, ← insertionMultimap_push s, Multimap.unary_eval]

variable {D : ∀ {A B : MarkedDG}, (A ⟶ B) → Prop} (k : DKInvariant D)
variable {P : Topology.Prism}
include k

theorem insertionMultimap_at {a : I → Color (allSignatures h) P} {b : Color (allSignatures h) P}
    (m : OperationFamily a b) (p : P) :
    D (s.insertionMultimap (m.op p)).hom ↔ D (s.algebra.action m).hom :=
  (k.square (s.insertionMultimap_sample m p)
    (fun _ => (dk_strict _).mpr (s.sample _ p))
    ((dk_strict _).mpr (s.sample _ p))).symm

theorem insertionMultimap_pp {v : P → ∀ i, Background h (B i)} {t : P → Background h M}
    {f : ∀ p, Insertion (v p) (t p)}
    (w : InsertionPlot f) (p q : P) :
    D (s.insertionMultimap (f p)).hom ↔ D (s.insertionMultimap (f q)).hom :=
  let a : I → Color (allSignatures h) P :=
    fun i => ⟨B i, (fun x => v x i), (fun _ => trivial), w.dom i⟩
  let b : Color (allSignatures h) P := ⟨M, t, (fun _ => trivial), w.cod⟩
  let m : OperationFamily a b := plainOperationFamily f w
  (s.insertionMultimap_at k m p).trans (s.insertionMultimap_at k m q).symm

end IsLocal
end SpatialAlgebra

/-! Elementary lemmas without axial deformation. -/

namespace Cylinder.DisjointPlacements
open EnhancedSewing PhasedTangle

variable {h : PhaseMode} {I K : Type} [Finite I] [Finite K]
variable {X : I → Manifold.Collars.OrientedManifold 2} {Y : Manifold.Collars.OrientedManifold 2}

variable (f : DisjointPlacements X Y)

def pushforward (a : ∀ i, Cylinder.Boundary h (X i)) (b : Cylinder.Boundary h Y)
    (w : f.boundary a = b) :
    Insertion (fun i => (a i).signature) b.signature :=
  (f.op a).retag (fun _ => rfl) (congrArg Boundary.signature w)

theorem realizes_pushforward (a : ∀ i, Cylinder.Boundary h (X i)) (b : Cylinder.Boundary h Y)
    (w : f.boundary a = b) :
    Realizes f.rect 0 (f.pushforward a b w) := by
  subst b; exact f.realizes a

theorem pushforward_subst {Z : K → Manifold.Collars.OrientedManifold 2} {L : K → Type}
    [∀ k, Finite (L k)] {r : ∀ k, L k → I}
    (g : DisjointPlacements Z Y) (p : ∀ k, DisjointPlacements (fun j => X (r k j)) (Z k))
    (hr : InputPartition r)
    (e : ∀ k j, f.e (r k j) = ((p k).e j).comp (g.e k))
    (a : ∀ i, Cylinder.Boundary h (X i)) (b : ∀ k, Cylinder.Boundary h (Z k))
      (c : Cylinder.Boundary h Y)
    (w : f.boundary a = c) (w' : g.boundary b = c)
    (u : ∀ k, (p k).boundary (fun j => a (r k j)) = b k) :
    f.pushforward a c w =
      (g.pushforward b c w').subst _ hr (fun k => (p k).pushforward _ _ (u k)) :=
  (f.realizes_pushforward ..).unique ((g.realizes_pushforward ..).subst
    (fun k => (p k).realizes_pushforward _ _ (u k)) hr
    (fun k j => by simp only [rect, Rect.seq, e, mul_one])
    (by simp))

end Cylinder.DisjointPlacements

namespace SpatialAlgebra
open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG EnhancedSewing
  PhasedTangle Cylinder

variable {h : PhaseMode} {F : GlobalDiagram h} {I : Type} [Finite I]
variable {X : I → Manifold.Collars.OrientedManifold 2} {Y : Manifold.Collars.OrientedManifold 2}

variable (f : DisjointPlacements X Y) (a : ∀ i, Cylinder.Boundary h (X i))

theorem CoverGeneratedLocal.dk_placement
    (b : Cylinder.Boundary h Y) (w : f.boundary a = b)
    (g : CoverGeneratedLocal F) (s : IsLocal F)
    (occ : ∀ i, Nonempty (DecoratedTangle (a i).signature)) (full : ∀ y, y ∈ f.images) :
    DKEquivalence (s.insertionMultimap (f.pushforward a b w)).hom := by
  subst b
  refine g.insertionMultimap s (f.op a) occ ?_
  rintro ⟨y, x⟩
  obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.mp (full y)
  refine ⟨i, (u, x), ?_⟩
  rw [DisjointPlacements.op_placement]; rfl

theorem CoverGeneratedLocal.horizontal
    (g : CoverGeneratedLocal F) (s : IsLocal F)
    (occ : ∀ i, Nonempty (DecoratedTangle (a i).signature)) (full : ∀ y, y ∈ f.images) :
    DKEquivalence (s.insertionMultimap (f.op a)).hom :=
  g.dk_placement f a _ rfl s occ full

namespace IsLocal

variable (s : IsLocal F)

theorem perform_horiz_invariant {D : ∀ {A B : MarkedDG}, (A ⟶ B) → Prop} (k : DKInvariant D)
    {P : Topology.Prism} {f : P → DisjointPlacements X Y} (hf : DisjointPlacementsPiecewiseSmooth f)
    {a : P → ∀ i, Cylinder.Boundary h (X i)} (ha : ∀ i, BoundaryPiecewiseSmooth (fun p => a p i))
    (p q : P) :
    D (s.insertionMultimap ((f p).op (a p))).hom ↔ D (s.insertionMultimap ((f q).op (a q))).hom :=
  s.insertionMultimap_pp k (hf.op ha) p q

theorem insertionMultimap_horiz_move {D : ∀ {A B : MarkedDG}, (A ⟶ B) → Prop} (k : DKInvariant D)
    {P : Topology.Prism} {f : P → DisjointPlacements X Y} (hf : DisjointPlacementsPiecewiseSmooth f)
      (p q : P) :
    D (s.insertionMultimap ((f p).op a)).hom ↔ D (s.insertionMultimap ((f q).op a)).hom :=
  s.perform_horiz_invariant k hf (a := fun _ => a) (fun _ => .const _) p q

theorem action_postcomp
    {Z : Manifold.Collars.OrientedManifold 2} (g : Manifold.Collars.OrientedEmbedding Y Z)
      (j : DisjointPlacements X Z)
    (e : ∀ i, j.e i = (f.e i).comp g)
    (b : Cylinder.Boundary h Y) (c : Cylinder.Boundary h Z)
    (w : f.boundary a = b) (u : (DisjointPlacements.single g).boundary (fun _ => b) = c)
      (v : j.boundary a = c) :
    s.insertionMultimap (j.pushforward _ _ v) =
      (s.insertionMultimap (f.pushforward _ _ w)).post
        (strict (push F ((DisjointPlacements.single g).pushforward _ _ u))) := by
  have hr : InputPartition (fun (_ : Unit) (i : I) => i) :=
    ⟨by rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ rfl; rfl, fun i => ⟨⟨(), i⟩, rfl⟩⟩
  rw [j.pushforward_subst (.single g) (fun _ => f) hr (fun _ => e) a _ c v u (fun _ => w)]
  exact s.insertionMultimap_post ..

theorem action_precomp {Z : I → Manifold.Collars.OrientedManifold 2} (g : DisjointPlacements Z Y)
    (p : ∀ i, Manifold.Collars.OrientedEmbedding (X i) (Z i))
    (e : ∀ i, f.e i = (p i).comp (g.e i))
    (b : ∀ i, Cylinder.Boundary h (Z i)) (c : Cylinder.Boundary h Y)
    (w : f.boundary a = c) (u : g.boundary b = c)
    (v : ∀ i, (DisjointPlacements.single (p i)).boundary (fun _ => a i) = b i) :
    s.insertionMultimap (f.pushforward _ _ w) =
      (s.insertionMultimap (g.pushforward _ _ u)).pre
        (fun i => strict (push F ((DisjointPlacements.single (p i)).pushforward _ _ (v i)))) := by
  have hr : InputPartition (fun (i : I) (_ : Unit) => i) :=
    ⟨by rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ rfl; rfl, fun i => ⟨⟨i, ()⟩, rfl⟩⟩
  rw [f.pushforward_subst (r := fun i (_ : Unit) => i) g (fun i => .single (p i)) hr
      (fun i _ => e i) a b c w u v]
  exact s.insertionMultimap_pre ..

def FullyFaithfulPlacements : Prop :=
  ∀ {I : Type} [Finite I]
    (f : DisjointPlacements (fun _ : I => Manifold.Collars.planeDisk) Manifold.Collars.planeDisk)
      (a : I → Cylinder.Boundary h Manifold.Collars.planeDisk),
      QuasiFullyFaithful (s.insertionMultimap (f.op a)).hom

theorem FullyFaithfulPlacements.fullyFaithful_placement {s : IsLocal F}
    (g : s.FullyFaithfulPlacements)
    (f : DisjointPlacements (fun _ : I => Manifold.Collars.planeDisk) Manifold.Collars.planeDisk)
    (a : I → Cylinder.Boundary h Manifold.Collars.planeDisk)
      (b : Cylinder.Boundary h Manifold.Collars.planeDisk) (w : f.boundary a = b) :
    QuasiFullyFaithful (s.insertionMultimap (f.pushforward a b w)).hom := by
  subst b; exact g f a

end IsLocal
end SpatialAlgebra

end

end OAI.Geometry.Skein
