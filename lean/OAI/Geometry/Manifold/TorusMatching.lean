import OAI.Geometry.Manifold.Gluing.CylinderInsertion
import OAI.Geometry.Manifold.TorusGluing

/-!
A matching partitions marked boundary tori into paired components and free components. Its two
matrices on each pair determine how the tori are identified.
-/

namespace OAI.Geometry.Manifold.TorusGluing

open Set Function _root_.Topology Filter TopologicalSpace Gluing Surface _root_.Manifold
open scoped ContDiff
noncomputable section

structure Matching (I J K : Type) where
  p : ComponentMap J I
  q : ComponentMap J I
  freeRoute : ComponentMap K I
  bijective : Bijective (Sum.elim p.index (Sum.elim q.index freeRoute.index))

variable {I J K X Y Z : Type} [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J]
  [DiscreteTopology J]
 [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace X] [DiscreteTopology X]
   [TopologicalSpace Y] [DiscreteTopology Y]
 [TopologicalSpace Z] [DiscreteTopology Z] {B T E D T' E' : OpenManifold 2}
open Sum (inl inr)

namespace ComponentMap
omit [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
 [TopologicalSpace K] [DiscreteTopology K] in
lemma bijective_elim (p q : ComponentMap J I) (s : ComponentMap K I) (hp : Injective p.index)
    (hq : Injective q.index) (hs : Injective s.index)
    (pq : ∀ x y, p.index x ≠ q.index y) (ps : ∀ x y, p.index x ≠ s.index y) (qs : ∀ x y,
        q.index x ≠ s.index y)
    (t : ∀ z, z ∈ range p.index ∨ z ∈ range q.index ∨ z ∈ range s.index) :
      Bijective (Sum.elim p.index (Sum.elim q.index s.index)) := by
  constructor
  · rintro (x|(x|x)) (y|(y|y)) h
    · exact congrArg inl (hp h)
    · exact (pq x y h).elim
    · exact (ps x y h).elim
    · exact (pq y x h.symm).elim
    · exact congrArg (inr ∘ inl) (hq h)
    · exact (qs x y h).elim
    · exact (ps y x h.symm).elim
    · exact (qs y x h.symm).elim
    exact congrArg (inr ∘ inr) (hs h)
  intro i; rcases t i with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  exact ⟨inl x, rfl⟩; exact ⟨inr (inl x), rfl⟩; exact ⟨inr (inr x), rfl⟩

end ComponentMap
namespace Matching
variable (L : Matching I J K)
omit [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
 [TopologicalSpace K] [DiscreteTopology K] in
lemma cover (i : I) : i ∈ range L.p.index ∨ i ∈ range L.q.index ∨ i ∈ range L.freeRoute.index := by
  obtain ⟨x|(x|x),h⟩ := L.bijective.2 i
  exact Or.inl ⟨x, h⟩; exact Or.inr (Or.inl ⟨x, h⟩); exact Or.inr (Or.inr ⟨x, h⟩)

open Parametrization

structure Realizes (A : Parametrization B I) (R : Parametrization T J) (Q : Parametrization E K)
    (C : BoundaryPairing B T E) :
    Prop where
  src : R.Realizes A L.p C.left
  dest : R.Realizes A L.q C.right
  free : Q.Realizes A L.freeRoute C.free

variable (A : Parametrization B I) (R : Parametrization T J) (Q : Parametrization E K)

private lemma disjoint_ranges {A : Parametrization B I} {R : Parametrization T J}
    {D : Parametrization E K} {b : ComponentMap J I} {a : ComponentMap K I}
    {f : T.X → B.X} {g : E.X → B.X} (X : Parametrization.Realizes R A b f)
      (Y : Parametrization.Realizes D A a g) (Z : ∀ x y, b.index x ≠ a.index y) :
    ∀ x y, f x ≠ g y := by
  intro i t k; obtain ⟨x, v, rfl⟩ := R.chart_cover i; obtain ⟨y, w, rfl⟩ := D.chart_cover t
  rw [X.map_chart, Y.map_chart] at k; exact Z _ _ (A.chart_eq_iff.1 k).1

def gluing : BoundaryPairing B T E := by
  have h := R.realizes_map A L.p; have k := R.realizes_map A L.q; have v := Q.realizes_map A L.freeRoute
  refine BoundaryPairing.ofEmbeddings _ _ _ h.isLocalDiffeomorph k.isLocalDiffeomorph
    v.isLocalDiffeomorph (h.injective ?_) (k.injective ?_) (v.injective ?_)
      (disjoint_ranges h k ?_) (disjoint_ranges h v ?_) (disjoint_ranges k v ?_) ?_
  · exact fun x y e => Sum.inl_injective (L.bijective.1 (a₁ := inl x) (a₂ := inl y) e)
  · exact fun x y e => Sum.inl_injective <| Sum.inr_injective (L.bijective.1 (a₁:=inr (inl x)) (a₂:=inr (inl y)) e)
  · exact fun x y e => Sum.inr_injective <| Sum.inr_injective (L.bijective.1 (a₁:=inr (inr x)) (a₂:=inr (inr y)) e)
  · exact fun x y e => Sum.inl_ne_inr (L.bijective.1 (a₁ := inl x) (a₂ := inr (inl y)) e)
  · exact fun x y e => Sum.inl_ne_inr (L.bijective.1 (a₁ := inl x) (a₂ := inr (inr y)) e)
  · exact fun x y e => Sum.inl_ne_inr <| Sum.inr_injective (L.bijective.1 (a₁:=inr (inl x)) (a₂:=inr (inr y)) e)
  intro z; obtain ⟨i,w,rfl⟩ := A.chart_cover z; rcases L.cover i with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  exact Or.inl (h.chart_mem_range (i := x) rfl w); exact Or.inr (Or.inl (k.chart_mem_range (i := x) rfl w)); exact Or.inr (Or.inr (v.chart_mem_range (i := x) rfl w))

lemma realizes_gluing : Matching.Realizes L A R Q (L.gluing A R Q) :=
  ⟨R.realizes_map A _, R.realizes_map A _, Q.realizes_map A _⟩

end Matching
end

end OAI.Geometry.Manifold.TorusGluing

namespace OAI.Geometry.Manifold.TorusGluing

open Set Function _root_.Topology TopologicalSpace Filter Gluing Surface _root_.Manifold
open scoped ContDiff
noncomputable section

deriving instance DecidableEq for TorusMatrix

variable {I J K I' J' K' : Type}
open Sum (inl inr)
namespace Matching
variable (R : Matching I J K) (D : Matching I' J' K')

lemma p_inj : Injective R.p.index :=
  fun x y e => Sum.inl_injective (R.bijective.1 (a₁ := inl x) (a₂ := inl y) e)

lemma q_inj : Injective R.q.index :=
  fun x y e => Sum.inl_injective (Sum.inr_injective (R.bijective.1 (a₁ := inr (inl x))
        (a₂ := inr (inl y)) e))

lemma freeRoute_injective : Injective R.freeRoute.index :=
  fun x y e => Sum.inr_injective (Sum.inr_injective (R.bijective.1 (a₁ := inr (inr x))
        (a₂ := inr (inr y)) e))

lemma p_ne_q (x y) : R.p.index x ≠ R.q.index y :=
  fun e => Sum.inl_ne_inr (R.bijective.1 (a₁ := inl x) (a₂ := inr (inl y)) e)

lemma p_ne_s (x y) : R.p.index x ≠ R.freeRoute.index y :=
  fun e => Sum.inl_ne_inr (R.bijective.1 (a₁ := inl x) (a₂ := inr (inr y)) e)

lemma q_ne_s (x y) : R.q.index x ≠ R.freeRoute.index y :=
  fun e => Sum.inl_ne_inr (Sum.inr_injective (R.bijective.1 e))

private lemma disjoint_sum {I J K I' J' K' : Type} (u : ComponentMap I J) (v : ComponentMap K J)
    (U : ComponentMap I' J') (V : ComponentMap K' J')
    (h : ∀ x y, u.index x ≠ v.index y) (k : ∀ x y, U.index x ≠ V.index y) : ∀ x y,
      (u.sum U).index x ≠ (v.sum V).index y := by
  rintro (x|x) (y|y) e
  · exact h x y (Sum.inl_injective e)
  · cases e
  · cases e
  exact k x y (Sum.inr_injective e)

def sum : Matching (I ⊕ I') (J ⊕ J') (K ⊕ K') := by
  refine ⟨R.p.sum D.p, R.q.sum D.q, R.freeRoute.sum D.freeRoute,
      ComponentMap.bijective_elim _ _ _ (Sum.map_injective.2 ⟨R.p_inj, D.p_inj⟩)
        (Sum.map_injective.2 ⟨R.q_inj, D.q_inj⟩) (Sum.map_injective.2 ⟨R.freeRoute_injective, D.freeRoute_injective⟩)
    (disjoint_sum _ _ _ _ R.p_ne_q D.p_ne_q) (disjoint_sum _ _ _ _ R.p_ne_s D.p_ne_s) (disjoint_sum _ _ _ _ R.q_ne_s D.q_ne_s) ?_⟩
  rintro (x|y)
  · rcases R.cover x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
    exact Or.inl ⟨inl x, rfl⟩; exact Or.inr (Or.inl ⟨inl x, rfl⟩); exact Or.inr (Or.inr ⟨inl x, rfl⟩)
  rcases D.cover y with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  exact Or.inl ⟨inr x, rfl⟩; exact Or.inr (Or.inl ⟨inr x, rfl⟩); exact Or.inr (Or.inr ⟨inr x, rfl⟩)

private lemma disjoint_comp (u : ComponentMap I J) (v : ComponentMap K J) (A : Injective u.index)
    (B : Injective v.index) (h : ∀ x y, u.index x ≠ v.index y) :
    Injective (u.elim v).index := by
  rintro (x|x) (y|y) e
  · exact congrArg inl (A e)
  · exact (h x y e).elim
  · exact (h y x e.symm).elim
  exact congrArg inr (B e)

def extend (Z : Matching K J' K') : Matching I (J ⊕ J') K' := by
  refine ⟨R.p.elim (Z.p.trans R.freeRoute), R.q.elim (Z.q.trans R.freeRoute),
      Z.freeRoute.trans R.freeRoute,
    ComponentMap.bijective_elim _ _ _ (disjoint_comp _ _ R.p_inj (R.freeRoute_injective.comp Z.p_inj) (fun x y => R.p_ne_s x (Z.p.index y)))
      (disjoint_comp _ _ R.q_inj (R.freeRoute_injective.comp Z.q_inj) (fun x y => R.q_ne_s x (Z.q.index y))) (R.freeRoute_injective.comp Z.freeRoute_injective) ?_ ?_ ?_ ?_⟩
  · rintro (x|x) (y|y) h
    exact R.p_ne_q x y h; exact R.p_ne_s x _ h; exact R.q_ne_s y _ h.symm; exact Z.p_ne_q x y (R.freeRoute_injective h)
  · rintro (x|x) y h; exact R.p_ne_s x _ h; exact Z.p_ne_s x y (R.freeRoute_injective h)
  · rintro (x|x) y h; exact R.q_ne_s x _ h; exact Z.q_ne_s x y (R.freeRoute_injective h)
  intro x; rcases R.cover x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  · exact Or.inl ⟨inl x, rfl⟩
  · exact Or.inr (Or.inl ⟨inl x, rfl⟩)
  rcases Z.cover x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  exact Or.inl ⟨inr x, rfl⟩; exact Or.inr (Or.inl ⟨inr x, rfl⟩); exact Or.inr (Or.inr ⟨x, rfl⟩)

variable (I) in
def empty : Matching I Empty I :=
  ⟨ComponentMap.reindex Empty.elim, ComponentMap.reindex Empty.elim, ComponentMap.id I, by
  constructor
  · rintro (x|(x|x)) (y|(y|y)) e <;> first | exact x.elim | exact y.elim | exact congrArg (inr ∘ inr) (show x=y from e)
  intro x; exact ⟨inr (inr x), rfl⟩⟩

variable (I) in
def double : Matching (I ⊕ I) I Empty :=
  ⟨ComponentMap.reindex inl, ComponentMap.reindex inr, ComponentMap.reindex Empty.elim, by
  constructor
  · rintro (x|(x|x)) (y|(y|y)) e
    · exact congrArg inl (Sum.inl_injective e)
    · cases e
    · exact y.elim
    · cases e
    · exact congrArg (inr ∘ inl) (Sum.inr_injective e)
    · exact y.elim
    all_goals exact x.elim
  rintro (x|x); exact ⟨inl x,rfl⟩; exact ⟨inr (inl x),rfl⟩⟩

end Matching

variable [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
  [TopologicalSpace K] [DiscreteTopology K]
  [TopologicalSpace I'] [DiscreteTopology I'] [TopologicalSpace J'] [DiscreteTopology J']
    [TopologicalSpace K'] [DiscreteTopology K']
  {B B' T T' E E' : OpenManifold 2} {u : Parametrization B I} {v : Parametrization T J}
    {w : Parametrization E K} {u' : Parametrization B' I'}
  {v' : Parametrization T' J'} {w' : Parametrization E' K'}

namespace Parametrization.Realizes
variable {P : ComponentMap I J} {f : B.X → T.X} (X : u.Realizes v P f) {Q : ComponentMap I' J'}
  {g : B'.X → T'.X}

include X in
theorem sum (Y : u'.Realizes v' Q g) : (u.sum u').Realizes (v.sum v') (P.sum Q) (Sum.map f g) := by
  constructor; rintro (x|x) t; exact congrArg inl (X.map_chart x t); exact congrArg inr (Y.map_chart x t)

theorem elim {Q : ComponentMap I' J} {f : B.X ⊕ B'.X → T.X} (X : u.Realizes v P (f ∘ inl))
    (Y : u'.Realizes v Q (f ∘ inr)) :
    (u.sum u').Realizes v (P.elim Q) f := by
  constructor; rintro (x|x) t; exact X.map_chart x t; exact Y.map_chart x t

end Parametrization.Realizes

namespace Matching
variable {R : Matching I J K} {P : BoundaryPairing B T E} {S : Matching I' J' K'}
  {Q : BoundaryPairing B' T' E'}
namespace Realizes
variable (U : R.Realizes u v w P)

include U in
theorem sum (V : S.Realizes u' v' w' Q) :
    (R.sum S).Realizes (u.sum u') (v.sum v') (w.sum w') (P.sum Q) := by
  have A : (P.sum Q).left = Sum.map P.left Q.left := funext (by rintro (x|x) <;> rfl)
  have E : (P.sum Q).right = Sum.map P.right Q.right := funext (by rintro (x|x) <;> rfl)
  have I : (P.sum Q).free = Sum.map P.free Q.free := funext (by rintro (x|x) <;> rfl)
  exact ⟨A.symm ▸ (U.src.sum V.src), E.symm ▸ (U.dest.sum V.dest), I.symm ▸ (U.free.sum V.free)⟩

include U in
theorem extend {S : Matching K J' K'} {Q : BoundaryPairing E T' E'} (V : S.Realizes w v' w' Q) :
    (R.extend S).Realizes u (v.sum v') w' (P.thenPair Q) := by
  refine ⟨Parametrization.Realizes.elim U.src (V.src.trans U.free),
      Parametrization.Realizes.elim U.dest (V.dest.trans U.free), V.free.trans U.free⟩

end Realizes

lemma realizes_empty (A : Parametrization B I) :
    (empty I).Realizes A Parametrization.empty A (BoundaryPairing.none B) :=
  ⟨⟨fun x => x.elim⟩, ⟨fun x => x.elim⟩, Parametrization.Realizes.id A⟩

lemma realizes_double (A : Parametrization B I) :
    (double I).Realizes (A.sum A) A Parametrization.empty (BoundaryPairing.double B) :=
  ⟨⟨fun i x => congrArg (Sum.inl ∘ A.chart i) (TorusMatrix.one_act x).symm⟩,
      ⟨fun i x => congrArg (Sum.inr ∘ A.chart i) (TorusMatrix.one_act x).symm⟩, ⟨fun x => x.elim⟩⟩

end Matching
end

end OAI.Geometry.Manifold.TorusGluing

namespace OAI.Geometry.Manifold.TorusGluing

open Set Function _root_.Topology TopologicalSpace Filter Gluing Surface _root_.Manifold
open scoped ContDiff
noncomputable section

variable {I J K I' J' K' : Type}
namespace Matching

abbrev AgreesAt (X Y : ComponentMap I J) (i : I) := X.index i = Y.index i ∧ X.matrix i = Y.matrix i

variable (L : Matching I J K) (R : Matching I' J' K') (eB : ComponentMap I I')
  (eT : ComponentMap J J') (eF : ComponentMap K K')

abbrev Compatible :=
  (∀ i, (AgreesAt (L.p.trans eB) (eT.trans R.p) i ∧ AgreesAt (L.q.trans eB) (eT.trans R.q) i) ∨
    (AgreesAt (L.p.trans eB) (eT.trans R.q) i ∧ AgreesAt (L.q.trans eB) (eT.trans R.p) i)) ∧
      ∀ i, AgreesAt (L.freeRoute.trans eB) (eF.trans R.freeRoute) i

-- Candidate for a turn-list matching theorem, with fixed orientation pattern (true=p left, false=switch to q).
def inducedMap (τ : J → J') (b : J → Bool) : ComponentMap J J' :=
  ⟨τ, fun i => (if b i then (R.p.matrix (τ i)) else R.q.matrix (τ i))⁻¹ *
    eB.matrix (L.p.index i) * L.p.matrix i⟩

variable {L R eB eT eF}
variable [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
  [TopologicalSpace K] [DiscreteTopology K]
  [TopologicalSpace I'] [DiscreteTopology I'] [TopologicalSpace J'] [DiscreteTopology J']
    [TopologicalSpace K'] [DiscreteTopology K']
  {B B' T T' E E' : OpenManifold 2} {u : Parametrization B I} {v : Parametrization T J}
    {w : Parametrization E K} {u' : Parametrization B' I'}
  {v' : Parametrization T' J'} {w' : Parametrization E' K'}

namespace Realizes
variable {C : BoundaryPairing B T E} {D : BoundaryPairing B' T' E'} (U : L.Realizes u v w C)
  (V : R.Realizes u' v' w' D)
  {f : B.atlas.Diffeo B'.atlas} {g : T.atlas.Diffeo T'.atlas} {h : E.atlas.Diffeo E'.atlas}

private lemma comp_eq {I J : Type} [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J]
    [DiscreteTopology J]
    {B D : OpenManifold 2} {T : Parametrization B I} {R : Parametrization D J} {f g : B.X → D.X}
    {A W : ComponentMap I J} (u : T.Realizes R A f) (v : T.Realizes R W g) {i} (p : AgreesAt A W i)
      (x : TorusModel.Torus) :
    f (T.chart i x) = g (T.chart i x) := by rw [u.map_chart,v.map_chart,p.1,p.2]

include U V
lemma transport (A : u.Realizes u' eB f) (Y : v.Realizes v' eT g) (B : w.Realizes w' eF h)
    (Q : L.Compatible R eB eT eF) : C.Compatible D f g h := by
  constructor
  · intro x; obtain ⟨i,x,rfl⟩ := v.chart_cover x; rcases Q.1 i with ⟨l,r⟩|⟨l,r⟩
    exact Or.inl ⟨comp_eq (U.src.trans A) (Y.trans V.src) l x, comp_eq (U.dest.trans A)
        (Y.trans V.dest) r x⟩
    exact Or.inr ⟨comp_eq (U.src.trans A) (Y.trans V.dest) l x, comp_eq (U.dest.trans A)
        (Y.trans V.src) r x⟩
  intro x; obtain ⟨i, x, rfl⟩ := w.chart_cover x; exact comp_eq (U.free.trans A) (B.trans V.free) (Q.2 i) x

lemma transport_of_bijective (A : u.Realizes u' eB f) (B : w.Realizes w' eF h)
    (Y : Bijective eT.index)
    (Q : L.Compatible R eB eT eF) : C.Compatible D f (v.diffeomorph v' eT Y) h :=
      U.transport V A (v.realizes_diffeomorph ..) B Q

end Realizes
end Matching
end

end OAI.Geometry.Manifold.TorusGluing

namespace OAI.Geometry.Manifold.TorusGluing

open Set Function _root_.Topology TopologicalSpace Filter Gluing Surface _root_.Manifold
  Gluing.PairedCylinder
open scoped ContDiff
noncomputable section
variable {I J K I' J' K' : Type}
 [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
   [TopologicalSpace K] [DiscreteTopology K]
  [TopologicalSpace I'] [DiscreteTopology I'] [TopologicalSpace J'] [DiscreteTopology J']
    [TopologicalSpace K'] [DiscreteTopology K']
  {B B' T T' E E' : OpenManifold 2} {u : Parametrization B I} {v : Parametrization T J}
    {w : Parametrization E K} {u' : Parametrization B' I'}
  {v' : Parametrization T' J'} {w' : Parametrization E' K'}
namespace Matching
variable (A : Matching I J K) (E : Matching I' J' K') (P : ComponentMap I I')
  (U : ComponentMap J J')

abbrev PreservesSides :=
  ∀ x : J, AgreesAt (A.p.trans P) (U.trans E.p) x ∧ AgreesAt (A.q.trans P) (U.trans E.q) x

namespace Realizes
variable {A P U} {f : B.atlas.Diffeo B'.atlas} {g : T.atlas.Diffeo T'.atlas}
variable {R : Matching I J Empty} {Y : Matching I' J' Empty}
  {C : BoundaryPairing B T (OpenManifold.empty 2)} {D : BoundaryPairing B' T'
      (OpenManifold.empty 2)}

lemma transport_preservingSides (X : R.Realizes u v Parametrization.empty C)
    (K : Y.Realizes u' v' Parametrization.empty D) (H : u.Realizes u' P f) (V : v.Realizes v' U g)
    (S : R.PreservesSides Y P U) : (manifold C).PreservesCollar (manifold D) f
      (g.toHomeomorph.prodCongr (Homeomorph.refl ↑ClosedBand)) := by
  let e :=
    ((boundaryDiffeo C).symm.trans (SmoothStructure.sumCongr T.atlas T.atlas g g)).trans
      (boundaryDiffeo D)
  have L :
      (manifold C).PreservesCollar (manifold D) e (g.toHomeomorph.prodCongr
          (Homeomorph.refl ↑ClosedBand)) :=
    ((preservesCollar C).symm.trans (CollaredCylinder.preservesCollar g)).trans (preservesCollar D)
  have k : e = f := by
    ext x
    obtain ⟨x|x,I⟩ := (boundaryDiffeo C).surjective x <;> rw [← I]
    · change ((boundaryDiffeo D) ((SmoothStructure.sumCongr _ _ g g)
            ((boundaryDiffeo C).symm ((boundaryDiffeo C) (.inl x))))) = f (C.left x)
      erw [Diffeomorph.symm_apply_apply]; obtain ⟨i, w, rfl⟩ := v.chart_cover x
      change D.left (g (v.chart i w)) = _
      have t := (S i).1; change (D.left ∘ g) (v.chart i w) = (f ∘ C.left) (v.chart i w)
      rw [(X.src.trans H).map_chart, (V.trans K.src).map_chart, t.1, t.2]
    change ((boundaryDiffeo D) ((SmoothStructure.sumCongr _ _ g g) ((boundaryDiffeo C).symm
            ((boundaryDiffeo C) (.inr x))))) = f (C.right x)
    erw [Diffeomorph.symm_apply_apply]; obtain ⟨i, w, rfl⟩ := v.chart_cover x
    change (D.right ∘ g) (v.chart i w) = (f ∘ C.right) (v.chart i w); have t := (S i).2; rw [(X.dest.trans H).map_chart, (V.trans K.dest).map_chart, t.1, t.2]
  exact k ▸ L

end Realizes
end Matching
end

end OAI.Geometry.Manifold.TorusGluing

/-! ## Slides and label shifts -/

namespace OAI.Geometry.Manifold.TorusGluing

open Set Function _root_.Topology TopologicalSpace Filter Gluing Surface _root_.Manifold
open scoped ContDiff
noncomputable section
variable {I J K I' J' : Type}
 [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
   [TopologicalSpace K] [DiscreteTopology K]
  [TopologicalSpace I'] [DiscreteTopology I'] [TopologicalSpace J'] [DiscreteTopology J']
variable {X Y Z X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 [TopologicalSpace X'] [TopologicalSpace Y'] {A B D A' B' : OpenManifold 2}
open Sum (inl inr)

structure MarkedEquiv (P : CollaredManifold X A) (U : Parametrization A I)
    (Q : CollaredManifold Y B) (V : Parametrization B J) where
  homeomorph : X ≃ₜ Y
  boundaryEquiv : A.atlas.Diffeo B.atlas
  componentMap : ComponentMap I J
  preservesCollar : P.PreservesCollar Q boundaryEquiv homeomorph
  realizes : U.Realizes V componentMap boundaryEquiv

namespace MarkedEquiv
variable {P : CollaredManifold X A} {Q : CollaredManifold Y B} {U : Parametrization A I}
  {V : Parametrization B J}
  {W : Parametrization D K} {R : CollaredManifold Z D}
variable (C : MarkedEquiv P U Q V)

def trans (L : MarkedEquiv Q V R W) : MarkedEquiv P U R W where
  homeomorph := C.homeomorph.trans L.homeomorph
  boundaryEquiv := C.boundaryEquiv.trans L.boundaryEquiv
  componentMap := C.componentMap.trans L.componentMap
  preservesCollar := C.preservesCollar.trans L.preservesCollar
  realizes := C.realizes.trans L.realizes

def sum {P' : CollaredManifold X' A'} {Q' : CollaredManifold Y' B'} {U' : Parametrization A' I'}
    {V' : Parametrization B' J'}
    (L : MarkedEquiv P' U' Q' V') : MarkedEquiv (P.sum P') (U.sum U') (Q.sum Q') (V.sum V') :=
  ⟨C.homeomorph.sumCongr L.homeomorph, SmoothStructure.sumCongr _ _ C.boundaryEquiv L.boundaryEquiv,
      C.componentMap.sum L.componentMap, C.preservesCollar.sum L.preservesCollar,
      C.realizes.sum L.realizes⟩

variable (P U Q V R W)

abbrev id : MarkedEquiv P U P U :=
  ⟨Homeomorph.refl _, Diffeomorph.refl .., ComponentMap.id I,
      CollaredManifold.PreservesCollar.refl P, Parametrization.Realizes.id _⟩

private def sumSwap (A : OpenManifold 2) (B : OpenManifold 2) :
    (A.sum B).atlas.Diffeo (B.sum A).atlas :=
  IsLocalDiffeomorph.diffeomorphOfBijective (SmoothStructure.localDiffeo_of_sum A.atlas B.atlas _
      (f := Sum.swap) (SmoothStructure.localDiffeo_inr B.atlas A.atlas)
      (SmoothStructure.localDiffeo_inl B.atlas A.atlas)) (Equiv.sumComm ..).bijective

def swap : MarkedEquiv (P.sum Q) (U.sum V) (Q.sum P) (V.sum U) := by
  refine ⟨Homeomorph.sumComm X Y, sumSwap A B, ComponentMap.reindex (Equiv.sumComm I J),
      CollaredManifold.PreservesCollar.certify (g := Sum.swap) ?_ ?_ ?_, ⟨?_⟩⟩
  · rintro (x|x) t <;> rfl
  · rintro (x|x) <;> rfl
  · exact SmoothStructure.localDiffeo_of_sum _ _ _ (SmoothStructure.localDiffeo_inr _ _)
      (SmoothStructure.localDiffeo_inl _ _)
  rintro (x|y) t
  exact congrArg (Sum.inr ∘ U.chart x) (TorusMatrix.one_act t).symm
  exact congrArg (Sum.inl ∘ V.chart y) (TorusMatrix.one_act t).symm

private lemma sumAssoc_local {m : ℕ} (A : SmoothStructure X m) (B : SmoothStructure Y m)
    (C : SmoothStructure Z m) :
    ((A.sum B).sum C).LocalDiffeo (A.sum (B.sum C)) (Equiv.sumAssoc X Y Z) := by
  refine SmoothStructure.localDiffeo_of_sum (SmoothStructure.sum A B) C _ ?_
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr B C)
      (SmoothStructure.localDiffeo_inr _ _))
  exact SmoothStructure.localDiffeo_of_sum A B _ (SmoothStructure.localDiffeo_inl A (B.sum C))
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl B C)
      (SmoothStructure.localDiffeo_inr _ _))

private def sumAssoc (A B C : OpenManifold 2) :
    ((A.sum B).sum C).atlas.Diffeo (A.sum (B.sum C)).atlas :=
  IsLocalDiffeomorph.diffeomorphOfBijective (sumAssoc_local A.atlas B.atlas C.atlas)
    (Equiv.sumAssoc ..).bijective

def assoc :
    MarkedEquiv ((P.sum Q).sum R) ((U.sum V).sum W) (P.sum (Q.sum R)) (U.sum (V.sum W)) := by
  refine ⟨Homeomorph.sumAssoc X Y Z, sumAssoc A B D, ComponentMap.reindex (Equiv.sumAssoc I J K),
      CollaredManifold.PreservesCollar.certify ?_ ?_ (sumAssoc_local P.inner.domain.atlas
        Q.inner.domain.atlas R.inner.domain.atlas), ⟨?_⟩⟩
  · rintro ((x|y)|v) t <;> rfl
  · rintro ((x|y)|v) <;> rfl
  rintro ((x|x)|x) t
  · exact congrArg ((U.sum (V.sum W)).chart (inl x)) (TorusMatrix.one_act t).symm
  · exact congrArg ((U.sum (V.sum W)).chart (inr (inl x))) (TorusMatrix.one_act t).symm
  exact congrArg ((U.sum (V.sum W)).chart (inr (inr x))) (TorusMatrix.one_act t).symm

-- Reversal with explicit flag function.
variable {P U Q V R W}

def symm (k : J → I) (h : ∀ x, C.componentMap.index (k x) = x) : MarkedEquiv Q V P U := by
  refine ⟨C.homeomorph.symm, C.boundaryEquiv.symm, { index := k, matrix := fun x => (C.componentMap.matrix (k x))⁻¹ }, C.preservesCollar.symm, ⟨?_⟩⟩
  intro x t; apply (show Injective C.boundaryEquiv from C.boundaryEquiv.injective)
  rw [Diffeomorph.apply_symm_apply, C.realizes.map_chart]; change _ = V.chart (C.componentMap.index (k x)) _; rw [TorusMatrix.act_inv, h]

variable (P U Q V R W) in
def assocSymm :
    MarkedEquiv (P.sum (Q.sum R)) (U.sum (V.sum W)) ((P.sum Q).sum R) ((U.sum V).sum W) := by

  exact (assoc (P := P) (Q := Q) (R := R) (V := V) (U := U) (W := W)).symm
    (Equiv.sumAssoc I J K).symm (fun x => (Equiv.sumAssoc I J K).apply_symm_apply x)

end MarkedEquiv
end

end OAI.Geometry.Manifold.TorusGluing

namespace OAI.Geometry.Manifold.TorusGluing.MarkedEquiv

open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold Gluing Surface
open scoped ContDiff
noncomputable section
variable {I J K W : Type} [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J]
  [DiscreteTopology J]
 [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace W] [DiscreteTopology W]
variable {X Y Z X' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace X']
  {A B D S : OpenManifold 2} {P : CollaredManifold X A} {Q : CollaredManifold Y B}
    {R : CollaredManifold Z D} {T : CollaredManifold X' S}
  {U : Parametrization A I} {V : Parametrization B J} {F : Parametrization D K}
    {G : Parametrization S W}

def swapLast :
    MarkedEquiv ((P.sum Q).sum R) ((U.sum V).sum F) ((P.sum R).sum Q) ((U.sum F).sum V) := by
  refine ((assoc ..).trans ((MarkedEquiv.id ..).sum (MarkedEquiv.swap ..))).trans (assocSymm ..)

def swapFirst :
    MarkedEquiv (P.sum (Q.sum R)) (U.sum (V.sum F)) (Q.sum (P.sum R)) (V.sum (U.sum F)) := by
  refine ((assocSymm ..).trans ((swap ..).sum (MarkedEquiv.id R F))).trans (assoc ..)

def swapMiddle :
    MarkedEquiv ((P.sum Q).sum (R.sum T)) ((U.sum V).sum (F.sum G)) ((P.sum R).sum (Q.sum T))
      ((U.sum F).sum (V.sum G)) := by
  refine ((assoc ..).trans ((MarkedEquiv.id P U).sum MarkedEquiv.swapFirst)).trans (assocSymm ..)

abbrev refl : MarkedEquiv P U P U := MarkedEquiv.id _ _

def reassocLeft :
    MarkedEquiv (P.sum (Q.sum R)) (U.sum (V.sum F)) ((P.sum Q).sum R) ((U.sum V).sum F) :=
      assocSymm ..

def reassocRight :
    MarkedEquiv ((P.sum Q).sum R) ((U.sum V).sum F) (P.sum (Q.sum R)) (U.sum (V.sum F)) := assoc ..

end

end OAI.Geometry.Manifold.TorusGluing.MarkedEquiv

/-! ## The two edges of each exposure width -/

namespace OAI.Geometry.Manifold.TorusGluing

open Set Filter _root_.Topology Function TopologicalSpace _root_.Manifold Gluing
open scoped ContDiff
noncomputable section
open Sum (inl inr)
variable {I J K : Type}
namespace Matching
variable (L : Matching I J K)

def insertCylinders : Matching (I ⊕ (J ⊕ J)) (J ⊕ J) K := by
  have k := L.bijective
  refine ⟨(ComponentMap.mk (inl ∘ L.p.index) L.p.matrix).elim (ComponentMap.reindex (inr ∘ inr)),
          (ComponentMap.reindex (inr ∘ inl)).elim (ComponentMap.mk (inl ∘ L.q.index) L.q.matrix),
          ComponentMap.mk (inl ∘ L.freeRoute.index) L.freeRoute.matrix,
          ComponentMap.bijective_elim _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rintro (x|x) (y|y) e; exact congrArg inl (L.p_inj (Sum.inl_injective e)); cases e; cases e; exact Sum.inr_injective e
  · rintro (x|x) (y|y) e; exact Sum.inr_injective e; cases e; cases e; exact congrArg inr (L.q_inj (Sum.inl_injective e))
  · exact Sum.inl_injective.comp L.freeRoute_injective
  · rintro (x|x) (y|y) e; cases e; exact L.p_ne_q x y (Sum.inl_injective e); exact Sum.inl_ne_inr (Sum.inr_injective e.symm); cases e
  · rintro (x|x) y e; exact L.p_ne_s _ _ (Sum.inl_injective e); cases e
  · rintro (x|x) y e; cases e; exact L.q_ne_s _ _ (Sum.inl_injective e)
  · rintro (x|(x|x))
    · rcases L.cover x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
      exact Or.inl ⟨inl x, rfl⟩; exact Or.inr (Or.inl ⟨inr x, rfl⟩); exact Or.inr (Or.inr ⟨x, rfl⟩)
    exact Or.inr (Or.inl ⟨inl x, rfl⟩); exact Or.inl ⟨inr x, rfl⟩

end Matching
variable [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
  [TopologicalSpace K] [DiscreteTopology K]
variable {R T U : OpenManifold 2} {A : Parametrization R I} {B : Parametrization T J}
  {E : Parametrization U K}

namespace Matching.Realizes
variable {L : Matching I J K} {C : BoundaryPairing R T U}

lemma insertCylinders (M : L.Realizes A B E C) :
    L.insertCylinders.Realizes (A.sum (B.sum B)) (B.sum B) E C.insertCylinder := by
  constructor <;> constructor
  · rintro (x|x) v
    · exact congrArg inl (M.src.map_chart x v)
    exact congrArg (inr ∘ inr ∘ B.chart x) (TorusMatrix.one_act v).symm
  · rintro (x|x) v
    · exact congrArg (inr ∘ inl ∘ B.chart x) (TorusMatrix.one_act v).symm
    exact congrArg inl (M.dest.map_chart x v)
  intro x v; exact congrArg inl (M.free.map_chart ..)

end Matching.Realizes

abbrev cylinderBoundary (A : Parametrization R I) := A.sum A

namespace MarkedEquiv
variable (A B)

def distribCylinder : MarkedEquiv (Cylinder.manifold (R.sum T)) (cylinderBoundary (A.sum B))
    ((Cylinder.manifold R).sum (Cylinder.manifold T)) ((cylinderBoundary A).sum
        (cylinderBoundary B)) := by
  let f : Cylinder.Space (R.sum T) ≃ₜ ((Cylinder.Space R) ⊕ Cylinder.Space T) :=
    Homeomorph.sumProdDistrib

  let p : ComponentMap ((I⊕J)⊕ (I⊕J)) ((I⊕I) ⊕ (J⊕J)) := ComponentMap.reindex (Sum.elim
    (Sum.elim (inl ∘ inl) (inr ∘ inl)) (Sum.elim (inl ∘ inr) (inr ∘ inr)))
  have h : Bijective p.index := by
    constructor
    · rintro ((x|x)|(x|x)) ((y|y)|(y|y)) e <;> simp [p,ComponentMap.reindex] at * <;> assumption
    · rintro ((x|x)|(x|x))
      exact ⟨inl (inl x), rfl⟩; exact ⟨inr (inl x), rfl⟩; exact ⟨inl (inr x), rfl⟩; exact ⟨inr (inr x), rfl⟩
  let M := Cylinder.manifold (R.sum T); let L := (Cylinder.manifold R).sum (Cylinder.manifold T)
  let χ :=
    (cylinderBoundary (A.sum B)).diffeomorph ((cylinderBoundary A).sum (cylinderBoundary B)) p h
  have V :=
    (cylinderBoundary (A.sum B)).realizes_diffeomorph ((cylinderBoundary A).sum
        (cylinderBoundary B)) p h
  refine ⟨f, χ, p, CollaredManifold.PreservesCollar.certify (P := M) (Q := L)
      (g := Homeomorph.sumProdDistrib) ?_ ?_ ?_, V⟩
  · intro x t; obtain ⟨i, w, rfl⟩ := (cylinderBoundary (A.sum B)).chart_cover x; have v := V.map_chart i w
    erw [(show χ _ = _ from (v : χ _ = _)), (show p.matrix i = 1 from rfl), TorusMatrix.one_act]
    rcases i with (i|i)|(i|i)<;> rfl
  · rintro ⟨x|x,v⟩ <;> rfl
  exact SmoothStructure.localDiffeo_of_sum_prod R.atlas T.atlas _ _
    (SmoothStructure.localDiffeo_inl _ _) (SmoothStructure.localDiffeo_inr _ _)

end MarkedEquiv
end

end OAI.Geometry.Manifold.TorusGluing

/-! ## Sum of matches, still no free legs -/

namespace OAI.Geometry.Manifold.TorusGluing

open Set Function _root_.Topology TopologicalSpace Filter _root_.Manifold Gluing Surface
open scoped ContDiff
noncomputable section
variable {I J K H : Type}
namespace Matching

open Sum (inl inr)
variable (A : Matching I J Empty) (B : Matching K H Empty)

private lemma exact_cover (x : I⊕K) :
    x ∈ range (A.sum B).p.index ∨ x ∈ range (A.sum B).q.index := by
  rcases (A.sum B).cover x with h|h|⟨x|x,_⟩
  exact Or.inl h; exact Or.inr h; exact x.elim; exact x.elim

def closedSum : Matching (I⊕K) (J⊕H) Empty :=
  ⟨(A.sum B).p, (A.sum B).q, ComponentMap.reindex Empty.elim,
      ComponentMap.bijective_elim _ _ _ (A.sum B).p_inj (A.sum B).q_inj (fun {x} => x.elim)
        (A.sum B).p_ne_q
           (fun _ x => x.elim) (fun _ x => x.elim) (fun x => Or.imp_right Or.inl (exact_cover A B x))⟩

variable [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J] [DiscreteTopology J]
 [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace H] [DiscreteTopology H]
variable {R B' T U : OpenManifold 2} {x : Parametrization R I} {t : Parametrization T J}
  {y : Parametrization B' K} {u : Parametrization U H}
  {C : BoundaryPairing R T (OpenManifold.empty 2)} {D : BoundaryPairing B' U (OpenManifold.empty 2)}
    {A B}

lemma Realizes.closedSum (X : A.Realizes x t Parametrization.empty C)
    (Y : B.Realizes y u Parametrization.empty D) :
    (A.closedSum B).Realizes (x.sum y) (t.sum u) Parametrization.empty
      (PairedCylinder.sumPairing C D) :=
  ⟨(X.sum Y).src, (X.sum Y).dest, ⟨fun x => x.elim⟩⟩

end Matching
end

end OAI.Geometry.Manifold.TorusGluing

/-! ## Shifting pipes, allowing orientation change on selected (labelled) components -/

namespace OAI.Geometry.Manifold.TorusGluing

open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold Gluing Surface
  Gluing.PairedCylinder
open scoped ContDiff
noncomputable section
open Sum (inl inr)
variable {I J : Type} [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace J]
  [DiscreteTopology J]
  {R T : OpenManifold 2}
variable (A : Parametrization R I)
namespace Cylinder
-- Orientation true for orientation preserving in **base interval**.
variable (b : I → Bool)

def reflectHeight (u : R.X) (v : ClosedBand) := if b (A.equiv.symm u).1 then v else ClosedBand.neg v

def reflectEnds : ComponentMap (I ⊕ I) (I ⊕ I) where
  index := Sum.elim (fun s => if b s then inl s else inr s) (fun t => if b t then inr t else inl t)
  matrix _ := 1

omit [TopologicalSpace I] [DiscreteTopology I] in
lemma reflectEnds_bijective : Bijective (reflectEnds b).index := by
  let f x := (reflectEnds b).index x; have k : ∀ x, f (f x) = x := by
    rintro (x|x) <;> cases h : b x <;> simp [f,reflectEnds,h]
  exact ⟨(show LeftInverse f f from k).injective, fun x => ⟨f x, k x⟩⟩

def reflectBoundary : (Cylinder.boundary R).atlas.Diffeo (Cylinder.boundary R).atlas :=
  (cylinderBoundary A).diffeomorph (cylinderBoundary A) (reflectEnds b) (reflectEnds_bijective b)

def reflect : Cylinder.Space R ≃ₜ Cylinder.Space R := by
  let f (x : Cylinder.Space R) : Cylinder.Space R := (x.1, reflectHeight A b x.1 x.2)
  have h : Continuous f := by
    apply continuous_iff_continuousAt.mpr; intro x
    have k : ∀ᶠ s : Cylinder.Space R in 𝓝 x, (A.equiv.symm s.1).1 = (A.equiv.symm x.1).1 := by
      let g (s : Cylinder.Space R) := (A.equiv.symm s.1).1
      have h : Continuous g :=
        continuous_fst.comp (A.equiv.toHomeomorph.symm.continuous.comp continuous_fst)
      exact h.continuousAt (x := x) (isOpen_discrete {g x} |>.mem_nhds rfl)
    cases H : b (A.equiv.symm x.1).1
    · refine ((show Continuous (fun x : Cylinder.Space R => (x.1,
              ClosedBand.neg x.2)) from continuous_fst.prodMk
        (ClosedBand.neg.continuous.comp continuous_snd)).continuousAt).congr_of_eventuallyEq ?_
      filter_upwards [k] with x hx; simp [f, reflectHeight, hx, H]
    apply continuousAt_id.congr_of_eventuallyEq; filter_upwards [k] with x hx; simp [f, reflectHeight, hx, H]
  have I (x) : f (f x) = x := by
    refine Prod.ext rfl ?_; change reflectHeight A b x.1 (reflectHeight A b x.1 x.2) = x.2
    cases H : b (A.equiv.symm x.1).1 <;> simp only [reflectHeight, H, Bool.false_eq_true, ↓reduceIte]; exact ClosedBand.neg.left_inv _
  exact ⟨⟨f, f, I, I⟩, h, h⟩

lemma reflect_apply (i x v) :
    reflect A b (A.chart i x, v) = (A.chart i x, if b i then v else ClosedBand.neg v) := by
  change (A.chart i x, reflectHeight A b (A.chart i x) v) = _; simp only [reflectHeight, Parametrization.chart, Diffeomorph.symm_apply_apply]

def reflectEquiv :
    MarkedEquiv (Cylinder.manifold R) (cylinderBoundary A) (Cylinder.manifold R)
      (cylinderBoundary A) := by
  have L :=
    (cylinderBoundary A).realizes_diffeomorph (cylinderBoundary A) (reflectEnds b)
      (reflectEnds_bijective b)
  refine ⟨reflect A b, reflectBoundary A b, reflectEnds b, ?_ , L⟩
  let f (x : R.X × Band) := (x.1, if b (A.equiv.symm x.1).1 then x.2 else Band.reflect x.2)
  refine CollaredManifold.PreservesCollar.certify (g := f) ?_ ?_ ?_
  · intro x t; obtain ⟨i, w, rfl⟩ := (cylinderBoundary A).chart_cover x; rw [show reflectBoundary A b ((cylinderBoundary A).chart i w) = (cylinderBoundary A).chart ((reflectEnds b).index i) w from
      (L.map_chart ..).trans (congrArg _ (TorusMatrix.one_act w))]; rcases i with i|i
    · change reflect A b (A.chart i w, ClosedBand.left t) = (Cylinder.manifold R).collar.map
        ((cylinderBoundary A).chart (if b i then _ else _) w, t)
      cases H : b i <;> rw [reflect_apply] <;> simp only [H, Bool.false_eq_true, ↓reduceIte] <;> rfl
    change reflect A b (A.chart i w, ClosedBand.right t) = (Cylinder.manifold R).collar.map
      ((cylinderBoundary A).chart (if b i then _ else _) w, t)
    cases H : b i
    · rw [reflect_apply]; simp only [H, Bool.false_eq_true,↓reduceIte]; exact Prod.ext rfl (ClosedBand.neg.left_inv (ClosedBand.left t))
    rw [reflect_apply]; simp only [H,↓reduceIte]; rfl
  · intro x; change ((f x).1, ClosedBand.into (f x).2) = (x.1, reflectHeight A b x.1 (ClosedBand.into x.2)); change (x.1, ClosedBand.into _) = _
    cases H : b (A.equiv.symm x.1).1 <;> dsimp only [f, reflectHeight] <;> rw [H] <;> rfl
  · rintro ⟨x, u⟩; obtain ⟨i, v, rfl⟩ := A.chart_cover x
    change (R.atlas.prod bandAtlas).LocalDiffeoAt (R.atlas.prod bandAtlas) f (A.chart i v, u)
    have k := SmoothStructure.LocalDiffeo.prod (A.chart_local i) bandAtlas.id_local
    apply SmoothStructure.LocalDiffeoAt.cancel_right (k (v, u)); cases H : b i
    · erw [show f ∘ Prod.map (A.chart i) id = Prod.map (A.chart i) Band.reflect from funext (fun x => by simp [f, Parametrization.chart, H]; rfl)]; exact SmoothStructure.LocalDiffeo.prod (A.chart_local i) Gluing.reflection.isLocalDiffeomorph _
    erw [show f ∘ Prod.map (A.chart i) id = Prod.map (A.chart i) id from funext (fun x => by simp [f, Parametrization.chart, H]; rfl)]; exact k _

variable (B : Parametrization T J) (P : ComponentMap I J) (h : Bijective P.index)

def mapBase :
    MarkedEquiv (Cylinder.manifold R) (cylinderBoundary A) (Cylinder.manifold T)
      (cylinderBoundary B) := by
  refine ⟨_, _, P.sum P, CollaredCylinder.preservesCollar (A.diffeomorph B P h),
      (A.realizes_diffeomorph B P h).sum (A.realizes_diffeomorph B P h)⟩

def mapReflect :
    MarkedEquiv (Cylinder.manifold R) (cylinderBoundary A) (Cylinder.manifold T)
      (cylinderBoundary B) :=
  (reflectEquiv A b).trans (mapBase A B P h)

lemma mapReflect_apply (i w t) : (mapReflect A b B P h).homeomorph (A.chart i w, t) =
    (B.chart (P.index i) ((P.matrix i).act w), if b i then t else ClosedBand.neg t) := by
  refine (congrArg (mapBase A B P h).homeomorph (reflect_apply A b i w t)).trans
    (Prod.ext ((A.realizes_diffeomorph B P h).map_chart ..) rfl)

def sumInterchange (t : (I⊕I)⊕ (J⊕J)) : (I⊕J)⊕(I⊕J) :=
  Sum.elim (Sum.elim (inl ∘ inl) (inr ∘ inl)) (Sum.elim (inl ∘ inr) (inr ∘ inr)) t

def sumEquiv :
    MarkedEquiv ((Cylinder.manifold R).sum (Cylinder.manifold T)) ((cylinderBoundary A).sum
        (cylinderBoundary B))
    (Cylinder.manifold (R.sum T)) (cylinderBoundary (A.sum B)) :=
  (MarkedEquiv.distribCylinder ..).symm sumInterchange (by rintro ((x|x)|(x|x)) <;> rfl)

end Cylinder

namespace Matching
variable {R : OpenManifold 2} {U : Parametrization R I} {V : Parametrization T J}
  {L : Matching I J Empty}
variable {C : BoundaryPairing R T (OpenManifold.empty 2)}

def cylinderEquiv (K : L.Realizes U V Parametrization.empty C) :
    MarkedEquiv (Cylinder.manifold T) (cylinderBoundary V) (PairedCylinder.manifold C) U where
  homeomorph := Homeomorph.refl _
  boundaryEquiv := PairedCylinder.boundaryDiffeo C
  componentMap := L.p.elim L.q
  preservesCollar := PairedCylinder.preservesCollar C
  realizes := by constructor; rintro (x|x) t; exact K.src.map_chart x t; exact K.dest.map_chart x t

end Matching
end

end OAI.Geometry.Manifold.TorusGluing
