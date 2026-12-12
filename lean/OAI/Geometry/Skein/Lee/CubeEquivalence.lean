import OAI.Geometry.Skein.DiagramComposition

/-!
Gluing identifies the vertices of a concatenated resolution cube with pairs of vertices. A sign
correction lifts this identification to a graded equivalence.
-/

namespace OAI.Geometry.Skein.Lee.Diagram
open BasedTangle

noncomputable section

open Complexes Tangle Tangle.Boundary Complexes.ChainComplex Complexes.Matching
open scoped Classical Matrix

variable {ι U : Type}

variable {I J K : BasedBoundary} {X Y Z : BasedComplex I J} {N V : BasedComplex J K}

abbrev StateLabeling (X : BasedComplex I J) (ι U : Type) :=
  BasedTangle.State X.complex → (ι→Bool)→(U→Bool)→Prop

open Set

structure CubePresentation (d : CrossingOrder ι U) {X : BasedComplex I J}
    (P : StateLabeling X ι U) :
    Prop where
 vertex_iff {i b f j c g} : P i b f → P j c g → (i.1 = j.1 ↔ EqOn b c ↑d.crossings)
 state_iff {i b f j c g} : P i b f → P j c g → i.1 = j.1 →
      (i = j ↔ EqOn f g d.visibleArcs)
 value {i b f} : P i b f → X.complex.gradedSum.h i.1 = d.homologicalDegree b ∧ X.complex.gradedSum.q i.1 = d.quantumDegree b
 edge {i b f j c g} : P i b f → P j c g →
         X.complex.d j i ≠ 0 → EqOn f g d.visibleArcs ∧ ∃l, d.Edge b c l
 differential_entry {i b f j c g l} : P i b f → P j c g → EqOn f g d.visibleArcs → d.Edge b c l→
     X.complex.d j i = χ (d.prefixDegree b (d.position l)) * leeRoot (d.edgeLabel l f)
 base {b f} : P X.baseState.val b f → d.base b

def Combines (d e r : CrossingOrder ι U) : Prop :=
 Disjoint d.crossings e.crossings ∧ r.crossings = d.crossings∪e.crossings ∧ r.visibleArcs =
   d.visibleArcs∪e.visibleArcs ∧
  d.shift = r.shift ∧ e.shift = r.shift ∧ d.edgeLabel = r.edgeLabel ∧ e.edgeLabel = r.edgeLabel ∧
  d.position = r.position ∧ e.position = r.position ∧ (∀i ∈ d.crossings, ∀j ∈ e.crossings,
      d.position i < d.position j)

namespace StateEquiv

def PreservesVertices (t : StateEquiv X Y) : Prop :=
  (∀i j, i.1 = j.1 ↔ (t.equiv i).1 = (t.equiv j).1) ∧
  (∀i, Y.complex.gradedSum.h (t.equiv i).1 = X.complex.gradedSum.h i.1 ∧
      Y.complex.gradedSum.q (t.equiv i).1 = X.complex.gradedSum.q i.1)

lemma preservesVertices_trans {t : StateEquiv X Y} {r : StateEquiv Y Z} (a : t.PreservesVertices)
    (b : r.PreservesVertices) :
    (t.trans r).PreservesVertices :=
   ⟨fun _ _ => (a.1 ..).trans (b.1 ..), fun _ => ⟨(b.2 _).1.trans (a.2 _).1,
     (b.2 _).2.trans (a.2 _).2⟩⟩

lemma preservesVertices_tensor {t : StateEquiv X Y} {r : StateEquiv N V} (a : t.PreservesVertices)
    (b : r.PreservesVertices) :
    (t.pair r).PreservesVertices := by
    constructor
    · intro i j
      change i.fst = j.fst ↔ ((t.equiv (firstState i)).fst, (r.equiv (secondState i)).fst) =
        ((t.equiv (firstState j)).fst, (r.equiv (secondState j)).fst)
      rw [Prod.mk.injEq, ←a.1, ←b.1]
      exact Prod.ext_iff
    intro i
    exact ⟨congrArg₂ (·+·) (a.2 _).1 (b.2 _).1,
            congrArg₂ (·+·) (a.2 _).2 (b.2 _).2⟩

lemma preservesVertices_concat {A B C : OrientedBoundary} (x : Word A B) (y : Word B C) :
    (x.concatEquiv y).PreservesVertices := by
  induction x with
  | nil=>
    exact ⟨fun i j => gradedLeftUnitor.vertexEquiv.apply_eq_iff_eq.symm,
           fun i=>by simpa using! And.intro (Tangle.gradedLeftUnitor (M:=y.basedComplex.complex)|>.degree i.1) (Tangle.gradedLeftUnitor (M:=y.basedComplex.complex)|>.quantumDegree i.1)⟩
  | cons f z ih=>
    let w := gradedAssoc f.complex z.basedComplex.complex y.basedComplex.complex
    exact preservesVertices_trans (by
       exact ⟨fun i j => w.vertexEquiv.apply_eq_iff_eq.symm,
           fun i=>by simpa using! And.intro (w.degree i.1) (w.quantumDegree i.1)⟩)
      (preservesVertices_tensor ⟨fun _ _ => Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩ (ih y))

lemma d_eq (t : StateEquiv X Y) (i j) :
      X.complex.d i j = Y.complex.d (t.equiv i) (t.equiv j) := by
  have k := hom0_comm t.forward_permutation.chain
  apply Eq.symm
  rw [←t.forward_permutation.last (L := Y.complex) (g := Y.complex.d), k, Matrix.mul_apply,
     Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun v _ h => by
        rw [t.forward_permutation.entry_eq, ite_eq_right (t.equiv.injective.ne h), zero_mul]),
      t.forward_permutation.entry_eq, ite_eq_left rfl, one_mul]

variable {d : CrossingOrder ι U} {P : StateLabeling X ι U} {P' : StateLabeling Y ι U}

lemma push {t : StateEquiv X Y} (a : t.PreservesVertices) (u : CubePresentation d P)
   (r : ∀i b f, P' (t.equiv i) b f → P i b f) :
   CubePresentation d P' := by
 constructor
 case value=> rintro i b f
              obtain ⟨i, rfl⟩ := t.equiv.surjective i
              rw [(a.2 i).1, (a.2 i).2]
              exact fun h => u.value (r _ _ _ h)
 case base=>
      intro b f
      rw [←t.basedEquiv.map_baseState, t.map_isolated]
      exact fun h => u.base (r _ _ _ h)
 all_goals
   rintro i b f j c g
   obtain ⟨i, rfl⟩ := t.equiv.surjective i
   obtain ⟨j, rfl⟩ := t.equiv.surjective j
 case vertex_iff => rw [←a.1];exact fun k l=>u.vertex_iff (r _ _ _ k) (r _ _ _ l)
 case state_iff => rw [←a.1,t.equiv.injective.eq_iff];exact fun k l=>u.state_iff (r _ _ _ k) (r _ _ _ l)
 case edge=> rw [←t.d_eq];exact fun k l=>u.edge (r _ _ _ k) (r _ _ _ l)
 case differential_entry => rw [←t.d_eq];exact fun {_} k l x=>u.differential_entry (r _ _ _ k) (r _ _ _ l) x

end StateEquiv

namespace CubePresentation
variable {d e r : CrossingOrder ι U} {P : StateLabeling X ι U} {Q : StateLabeling N ι U}
 {Z : StateLabeling (X⋆N) ι U}

lemma join (t : Combines d e r) (a : CubePresentation d P) (u : CubePresentation e Q)
   (left : ∀i b f, Z i b f→P (firstState i) b f)(right : ∀i b f, Z i b f→Q (secondState i) b f) :
   CubePresentation r Z := by
 obtain ⟨dn, rt, rs, dk, ek, df, ef, dx, ex, t⟩ := t
 have pre (b) (x) : r.prefixDegree b x = d.prefixDegree b x+e.prefixDegree b x := by
   rw [CrossingOrder.prefixDegree, rt, Finset.sum_union dn]; simp only [CrossingOrder.prefixDegree, CrossingOrder.localDegree, dk, ek, dx, ex]
 constructor
 · intro i b f j c g v w
   rw [rt, Finset.coe_union, eqOn_union, ←a.vertex_iff (left _ _ _ v) (left _ _ _ w),
       ←u.vertex_iff (right _ _ _ v) (right _ _ _ w)]
   exact Prod.ext_iff
 · intro i b f j c g v w z
   rw [rs, eqOn_union,
     ←a.state_iff (left _ _ _ v) (left _ _ _ w) (Prod.ext_iff.mp z).1,
     ←u.state_iff (right _ _ _ v) (right _ _ _ w) (Prod.ext_iff.mp z).2]
   exact ⟨by rintro rfl; simp, fun p => BasedTangle.state_ext p.1 p.2⟩
 · intro i b f v
   change X.complex.gradedSum.h (firstState i).1+N.complex.gradedSum.h (secondState i).1 = _ ∧
      X.complex.gradedSum.q (firstState i).1+N.complex.gradedSum.q (secondState i).1 = _
   simp only [(a.value (left _ _ _ v)).1, (u.value (right _ _ _ v)).1,
    (a.value (left _ _ _ v)).2, (u.value (right _ _ _ v)).2,
    CrossingOrder.homologicalDegree, CrossingOrder.quantumDegree, CrossingOrder.localDegree, rt, Finset.sum_union dn, dk, ek, and_self]

 · intro i b f j c g v w n
   let p := left _ _ _ v; let q := right _ _ _ v
   let p' := left _ _ _ w; let q' := right _ _ _ w
   rw [rs, eqOn_union]
   rcases (BasedTangle.differential_ne_zero_iff ..).mp n with h|h
   · obtain ⟨g, l, k, s, y, z⟩ := a.edge p p' h.1
     refine ⟨⟨g, (u.state_iff q q' (congrArg Sigma.fst h.2.symm)).mp h.2.symm⟩,
         l, by simp [rt, k], s, y, ?_⟩
     rw [rt, Finset.forall_mem_union]
     exact ⟨z, fun _ t _ => (u.vertex_iff q q').mp (congrArg Sigma.fst h.2.symm) t⟩
   obtain ⟨g, l, k, s, y, z⟩ := u.edge q q' h.1
   refine ⟨⟨(a.state_iff p p' (congrArg Sigma.fst h.2.symm)).mp h.2.symm, g⟩,
       l, by simp [rt, k], s, y, ?_⟩
   rw [rt, Finset.forall_mem_union]
   exact ⟨fun _ t _ => (a.vertex_iff p p').mp (congrArg Sigma.fst h.2.symm) t, z⟩

 · intro i b f j c g l v w m
   rw [rs, eqOn_union] at m
   rw [CrossingOrder.Edge, rt, Finset.mem_union, Finset.forall_mem_union]
   rintro ⟨k, s, y, z, o⟩
   let p := left _ _ _ v; let q := right _ _ _ v
   let p' := left _ _ _ w; let q' := right _ _ _ w
   change (tensorMap 0 X.complex.d (1 : N.complex.Matrices N.complex)+tensorMap 1
       (1 : X.complex.Matrices X.complex) N.complex.d) j i = _
   erw [Matrix.add_apply, tensorMap_at, tensorMap_at, Matrix.one_apply, Matrix.one_apply]
   change χ _*(X.complex.d (firstState j) (firstState i)* (if secondState j =
         secondState i then 1 else 0))+
     χ (1*X.complex.gradedSum.h (firstState i).1) *((if firstState j = firstState i then 1 else 0)*N.complex.d (secondState j) (secondState i)) = _
   rcases k with k|k
   · have c₀ : (secondState i).1 = (secondState j).1 := (u.vertex_iff q q').mpr fun j hj => o _ hj
        (Ne.symm fun e => Finset.disjoint_left.1 dn k (e.symm ▸ hj))
     have nc : firstState j ≠ firstState i := fun e =>
       Bool.false_ne_true (s.symm.trans (((a.vertex_iff p p').mp (congrArg Sigma.fst e.symm) k).trans y))
     have py : e.prefixDegree b (r.position l) = 0 := Finset.sum_eq_zero fun j hj => ite_eq_right (by rw [ex, ←dx]; exact (t _ k _ hj).not_gt)
     rw [ite_eq_right nc, ite_eq_left ((u.state_iff q q' c₀).mpr m.2).symm, zero_mul, zero_mul,
         mul_zero, add_zero, mul_one, χ_zero,
          one_mul, a.differential_entry p p' m.1 ⟨k, s, y, z⟩, pre, py, add_zero, dx, df]
   have c₀ : (firstState i).1 = (firstState j).1 := (a.vertex_iff p p').mpr fun j hj => z _ hj
        (fun e => Finset.disjoint_right.1 dn k (e ▸ hj))
   have nc : secondState j ≠ secondState i := fun e =>
     Bool.false_ne_true (s.symm.trans (((u.vertex_iff q q').mp (congrArg Sigma.fst e.symm) k).trans y))
   have py : d.prefixDegree b (r.position l) = d.homologicalDegree b := Finset.sum_congr rfl fun j hj => ite_eq_left (by rw [←dx]; exact t _ hj _ k)
   rw [ite_eq_right nc, ite_eq_left ((a.state_iff p p' c₀).mpr m.1).symm, mul_zero, mul_zero,
       one_mul, one_mul,
       zero_add, (a.value p).1,
       u.differential_entry q q' m.2 ⟨k, s, y, o⟩, pre, py, ex, ef, χ_add, mul_assoc]

 intro b f h
 have k : P X.baseState.val b f := by
   have m := left _ _ _ h
   rw [show firstState (X⋆N).baseState.val = X.baseState.val from congrArg Subtype.val
       (X.fst_glue N X.baseState N.baseState (X.right.trans N.left.symm))] at m
   exact m
 have l : Q N.baseState.val b f := by
   have m := right _ _ _ h
   rw [show secondState (X⋆N).baseState.val = N.baseState.val from congrArg Subtype.val
       (X.snd_glue N X.baseState N.baseState (X.right.trans N.left.symm))] at m
   exact m
 rw [CrossingOrder.base, rt, Finset.forall_mem_union]
 exact ⟨fun i h => by rw [CrossingOrder.localDegree, ←dk];exact a.base k i h, fun i h => by rw [CrossingOrder.localDegree, ←ek];exact u.base l i h⟩

variable {A B C : OrientedBoundary} {x : Word A B} {y : Word B C}
  {p : StateLabeling x.basedComplex ι U} {q : StateLabeling y.basedComplex ι U}
 {m : StateLabeling (x.cat y).basedComplex ι U}

lemma cat (t : Combines d e r) (a : CubePresentation d p) (b : CubePresentation e q)
   (w : ∀i u v, m i u v→p (x.firstState y i) u v ∧ q (x.secondState y i) u v) :
   CubePresentation r m := by
 apply StateEquiv.push (StateEquiv.preservesVertices_concat x y)
   (P := fun i => m ((x.concatEquiv y).equiv i)) _ (fun _ _ _ h => h)
 apply a.join t b
 · intro i u v h; simpa only [Word.firstState, Equiv.symm_apply_apply] using (w _ _ _ h).1
 intro i u v h; simpa only [Word.secondState, Equiv.symm_apply_apply] using (w _ _ _ h).2

end CubePresentation

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram
open BasedTangle

noncomputable section

open Complexes Tangle Tangle.Boundary Complexes.ChainComplex Complexes.Matching
open scoped Classical Matrix

variable {ι U : Type}

variable {A B : OrientedBoundary} {M N : BasedComplex A.basedBoundary B.basedBoundary}

open Set
namespace CubePresentation
open Relation

theorem connectedCube {I J : BasedBoundary} {X : BasedComplex I J} {d : CrossingOrder ι U}
    {P : StateLabeling X ι U}
   (p : CubePresentation d P)
   (total : ∀i, ∃b f, P i b f)
   (zero : ∀b, ∃i, P i b (fun _ => false)) :
   ConnectedCube X.complex := by
  obtain ⟨i, z⟩ := zero (fun _ => true)
  suffices w : ∀b j, P j b (fun _ => false) →
       EqvGen (Adjacent X.complex) j.1 i.1 by
    have g (v : X.complex.gradedSum.Vertex) : EqvGen (Adjacent X.complex) v i.1 := by

      let m := X.complex.gradedSum.resolution v
      let y : BasedTangle.State X.complex := ⟨v, positiveColoring _⟩
      obtain ⟨b, f, h⟩ := total y
      obtain ⟨j, d⟩ := zero b
      rw [show v = j.1 from (p.vertex_iff h d).mpr (eqOn_refl ..)]; exact w _ _ d
    exact fun x y => .trans _ _ _ (g x) (.symm _ _ (g y))
  have s' : ∀ n : ℕ, ∀b : ι→Bool, (d.crossings.filter (fun j => !(b j))).card = n→
    ∀ j, P j b (fun _ => false)→ EqvGen (Adjacent X.complex) j.1 i.1 := by

    intro n; induction n using Nat.strong_induction_on with
    | h n w =>
     intro b eq j y
     by_cases l : EqOn b (fun _ => true) ↑d.crossings
     · rw [(p.vertex_iff y z).mpr l];exact .refl _
     obtain ⟨k, u, v⟩ : ∃ k ∈ d.crossings, b k = false := by
       by_contra! h; exact l (fun i x => by simpa using h i x)
     let c := Function.update b k true
     obtain ⟨m, v'⟩ := zero c
     refine .trans _ _ _ (EqvGen.rel j.1 m.1 ?_) (w _ ?_ c rfl m v')
     · have e := p.differential_entry y v' (eqOn_refl ..) (l := k) ⟨u, v, Function.update_self ..,
                  fun _ _ n => (Function.update_of_ne n ..).symm⟩
       unfold Adjacent; intro s
       have e' : X.complex.d m j = 0 := congrFun (congrFun s m.2) j.2
       rw [e] at e'; exact (mul_ne_zero (left_ne_zero_of_mul_eq_one (χ_flat _)) (by simp) e')
     rw [←eq]
     refine Finset.card_lt_card ⟨?_, fun s => ?_⟩
     · intro i; by_cases l : i = k; subst i; simp [c]; simp [c, l]
     have := s (Finset.mem_filter.mpr ⟨u, by simp [v]⟩)
     simp [c] at this

  exact fun b j => s' _ b rfl j

end CubePresentation

abbrev DeterminedByEnds (M : BasedComplex A.basedBoundary B.basedBoundary) :=
   ∀i j : BasedTangle.State M.complex, i.1 = j.1 → leftColors i = leftColors j → rightColors i =
     rightColors j → i = j

private lemma exists_vertexEquiv (p : BasedTangle.State M.complex≃BasedTangle.State N.complex)
    (ends : ∀i, leftColors i = leftColors (p i) ∧ rightColors i = rightColors (p i))
    (shape : ∀i j, i.1 = j.1 ↔ (p i).1 = (p j).1)
    (u : DeterminedByEnds M)(v : DeterminedByEnds N) :
   ∃s : M.complex.gradedSum.Vertex≃N.complex.gradedSum.Vertex, ∀i,
     (∀j, j.1 = i→(p j).1 = s i) ∧
       Nonempty (ColoringEquiv (M.complex.gradedSum.resolution i) (N.complex.gradedSum.resolution
             (s i))) := by
  let t i := (p ⟨i, positiveColoring _⟩).1
  have g i (j : BasedTangle.State M.complex) (e : j.1 = i) : (p j).1 = t i := (shape ..).mp e
  let s :=
    Equiv.ofBijective t (show Function.Bijective t from ⟨fun i j h => (shape ⟨i, _⟩ ⟨j, _⟩).mpr h,
          fun i => by
      obtain ⟨j, h⟩ := p.surjective ⟨i, positiveColoring _⟩
      exact ⟨j.1, (g _ j rfl).symm.trans (congrArg Sigma.fst h)⟩⟩)

  have f {X : BasedComplex A.basedBoundary B.basedBoundary} (cl : DeterminedByEnds X)i :
      MultiplicityFree (counts (m := A.n) (n := B.n) (X.complex.gradedSum.resolution i)) := by
    intro a b
    apply Fintype.card_le_one_iff.mpr
    intro x y
    apply Subtype.ext; apply eq_of_heq
    exact (Sigma.mk.inj (cl ⟨i, x.val⟩ ⟨i, y.val⟩ rfl
       ((colorVector _).injective (x.prop.1.trans y.prop.1.symm))
       ((colorVector _).injective (x.prop.2.trans y.prop.2.symm)))).2
  refine ⟨s, fun i => ⟨g i, exists_coloringEquiv (f u i) ?_⟩⟩
  ext a b
  have pos :
    0 < counts (m := A.n) (n := B.n) (M.complex.gradedSum.resolution i) a b ↔
     0 < counts (m := A.n) (n := B.n) (N.complex.gradedSum.resolution (s i)) a b := by
    rw [counts_pos_iff, counts_pos_iff]
    constructor
    · rintro ⟨⟨x, rfl, rfl⟩⟩
      have e : (p ⟨i, x⟩).1 = s i := g _ _ rfl
      rw [←e]
      have k := ends ⟨i, x⟩
      exact ⟨⟨_, congrArg (colorVector _) k.1.symm, congrArg (colorVector _) k.2.symm⟩⟩
    rintro ⟨⟨x, rfl, rfl⟩⟩
    obtain ⟨y, h⟩ := p.surjective ⟨_, x⟩
    have e := ends y; rw [h] at e
    have j : y.1 = i := s.injective (((g _ y rfl).symm).trans (by rw [h]))
    exact (show Nonempty (StatesWithEnds _ (Diagram.sourceColors x) (Diagram.targetColors x)) from
      congrArg M.complex.gradedSum.resolution j ▸ (⟨⟨_, congrArg (colorVector _) e.1, congrArg (colorVector _) e.2⟩⟩ :
         Nonempty (StatesWithEnds (M.complex.gradedSum.resolution y.1) (Diagram.sourceColors x) (Diagram.targetColors x))))
  have := f u i a b
  have := f v (s i) a b
  omega

variable {d e : CrossingOrder ι U} {P : StateLabeling M ι U} {Q : StateLabeling N ι U}
open CubePresentation

theorem exists_gradedEquiv (cd : CubePresentation d P) (ce : CubePresentation e Q)
   (td : d.strict)(te : e.strict)
   (cu : DeterminedByEnds M)(cv : DeterminedByEnds N)
   (p : BasedTangle.State M.complex≃BasedTangle.State N.complex)
   (ends : ∀i, leftColors i = leftColors (p i) ∧ rightColors i = rightColors (p i))
   (t : d.crossings = e.crossings)(k : d.shift = e.shift)
   (co : ∀i, ∃b f, P i b f ∧ Q (p i) b f)
   (y : ∀i b f j c g,
      P i b f ∧ Q (p i) b f →
      P j c g ∧ Q (p j) c g →
        (EqOn f g d.visibleArcs ↔ EqOn f g e.visibleArcs))

   (fee : d.edgeLabel = e.edgeLabel) :
  ∃ r : GradedEquiv M.complex.gradedSum N.complex.gradedSum 0 0,
    r.stateEquiv = p ∧ r.forwardMap ∈ M.complex.Hom N.complex 0 0 ∧ r.forwardMap (p M.baseState.val) M.baseState.val = 1 := by
  choose u f h using co
  obtain ⟨s, w⟩ := exists_vertexEquiv p ends (fun i j => by
    rw [cd.vertex_iff (h i).1 (h j).1, ce.vertex_iff (h i).2 (h j).2, t]) cu cv
  let a (i : M.complex.gradedSum.Vertex) : BasedTangle.State M.complex := ⟨i, positiveColoring _⟩
  have m :
      ∀i, N.complex.gradedSum.h (s i) = M.complex.gradedSum.h i+0 ∧ N.complex.gradedSum.q (s i) =
        M.complex.gradedSum.q i+0 := by
    intro i
    rw [← (w i).1 (a i) rfl]
    erw [(cd.value (h (a i)).1).1, (cd.value (h (a i)).1).2,
      (ce.value (h (a i)).2).1, (ce.value (h (a i)).2).2]
    simp [CrossingOrder.homologicalDegree, CrossingOrder.localDegree, CrossingOrder.quantumDegree,
        t, k]
  let r : GradedEquiv M.complex.gradedSum N.complex.gradedSum 0 0 := {
    vertexEquiv := s
    localEquiv := fun i => Classical.choice (w i).2
    degree := fun i => (m i).1
    quantumDegree := fun i => (m i).2
    scale := fun i => χ (d.koszulExponent (u (a i)) e.position)
    scale_ne_zero := fun _ => left_ne_zero_of_mul_eq_one (χ_flat _) }
  have scale (i : BasedTangle.State M.complex) :
      r.scale i.1 = χ (d.koszulExponent (u i) e.position) :=
    congrArg χ (CrossingOrder.koszulExponent_eq _ (fun _ h₁ => (cd.vertex_iff (h (a i.1)).1 (h i).1).mp rfl h₁))
  have po : r.stateEquiv = p := Equiv.ext fun i => cv _ _
    ((w i.1).1 i rfl).symm
    (((sameEnds_iff ..).mp ((r.localEquiv i.1).align i.2)).1.symm.trans (ends i).1)
    (((sameEnds_iff ..).mp ((r.localEquiv i.1).align i.2)).2.symm.trans (ends i).2)
  refine ⟨r, po, r.forward_mem_hom ?_, ?_⟩
  · have et : InjOn e.position (d.crossings : Set ι) :=
      t.symm ▸ (show InjOn e.position (e.crossings : Set ι) from te)
    intro j i
    rw [po, χ_zero, one_mul]
    have equivalence := y _ _ _ _ _ _ (h i) (h j)
    have edge {l}: d.Edge (u i) (u j) l ↔ e.Edge (u i) (u j) l:= by unfold CrossingOrder.Edge; rw [t]
    by_cases n : EqOn (f i) (f j) d.visibleArcs ∧ ∃l, d.Edge (u i) (u j) l
    · obtain ⟨n, l, g⟩ := n
      rw [ce.differential_entry (h i).2 (h j).2 (equivalence.mp n) (edge.mp g),
          cd.differential_entry (h i).1 (h j).1 n g,
          scale, scale, fee]
      have v := CrossingOrder.koszulExponent_edge td e.position et g
      rw [show CrossingOrder.prefixDegree {d with position := e.position} (u i) = e.prefixDegree (u i) from by
        funext x; simp [CrossingOrder.prefixDegree, CrossingOrder.localDegree, t, k]] at v
      linear_combination -leeRoot (e.edgeLabel l (f i))*v
    have u₁ : M.complex.d j i = 0 := by_contra fun r => n (cd.edge (h i).1 (h j).1 r)
    have u₂ : N.complex.d (p j) (p i) = 0 := by
       by_contra w
       obtain ⟨r, l, g⟩ := ce.edge (h i).2 (h j).2 w
       exact n ⟨equivalence.mpr r, l, edge.mpr g⟩
    rw [u₁, u₂, zero_mul, mul_zero]
  rw [←po, r.forward_apply, scale, d.koszulExponent_base (cd.base (h _).1), χ_zero]

end

end OAI.Geometry.Skein.Lee.Diagram
