import OAI.Geometry.Skein.CouponArray.VertexLabels
import OAI.Geometry.Skein.SpatialAlgebra.AlgebraAction

/-!
Decorations on the inputs of a bar act by unary operations.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category SpatialAlgebra OAI.CategoryTheory.DG

variable {H : Decoration} {P Q : Topology.Prism}

namespace Decoration

variable {I : Type} {u : I → Color (Rectangles H) P} {a b : Color (Rectangles H) P}

def unaryDecoration (g : H.Plot P) (a : Color (Rectangles H) P) : Unary a a where
  op := (Unary.id a).op
  pp := (Unary.id a).pp
  tag _ p := g.get p
  admissible _ := ⟨.refl, g.2⟩

lemma unaryDecoration_mul (g k : H.Plot P) (a : Color (Rectangles H) P) :
    unaryDecoration (g * k) a = (unaryDecoration k a).seq (unaryDecoration g a) := by
  refine Unary.ext (fun p => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Unary.legAt_seq]
  refine Leg.ext ?_ ?_ rfl
  · rfl
  · have e := congrArg Leg.gauge (Leg.id_seq (Leg.id (Rectangles H) a.i)).symm
    exact e

def decorateAt (u : I → Color (Rectangles H) P) (g : I → H.Plot P) (i : I) : Operation u (u i) :=
  (unaryDecoration (g i) (u i)).atInput u i

lemma used_decorateAt (g : I → H.Plot P) (i : I) :
    (decorateAt u g i).used = {i} := Unary.used_atInput ..

lemma disjointUses_decorateAt (u : I → Color (Rectangles H) P) (g : I → H.Plot P) :
    DisjointUses (decorateAt u g) := by
  simp [DisjointUses, used_decorateAt]

lemma decorationAt_decorateAt (g : I → H.Plot P) (i : I) :
    decorationAt (decorateAt u g i) (Unary.mem_atInput i _) = g i :=
  Plot.ext fun p => congrArg Leg.tag (Unary.leg_atInput _ _ p)

lemma forgetDecoration_decorateAt (g : I → H.Plot P) (i : I) :
    H.forgetDecoration.operation (decorateAt u g i) = Operation.var _ i := by
  rw [decorateAt, DecorationMap.operation_atInput]
  exact Unary.atInput_id ..

lemma sub_decorateAt [Finite I] (z : Operation u a) (g : I → H.Plot P)
    (e : ∀ i (m : i ∈ z.used), g i = decorationAt z m) :
    ((H.trivialMap H).operation z).sub _ (disjointUses_decorateAt u g) = z := by
  refine ext ?_ (fun i m p => ?_)
  · rw [DecorationMap.sub]
    refine Eq.trans ?_ (Operation.sub_var (H.forgetDecoration.operation z))
    exact Operation.sub_congr₀ _ (forgetDecoration_decorateAt _)
  · refine (decorationAt_sub ((H.trivialMap H).operation z) _ _ p (Unary.mem_atInput i _)).trans ?_
    rw [decorationAt_decorateAt, e i p]
    exact one_mul (decorationAt z p)

variable {t : I → Color (Rectangles .plain) P} {b' : Color (Rectangles .plain) P}

lemma uniform [Finite I] (z : Operation t b') (g : H.Plot P) :
    (H.trivialDecoration.operation z).sub _ (disjointUses_decorateAt _ (fun _ => g)) =
      (decorateAt (fun _ : Unit => H.trivialDecoration.color b') (fun _ => g) ()).sub
        (fun _ => H.trivialDecoration.operation z) (fun {_ _ _} _ _ => rfl) := by
  apply ext
  · rw [DecorationMap.sub, DecorationMap.sub, forgetDecoration_decorateAt, Operation.var_sub]
    refine Eq.trans ?_ (Operation.sub_var _)
    exact Operation.sub_congr₀ _ (forgetDecoration_decorateAt _)
  · rintro i _ ⟨⟨⟨⟩, p⟩, m⟩
    rw [decorationAt_sub _ _ _ p m, decorationAt_sub _ _ _ m (Unary.mem_atInput i _),
        decorationAt_decorateAt, decorationAt_decorateAt]
    exact (one_mul g).trans (mul_one g).symm

variable (A : SpatialAlgebra.Algebra (Rectangles H))

def decorationAction (g : H.Plot P) (a : Color (Rectangles H) P) : A.cat a ⟶ A.cat a :=
  A.unary (unaryDecoration g a)

lemma decorationAction_obj (g : H.Plot P) (a : Color (Rectangles H) P) (x : ObjectFamily a) :
    (decorationAction A g a).obj x = x := A.unary_obj _ x

@[reassoc] lemma decorationAction_one (a : Color (Rectangles H) P) :
    decorationAction A 1 a = 𝟙 _ := A.unary_id a

@[reassoc] lemma decorationAction_mul (g k : H.Plot P) (a : Color (Rectangles H) P) :
    decorationAction A (g * k) a = decorationAction A k a ≫ decorationAction A g a := by
  unfold decorationAction; rw [unaryDecoration_mul, Algebra.unary_seq]

instance (g : H.Plot P) (a : Color (Rectangles H) P) : IsIso (decorationAction A g a) :=
  ⟨decorationAction A g⁻¹ a,
    by rw [← decorationAction_mul, inv_mul_cancel, decorationAction_one],
    by rw [← decorationAction_mul, mul_inv_cancel, decorationAction_one]⟩

@[reassoc] lemma decorationAction_pull (g : H.Plot P) (a : Color (Rectangles H) P) (r : Q ⟶ P) :
    decorationAction A g a ≫ A.pull a r = A.pull a r ≫ decorationAction A (g.shift r) (a.pull r) :=
  A.unary_pull _ _

universe w

lemma decorateAt_toArrow [Finite I] (g : I → H.Plot P) (i : I)
    (F : LaxLabels.{w} MarkedDG) (x : ∀ i, F.obj (A.cat (u i))) :
    (A.partialAction (decorateAt u g i)).evalLabels F x = F.map (decorationAction A (g i) (u i))
      (x i) := by
  rw [decorateAt, A.partialAction_atInput, SupportedMap.post_evalLabels,
      SupportedMap.var_evalLabels]
  rfl

lemma decorationAction_trivialDecoration [Finite I] (z : Operation t b') (g : H.Plot P) :
    (A.partialAction (H.trivialDecoration.operation z)).CommSquare
      (A.partialAction (H.trivialDecoration.operation z))
      (fun _ => decorationAction A g _) (decorationAction A g _) := by
  apply SupportedMap.CommSquare.of_evalLabels
  intro F x
  have e := congrArg (fun n => (A.partialAction n).evalLabels F x) (uniform z g)
  simp only [A.partialAction_sub, SupportedMap.sub_evalLabels, decorateAt_toArrow] at e
  exact e.symm

lemma strip_toArrow [Finite I] (z : Operation u a) (g : I → H.Plot P)
    (e : ∀ i (m : i ∈ z.used), g i = decorationAt z m)
    (F : LaxLabels.{w} MarkedDG) (x : ∀ i, F.obj (A.cat (u i))) :
    (A.partialAction z).evalLabels F x =
      (A.partialAction ((H.trivialMap H).operation z)).evalLabels F
        (fun i => F.map (decorationAction A (g i) (u i)) (x i)) := by
  refine (congrArg (fun n => (A.partialAction n).evalLabels F x) (sub_decorateAt z g e).symm).trans
    ?_
  simp only [A.partialAction_sub, SupportedMap.sub_evalLabels, decorateAt_toArrow]

end Decoration

open Decoration

def DecorationInvariant (A : SpatialAlgebra.Algebra (Rectangles H)) : Prop :=
  ∀ {P'} (g : H.Plot P') (a : Color (Rectangles H) P'), decorationAction A g a = 𝟙 _

namespace DecorationInvariant

variable {A : SpatialAlgebra.Algebra (Rectangles H)} {I : Type} [Finite I]
variable {u : I → Color (Rectangles H) P} {a b : Color (Rectangles H) P}

lemma partialAction (h : DecorationInvariant A) (z : Operation u a) :
    A.partialAction z = A.partialAction ((H.trivialMap H).operation z) := by
  classical
  let g (i : I) : H.Plot P := if m : i ∈ z.used then decorationAt z m else 1
  apply SupportedMap.ext_evalLabels
  intro F x
  rw [strip_toArrow A z g (fun _ m => dite_eq_left m)]
  apply SupportedMap.evalLabels_congr
  intro i _
  change F.map (decorationAction A (g i) (u i)) (x i) = _
  rw [h (g i), F.map_id]

lemma unary (h : DecorationInvariant A) (s : Unary a b) :
    A.unary s = A.unary ((H.trivialMap H).unary s) := by
  apply Multimap.atom_ext
  intro F x
  have e := h.partialAction (s.atInput (fun _ : Unit => a) ())
  rw [DecorationMap.operation_atInput, Algebra.partialAction_atInput,
      Algebra.partialAction_atInput] at e
  let t : Unary a b := (H.trivialMap H).unary s
  let bag := A.tensorInputs (fun _ : Unit => a)
  change (bag.var ()).post (A.unary s) = (bag.var ()).post (A.unary t) at e
  have e' := congrArg (fun q => q.evalLabels F (fun _ => x)) e
  simp only [bag, SupportedMap.post_evalLabels, SupportedMap.var_evalLabels] at e'
  exact e'

lemma vertex (ff : ∀ {P' Q'} (a : Color (Rectangles H) P') (r : Q' ⟶ P'),
      MarkedDG.QuasiFullyFaithful (A.pull a r))
    (v : ∀ (g : H.Plot Topology.Prism.unit) (a : Color (Rectangles H) Topology.Prism.unit),
        decorationAction A g a = 𝟙 _) :
    DecorationInvariant A := by
  intro P g a
  apply (ff a (Topology.Prism.const Topology.Prism.unit (Topology.Prism.point _))).cancel
    (decorationAction_obj A g a)
  rw [decorationAction_pull, v, comp_id, id_comp]

end DecorationInvariant

end

end OAI.Geometry.Skein.CouponArray
