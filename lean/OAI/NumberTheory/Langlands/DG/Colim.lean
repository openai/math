module

public import OAI.NumberTheory.Langlands.DG.ShapeDiagram.Delta
public import OAI.NumberTheory.Langlands.DG.ShapeSpan.Generated

/-!
# Colimits of shapes

Take vertex quotients then edge colimits; descend comultiplication; check all axioms on
the spanning leg images. This file proves the universal property for unmarked maps; also,
marks of colimit are exactly union images, so any semantic condition respecting marks
transfers to descended maps as well.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open PreShape ShapeDiagram

namespace ShapeSpan

variable (S : ShapeSpan) {L : PreShape}

theorem uniq {p q : HomData S.L L}
    (h : ∀ i, mul (S.f i).toHomData p = mul (S.f i).toHomData q) : p = q := by
  have vtx : ∀ a, p.obj a = q.obj a :=
    S.vertex (fun i x => congrArg (fun t => t.obj x) (h i))
  obtain ⟨v,t⟩ := p
  obtain ⟨w,s⟩ := q
  obtain rfl : v = w := funext vtx
  congr
  funext a b
  refine Chain.ext ?_
  intro z
  induction a,b,z using S.span with
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
  | gen i x y z =>
    let key : ∀ (j k : HomData (S.K i).toPreShape L) (_ : j = k), j.map z ≍ k.map z :=
      by rintro _ _ rfl; rfl
    exact eq_of_heq (key _ _ (h i))

def lift (p : HomData S.L L)
    (j : ∀ i, Hom (S.K i).toPreShape L)
    (h : ∀ i, mul (S.f i).toHomData p = (j i).toHomData) : Hom S.L L where
  toHomData := p
  map_point := by
    refine S.vertex ?_
    intro i x
    rw [← Hom.map_point]
    change (mul _ p).map _ = L.point ((mul (S.f i).toHomData p).obj x)
    rw [h]
    exact (j i).map_point x
  map_eps {a b} z := by
    induction a,b,z using S.span with
    | zero => rw [map_zero,map_zero,map_zero]
    | add _ _ _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
    | gen i _ _ w =>
      rw [Hom.map_eps]
      change L.eps ((mul (S.f i).toHomData p).map w) = _
      rw [h]
      exact (j i).map_eps w
  map_delta {a b} z := by
    induction a,b,z using S.span with
    | zero => rw [LinearMap.map_zero,LinearMap.map_zero,LinearMap.map_zero,LinearMap.map_zero]
    | add _ _ _ _ hx hy =>
      rw [LinearMap.map_add,LinearMap.map_add,LinearMap.map_add,LinearMap.map_add,hx,hy]
    | gen i _ _ w =>
      rw [Hom.map_delta]
      refine Eq.trans ?_ (duo_mul _ _ _)
      change L.delta ((mul (S.f i).toHomData p).map w) =
        (mul (S.f i).toHomData p).duoMap _
      rw [h]
      exact (j i).map_delta w

end ShapeSpan

namespace ShapeDiagram

variable (D : ShapeDiagram)

abbrev span : ShapeSpan where
  L := D.pre
  I := D.I
  K := D.K
  f := D.leg
  vertex h a := D.vertex_induction a h
  span z h i j := D.induction z h i j
  eps_deg {a b n} h {z} hz := by
    have w := D.eps.deg hz
    change (↑(0 : ℤ) : ℚ) • (D.pre.eps z : ℚ) = (n : ℚ) • (D.pre.eps z : ℚ) at w
    rw [Int.cast_zero,zero_smul,smul_eq_mul] at w
    exact (mul_eq_zero.mp w.symm).resolve_left (Int.cast_ne_zero.mpr h)

/-- Colimit, marking images of all component marks. -/
abbrev colim : Shape := D.span.shape

theorem leg_f {i} (e : D.E i) :
    mul (D.f e).toHomData (D.leg _).toHomData = (D.leg i).toHomData :=
  ext (D.glue_obj e) (fun _ _ => D.glue e)

theorem leg_marked {i} {x y} {z : (D.K i).edge x y} (h : (D.K i).marked z) :
    D.colim.marked ((D.leg i).map z) :=
  ShapeSpan.Mark.gen (S := D.span) i (z := z) h

variable {L : PreShape} (j : ∀ i, Hom (D.K i).toPreShape L)

def Compatible : Prop :=
  ∀ i (e : D.E i), mul (D.f e).toHomData (j _).toHomData = (j i).toHomData

def descObj (h : D.Compatible j) : D.Obj → L.Obj :=
  D.vertices (A := fun _ => L.Obj) (fun i => (j i).obj) fun i e x =>
    heq_of_eq (congrArg (fun t => t.obj x) (h i e))

theorem descGlue (h : D.Compatible j) :
    D.Glues (fun a b => L.edge (D.descObj j h a) (D.descObj j h b))
      (fun i x y => @(j i).map x y) := by
  intro i e x y z
  change (mul (D.f e).toHomData (j _).toHomData).map z ≍ (j i).map z
  rw [h]

def descData (h : D.Compatible j) : HomData D.pre L where
  obj := D.descObj j h
  map := D.edges _ _ (D.descGlue j h)

theorem descData_leg (h : D.Compatible j) (i) :
    mul (D.leg i).toHomData (D.descData j h) = (j i).toHomData :=
  ext (fun _ => rfl) (fun _ _ z => heq_of_eq (D.edges_gen _ _ (D.descGlue j h) i z))

def desc (h : D.Compatible j) : Hom D.pre L :=
  D.span.lift (D.descData j h) j (D.descData_leg j h)

theorem desc_leg (h : D.Compatible j) (i) :
    mul (D.leg i).toHomData (D.desc j h).toHomData = (j i).toHomData :=
  D.descData_leg j h i

theorem uniq {p q : Hom D.pre L} (h : ∀ i,
    mul (D.leg i).toHomData p.toHomData = mul (D.leg i).toHomData q.toHomData) :
    p = q := by
  obtain ⟨p,_⟩ := p
  obtain ⟨q,_⟩ := q
  obtain rfl : p = q := D.span.uniq h
  rfl

end ShapeDiagram

end OAI.NumberTheory.Langlands.DG
