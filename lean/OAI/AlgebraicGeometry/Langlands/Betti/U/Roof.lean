module

public import OAI.AlgebraicGeometry.Langlands.Betti.U.Wrap
public import OAI.AlgebraicGeometry.Langlands.Betti.U.Sounding
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Run

/-! Comparison map via roof. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.U
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

open TopologicalSpace

variable {R : Type} [CommRing R]
  (A : Coeff (spec R))
  {X Y : Spc} {u : X ⟶ spec R} {v : Y ⟶ spec R}

def stair : A.Hom ((wrap A).derived zariski) :=
  ((wrap A).unit zariski).comp (pack A)

def Landing (u : X ⟶ spec R) := ((stair A).app u).QI

lemma landing [Concrete] [IsScheme X] [NoetherianSpace X.Pt]
    (h : (port (A.pull u)).Good) : Landing A u :=
  ((germ_unit ((wrap A).pull u)).comp
    (germ_affine ((pack A).pull u) (fun _ _ x => qi_pack A (x ≫ u)))).qi h (good _)

variable {A} {B C : Coeff (spec R)} {D E F : AffCoeff R}

lemma map_stair (r : A.Hom B) :
    ((send (sliceMap r)).derived zariski).comp (stair A) = (stair B).comp r :=
  (congrArg (Coeff.Hom.comp · (pack A)) ((send (sliceMap r)).derived_unit zariski)).trans
    (congrArg (Coeff.Hom.comp _) (map_pack r))

lemma pair_stair (p : A.Pair B C) :
    p.Comm ((slicePair p).extend.derived zariski) (stair A) (stair B) (stair C) :=
  fun _ x _ _ _ e a b =>
    (congrArg ((((wrap C).unit zariski).app x).f _) (pair_pack p x e a b)).trans
      ((slicePair p).extend.derived_unit zariski x e _ _)

abbrev solved (D : AffCoeff R) := D.extend.derived zariski

def jump (f : D.Hom E) : (solved D).Hom (solved E) := (send f).derived zariski

variable (f : D.Hom (slice A))

/-- From the D theory to A-cohomology. -/
def roof (l : Landing A u) (i) : ((solved D).val u).H i →+ (A.val u).H i :=
  (AddEquiv.ofBijective _ (l i)).symm.toAddMonoidHom.comp (((jump f).app u).H i)

lemma stair_roof (l : Landing A u) (i x) :
    ((stair A).app u).H i (roof f l i x) = ((jump f).app u).H i x :=
  (AddEquiv.ofBijective _ (l i)).apply_symm_apply _

lemma res_roof (l : Landing A u) (m : Landing A v) (r : Y ⟶ X) (e : r ≫ u = v) (i x) :
    (A.res r e).H i (roof f l i x) = roof f m i (((solved D).res r e).H i x) := by
  apply (m i).1
  refine (Cx.comm_H ((stair A).res r e) i _).symm.trans ?_
  rw [stair_roof,stair_roof]
  exact Cx.comm_H ((jump f).res r e) i _

private lemma compH {P Q S T : Coeff (spec R)}
    {a : P.Hom Q} {b : Q.Hom T} {c : P.Hom S} {d : S.Hom T}
    (e : b.comp a = d.comp c) (u : X ⟶ spec R) (i x) :
    (b.app u).H i ((a.app u).H i x) = (d.app u).H i ((c.app u).H i x) :=
  Cx.comm_H (fun i x => congrArg (fun f => Cx.Hom.f (Coeff.Hom.app f u) i x) e) i x

lemma map_roof (g : E.Hom (slice B)) (r : A.Hom B) (t : D.Hom E)
    (h : ∀ {S : Type} [CommRing S] (x : R →+* S) (i a),
      (r.app (sp x)).f i ((f.app x).f i a) = (g.app x).f i ((t.app x).f i a))
    (l : Landing A u) (m : Landing B u) (i x) :
    (r.app u).H i (roof f l i x) = roof g m i (((jump t).app u).H i x) := by
  apply (m i).1
  rw [compH (map_stair r).symm,stair_roof,stair_roof]
  apply compH
  unfold jump
  rw [← DR.derived_comp, ← DR.derived_comp, square_send f g t (sliceMap r) h]

lemma cup_roof (g : E.Hom (slice B)) (t : F.Hom (slice C))
    (p : D.Pair E F) (q : A.Pair B C)
    (h : ∀ {S : Type} [CommRing S] (x : R →+* S),
      (p.app x).Comm (q.app (sp x)) (f.app x) (g.app x) (t.app x))
    (l : Landing A u) (m : Landing B u) (n : Landing C u)
    {i j k} (e : i+j=k) (a b) :
    roof t n k (((p.extend.derived zariski).app u).H e a b) =
      (q.app u).H e (roof f l i a) (roof g m j b) := by
  apply (n k).1
  rw [stair_roof,(pair_stair q u).H e,stair_roof,stair_roof]
  exact ((p.commute (slicePair q) f g t h).derived zariski u).H e a b

lemma roof_cls (l : Landing A u) {i} (a : (D.extend.val u).X i) (ha : _)
    (b : (A.val u).X i) (hb : _) (e : ((send f).app u).f i a = ((pack A).app u).f i b) :
    roof f l i (((D.extend.unit zariski).app u).H i ((D.extend.val u).cls a ha)) =
      (A.val u).cls b hb := by
  apply (l i).1
  rw [stair_roof]
  refine (compH ((send f).derived_unit zariski) u i _).trans ?_
  exact Cx.cls_congr _ (congrArg ((((wrap A).unit zariski).app u).f i) e)

end OAI.AlgebraicGeometry.Langlands.Betti.U
