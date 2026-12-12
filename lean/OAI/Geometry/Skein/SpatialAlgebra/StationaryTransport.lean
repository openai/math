import OAI.Geometry.Skein.PhasedTangle.IsotopyTransport
import OAI.Geometry.Skein.SpatialAlgebra.PiecewiseTransport

/-!
The pointwise cylinder algebra supplies transport in piecewise smooth families with stationary
background.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle CylinderMovie OAI.Topology.AffinePlot
open OAI.CategoryTheory.DG.ArrowUnit OAI.CategoryTheory.DG.ArrowMonoid OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG
open CylinderAlgebraAction

open Set Filter FramedFamily Manifold.Gluing

variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M}
  {c : Background h N} {P Q : Topology.Prism}

variable (A : CylinderAlgebra h)
variable {a d : Color (allSignatures h) P}

def Transport.unaryAt (f : SpatialAlgebra.Unary a d) (p : P) :
    fiber A (a.signature p) ⟶ fiber A (d.signature p) :=
  unary A (f.op p)

lemma Transport.unaryAt_seq {e : Color (allSignatures h) P} (f : SpatialAlgebra.Unary a d)
    (g : SpatialAlgebra.Unary d e) (p : P) :
    unaryAt A (f.seq g) p = unaryAt A f p ≫ unaryAt A g p :=
  unary_nest A (f.op p) (g.op p)

lemma Transport.unaryAt_id (a : Color (allSignatures h) P) (p : P) :
    unaryAt A (.id a) p = 𝟙 _ := unary_self A _

section Stationary

def Transport.Horizontal (x y : ObjectFamily (constantColor b P)) (u : P → ArrowMonoid (A.cat b)) :=
  ∀ p q, (γ A x p q).val * u q = u p * (γ A y p q).val

variable {A} {x y : ObjectFamily (constantColor b P)} {u : P → ArrowMonoid (A.cat b)}

lemma Transport.horizontal_of_cover
    (loc : ∀ᶠ k in cover P.s, ∀ p q : k.v,
      (γ A x (k.i p) (k.i q)).val * u (k.i q) = u (k.i p) * (γ A y (k.i p) (k.i q)).val) :
    Horizontal A x y u := by
  refine propagate P.cell _ ?_ loc
  intro p q r e d
  rw [← γ_comp A x p q r, ← γ_comp A y p q r,
    Units.val_mul, Units.val_mul, mul_assoc, d, ← mul_assoc, e, mul_assoc]

lemma Transport.Horizontal.congr {v : P → ArrowMonoid (A.cat b)} (hu : Horizontal A x y u)
    (uv : ∀ p, u p = v p) : Horizontal A x y v := funext uv ▸ hu

lemma Transport.Horizontal.eq {v : P → ArrowMonoid (A.cat b)}
    (hu : Horizontal A x y u) (hv : Horizontal A x y v)
    (p : P) (e : u p = v p) (q : P) :
    u q = v q := by
  apply (γ A x p q).isUnit.mul_left_cancel
  rw [hu, hv, e]

lemma Transport.Horizontal.pull (hu : Horizontal A x y u) (r : Q ⟶ P) :
    Horizontal A (x.pull r) (y.pull r) (fun q => u (r q)) := by
  intro p q
  rw [γ_pull, γ_pull]; exact hu ..

lemma Transport.applyUnaryObjectPath_natural {F G : PhasedTangle.Unary b c}
    {x y x' y' : DecoratedTangle b} (r : OperationPath F G) (l : ObjectPath x x')
      (m : ObjectPath y y')
    {u v : ArrowMonoid (A.cat b)} (ru : Represents x y u) (rv : Represents x' y' v)
    (eq : tag (A.trace l) * v = u * tag (A.trace m)) :
    tag (A.trace (r.applyUnaryObjectPath l)) * (unary A G).monoidMap v =
      (unary A F).monoidMap u * tag (A.trace (r.applyUnaryObjectPath m)) := by
  obtain ⟨u, rfl⟩ := ru
  obtain ⟨v, rfl⟩ := rv
  rw [← tag_mul, ← tag_mul] at eq
  change tag (A.trace (r.applyUnaryObjectPath l)) * tag (A.send G v) =
    tag (A.send F u) * tag (A.trace (r.applyUnaryObjectPath m))
  rw [← tag_mul, ← tag_mul, A.applyUnary_trace, A.applyUnary_trace,
    ← Morita.cohomComp_assoc, ← A.natural, Morita.cohomComp_assoc, Morita.cohomComp_assoc, ← A.mul, ← A.mul, tag_inj eq]

lemma Transport.Horizontal.send (hu : Horizontal A x y u)
    (read : ∀ p, Represents (x.get p) (y.get p) (u p))
    (f : SpatialAlgebra.Unary (constantColor b P) (constantColor c P)) :
    Horizontal A (f.apply x) (f.apply y) (fun p => (unaryAt A f p).monoidMap (u p)) := by
  apply horizontal_of_cover
  filter_upwards [smoothFamily_often x, smoothFamily_often y, smoothFamily_often (f.apply x),
      smoothFamily_often (f.apply y), f.pp]
    with k gx gy gx' gy' gf p q
  have h := hu (k.i p) (k.i q)
  rw [γ_smoothFamily A k p q gx, γ_smoothFamily A k p q gy] at h
  rw [γ_smoothFamily A k p q gx', γ_smoothFamily A k p q gy']
  exact applyUnaryObjectPath_natural (operationPath k p q gf) (objectPath k p q gx) (objectPath k p q gy) (read _)
    (read _) h

end Stationary

lemma Transport.chart (a : Color (allSignatures h) P) :
    ∃ (b : Background h a.chamber) (f : SpatialAlgebra.Unary a (constantColor b P))
      (g : SpatialAlgebra.Unary (constantColor b P) a),
      f.seq g = .id a ∧ g.seq f = .id _ := by
  obtain ⟨g, f, kg, kf, _, _, e⟩ := a.pp.trivialize P.cell P.point
  exact ⟨_, plainOperationFamily f kf, plainOperationFamily g kg,
    OperationFamily.ext (fun p => (e p).2) rfl,
    OperationFamily.ext (fun p => (e p).1) rfl⟩

lemma Transport.undo_emit {f : SpatialAlgebra.Unary a d} {g : SpatialAlgebra.Unary d a}
    (e : f.seq g = .id a) (x : ObjectFamily a) :
    g.apply (f.apply x) = x := by rw [← f.apply_seq,e]; rfl

lemma Transport.undo_unaryAt {f : SpatialAlgebra.Unary a d} {g : SpatialAlgebra.Unary d a}
    (e : f.seq g = .id a) (p : P) :
    unaryAt A f p ≫ unaryAt A g p = 𝟙 _ := by rw [← unaryAt_seq,e,unaryAt_id]

lemma Transport.leftInverse_arrowMap {f : SpatialAlgebra.Unary a d} {g : SpatialAlgebra.Unary d a}
    (e : f.seq g = .id a) (p : P)
    (u : ArrowMonoid (A.cat (a.signature p))) :
    (unaryAt A g p).monoidMap ((unaryAt A f p).monoidMap u) = u := by
  rw [← CohomologyCat.comp_monoidMap, undo_unaryAt A e, CohomologyCat.id_monoidMap]

lemma Transport.onto (a : Color (allSignatures h) P) (p : P) :
    Function.Surjective (fun n : ObjectFamily a => n.get p) := by
  obtain ⟨b, f, g, e, _⟩ := chart a
  intro x
  refine ⟨g.apply (constantObject (applyUnary (f.op p) x) P), ?_⟩
  exact congrArg (fun w => applyUnary (w.op p) x) e

structure Transport.HorizontalSection (x y : ObjectFamily a)
    (u : ∀ p, ArrowMonoid (A.cat (a.signature p))) :
    Prop where
  read (p : P) : Represents (x.get p) (y.get p) (u p)
  test {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (f : SpatialAlgebra.Unary a (constantColor b P)) :
    Horizontal A (f.apply x) (f.apply y) (fun p => (unaryAt A f p).monoidMap (u p))

section
variable {A}

lemma Transport.HorizontalSection.static {x y : ObjectFamily (constantColor b P)}
    {u : P → ArrowMonoid (A.cat b)}
    (hu : HorizontalSection A x y u) : Horizontal A x y u := by
  have h := hu.test (.id _)
  exact h.congr (fun _ => by rw [unaryAt_id, CohomologyCat.id_monoidMap])

lemma Transport.Horizontal.horizontalSection {x y : ObjectFamily (constantColor b P)}
    {u : P → ArrowMonoid (A.cat b)}
    (hu : Horizontal A x y u) (hr : ∀ p, Represents (x.get p) (y.get p) (u p)) :
    HorizontalSection A x y u :=
  ⟨hr, hu.send hr⟩

variable {x y : ObjectFamily a} {u v : ∀ p, ArrowMonoid (A.cat (a.signature p))}

lemma Transport.HorizontalSection.congr (hu : HorizontalSection A x y u)
    {x' y' : ObjectFamily a} (ex : x = x') (ey : y = y') (uv : ∀ p, u p = v p) :
    HorizontalSection A x' y' v :=
  ex ▸ ey ▸ funext uv ▸ hu

lemma Transport.HorizontalSection.eq (hu : HorizontalSection A x y u)
    (hv : HorizontalSection A x y v) (p : P)
    (e : u p = v p) (q : P) :
    u q = v q := by
  obtain ⟨b, f, g, fg, _⟩ := chart a
  rw [← leftInverse_arrowMap A fg q (u q), ← leftInverse_arrowMap A fg q (v q)]
  exact congrArg _ ((hu.test f).eq (hv.test f) p (congrArg _ e) q)

lemma Transport.HorizontalSection.send (hu : HorizontalSection A x y u)
    (f : SpatialAlgebra.Unary a d) :
    HorizontalSection A (f.apply x) (f.apply y) (fun p => (unaryAt A f p).monoidMap (u p)) where
  read p := (unaryAt A f p).read (hu.read p)
  test g := (hu.test (f.seq g)).congr (fun _ => by rw [unaryAt_seq, CohomologyCat.comp_monoidMap])

lemma Transport.HorizontalSection.pull (hu : HorizontalSection A x y u) (r : Q ⟶ P) :
    HorizontalSection A (x.pull r) (y.pull r) (fun p => u (r p)) := by
  obtain ⟨b, f, g, fg, _⟩ := chart a
  have k := ((hu.test f).pull r).horizontalSection (fun p => (hu.send f).read (r p))
  exact (k.send (g.pull r)).congr
    (congrArg (fun z => ObjectFamily.pull z r) (undo_emit fg x))
    (congrArg (fun z => ObjectFamily.pull z r) (undo_emit fg y))
    (fun p => leftInverse_arrowMap A fg (r p) _)

end

/-- Test object carrying horizontal sampling maps. -/
structure Transport.FiberModel (a : Color (allSignatures h) P) where
  dg : Morita.IndexedCategory (ObjectFamily a)
  homologyFunctor (p : P) : HomologyFunctor dg.asBimoduleObject (fiber A (a.signature p)) (fun n => n.get p)
  ff (p : P) : CohomologyCat.QuasiFullyFaithful (homologyFunctor p).hom
  horizontalSection {x y : ObjectFamily a} {u : ArrowMonoid dg} (r : Represents x y u) :
    HorizontalSection A x y (fun p => (homologyFunctor p).hom.monoidMap u)

namespace Transport.FiberModel
variable {A} (H : FiberModel A a)

abbrev sample (p : P) := (H.homologyFunctor p).hom

lemma exists_homologyFunctor {X : CohomologyCat} (l : X.Obj → ObjectFamily a)
    (v : ∀ p : P, X ⟶ fiber A (a.signature p))
    (obj : ∀ p i, (v p).obj i = (l i).get p)
    (hor : ∀ {i j : X.Obj} {u : ArrowMonoid X.dg}, Represents i j u →
      HorizontalSection A (l i) (l j) (fun p => (v p).monoidMap u)) :
    ∃ w : HomologyFunctor X H.dg.asBimoduleObject l, ∀ p, w.hom ≫ H.sample p = v p := by
  obtain ⟨w, hw, e⟩ := (H.ff P.point).lift_exists (v P.point) l (obj _)
  subst l
  refine ⟨HomologyFunctor.of w, fun p => CohomologyCat.monoidMap_ext (fun i => (obj p i).symm) ?_⟩
  intro i j u r
  rw [CohomologyCat.comp_monoidMap]
  refine (H.horizontalSection (w.read r)).eq (hor r) P.point ?_ p
  rw [← CohomologyCat.comp_monoidMap, e]

lemma exists_pull (r : Q ⟶ P) (G : FiberModel A (a.pull r)) :
    ∃ w : HomologyFunctor H.dg.asBimoduleObject G.dg.asBimoduleObject (fun n => n.pull r),
      ∀ q, w.hom ≫ G.sample q = H.sample (r q) :=
  G.exists_homologyFunctor _ _ (fun _ _ => rfl) (fun k => (H.horizontalSection k).pull r)

lemma exists_unary (G : FiberModel A d) (f : SpatialAlgebra.Unary a d) :
    ∃ w : HomologyFunctor H.dg.asBimoduleObject G.dg.asBimoduleObject f.apply,
      ∀ p, w.hom ≫ G.sample p = H.sample p ≫ unaryAt A f p := by
  refine G.exists_homologyFunctor _ _ (fun _ _ => rfl) (fun k => ?_)
  exact ((H.horizontalSection k).send f).congr rfl rfl
    (fun _ => (CohomologyCat.comp_monoidMap ..).symm)

lemma via (H : FiberModel A (constantColor b P)) (p q : P) :
    CohomologyCat.Comparison (H.sample p) (H.sample q) (fun n => γ A n p q) where
  representsIso n := says_γ A n p q
  natural r := (H.horizontalSection r).static p q

end Transport.FiberModel

def Transport.installPrismExtension (H : ∀ {P : Topology.Prism} (a : Color (allSignatures h) P),
      FiberModel A a) :
    PrismExtension A where
  dg a := (H a).dg
  evalHomologyFunctor a := (H a).homologyFunctor
  pullHomologyFunctor a r := ((H a).exists_pull r (H _)).choose
  unaryHomologyFunctor f := ((H _).exists_unary (H _) f).choose
  interval p q n := γ A n p q
  eval_surjective a p := onto a p
  eval_fullyFaithful a p := (H a).ff p
  eval_pull a r p := ((H a).exists_pull r (H _)).choose_spec p
  eval_unary f p := ((H _).exists_unary (H _) f).choose_spec p
  via _ p q := (H _).via p q
  transport_constant p q x := γ_constantObject A x p q
  interval_eq_ofIso j n agree := γ_eq_ofIso A j n agree

lemma Transport.fiberModel_exists (a : Color (allSignatures h) P) : Nonempty (FiberModel A a) := by
  obtain ⟨b, f, g, fg, gf⟩ := chart a
  let D : Morita.IndexedCategory (ObjectFamily a) :=
    (A.cat b).restrict (fun n => (f.apply n).get P.point)
  let v : D.asBimoduleObject ⟶ fiber A b :=
    ⟨fun n => (f.apply n).get P.point, Morita.CohomologyMap.id _, fun _ => rfl, fun _ _ => rfl⟩
  have fv : CohomologyCat.QuasiFullyFaithful v := fun _ _ => Function.bijective_id
  let e (p : P) : D.asBimoduleObject ⟶ fiber A b :=
    v.shift (fun n => (f.apply n).get p) _ (fun n => says_γ A (f.apply n) P.point p)
  have ve (p) : CohomologyCat.Comparison v (e p) (fun n => γ A (f.apply n) P.point p) :=
    v.comparison_shift ..
  have via (p q) : CohomologyCat.Comparison (e p) (e q) (fun n => γ A (f.apply n) p q) :=
    ((ve p).symm.trans (ve q)).congr fun n => by
      dsimp only [Pi.mul_apply, Pi.inv_apply]
      rw [← γ_comp _ _ P.point p q, inv_mul_cancel_left]
  let w (p) := HomologyFunctor.over (e p ≫ unaryAt A g p) (fun n => n.get p)
    (fun n => congrArg (fun z => z.get p) (undo_emit fg n))
  have ww (p) : (w p).hom = e p ≫ unaryAt A g p := HomologyFunctor.over_hom ..
  refine ⟨⟨D, w, fun p => ?_, ?_⟩⟩
  · have : IsIso (unaryAt A g p) := ⟨unaryAt A f p, undo_unaryAt A gf p, undo_unaryAt A fg p⟩
    rw [ww]
    exact ((ve p).qff fv).comp (CohomologyCat.qff_of_iso _)
  intro x y u r
  have hr : Horizontal A (f.apply x) (f.apply y) (fun p => (e p).monoidMap u) :=
    fun p q => (via p q).natural r
  exact ((hr.horizontalSection (fun p => (e p).read r)).send g).congr
    (undo_emit fg x) (undo_emit fg y) (fun _ => by rw [ww, CohomologyCat.comp_monoidMap]; rfl)

def PrismExtension.standard : PrismExtension A :=
  Transport.installPrismExtension A (fun a => (Transport.fiberModel_exists A a).some)

variable {A}

lemma Transport.FiberModel.exists_arrow (H : FiberModel A a) {x y : ObjectFamily a}
    (u : ∀ p, A.Hom (x.get p) (y.get p))
    (hu : HorizontalSection A x y (fun p => tag (u p))) :
    ∃ v : H.dg.cohomHom x y, ∀ p, (H.sample p).map v = u p := by
  obtain ⟨v, hv⟩ := (H.ff P.point x y).2 (u P.point)
  exact ⟨v, fun p => tag_inj
    ((H.horizontalSection (represents_tag v)).eq hu P.point (congrArg tag hv) p)⟩

lemma Transport.horizontalSection_of {X : CohomologyCat} (l : X.Obj → ObjectFamily a)
    (e : ∀ p, X ⟶ fiber A (a.signature p)) (obj : ∀ p i, (e p).obj i = (l i).get p)
    (via : ∀ {N : Manifold.Collars.CollaredPiece 2} {b : Background h N}
        (f : SpatialAlgebra.Unary a (constantColor b P)) (p q : P),
      CohomologyCat.Comparison (e p ≫ unaryAt A f p) (e q ≫ unaryAt A f q)
        (fun i => γ A (f.apply (l i)) p q))
    {x y : X.Obj} {u : ArrowMonoid X.dg} (hu : Represents x y u) :
    HorizontalSection A (l x) (l y) (fun p => (e p).monoidMap u) where
  read p := by rw [← obj,← obj]; exact (e p).read hu
  test f p q := by
    have h := (via f p q).natural hu
    rw [CohomologyCat.comp_monoidMap, CohomologyCat.comp_monoidMap] at h
    exact h

def PrismExtension.fiberModel (o : PrismExtension A) (a : Color (allSignatures h) P) :
    Transport.FiberModel A a where
  dg := o.dg a
  homologyFunctor := o.evalHomologyFunctor a
  ff := o.eval_fullyFaithful a
  horizontalSection r := by
    refine Transport.horizontalSection_of id (o.eval a) (fun _ _ => rfl) ?_ r
    intro _ b f p q
    rw [Transport.unaryAt, Transport.unaryAt, ← o.eval_unary, ← o.eval_unary]
    exact ((o.via b p q).pre (o.unary f)).congr (fun _ => (Transport.γ_interval A _ o p q).symm)

end

end OAI.Geometry.Skein.SpatialAlgebra
