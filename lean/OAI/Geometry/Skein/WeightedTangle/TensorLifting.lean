import OAI.CategoryTheory.BigradedDG.CurvedLifting
import OAI.Geometry.Skein.WeightedTangle.CentralPotential

/-!
A two-input presentation gives forward and backward comparison arrows that lift tensor operations.
-/

/-! Helps lift a vacuum (co)evaluation to an integral twist. -/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily
open OAI.CategoryTheory.BigradedDG.Curved OAI.CategoryTheory.BigradedDG.Curved.LiftingProblem
  OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  _root_.CategoryTheory MonoidalCategory Function

variable {M : Manifold.Collars.CollaredPiece 2} {A : OrdinaryTheory}

namespace TensorComparison

variable {C D : DGCat} {I : Type} {G : Morita.IndexedCategory I} {i j k l : I}

lemma gr_mul {x : G.cohomHom j k} {y : G.cohomHom i j} (gx : Morita.Homogeneous 0 x)
    (gy : Morita.Homogeneous 0 y) :
    Morita.Homogeneous 0 (x ⋄ y) :=
  zero_add (0 : Degree) ▸ gx.mul gy

def symm (p : Morita.CohomologyIso G i j) : Morita.CohomologyIso G j i :=
  ⟨_, p.inv_degree, _, p.degree, p.inverse_laws.2, p.inverse_laws.1⟩

def trans (p : Morita.CohomologyIso G i j) (q : Morita.CohomologyIso G j k) :
    Morita.CohomologyIso G i k :=
  ⟨_, gr_mul q.degree p.degree, _, gr_mul p.inv_degree q.inv_degree,
    by rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc p.val, p.inverse_laws.1, Morita.id_cohomComp, q.inverse_laws.1],
    by rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc q.inv, q.inverse_laws.2, Morita.id_cohomComp, p.inverse_laws.2]⟩

lemma post (p : Morita.CohomologyIso G i j) (v : I) :
    Bijective (fun a : G.cohomHom v i => p.val ⋄ a) :=
  (invh_iff p.val).mp ⟨_, p.inverse_laws⟩ v

lemma pre (p : Morita.CohomologyIso G i j) (v : I) :
    Bijective (fun a : G.cohomHom j v => a ⋄ p.val) := by
  have left (a : G.cohomHom j v) : (a ⋄ p.val) ⋄ p.inv = a := by
    rw [Morita.cohomComp_assoc, p.inverse_laws.1, Morita.cohomComp_id]
  exact ⟨Function.LeftInverse.injective (g := fun x => x ⋄ p.inv) left,
    fun a => ⟨a ⋄ p.inv, by beta_reduce; rw [Morita.cohomComp_assoc,p.inverse_laws.2,Morita.cohomComp_id]⟩⟩

def pack {a : G.cohomHom i j} (g : Morita.Homogeneous 0 a) (ia : Morita.IsInvertible a) :
    Morita.CohomologyIso G i j :=
  ⟨a, g, ia.choose, (Morita.CohomologyMap.atLeft (G.compPair j i j) g).reflects_degree
    ((invh_iff _).mp ia j).1
    (show Morita.Homogeneous 0 (a ⋄ ia.choose) from ia.choose_spec.1.symm ▸ G.one_degree _), ia.choose_spec⟩

def mapOnHomologyIso (f : C ⟶ D) {x y} (p : C.bundled.Iso x y) :
    D.bundled.Iso (f.obj x) (f.obj y) :=
  ⟨_, (mapOnHomology f).map_degree p.degree, _, (mapOnHomology f).map_degree p.inv_degree,
    by rw [← mapOnHomology_mul,p.inverse_laws.1,mapOnHomology_one],by rw [← mapOnHomology_mul,p.inverse_laws.2,mapOnHomology_one]⟩

lemma fetch {f : C ⟶ D} (ff : ∀ x y, Bijective (mapOnHomology f (x := x) (y := y)))
    {x y} (p : D.bundled.Iso (f.obj x) (f.obj y)) :
    ∃ e : C.bundled.Iso x y, mapOnHomology f e.val = p.val ∧ mapOnHomology f e.inv = p.inv := by
  obtain ⟨a, ha⟩ := (ff x y).2 p.val
  obtain ⟨b, hb⟩ := (ff y x).2 p.inv
  exact ⟨⟨a, (mapOnHomology f).reflects_degree (ff _ _).1 (ha.symm ▸ p.degree),
    b, (mapOnHomology f).reflects_degree (ff _ _).1 (hb.symm ▸ p.inv_degree),
    (ff _ _).1 (by rw [mapOnHomology_mul, mapOnHomology_one, ha, hb, p.inverse_laws.1]),
    (ff _ _).1 (by rw [mapOnHomology_mul,mapOnHomology_one,ha,hb,p.inverse_laws.2])⟩,ha,hb⟩

section Residue
variable {P : Potential C} {Q : Potential D}

abbrev res {x y : TwistedObject P} (a : cls false x y) : C.bundled.cohomology x.obj y.obj :=
  mapOnHomology P.specialize a

lemma res_mul {x y z : TwistedObject P} (a : cls false y z) (b : cls false x y) :
    res (a ⋄ b) = res a ⋄ res b :=
  mapOnHomology_mul P.specialize a b

lemma res_send {f : C ⟶ D} (hf : PreservesPotential P Q f) {x y : TwistedObject P}
    (a : cls false x y) :
    res (mapOnHomology (hf.func false) a) = mapOnHomology f (res a) := by
  obtain ⟨a, ca, rfl⟩ := Cochain.surj _ a
  change mapH _ (mapH _ _) = mapH _ (mapH _ _)
  rw [mapH_cl, mapH_cl, mapH_cl, mapH_cl]; rfl

lemma res_east (x : TwistedObject P) {y z : TwistedObject Q} (a : cls false y z) :
    res (mapOnHomology (twistedRight x Q false) a) = mapOnHomology (includeRight x.obj D)
      (res a) := by
  obtain ⟨a, ca, rfl⟩ := Cochain.surj _ a
  change mapH _ (mapH _ _) = mapH _ (mapH _ _)
  rw [mapH_cl, mapH_cl, mapH_cl, mapH_cl]; rfl

end Residue

variable {R : TwistModel A} {c : TensorContext R.labels M}

lemma thick (h : TensorPresentation R) (x : A.interpretation.category (vac M)) :
    ∃ z, (A.interpretation.category (vac M)).Isomorphic x (A.interpretation.eval
        (R.twistSystem.forgetAtEmpty z)) := by
  have black : (R.vacuumPotential M).IsZero := R.zero_of_noPorts _ rfl
  let v := Potential.bare black ((R.enter (vac M)).obj x)
  obtain ⟨y, ⟨e⟩⟩ := h.hit (vac M) v
  let z : R.twistSystem.emptyBoundaryTerms M := ClosedTerm.atom R.labels y
  obtain ⟨d, _⟩ :=
    fetch (f := R.enter (vac M)) (R.enter_bij (vac M)) (x := x) (y := A.interpretation.eval
        (R.twistSystem.forgetAtEmpty z))
    (mapOnHomologyIso (R.vacuumPotential M).specialize e)
  exact ⟨z, ⟨d⟩⟩

section Schur

lemma hsub {X : I → Cochain} {Y : Cochain} (F : Algebra.LaurentSeriesAtInfinity.ProductChainMap X Y)
    (a b : ∀ i, Morita.Cohomology (X i)) :
    F.onCohomology (a-b) = F.onCohomology a - F.onCohomology b := by
  choose x cx hx using fun i => (X i).surj (a i)
  choose y cy hy using fun i => (X i).surj (b i)
  let z := x-y
  have cz (i) : (X i).d (z i) = 0 := by unfold z; rw [Pi.sub_apply,map_sub,cx,cy,sub_self]
  have hz (i) : (X i).cl _ (cz i) = (a-b) i :=
    (Algebra.LaurentSeriesAtInfinity.class_sub (cx i) (cy i)).trans (by rw [hx, hy]; rfl)
  rw [← funext hz, ← funext hx, ← funext hy, ← F.map_class z cz (F.closed cz),
    ← F.map_class x cx (F.closed cx), ← F.map_class y cy (F.closed cy),
    ← Algebra.LaurentSeriesAtInfinity.class_sub]
  exact Cochain.cl_congr _ (map_sub F.op x y)

lemma eliminate {Y : Bool → Cochain} {X : I → Cochain}
    (F : ∀ j, Algebra.LaurentSeriesAtInfinity.ProductChainMap X (Y j))
    {P U : Type}
    (project : (∀ i, Morita.Cohomology (X i)) → P)
    (left : ∀ y p, ∃! a, (F false).onCohomology a = y ∧ project a = p)
    (param : U → P) (b : Bijective param)
    (out : U → Morita.Cohomology (Y true)) (r : Bijective out)
    (diag : ∀ a u, (F false).onCohomology a = 0 → project a = param u → (F true).onCohomology a =
        out u) :
    Bijective (Algebra.LaurentSeriesAtInfinity.ProductChainMap.onProductCohomology F) := by
  constructor
  · intro a c e
    have h (j) : (F j).onCohomology (a-c) = 0 := (hsub ..).trans (sub_eq_zero.mpr (congrFun e j))
    obtain ⟨u, hu⟩ := b.2 (project (a-c))
    obtain ⟨v, hv⟩ := b.2 (project 0)
    have huv : u = v := by
      apply r.1
      rw [← diag _ u (h false) hu.symm, ← diag _ v (F false).onCohomology_zero hv.symm,
        h, Algebra.LaurentSeriesAtInfinity.ProductChainMap.onCohomology_zero]
    cases huv
    exact sub_eq_zero.mp ((left 0 (param u)).unique ⟨h false, hu.symm⟩
      ⟨(F false).onCohomology_zero, hv.symm⟩)
  · intro y
    obtain ⟨a, ⟨h, _⟩, _⟩ := left (y false) (project 0)
    obtain ⟨u, hu⟩ := r.2 ((F true).onCohomology a - y true)
    obtain ⟨c, ⟨g, k⟩, _⟩ := left 0 (param u)
    exact ⟨a-c, funext fun
      | false => (hsub ..).trans (by rw [h,g,sub_zero])
      | true => (hsub ..).trans (by rw [diag c u g k,hu,sub_sub_cancel])⟩

end Schur

section

def linkOfHom {N : Bool → Node} {P : Potential C} {x y}
    (s : LiftingProblem.CochainMap N ⟨C, P, x⟩) (t : LiftingProblem.CochainMap N ⟨C, P, y⟩)
    {a : C.bundled.cohomology x y} (g : Morita.Homogeneous 0 a) : LiftingProblem.Link N where
  A := C
  P := P
  x := x
  y := y
  src := s
  dst := t
  leadingTerm := g.representative.val
  gr := g.representative.degree
  closed := g.representative.closed

lemma row_test {N : Bool → Node} {P : Potential C} {x y}
    (s : LiftingProblem.CochainMap N ⟨C, P, x⟩) (t : LiftingProblem.CochainMap N ⟨C, P, y⟩)
    {a : C.bundled.cohomology x y} (g : Morita.Homogeneous 0 a) (f) :
    (linkOfHom s t g).test.onCohomology f = (t.linearPart.onCohomology f) ⋄ a -
      a ⋄ (s.linearPart.onCohomology f) := by
  rw [test_h]
  exact congrArg (fun b : C.bundled.cohomology x y => (t.linearPart.onCohomology f) ⋄ b -
      b ⋄ (s.linearPart.onCohomology f)) g.representative.class_eq

def tensorLeg {N : Bool → Node} {P : Potential C} (x : TwistedObject P) (i : Bool) :
    LiftingProblem.CochainMap N ⟨C ⊗ (N i).A, P.externalTensor (N i).P, (x.obj, (N i).x)⟩ :=
  unary i x.cochain.externalTensor ((includeRight x.obj (N i).A).map _ _)
    (fun y => by rw [TwistingCochain.err_externalTensor, x.mc, map_zero, zero_add])
    (fun y z => by
      change (_ + _) - (_ + _) = mapSeries (includeRight x.obj (N i).A) (y.val - z.val)
      rw [add_sub_add_left_eq_sub, map_sub])

end

variable (p : TensorSpan R c) (y : R.twistSystem.emptyBoundaryTerms M)

def graph : Bool → Node
  | false => ⟨R.ambientVacuum M,R.vacuumPotential M,(R.value y).obj⟩
  | true => ⟨p.source,p.potential,(p.liftObj y).obj⟩

abbrev leftReduction : (R.ambientVacuum M ⊗ R.ambientVacuum M).bundled.Iso
    (p.l.obj (p.liftObj y).obj) ((R.value c.leg).obj, (R.value y).obj) := mapOnHomologyIso
      (R.tensorPotential M).specialize (p.left y)

abbrev rightReduction : (R.ambientVacuum M).bundled.Iso
    (p.r.obj (p.liftObj y).obj) (R.value (c.tensor y)).obj := mapOnHomologyIso
      (R.vacuumPotential M).specialize (p.right y)

abbrev tensorWith (_ : TensorSpan R c) := includeRight (R.value c.leg).obj (R.ambientVacuum M)

def tensorLink : LiftingProblem.Link (graph p y) :=
  linkOfHom (send true p.preservesTensorPotential) (tensorLeg (R.value c.leg) false)
    (leftReduction p y).degree

abbrev NodeClasses := ∀ i, Morita.Cohomology (Ends (graph p y) i)

abbrev targetImage (d : Morita.Cohomology (Ends (graph p y) false)) :
    Morita.Cohomology (tensorLink p y).homSeries :=
  mapOnHomology (tensorWith p) d ⋄ (leftReduction p y).val

abbrev sourceImage (v : Morita.Cohomology (Ends (graph p y) true)) :
    Morita.Cohomology (tensorLink p y).homSeries :=
  (leftReduction p y).val ⋄ mapOnHomology p.l v

lemma tensorLink_test (f : NodeClasses p y) :
    (tensorLink p y).test.onCohomology f = targetImage p y (f false) - sourceImage p y (f true) :=
  row_test (N := graph p y) (send true p.preservesTensorPotential) (tensorLeg (R.value c.leg) false)
    (leftReduction p y).degree f

lemma tensorLink_ind (a : Morita.Cohomology (tensorLink p y).homSeries)
    (d : Morita.Cohomology (Ends (graph p y) false)) :
    ∃! f : NodeClasses p y, (tensorLink p y).test.onCohomology f = a ∧ f false = d := by
  have bij : Bijective (sourceImage p y) :=
    (TensorComparison.post (leftReduction p y) _).comp (p.ff _ _)
  obtain ⟨v, hv⟩ := bij.2 (targetImage p y d - a)
  refine ⟨fun | false => d | true => v, ⟨?_,rfl⟩,?_⟩
  · rw [tensorLink_test]
    change targetImage p y d - sourceImage p y v = a
    rw [hv, sub_sub_cancel]
  · rintro f ⟨h, k⟩
    refine funext fun | false => k | true => show f true = v from bij.1 ?_
    rw [tensorLink_test, k] at h
    rw [hv, ← h, sub_sub_cancel]

abbrev rows (r : LiftingProblem.Link (graph p y)) : Bool → LiftingProblem.Link (graph p y)
  | false => tensorLink p y
  | true => r

lemma underlyingMap_bij (x y : R.twistSystem.emptyBoundaryTerms M) :
    Bijective (R.underlyingMap x y) :=
  R.enter_bij (vac M) (A.interpretation.eval (R.twistSystem.forgetAtEmpty x))
    (A.interpretation.eval (R.twistSystem.forgetAtEmpty y))

lemma solve (r : LiftingProblem.Link (graph p y)) (out : R.twistSystem.underlyingHom y y →
      Morita.Cohomology r.homSeries)
    (b : Bijective out)
    (diag : ∀ (f : NodeClasses p y) u, (rightReduction p y).val ⋄ mapOnHomology p.r (f true) =
        R.underlyingMap _ _ (R.twistSystem.tensorHom c u) ⋄ (rightReduction p y).val →
      r.test.onCohomology f = out u) :
    ∃ t : Approximation (rows p y r), t.Solves := by
  apply Approximation.solve
  refine eliminate (matrix (rows p y r)) (fun f => f false) (tensorLink_ind p y)
    (R.underlyingMap y y)
    (underlyingMap_bij y y) out b ?_
  intro f u h k
  change (tensorLink p y).test.onCohomology f = 0 at h
  rw [tensorLink_test, k] at h
  exact diag f u (p.compatibleOnHom y y u _ (sub_eq_zero.mp h).symm)

variable {r : LiftingProblem.Link (graph p y)} {t : Approximation (rows p y r)}

abbrev targetLift (w : t.Solves) : TwistedObject (R.vacuumPotential M) := w.twistedObject false

abbrev sourceLift (w : t.Solves) : TwistedObject p.potential := w.twistedObject true

lemma left_iso (w : t.Solves) :
    ∃ e : ((R.tensorPotential M).twisted false).bundled.Iso (p.preservesTensorPotential.give
        (sourceLift p y w))
      ((R.value c.leg).externalTensor (targetLift p y w)), res e.val = (leftReduction p y).val := by
  obtain ⟨a, g, h⟩ := w.edge false
  change cls false (p.preservesTensorPotential.give (sourceLift p y w))
    ((R.value c.leg).externalTensor (targetLift p y w)) at a
  have ha : res a = (leftReduction p y).val :=
    h.trans (leftReduction p y).degree.representative.class_eq
  have ia : Morita.IsInvertible a := conservative (show Morita.Homogeneous 0 a from g)
    (show Morita.IsInvertible (res a) from ha.symm ▸ ⟨_, (leftReduction p y).inverse_laws⟩)
  exact ⟨pack (show Morita.Homogeneous 0 a from g) ia, ha⟩

lemma turn (m : Morita.CohomologyIso G i j) (n : Morita.CohomologyIso G k l)
    (d : Morita.CohomologyIso G j l) (f : Morita.CohomologyIso G i k)
    (h : n.val ⋄ f.val = d.val ⋄ m.val) :
    m.val ⋄ f.inv = d.inv ⋄ n.val := by
  apply (TensorComparison.post d k).1
  beta_reduce
  rw [← Morita.cohomComp_assoc, ← h, Morita.cohomComp_assoc, f.inverse_laws.1, Morita.cohomComp_id,
    ← Morita.cohomComp_assoc, d.inverse_laws.1, Morita.id_cohomComp]

lemma res_square {P : Potential C} {x y z w : TwistedObject P}
    {g : cls false z w} {f : cls false x z} {q : cls false y w} {p : cls false x y}
    (sq : g ⋄ f = q ⋄ p)
    {f' q'} (hf : res f = f') (hq : res q = q') :
    res g ⋄ f' = q' ⋄ res p := by
  rw [← hf, ← hq, ← res_mul, ← res_mul, sq]

lemma bend_left {P : Potential C} {Q : Potential D} {F : C ⟶ D ⊗ D}
    (h : PreservesPotential P (Q.externalTensor Q) F) (ff : ∀ x z,
        Bijective (mapOnHomology F (x := x) (y := z)))
    {x z} (k : TwistedObject Q) {y₁ y₂}
    (a : ((Q.externalTensor Q).twisted false).bundled.Iso (h.give x) (k.externalTensor y₁))
    (a' : ((Q.externalTensor Q).twisted false).bundled.Iso (h.give z) (k.externalTensor y₂))
    (b : (Q.twisted false).bundled.Iso y₁ y₂) :
    ∃ f : (P.twisted false).bundled.Iso x z,
      res a'.val ⋄ mapOnHomology F (res f.val) = mapOnHomology (includeRight k.obj D)
        (res b.val) ⋄ res a.val ∧
      res a.val ⋄ mapOnHomology F (res f.inv) = mapOnHomology (includeRight k.obj D)
        (res b.inv) ⋄ res a'.val := by
  let E := twistedRight k Q false
  obtain ⟨f, hf, _⟩ := fetch (f := h.func false)
    (fun u v => h.func_ff (x := u) (y := v) (ff u.obj v.obj) false)
    (x := x) (y := z) (trans (trans a (mapOnHomologyIso E b)) (symm a'))
  have sq : a'.val ⋄ mapOnHomology (h.func false) f.val = mapOnHomology E b.val ⋄ a.val := by
    change mapOnHomology (h.func false) f.val = a'.inv ⋄ mapOnHomology E b.val ⋄ a.val at hf
    erw [hf, ← Morita.cohomComp_assoc, a'.inverse_laws.1, Morita.id_cohomComp]
  have op : a.val ⋄ mapOnHomology (h.func false) f.inv = mapOnHomology E b.inv ⋄ a'.val :=
    turn a a' (mapOnHomologyIso E b) (mapOnHomologyIso (h.func false) f) sq
  exact ⟨f, res_square sq (res_send h f.val) (res_east k b.val),
    res_square op (res_send h f.inv) (res_east k b.inv)⟩

lemma bounce {P : Potential C} {x y z : TwistedObject P} {v : C.Obj}
    (a : (P.twisted false).bundled.Iso x y) (b : (P.twisted false).bundled.Iso y z)
    {m n} (hm : res a.val = m) (hn : res a.inv = n)
    (e : C.bundled.cohomology x.obj v) {d : C.bundled.cohomology z.obj v} (h : e ⋄ n =
        d ⋄ res b.val) :
    ∃ t : (P.twisted false).bundled.Iso x z,
      res t.val = res b.val ⋄ m ∧ e ⋄ res t.inv = d := by
  refine ⟨trans a b, (res_mul b.val a.val).trans (congrArg _ hm), ?_⟩
  change _ ⋄ res (a.inv ⋄ b.inv) = d
  erw [res_mul, hn, ← Morita.cohomComp_assoc, h, Morita.cohomComp_assoc,
      (mapOnHomologyIso P.specialize b).inverse_laws.1, Morita.cohomComp_id]

lemma bridge (hit : LabelSurjective R.integral) (w : t.Solves) :
    ∃ y', ∃ e : A.interpretation.iso (R.twistSystem.forgetAtEmpty y)
      (R.twistSystem.forgetAtEmpty y'),
      ∃ d : ((R.vacuumPotential M).twisted false).bundled.Iso
        (p.preservesPotential.give (sourceLift p y w)) (R.value (c.tensor y')),
      res d.val = R.underlyingMap _ _ (R.twistSystem.tensorHom c e.val) ⋄ (rightReduction p y).val ∧
      (rightReduction p y).val ⋄ res d.inv = R.underlyingMap _ _
        (R.twistSystem.tensorHom c e.inv) := by
  obtain ⟨letter, ⟨b⟩⟩ := hit (vac M) (targetLift p y w)
  let y' : R.twistSystem.emptyBoundaryTerms M := ClosedTerm.atom R.labels letter
  change ((R.vacuumPotential M).twisted false).bundled.Iso (targetLift p y w) (R.value y') at b
  obtain ⟨e, hv, hi⟩ := fetch (f := R.enter (vac M)) (R.enter_bij (vac M))
    (x := A.interpretation.eval (R.twistSystem.forgetAtEmpty y)) (y := A.interpretation.eval (R.twistSystem.forgetAtEmpty y'))
    (mapOnHomologyIso (R.vacuumPotential M).specialize b)
  change R.underlyingMap y y' e.val = res b.val at hv
  change R.underlyingMap y' y e.inv = res b.inv at hi
  -- Lift bridge through left.
  obtain ⟨a, ha⟩ := left_iso p y w
  obtain ⟨f, rv, ri⟩ :=
    bend_left p.preservesTensorPotential p.ff (x := sourceLift p y w) (z := p.liftObj y')
    (R.value c.leg) a (p.left y') b
  erw [ha, ← hv] at rv
  erw [ha, ← hi] at ri
  obtain ⟨d, g, h⟩ := bounce (mapOnHomologyIso (p.preservesPotential.func false) f) (p.right y')
    (res_send p.preservesPotential f.val) (res_send p.preservesPotential f.inv)
    (rightReduction p y).val (p.compatibleOnHom y' y e.inv (res (y := sourceLift p y w) f.inv) ri)
  exact ⟨y', e, d, g.trans (p.compatibleOnHom y y' e.val (res (x := sourceLift p y w) f.val) rv), h⟩

end TensorComparison

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily
open OAI.CategoryTheory.BigradedDG.Curved OAI.CategoryTheory.BigradedDG.Curved.LiftingProblem
  OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  _root_.CategoryTheory MonoidalCategory Function

variable {M : Manifold.Collars.CollaredPiece 2} {A : OrdinaryTheory}

namespace TensorComparison

variable {C D : DGCat} {I : Type} {G : Morita.IndexedCategory I} {i j k l : I}

lemma on_left (e : Morita.CohomologyIso G j k) (a : G.cohomHom i k) {b : G.cohomHom k k}
    {d : G.cohomHom j j}
    (h : e.val ⋄ d = b ⋄ e.val) :
    d ⋄ e.inv ⋄ a = e.inv ⋄ b ⋄ a := by
  apply (TensorComparison.post e i).1
  beta_reduce
  rw [← Morita.cohomComp_assoc, h, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc e.val,
      e.inverse_laws.1, Morita.id_cohomComp,
    ← Morita.cohomComp_assoc e.val, e.inverse_laws.1, Morita.id_cohomComp]

lemma on_right (e : Morita.CohomologyIso G i j) (a : G.cohomHom j k) {b : G.cohomHom j j}
    {d : G.cohomHom i i}
    (h : e.val ⋄ d = b ⋄ e.val) :
    (a ⋄ e.val) ⋄ d = (a ⋄ b) ⋄ e.val := by
  rw [Morita.cohomComp_assoc, h, Morita.cohomComp_assoc]

lemma snap_left (e : Morita.CohomologyIso G j k) {a : G.cohomHom i k} {b : G.cohomHom k l}
    {d : G.cohomHom j l} {g : G.cohomHom i j}
    (hg : g = e.inv ⋄ a) (hd : d = b ⋄ e.val) : d ⋄ g = b ⋄ a := by
  rw [hg, hd, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc e.val, e.inverse_laws.1,
      Morita.id_cohomComp]

lemma snap_right (e : Morita.CohomologyIso G j k) {a : G.cohomHom k l} {b : G.cohomHom i k}
    {d : G.cohomHom i j} {g : G.cohomHom j l}
    (hg : g = a ⋄ e.val) (hd : e.val ⋄ d = b) : g ⋄ d = a ⋄ b := by
  rw [hg, Morita.cohomComp_assoc, hd]

variable {R : TwistModel A} {c : TensorContext R.labels M}

lemma underlyingMap_mul {x y z : R.twistSystem.emptyBoundaryTerms M}
    (a : R.twistSystem.underlyingHom y z) (b : R.twistSystem.underlyingHom x y) :
    R.underlyingMap x z (a ⋄ b) = R.underlyingMap y z a ⋄ R.underlyingMap x y b :=
  mapOnHomology_mul (R.enter (vac M)) a b

lemma reduceHom_pair {x y z : R.twistSystem.emptyBoundaryTerms M}
    {a : R.twistSystem.underlyingHom y z} {b : R.twistSystem.underlyingHom x y}
    {v : TwistedObject (R.vacuumPotential M)} (d : cls false v (R.value z))
      (e : cls false (R.value x) v)
    (h : res d ⋄ res e = R.underlyingMap y z a ⋄ R.underlyingMap x y b) :
    R.twistSystem.reduceHom (x := x) (y := z) (d ⋄ e) = a ⋄ b :=
  (underlyingMap_bij x z).1 (((R.enter_reduceHom (x := x) (y := z) (d ⋄ e)).trans
    ((res_mul d e).trans h)).trans (underlyingMap_mul a b).symm)

variable (p : TensorSpan R c) (y w : R.twistSystem.emptyBoundaryTerms M)

lemma fixedL {N : Bool → Node} {P : Potential C} {x} (z : TwistedObject P)
    (s : LiftingProblem.CochainMap N ⟨C, P, x⟩) {a : C.bundled.cohomology z.obj x}
      (g : Morita.Homogeneous 0 a) (f) :
    (linkOfHom (fixed z) s g).test.onCohomology f = s.linearPart.onCohomology f ⋄ a := by
  rw [row_test]
  change s.linearPart.onCohomology f ⋄ a - a ⋄ (0 : C.bundled.cohomology z.obj z.obj) = _
  rw [map_zero, sub_zero]

lemma fixedR {N : Bool → Node} {P : Potential C} {x} (z : TwistedObject P)
    (s : LiftingProblem.CochainMap N ⟨C, P, x⟩) {a : C.bundled.cohomology x z.obj}
      (g : Morita.Homogeneous 0 a) (f) :
    (linkOfHom s (fixed z) g).test.onCohomology f = -(a ⋄ s.linearPart.onCohomology f) := by
  rw [row_test]
  change (0 : C.bundled.cohomology z.obj z.obj) ⋄ a - a ⋄ s.linearPart.onCohomology f = _
  rw [map_zero, LinearMap.zero_apply, zero_sub]

section From

variable (a : R.twistSystem.underlyingHom w (c.tensor y)) (g : Morita.Homogeneous 0 a)

include g in
lemma toArm : Morita.Homogeneous 0 ((rightReduction p y).inv ⋄ R.underlyingMap w (c.tensor y) a) :=
  gr_mul (rightReduction p y).inv_degree ((mapOnHomology (R.enter (vac M))).map_degree g)

def forwardLink : LiftingProblem.Link (graph p y) :=
  linkOfHom (fixed (R.value w)) (send true p.preservesPotential) (toArm p y w a g)

lemma forwardLink_solve
    (bij : Bijective (fun u : R.twistSystem.underlyingHom y y => R.twistSystem.tensorHom c u ⋄ a)) :
    ∃ t : Approximation (rows p y (forwardLink p y w a g)), t.Solves := by
  apply solve p y _ (fun u => (rightReduction p y).inv ⋄
    R.underlyingMap w (c.tensor y) (R.twistSystem.tensorHom c u ⋄ a))
  · exact (TensorComparison.post (symm (rightReduction p y)) (R.value w).obj).comp
      ((underlyingMap_bij w (c.tensor y)).comp bij)
  · intro f u h
    refine (fixedL (N := graph p y) (R.value w) (send true p.preservesPotential)
      (toArm p y w a g) f).trans ?_
    erw [underlyingMap_mul (R.twistSystem.tensorHom c u) a]
    exact on_left (rightReduction p y) (R.underlyingMap w (c.tensor y) a) h

include p in
lemma fromSource (hit : LabelSurjective R.integral) (g : Morita.Homogeneous 0 a)
    (bij : Bijective (fun u : R.twistSystem.underlyingHom y y => R.twistSystem.tensorHom c u ⋄ a)) :
    ∃ y', ∃ e : A.interpretation.iso (R.twistSystem.forgetAtEmpty y)
      (R.twistSystem.forgetAtEmpty y'),
      ∃ b : R.integral.homology w (c.tensor y'), Morita.Homogeneous 0 b ∧
        R.twistSystem.reduceHom b = R.twistSystem.tensorHom c e.val ⋄ a := by
  obtain ⟨t, h⟩ := forwardLink_solve p y w a g bij
  obtain ⟨y', e, d, hd, _⟩ := bridge p y hit h
  obtain ⟨v, gv, rv⟩ := h.edge true
  change cls false (R.value w) (p.preservesPotential.give (sourceLift p y h)) at v
  have rho : res v = (rightReduction p y).inv ⋄ R.underlyingMap w (c.tensor y) a :=
    rv.trans (toArm p y w a g).representative.class_eq
  exact ⟨y', e, d.val ⋄ v, gr_mul d.degree (show Morita.Homogeneous 0 v from gv),
    reduceHom_pair d.val v (snap_left (rightReduction p y) rho hd)⟩

end From

variable (a : R.twistSystem.underlyingHom (c.tensor y) w) (g : Morita.Homogeneous 0 a)

include g in
lemma fromArm :
    Morita.Homogeneous 0 (R.underlyingMap (c.tensor y) w a ⋄ (rightReduction p y).val) :=
  gr_mul ((mapOnHomology (R.enter (vac M))).map_degree g) (rightReduction p y).degree

def backwardLink : LiftingProblem.Link (graph p y) :=
  linkOfHom (send true p.preservesPotential) (fixed (R.value w)) (fromArm p y w a g)

lemma backwardLink_solve
    (bij : Bijective (fun u : R.twistSystem.underlyingHom y y => a ⋄ R.twistSystem.tensorHom c u)) :
    ∃ t : Approximation (rows p y (backwardLink p y w a g)), t.Solves := by
  apply solve p y _ (fun u =>
    -(R.underlyingMap (c.tensor y) w (a ⋄ R.twistSystem.tensorHom c u) ⋄ (rightReduction p y).val))
  · exact neg_bijective.comp ((pre (rightReduction p y) (R.value w).obj).comp
      ((underlyingMap_bij (c.tensor y) w).comp bij))
  · intro f u h
    refine (fixedR (N := graph p y) (R.value w) (send true p.preservesPotential)
      (fromArm p y w a g) f).trans ?_
    erw [underlyingMap_mul a (R.twistSystem.tensorHom c u)]
    exact congrArg Neg.neg (on_right (rightReduction p y) (R.underlyingMap (c.tensor y) w a) h)

include p in
lemma toTarget (hit : LabelSurjective R.integral) (g : Morita.Homogeneous 0 a)
    (bij : Bijective (fun u : R.twistSystem.underlyingHom y y => a ⋄ R.twistSystem.tensorHom c u)) :
    ∃ y', ∃ e : A.interpretation.iso (R.twistSystem.forgetAtEmpty y')
      (R.twistSystem.forgetAtEmpty y),
      ∃ b : R.integral.homology (c.tensor y') w, Morita.Homogeneous 0 b ∧
        R.twistSystem.reduceHom b = a ⋄ R.twistSystem.tensorHom c e.val := by
  obtain ⟨t, h⟩ := backwardLink_solve p y w a g bij
  obtain ⟨y', e, d, _, hd⟩ := bridge p y hit h
  obtain ⟨v, gv, rv⟩ := h.edge true
  change cls false (p.preservesPotential.give (sourceLift p y h)) (R.value w) at v
  have rho : res v = R.underlyingMap (c.tensor y) w a ⋄ (rightReduction p y).val :=
    rv.trans (fromArm p y w a g).representative.class_eq
  exact ⟨y', symm e, v ⋄ d.inv, gr_mul (show Morita.Homogeneous 0 v from gv) d.inv_degree,
    reduceHom_pair v d.inv (snap_right (rightReduction p y) rho hd)⟩

end TensorComparison

theorem TensorPresentation.tensorLifting {R : TwistModel A} (h : TensorPresentation R) :
    TensorLifting R.twistSystem where
  essentiallySurjective := TensorComparison.thick h
  fromSource c y w a := TensorComparison.fromSource (h.span c).some y w a h.hit
  toTarget c y w a := TensorComparison.toTarget (h.span c).some y w a h.hit

end

end OAI.Geometry.Skein.WeightedTangle
