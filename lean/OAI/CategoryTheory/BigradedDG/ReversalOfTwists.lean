import OAI.CategoryTheory.BigradedDG.CategoriesWithPotential
import OAI.CategoryTheory.DG.DGCat.Opposite

/-!
Rescaling the parameter and passing to the opposite category induce compatible equivalences of
twists.
-/

/-! ## Scaling and reversing -/

namespace OAI.CategoryTheory.BigradedDG.Curved

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open DG OAI.Algebra.LaurentSeriesAtInfinity _root_.CategoryTheory Category MonoidalCategory
open _root_.CategoryTheory.Functor.LaxMonoidal

variable {A B : DG.DGCat} {P : Potential A}
  {i j h : A.Obj} {s : B.Obj}
  {d₁ d₂ : Degree}

section Scaling

lemma tensorSum_smul (a : A.homComplex i i) (b : B.homComplex s s) (c : ℂ) :
    Curved.tensorSum (c • a) (c • b) = c • Curved.tensorSum a b := by
  rw [Curved.tensorSum, CochainMap.map_smul, CochainMap.map_smul, ← smul_add]

variable (k : ℂˣ)

def Potential.scale (P : Potential A) : Potential A where
  val i := (k : ℂ) • P.val i
  deg i := Submodule.smul_mem _ _ (P.deg i)
  closed i := by rw [map_smul,P.closed,smul_zero]
  comm x := by rw [map_smul,map_smul,LinearMap.smul_apply,P.comm]

lemma Potential.IsZero.scale (p : P.IsZero) : (P.scale k).IsZero := by
  intro i; simp [Potential.scale, p i]

namespace WithPotential

def scaleMonoidalPotential : MonoidalPotential forget where
  P X := X.P.scale k
  map f i := by
    change f.hom.map i i ((k : ℂ) • _) = (k : ℂ) • _
    rw [CochainMap.map_smul, f.sends]; rfl
  unit _ := (smul_zero (k : ℂ)).symm
  tensor X Y i := tensorSum_smul (X.P.val i.1) (Y.P.val i.2) k

/-- Scale potentials by k. Underlying dg categories unchanged. -/
def scale : WithPotential ⥤ WithPotential := (scaleMonoidalPotential k).lift

instance : (scale k).Braided := (scaleMonoidalPotential k).strong

end WithPotential

def rescale {X : Type} [AddCommGroup X] [Module ℂ X] :
    Algebra.LaurentSeriesAtInfinity X →ₗ[ℂ] Algebra.LaurentSeriesAtInfinity X :=
  diagonal fun n => ((k : ℂ) ^ (-n)) • LinearMap.id

lemma rescale_eq {X : Type} [AddCommGroup X] [Module ℂ X] (x : Algebra.LaurentSeriesAtInfinity X)
    (n : ℤ) :
    rescale k x n = ((k : ℂ) ^ (-n)) • x n := rfl

lemma rescale_single {X : Type} [AddCommGroup X] [Module ℂ X] (x : X) (n : ℤ) :
    rescale k (single n x) = single n (((k : ℂ) ^ (-n)) • x) :=
  diagonal_single _ _ _

lemma rescale_const {X : Type} [AddCommGroup X] [Module ℂ X] (x : X) :
    rescale k (single 0 x) = single 0 x := by rw [rescale_single]; simp

lemma rescale_grd {X : Cochain} {x : Algebra.LaurentSeriesAtInfinity X} (hx : Homogeneous d₁ x) :
    Homogeneous d₁ (rescale k x) := fun n => Submodule.smul_mem _ _ (hx n)

lemma rescale_bound {X : Cochain} {x : Algebra.LaurentSeriesAtInfinity X} {n} (hx : Bound x n) :
    Bound (rescale k x) n := by
  intro i hi; rw [rescale_eq, hx hi, smul_zero]

lemma rescale_d {X : Cochain} (x : Algebra.LaurentSeriesAtInfinity X) :
    rescale k (d x) = d (rescale k x) :=
  ext fun _ => by rw [rescale_eq,d_eq,d_eq,rescale_eq,map_smul]

lemma rescale_sgn {X : Cochain} (x : Algebra.LaurentSeriesAtInfinity X) :
    rescale k (sgn x) = sgn (rescale k x) :=
  ext fun _ => by rw [rescale_eq,sgn_eq,sgn_eq,rescale_eq,map_smul]

lemma rescale_mapSeries (f : A ⟶ B) (x : HomSeries A i j) :
    rescale k (mapSeries f x) = mapSeries f (rescale k x) :=
  ext fun _ => (CochainMap.map_smul ..).symm

lemma rescale_prod (x : HomSeries A j h) (y : HomSeries A i j) :
    rescale k (x ⊚ₛ y) = rescale k x ⊚ₛ rescale k y := by
  refine ext fun n => ?_
  rw [rescale_eq, seriesComp, convolution_eq, convolution_eq, smul_finsum]
  refine finsum_congr fun p => ?_
  rw [rescale_eq, rescale_eq, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    ← zpow_add₀ k.ne_zero, show -(n-p) + -p = -n by omega]

def TwistingCochain.rescaleBy (x : TwistingCochain A i) : TwistingCochain A i where
  val := rescale k x.val
  grd := rescale_grd _ x.grd
  ord := rescale_bound _ x.ord

lemma TwistingCochain.rescale_err (x : TwistingCochain A i) (P : Potential A) :
    rescale k (x.curvatureDefect P) = (x.rescaleBy k).curvatureDefect (P.scale k) := by
  rw [curvatureDefect, curvatureDefect, map_sub, map_add, rescale_d, rescale_prod,
      Potential.curvature, rescale_single, neg_neg, zpow_one]
  rfl

lemma TwistingCochain.rescale_D (x : TwistingCochain A i) (y : TwistingCochain A j)
    (a : HomSeries A i j) :
    rescale k (x.D y a) = (x.rescaleBy k).D (y.rescaleBy k) (rescale k a) := by
  rw [D_eq, D_eq, map_sub, map_add, rescale_d, rescale_prod, rescale_prod, rescale_sgn]
  rfl

def TwistedObject.rescaleBy (x : TwistedObject P) : TwistedObject (P.scale k) where
  obj := x.obj
  cochain := x.cochain.rescaleBy k
  mc := by rw [← TwistingCochain.rescale_err,x.mc,map_zero]

def Potential.rescaleTw (P : Potential A) (l : Bool) :
    P.twisted l ⟶ (P.scale k).twisted l where
  obj := TwistedObject.rescaleBy k
  map x y := (diff x y).hom _ (rescale k)
    (fun _ _ => rescale_grd _)
    (fun _ b e => rescale_bound k (b e))
    (TwistingCochain.rescale_D k x.cochain y.cochain)
  map_comp a b := raw_inj (rescale_prod k (toSeries a) (toSeries b))
  map_unit x := raw_inj (rescale_const k (A.unit x.obj))

namespace WithPotential

variable (l : Bool)

def sigmaTw : Tw l ⟶ scale k ⋙ Tw l where
  app X := X.P.rescaleTw k l
  naturality _ _ f := tw_ext _ _ (fun _ => rfl)
    (fun x => heq_of_eq (rescale_mapSeries k f.hom x.cochain.val))
    (fun _ _ a => heq_of_eq (rescale_mapSeries k f.hom (toSeries a)))

instance : NatTrans.IsMonoidal (sigmaTw k l) where
  unit := tw_ext _ _ (fun _ => rfl)
    (fun _ => heq_of_eq (map_zero (rescale k)))
    (fun _ _ a => heq_of_eq (rescale_const k a))
  tensor X Y := by
    change tensorMap l X Y ≫ (sigmaTw k l).app _ =
      ((sigmaTw k l).app X ⊗ₘ (sigmaTw k l).app Y) ≫
      tensorMap l ((scale k).obj X) ((scale k).obj Y) ≫ (Tw l).map (μ (scale k) X Y)
    apply leg_ext
    · intro y
      rw [includeLeft_tensorMap_assoc]
      erw [includeLeft_nat_assoc, includeLeft_tensorMap_assoc]
      exact tw_ext _ _ (fun _ => rfl)
        (fun x => heq_of_eq <| ext fun n =>
          (tensorSum_smul (x.cochain.val n) (y.cochain.val n) _).symm)
        (fun _ _ a => heq_of_eq (rescale_mapSeries k (includeLeft X.cat y.obj) (toSeries a)))
    · intro x
      rw [includeRight_tensorMap_assoc]
      erw [includeRight_nat_assoc, includeRight_tensorMap_assoc]
      exact tw_ext _ _ (fun _ => rfl)
        (fun y => heq_of_eq <| ext fun n =>
          (tensorSum_smul (x.cochain.val n) (y.cochain.val n) _).symm)
        (fun _ _ a => heq_of_eq (rescale_mapSeries k (includeRight x.obj Y.cat) (toSeries a)))

variable {X : WithPotential}

lemma sigmaTw_specialize :
    (sigmaTw k false).app X ≫ WithPotential.specialize.app ((scale k).obj X) =
      WithPotential.specialize.app X := by
  refine DGCat.DGFunctor.ext' rfl (fun x y => heq_of_eq (CochainMap.eq_of_apply_eq (fun a => ?_)))
  change rescale k (toSeries a) 0 = toSeries a 0
  simp [rescale_eq]

lemma sigmaTw_entry (p : X.P.IsZero) :
    p.entry l ≫ (sigmaTw k l).app X = (p.scale k).entry l :=
  tw_ext _ _ (fun _ => rfl)
    (fun _ => heq_of_eq (map_zero (rescale k)))
    (fun _ _ a => heq_of_eq (rescale_const k a))

lemma sigmaTw_parameterClass (x : ((Tw l).obj X).Obj) (n : ℤ) (hn : l = false → n ≤ 0) :
    mapH (((sigmaTw k l).app X).map x x) (parameterClass x n hn) =
      ((k : ℂ) ^ (-n)) • parameterClass (((sigmaTw k l).app X).obj x) n hn := by
  erw [parameterClass, mapH_cl, parameterClass, ← Cochain.cl_smul]
  refine Cochain.cl_congr _ (raw_inj ?_)
  change rescale k (single n (X.cat.unit x.obj)) =
    ((k : ℂ) ^ (-n)) • single n (X.cat.unit x.obj)
  rw [rescale_single, map_smul]

end WithPotential
end Scaling

abbrev oppositeJoin :
    (A.homComplex i j) →ₗ[ℂ] (A.homComplex j h) →ₗ[ℂ] (A.homComplex i h) :=
  compLinear (A := A.op)

lemma oppositeJoin_eq {a : A.homComplex j h} {b : A.homComplex i j}
    (ha : a ∈ (A.homComplex j h).G d₁) (hb : b ∈ (A.homComplex i j).G d₂) :
    oppositeJoin b a = koszulSign d₁ d₂ • (a ⊚₀ b) :=
  (A.comp ..).braided_apply ha hb

lemma tensorSum_neg (a : A.homComplex i i) (b : B.homComplex s s) :
    Curved.tensorSum (-a) (-b) = - Curved.tensorSum a b := by
  rw [Curved.tensorSum, CochainMap.map_neg, CochainMap.map_neg, Curved.tensorSum, neg_add]

def Potential.opposite (P : Potential A) : Potential A.op where
  val i := -P.val i
  deg i := neg_mem (P.deg i)
  closed i := (map_neg (A.homComplex i i).d _).trans (by rw [P.closed, neg_zero])
  comm {j i} x := by
    change A.Obj at i j
    change A.homComplex i j at x
    change oppositeJoin (-P.val i) x = oppositeJoin x (-P.val j)
    rw [map_neg, LinearMap.neg_apply, map_neg]
    refine congrArg Neg.neg ?_
    induction x using (A.homComplex i j).cx.toGrading.induction with
    | A _ _ h k => rw [map_add,h,k,map_add,LinearMap.add_apply]
    | H _ _ hx =>
      rw [oppositeJoin_eq hx (P.deg _), oppositeJoin_eq (P.deg _) hx,
        koszulSign_comm, P.comm]

lemma Potential.IsZero.opposite (p : P.IsZero) : P.opposite.IsZero := by
  intro i
  change -P.val i = 0
  rw [p i, neg_zero]

namespace WithPotential

def oppositeMonoidalPotential : MonoidalPotential (forget ⋙ DGCat.opp) where
  P X := X.P.opposite
  map f i := by
    change f.hom.map i i _ = -_
    erw [CochainMap.map_neg, f.sends]
    rfl
  unit _ := (neg_zero).symm
  tensor X Y i := tensorSum_neg (X.P.val i.1) (Y.P.val i.2)

def opposite : WithPotential ⥤ WithPotential := oppositeMonoidalPotential.lift

instance : opposite.Braided := oppositeMonoidalPotential.strong

end WithPotential

abbrev oppositeProd : HomSeries A i j →ₗ[ℂ] HomSeries A j h →ₗ[ℂ] HomSeries A i h :=
  seriesComp (A := A.op)

lemma oppositeProd_eq {a : HomSeries A j h} {b : HomSeries A i j}
    (ha : Homogeneous d₁ a) (hb : Homogeneous d₂ b) :
    oppositeProd b a = koszulSign d₁ d₂ • (a ⊚ₛ b) := by
  change convolution oppositeJoin b a = _
  rw [← convolution_flip]
  refine ext fun n => ?_
  rw [smul_eq, seriesComp, convolution_eq, convolution_eq, smul_finsum]
  exact finsum_congr fun p => (oppositeJoin_eq (ha p) (hb (n-p))).trans
    (by rw [koszulSign_add_degreeShift])

def TwistingCochain.reverse (x : TwistingCochain A.op i) : TwistingCochain A i where
  val := -x.val
  grd := x.grd.neg
  ord := x.ord.neg

lemma TwistingCochain.reverse_err (x : TwistingCochain A.op i) (P : Potential A) :
    x.reverse.curvatureDefect P = -x.curvatureDefect P.opposite := by
  let a : HomSeries A i i := x.val
  have ha : Homogeneous step a := x.grd
  change d (-a) + (-a) ⊚ₛ (-a) - single _ (P.val i) =
    -(d a + oppositeProd a a - single _ (-P.val i))
  rw [oppositeProd_eq ha ha, show koszulSign step step = -1 by simp [sign]]
  simp only [neg_one_smul, map_neg, LinearMap.neg_apply]
  abel

lemma TwistingCochain.reverse_D (x : TwistingCochain A.op i) (y : TwistingCochain A.op j)
    {l : Bool} {z : HomSeries A i j} (hz : Valid l z) :
    y.D x z = x.reverse.D y.reverse z := by
  induction hz with
  | add _ _ h k => erw [map_add,h,k,map_add]
  | @homogeneous d' a g _ =>
    let u : HomSeries A i i := x.val
    let v : HomSeries A j j := y.val
    have gu : Homogeneous step u := x.grd
    have gv : Homogeneous step v := y.grd
    change d a + oppositeProd u a - oppositeProd (sgn a) v =
      d a + (-v) ⊚ₛ a - sgn a ⊚ₛ (-u)
    rw [oppositeProd_eq g gu, oppositeProd_eq gv g.signed, koszulSign_step, step_koszulSign,
      g.sgn, map_smul, smul_smul, sign_sq, one_smul, map_neg, LinearMap.neg_apply, map_neg, map_smul,
      LinearMap.smul_apply]
    abel

def TwistedObject.reverse (x : TwistedObject P.opposite) : TwistedObject P where
  obj := x.obj
  cochain := x.cochain.reverse
  mc := by erw [TwistingCochain.reverse_err,x.mc,neg_zero]

def reverseOn {l : Bool} (x y : TwistedObject P.opposite) :
    Hom (twistedComplex l x y) (twistedComplex l y.reverse x.reverse) where
  map := LinearMap.id
  preservesDegree _ _ h := h
  comm z := raw_inj (y.cochain.reverse_D x.cochain ((diff x y).valid z))

def Potential.reverseTw (P : Potential A) (l : Bool) :
    P.opposite.twisted l ⟶ (P.twisted l).op where
  obj := TwistedObject.reverse
  map x y := reverseOn x y
  map_unit _ := rfl
  map_comp {x y z} b a := by
    change reverseOn x z (b ⊚₀ a) =
      oppositeJoin (A := P.twisted l) (reverseOn y z b) (reverseOn x y a)
    induction b using (twistedComplex l y z).cx.toGrading.induction with
    | A _ _ h k =>
      rw [map_add, LinearMap.add_apply, CochainMap.map_add, h, k, CochainMap.map_add, map_add,
          LinearMap.add_apply]
    | H _ b gb =>
      induction a using (twistedComplex l x y).cx.toGrading.induction with
      | A _ _ h k => rw [map_add,CochainMap.map_add,h,k,CochainMap.map_add,map_add]
      | H _ a ga =>
        rewrite (transparency := .default) [oppositeJoin_eq
          (A := P.twisted l) (i := z.reverse) (j := y.reverse) (h := x.reverse)
          ((reverseOn x y).preservesDegree ga) ((reverseOn y z).preservesDegree gb)]
        exact raw_inj (x := z.reverse) (y := x.reverse) <|
          oppositeProd_eq (A := A) (i := z.obj) (j := y.obj) (h := x.obj)
          ((diff x y).mem.mp ga) ((diff y z).mem.mp gb)

lemma tw_opp_ext {l : Bool} (f g : B ⟶ (P.twisted l).op)
    (ho : ∀ i, (f.obj i).obj = (g.obj i).obj)
    (he : ∀ i, (f.obj i).cochain.val ≍ (g.obj i).cochain.val)
    (ha : ∀ i j a, toSeries (x := f.obj j) (y := f.obj i) (l := l) (f.map i j a) ≍
                    toSeries (x := g.obj j) (y := g.obj i) (l := l) (g.map i j a)) :
    f = g := by
  have e := funext fun i => TwistedObject.ext _ _ (ho i) (he i)
  rcases f with ⟨u, f, _, _⟩
  rcases g with ⟨v, g, _, _⟩
  cases (e : u = v)
  have k : f = g := by
    apply funext; intro i; apply funext; intro j
    exact CochainMap.eq_of_apply_eq (fun a => raw_inj (x := u j) (y := u i) (l := l)
        (eq_of_heq (ha i j a)))
  cases k; rfl

namespace WithPotential

variable (l : Bool)

/-- Twisting the opposite gives the opposite twists. -/
def oppositeTw : opposite ⋙ Tw l ⟶ Tw l ⋙ DGCat.opp where
  app X := X.P.reverseTw l
  naturality X _ f := tw_opp_ext _ _ (fun _ => rfl)
    (fun x =>
      let a : HomSeries X.cat x.obj x.obj := x.cochain.val
      heq_of_eq (map_neg (mapSeries f.hom) a).symm)
    (fun _ _ _ => .refl _)

@[reassoc]
lemma includeLeft_opp (s : B.Obj) :
    includeLeft (DGCat.opp.obj A) (B := DGCat.opp.obj B) s ≫ μ DGCat.opp A B =
      DGCat.opp.map (includeLeft A s) := rfl

@[reassoc]
lemma includeRight_opp (i : A.Obj) :
    includeRight (A := DGCat.opp.obj A) i (DGCat.opp.obj B) ≫ μ DGCat.opp A B =
      DGCat.opp.map (includeRight i B) := rfl

instance : NatTrans.IsMonoidal (oppositeTw l) where
  unit := tw_opp_ext _ _ (fun _ => rfl)
    (fun _ => heq_of_eq neg_zero)
    (fun _ _ _ => .refl _)
  tensor X Y := by
    change (tensorMap l (opposite.obj X) (opposite.obj Y) ≫
        (Tw l).map (μ opposite X Y)) ≫ (oppositeTw l).app (X ⊗ Y) =
      ((oppositeTw l).app X ⊗ₘ (oppositeTw l).app Y) ≫
        μ DGCat.opp ((Tw l).obj X) ((Tw l).obj Y) ≫ DGCat.opp.map (tensorMap l X Y)
    rewrite [Category.assoc]
    have ink (x : TwistedObject X.P.opposite) (y : TwistedObject Y.P.opposite) (n : ℤ) :=
      (tensorSum_neg (A := X.cat) (B := Y.cat) (i := x.obj) (s := y.obj)
        (x.cochain.val n) (y.cochain.val n)).symm
    apply leg_ext
    · intro y
      rewrite (transparency := .default) [includeLeft_tensorMap_assoc, includeLeft_nat_assoc, includeLeft_opp_assoc, ← Functor.map_comp, includeLeft_tensorMap]
      exact tw_opp_ext _ _ (fun _ => rfl)
        (fun x => heq_of_eq (ext <| ink x y)) (fun _ _ _ => .refl _)
    · intro x
      rewrite (transparency := .default) [includeRight_tensorMap_assoc, includeRight_nat_assoc, includeRight_opp_assoc, ← Functor.map_comp, includeRight_tensorMap]
      exact tw_opp_ext _ _ (fun _ => rfl)
        (fun y => heq_of_eq (ext <| ink x y)) (fun _ _ _ => .refl _)

variable {X : WithPotential}

lemma oppositeTw_specialize :
    (oppositeTw false).app X ≫ DGCat.opp.map (WithPotential.specialize.app X) =
      WithPotential.specialize.app (opposite.obj X) := rfl

lemma oppositeTw_entry (p : X.P.IsZero) :
    p.opposite.entry l ≫ (oppositeTw l).app X = DGCat.opp.map (p.entry l) :=
  tw_opp_ext _ _ (fun _ => rfl)
    (fun _ => heq_of_eq neg_zero)
    (fun _ _ _ => .refl _)

lemma oppositeTw_parameterClass (x : TwistedObject X.P.opposite) (n : ℤ) (hn : l = false → n ≤ 0) :
    mapH (((oppositeTw l).app X).map x x) (parameterClass x n hn) =
      parameterClass (P := X.P) (((oppositeTw l).app X).obj x) n hn := rfl

def oppositeTwBack (X : WithPotential) :
    DGCat.opp.obj ((Tw l).obj X) ⟶ (Tw l).obj (opposite.obj X) :=
  let f : X ⟶ opposite.obj (opposite.obj X) :=
    ⟨DGCat.oppSquare.hom.app X.cat, fun i =>
      show X.P.val i = - -X.P.val i from (neg_neg _).symm⟩
  DGCat.opp.map ((Tw l).map f ≫ (oppositeTw l).app (opposite.obj X)) ≫
    DGCat.oppSquare.inv.app _

instance : IsIso ((oppositeTw l).app X) where
  out := ⟨oppositeTwBack l X,
    tw_ext _ _ (fun _ => rfl) (fun x => heq_of_eq (neg_neg x.cochain.val)) (fun _ _ _ => .refl _),
    tw_opp_ext _ _ (fun _ => rfl) (fun x => heq_of_eq (neg_neg x.cochain.val)) (fun _ _ _ => .refl _)⟩

def sigmaTwBack (k : ℂˣ) (X : WithPotential) :
    (Tw l).obj ((scale k).obj X) ⟶ (Tw l).obj X :=
  let f : (scale k⁻¹).obj ((scale k).obj X) ⟶ X :=
    ⟨𝟙 X.cat, fun i => by
      change ((k⁻¹ : ℂˣ) : ℂ) • (k : ℂ) • X.P.val i = X.P.val i
      rw [Units.val_inv_eq_inv_val, inv_smul_smul₀ k.ne_zero]⟩
  (sigmaTw k⁻¹ l).app _ ≫ (Tw l).map f

lemma rescale_inv {V : Type} [AddCommGroup V] [Module ℂ V] (k : ℂˣ)
    (x : Algebra.LaurentSeriesAtInfinity V) :
    rescale k⁻¹ (rescale k x) = x := by
  apply ext
  intro n
  rw [rescale_eq, rescale_eq, Units.val_inv_eq_inv_val, inv_zpow,
    inv_smul_smul₀ (zpow_ne_zero _ k.ne_zero)]

lemma rescale_inv' {V : Type} [AddCommGroup V] [Module ℂ V] (k : ℂˣ)
    (x : Algebra.LaurentSeriesAtInfinity V) :
    rescale k (rescale k⁻¹ x) = x := by simpa using rescale_inv k⁻¹ x

instance (k : ℂˣ) : IsIso ((sigmaTw k l).app X) where
  out := ⟨sigmaTwBack l k X,
    tw_ext _ _ (fun _ => rfl)
      (fun x => heq_of_eq (rescale_inv k x.cochain.val))
      (fun _ _ a => heq_of_eq (rescale_inv k (toSeries a))),
    tw_ext _ _ (fun _ => rfl)
      (fun x => heq_of_eq (rescale_inv' k x.cochain.val))
      (fun _ _ a => heq_of_eq (rescale_inv' k (toSeries a)))⟩

end WithPotential

end

end OAI.CategoryTheory.BigradedDG.Curved
