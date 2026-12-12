import OAI.CategoryTheory.BigradedDG.CurvedTwists

/-!
External tensor products add potentials and combine solutions of their curvature equations.
-/

/-!
## External tensor of curves

Tensor product with potential sum, both integral and Laurent. Twists add.
-/

namespace OAI.CategoryTheory.BigradedDG.Curved

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open DG _root_.CategoryTheory MonoidalCategory OAI.Algebra.LaurentSeriesAtInfinity

variable {A B : DG.DGCat}
  {i j k : A.Obj} {s t u : B.Obj} {r d : Degree} {l : Bool}

abbrev seriesTensor {i j : A.Obj} {s t : B.Obj} :
    Pairing (A.homComplex i j) (B.homComplex s t) ((A ⊗ B).homComplex (i, s) (j, t)) :=
  product _ _

lemma seriesTensor_interchange (a : A.homComplex j k) {b : B.homComplex t u}
    {c : A.homComplex i j} (hb : b ∈ (B.homComplex t u).G r)
    (hc : c ∈ (A.homComplex i j).G d) (e : B.homComplex s t) :
    (seriesTensor.e a b) ⊚₀ (seriesTensor.e c e) =
      koszulSign r d • seriesTensor.e (a ⊚₀ c) (b ⊚₀ e) :=
  Tensor.pair_eq _ _ hb hc a e

lemma seriesTensor_after (a : A.homComplex j k) (b : B.homComplex t u)
    (c : A.homComplex i j) :
    (seriesTensor.e a (B.unit u)) ⊚₀ (seriesTensor.e c b) =
      seriesTensor.e (a ⊚₀ c) b := by
  induction c using (A.homComplex i j).cx.toGrading.induction with
  | H _ _ h => rw [seriesTensor_interchange a (B.units.deg u) h b, zero_koszulSign, one_smul]
               exact congrArg _ (B.units.after ..)
  | A _ _ h k => simp [h,k]

lemma seriesTensor_before (a : A.homComplex i j) (b : B.homComplex t u)
    (e : B.homComplex s t) :
    (seriesTensor.e a b) ⊚₀ (seriesTensor.e (A.unit i) e) =
      seriesTensor.e a (b ⊚₀ e) := by
  induction b using (B.homComplex t u).cx.toGrading.induction with
  | H _ _ h => rw [seriesTensor_interchange a h (A.units.deg i) e, koszulSign_zero, one_smul]
               exact congrArg (fun x => seriesTensor.e x _) (A.units.before ..)
  | A _ _ h k => simp [h,k]

@[reducible] def includeLeft (A : DG.DGCat) (s : B.Obj) : A ⟶ A ⊗ B where
  obj i := (i, s)
  map _ _ := right seriesTensor (B.units.deg s) (B.unit_closed _)
  map_comp a b := (seriesTensor_after a (B.unit s) b).symm
  map_unit _ := rfl

@[reducible] def includeRight (i : A.Obj) (B : DG.DGCat) : B ⟶ A ⊗ B where
  obj s := (i, s)
  map _ _ := left seriesTensor (A.units.deg i) (A.unit_closed _)
  map_comp a b := (seriesTensor_before (A.unit i) a b).symm
  map_unit _ := rfl

lemma includeLeft_includeRight (a : A.homComplex i j) (b : B.homComplex s t) :
    (includeLeft A t).map _ _ a ⊚₀ (includeRight i B).map _ _ b = seriesTensor.e a b :=
  (seriesTensor_before a (B.unit t) b).trans (congrArg _ (B.units.after ..))

lemma includeRight_includeLeft {a : A.homComplex i j} {b : B.homComplex s t}
    (hb : b ∈ (B.homComplex s t).G r)
    (ha : a ∈ (A.homComplex i j).G d) :
    (includeRight j B).map _ _ b ⊚₀ (includeLeft A s).map _ _ a =
      koszulSign r d • seriesTensor.e a b :=
  (seriesTensor_interchange (A.unit j) hb ha (B.unit s)).trans
    (congrArg _ (congrArg₂ (fun x y => seriesTensor.e x y)
      (A.units.after ..) (B.units.before ..)))

lemma cross_zero_self (d : Degree) (h : d.1 = 0) (r) : koszulSign d r = 1 := by
  simp [koszulSign, h]

namespace Potential
variable (P : Potential A) (Q : Potential B)

/-- Sum potential on tensor. -/
def externalTensor : Potential (A ⊗ B) where
  val i := (includeLeft A i.2).map _ _ (P.val i.1) + (includeRight i.1 B).map _ _ (Q.val i.2)
  deg i := add_mem (((includeLeft A i.2).map _ _).preservesDegree (P.deg _))
    (((includeRight i.1 B).map _ _).preservesDegree (Q.deg _))
  closed i := by
    erw [map_add, map_closed ((includeLeft A i.2).map _ _) (P.closed i.1),
        map_closed ((includeRight i.1 B).map _ _) (Q.closed i.2), add_zero]
  comm {i j} f := by
    obtain ⟨i, s⟩ := i
    obtain ⟨j, t⟩ := j
    induction f using Tensor.ind with
    | ha x y h k =>
      rw [map_add, h, k]
      conv_rhs => arg 1; rw [map_add]
      rfl
    | hp a b _ _ ha hb =>
      change (seriesTensor.e (P.val j) (B.unit t) + seriesTensor.e (A.unit j) (Q.val t)) ⊚₀
        seriesTensor.e a b = seriesTensor.e a b ⊚₀
          (seriesTensor.e (P.val i) (B.unit s) + seriesTensor.e (A.unit i) (Q.val s))
      rw [map_add, LinearMap.add_apply, map_add, seriesTensor_after, seriesTensor_before,
        seriesTensor_interchange _ (Q.deg _) ha, seriesTensor_interchange _ hb (P.deg _),
        cross_zero_self _ rfl, koszulSign_comm, cross_zero_self _ rfl, one_smul, one_smul,
        P.comm, Q.comm]
      exact congrArg₂ (fun x y =>
          seriesTensor.e _ x + seriesTensor.e y _) (B.units.before ..).symm (A.units.after ..)

lemma IsZero.externalTensor {P : Potential A} {Q : Potential B} (p : P.IsZero) (q : Q.IsZero) :
    (P.externalTensor Q).IsZero := by intro i; simp [Potential.externalTensor,p _,q _]

lemma W_externalTensor (i s) : (P.externalTensor Q).curvature (i, s) =
    mapSeries (includeLeft A s) (P.curvature i) + mapSeries (includeRight i B) (Q.curvature s) := by
  unfold curvature
  unfold mapSeries
  rw [map_single, map_single, ← map_add]
  rfl

end Potential

variable {P : Potential A} {Q : Potential B}

private lemma series_exchange {a : HomSeries A i j} {b : HomSeries B s t}
    {f : HomSeries (A ⊗ B) (i, s) (j, t)}
    (h : ∀ k,
      f k = ∑ᶠ p, (includeRight j B).map _ _ (b (k-p)) ⊚₀ (includeLeft A s).map _ _ (a p)) :
    mapSeries (includeRight j B) b ⊚ₛ mapSeries (includeLeft A s) a = f := by
  rw [seriesComp, ← convolution_flip]
  exact ext fun k => (h k).symm

lemma zip_includeLeft_includeRight (a : HomSeries A i j) (b : HomSeries B s t) :
    mapSeries (includeLeft A t) a ⊚ₛ mapSeries (includeRight i B) b =
      convolution seriesTensor.e a b :=
  ext fun _ => finsum_congr fun _ => includeLeft_includeRight _ _

private lemma koszulSign_degreeShift_right (d : Degree) (m) :
    koszulSign d (degreeShift m) = 1 := by
  rw [koszulSign, degreeShift]
  dsimp
  rw [mul_left_comm, zpow_mul]
  norm_num

lemma koszulSign_add_degreeShift (r d : Degree) (n m) :
    koszulSign (r + degreeShift n) (d + degreeShift m) = koszulSign r d := by
  rw [koszulSign_add, koszulSign_degreeShift_right, mul_one, koszulSign_comm, koszulSign_add, koszulSign_degreeShift_right,
      mul_one, koszulSign_comm]

lemma zip_includeRight_includeLeft {a : HomSeries A i j} {b : HomSeries B s t}
    (hb : Homogeneous r b) (ha : Homogeneous d a) :
    mapSeries (includeRight j B) b ⊚ₛ mapSeries (includeLeft A s) a =
      koszulSign r d • (mapSeries (includeLeft A t) a ⊚ₛ mapSeries (includeRight i B) b) := by
  rw [zip_includeLeft_includeRight]
  refine series_exchange (fun n => ?_)
  rw [smul_eq, convolution_eq, smul_finsum]
  exact finsum_congr fun p => by rw [includeRight_includeLeft (hb (n-p)) (ha p),koszulSign_add_degreeShift]

def TwistingCochain.externalTensor (a : TwistingCochain A i) (b : TwistingCochain B s) :
    TwistingCochain (A ⊗ B) (i, s) where
  val := mapSeries (includeLeft A s) a.val + mapSeries (includeRight i B) b.val
  grd := ((a.map (includeLeft A s)).grd).add ((b.map (includeRight i B)).grd)
  ord := ((a.map (includeLeft A s)).ord).add ((b.map (includeRight i B)).ord)

lemma mapSeries_d (F : A ⟶ B) (x : HomSeries A i j) :
    mapSeries F (OAI.Algebra.LaurentSeriesAtInfinity.d x) = OAI.Algebra.LaurentSeriesAtInfinity.d (mapSeries F x) := map_d (F.map i j) x

lemma mapSeries_sgn (F : A ⟶ B) (x : HomSeries A i j) :
    mapSeries F (sgn x) = sgn (mapSeries F x) := map_sgn (F.map i j) x

lemma TwistingCochain.err_externalTensor (a : TwistingCochain A i) (b : TwistingCochain B s)
    (P : Potential A) (Q : Potential B) :
    (a.externalTensor b).curvatureDefect (P.externalTensor Q) =
      mapSeries (includeLeft A s) (a.curvatureDefect P) + mapSeries (includeRight i B)
        (b.curvatureDefect Q) := by
  simp only [externalTensor, curvatureDefect, Potential.W_externalTensor, map_add, map_sub,
      LinearMap.add_apply]
  rw [zip_includeRight_includeLeft b.grd a.grd]
  rw [show koszulSign step step =
      -1 by simp [sign], neg_one_smul, mapSeries_d, mapSeries_d, mapSeries_prod, mapSeries_prod]
  abel

/-- Pair of twists on tensor category. -/
def TwistedObject.externalTensor (x : TwistedObject P) (y : TwistedObject Q) :
    TwistedObject (P.externalTensor Q) where
  obj := (x.obj, y.obj)
  cochain := x.cochain.externalTensor y.cochain
  mc := by rw [TwistingCochain.err_externalTensor,x.mc,y.mc,map_zero,map_zero,add_zero]

private lemma twistingCochain_left (a : TwistingCochain A i) (b : HomSeries B s t) :
    mapSeries (includeRight i B) b ⊚ₛ mapSeries (includeLeft A s) a.val =
      mapSeries (includeLeft A t) a.val ⊚ₛ sgn (mapSeries (includeRight i B) b) := by
  rw [← mapSeries_sgn, zip_includeLeft_includeRight]
  refine series_exchange (fun n => ?_)
  rw [convolution_eq]
  refine finsum_congr fun p => ?_
  rw [sgn_eq]
  generalize b (n-p) = y
  induction y using (B.homComplex s t).cx.toGrading.induction with
  | A y z h k => simp only [map_add,h,k,CochainMap.map_add,LinearMap.add_apply]
  | H d _ h =>
    rw [includeRight_includeLeft h (a.grd p), koszulSign_add, koszulSign_degreeShift_right, mul_one,
        koszulSign_step,
      Cochain.parity_G _ h, map_smul]

private lemma twistingCochain_right (a : HomSeries A i j) (b : TwistingCochain B s) :
    mapSeries (includeRight j B) b.val ⊚ₛ mapSeries (includeLeft A s) a =
      sgn (mapSeries (includeLeft A s) a) ⊚ₛ mapSeries (includeRight i B) b.val := by
  rw [← mapSeries_sgn, zip_includeLeft_includeRight]
  refine series_exchange (fun n => ?_)
  rw [convolution_eq]
  refine finsum_congr fun p => ?_
  rw [sgn_eq]
  generalize a p = y
  induction y using (A.homComplex i j).cx.toGrading.induction with
  | A y z h k => simp only [map_add,h,k,CochainMap.map_add,LinearMap.add_apply]
  | H d _ h =>
    rw [includeRight_includeLeft (b.grd _) h, koszulSign_comm, koszulSign_add, koszulSign_degreeShift_right,
        mul_one, koszulSign_step,
      Cochain.parity_G _ h, map_smul, LinearMap.smul_apply]

lemma TwistingCochain.includeLeft_D (a : TwistingCochain A i) (a' : TwistingCochain A j)
    (b : TwistingCochain B s) (x : HomSeries A i j) :
    mapSeries (includeLeft A s) (a.D a' x) =
      (a.externalTensor b).D (a'.externalTensor b) (mapSeries (includeLeft A s) x) := by
  rw [D_eq, map_sub, map_add, mapSeries_prod, mapSeries_prod, mapSeries_d, mapSeries_sgn, D_eq]
  simp only [externalTensor, map_add, LinearMap.add_apply]
  rw [twistingCochain_right]
  abel

lemma TwistingCochain.includeRight_D (a : TwistingCochain A i) (b : TwistingCochain B s)
    (b' : TwistingCochain B t) (x : HomSeries B s t) :
    mapSeries (includeRight i B) (b.D b' x) =
      (a.externalTensor b).D (a.externalTensor b') (mapSeries (includeRight i B) x) := by
  have h := twistingCochain_left a (sgn x)
  rw [mapSeries_sgn, sgn_sgn] at h
  rw [D_eq, map_sub, map_add, mapSeries_prod, mapSeries_prod, mapSeries_d, mapSeries_sgn, D_eq]
  simp only [externalTensor, map_add, LinearMap.add_apply]
  rw [h]
  abel

lemma TwistingCochain.externalTensor_D (a : TwistingCochain A i) (a' : TwistingCochain A j)
    (b : TwistingCochain B s) (b' : TwistingCochain B t)
    (x : HomSeries A i j) (y : HomSeries B s t) :
    (a.externalTensor b).D (a'.externalTensor b') (convolution seriesTensor.e x y) =
      convolution seriesTensor.e (a.D a' x) y + convolution seriesTensor.e (sgn x) (b.D b' y) := by
  rw [← zip_includeLeft_includeRight, D_prod _ (a.externalTensor b'),
      ← zip_includeLeft_includeRight, ← zip_includeLeft_includeRight,
    includeRight_D a, includeLeft_D _ _ b', mapSeries_sgn]

def twistedLeft (P : Potential A) (y : TwistedObject Q) (l : Bool) :
    P.twisted l ⟶ (P.externalTensor Q).twisted l where
  obj x := x.externalTensor y
  map x x' := (diff x x').hom _
    (mapSeries (includeLeft A y.obj))
    (fun _ _ h => h.map ((includeLeft A y.obj).map _ _))
    (fun _ h b => (h b).map _) (x.cochain.includeLeft_D x'.cochain y.cochain)
  map_comp u v := raw_inj (mapSeries_prod _ (toSeries u) (toSeries v))
  map_unit _ := raw_inj (mapSeries_parameterPower _ _ _)

def twistedRight (x : TwistedObject P) (Q : Potential B) (l : Bool) :
    Q.twisted l ⟶ (P.externalTensor Q).twisted l where
  obj y := x.externalTensor y
  map y y' := (diff y y').hom _
    (mapSeries (includeRight x.obj B))
    (fun _ _ h => h.map ((includeRight x.obj B).map _ _))
    (fun _ h b => (h b).map _) (x.cochain.includeRight_D y.cochain y'.cochain)
  map_comp u v := raw_inj (mapSeries_prod _ (toSeries u) (toSeries v))
  map_unit _ := raw_inj (mapSeries_parameterPower _ _ _)

lemma zip_interchange (a : HomSeries A j k) {b : HomSeries B t u}
    {c : HomSeries A i j} (hb : Homogeneous r b) (hc : Homogeneous d c)
    (e : HomSeries B s t) :
    convolution seriesTensor.e a b ⊚ₛ convolution seriesTensor.e c e =
      koszulSign r d • convolution seriesTensor.e (a ⊚ₛ c) (b ⊚ₛ e) := by
  rw [← zip_includeLeft_includeRight, ← zip_includeLeft_includeRight,
      ← zip_includeLeft_includeRight,
    assoc, ← assoc _ (mapSeries (includeLeft A _) c), zip_includeRight_includeLeft hb hc,
    map_smul, LinearMap.smul_apply, map_smul, mapSeries_prod, mapSeries_prod, assoc, assoc]

lemma zip_parameterPower (i : A.Obj) (s : B.Obj) (n m : ℤ) :
    convolution seriesTensor.e (parameterPower A i n) (parameterPower B s m) =
      parameterPower (A ⊗ B) (i, s) (n+m) :=
  single_convolution_single _ _ _ _ _

lemma zip_parameterPower_left (i : A.Obj) (b : HomSeries B s t) :
    convolution seriesTensor.e (parameterPower A i 0) b = mapSeries (includeRight i B) b := by
  rw [← zip_includeLeft_includeRight, mapSeries_parameterPower, parameterPower_after]

lemma zip_parameterPower_right (a : HomSeries A i j) (s : B.Obj) :
    convolution seriesTensor.e a (parameterPower B s 0) = mapSeries (includeLeft A s) a := by
  rw [← zip_includeLeft_includeRight, mapSeries_parameterPower, parameterPower_before]

def externalTensorPair {x x' : TwistedObject P} {y y' : TwistedObject Q} :
    Pairing (twistedComplex l x x') (twistedComplex l y y') (twistedComplex l (x.externalTensor y)
        (x'.externalTensor y')) :=
  (diff x x').pair (diff y y') _ seriesTensor (x.cochain.externalTensor_D x'.cochain y.cochain
      y'.cochain)

private def fromSeriesTensor {C : DG.DGCat} (f : (A ⊗ B).Obj → C.Obj)
    (p : ∀ (x y : (A ⊗ B).Obj), Pairing (A.homComplex x.1 y.1) (B.homComplex x.2 y.2)
        (C.homComplex (f x) (f y)))
    (unit : ∀ x, (p x x).e (A.unit x.1) (B.unit x.2) = C.unit (f x))
    (mult : ∀ (x y z : (A ⊗ B).Obj) {r d : Degree} a {b c},
      b ∈ (B.homComplex y.2 z.2).G r → c ∈ (A.homComplex x.1 y.1).G d → ∀ e,
      (p y z).e a b ⊚₀ (p x y).e c e = koszulSign r d • (p x z).e (a ⊚₀ c) (b ⊚₀ e)) :
    A ⊗ B ⟶ C where
  obj := f
  map x y := Tensor.lift (p x y)
  map_unit x := (Tensor.lift_prod (p x x) _ _).trans (unit x)
  map_comp {x y z} a b := by
    change (Tensor.lift (p x z)) (a ⊚₀ b) =
      (Tensor.lift (p y z)) a ⊚₀ (Tensor.lift (p x y)) b
    induction a using Tensor.ind with
    | ha _ _ h k => rw [map_add,LinearMap.add_apply,CochainMap.map_add,h,k,CochainMap.map_add,map_add,LinearMap.add_apply]
    | hp f g _ _ _ hg =>
      induction b using Tensor.ind with
      | ha _ _ h k => rw [map_add,CochainMap.map_add,h,k,CochainMap.map_add,map_add]
      | hp i j _ _ hi _ =>
        erw [seriesTensor_interchange f hg hi j, CochainMap.map_smul, Tensor.lift_prod,
          Tensor.lift_prod, Tensor.lift_prod]
        exact (mult x y z f hg hi j).symm

/-- Tensor comparison on twists. -/
def tensorFunctor (P : Potential A) (Q : Potential B) (l : Bool) :
    (P.twisted l ⊗ Q.twisted l) ⟶ (P.externalTensor Q).twisted l :=
  fromSeriesTensor
    (fun z => TwistedObject.externalTensor z.1 z.2)
    (fun _ _ => externalTensorPair)
    (fun x => raw_inj (zip_parameterPower x.1.obj x.2.obj 0 0))
    (fun x y z _ _ a _ _ hb hc e =>
      raw_inj (zip_interchange (toSeries a) ((diff y.2 z.2).mem.mp hb)
        ((diff x.1 y.1).mem.mp hc) (toSeries e)))

lemma tensorFunctor_raw {x x' : TwistedObject P} {y y' : TwistedObject Q}
    (a : twistedComplex l x x') (b : twistedComplex l y y') :
    toSeries ((tensorFunctor P Q l).map (x, y) (x', y') ((product _ _).e a b)) =
      convolution seriesTensor.e (toSeries a) (toSeries b) :=
  congrArg toSeries (Tensor.lift_prod externalTensorPair a b)

lemma twistedLeft_tensorFunctor (P : Potential A) (y : TwistedObject Q) (l : Bool) :
    includeLeft (P.twisted l) y ≫ tensorFunctor P Q l = twistedLeft P y l := by
  refine tw_ext _ _ (fun _ => rfl) (fun _ => .refl _) (fun x x' a => heq_of_eq ?_)
  exact (tensorFunctor_raw (x := x) (x' := x') (l := l) a ((Q.twisted l).unit y)).trans
    (zip_parameterPower_right (toSeries a) y.obj)

lemma twistedRight_tensorFunctor (x : TwistedObject P) (Q : Potential B) (l : Bool) :
    includeRight x (Q.twisted l) ≫ tensorFunctor P Q l = twistedRight x Q l := by
  refine tw_ext _ _ (fun _ => rfl) (fun _ => .refl _) (fun y y' b => heq_of_eq ?_)
  exact (tensorFunctor_raw (y := y) (y' := y') (l := l) ((P.twisted l).unit x) b).trans
    (zip_parameterPower_left x.obj (toSeries b))

end

end OAI.CategoryTheory.BigradedDG.Curved
