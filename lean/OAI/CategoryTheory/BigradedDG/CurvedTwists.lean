import OAI.Algebra.LaurentSeriesAtInfinity.Cohomology

/-!
A central potential defines a curvature equation for twisting cochains and a differential on series
of morphisms between its solutions.
-/

namespace OAI.CategoryTheory.BigradedDG.Curved

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open scoped Morita

open DG OAI.Algebra.LaurentSeriesAtInfinity
open _root_.CategoryTheory
set_option genInjectivity false

variable {A B : DG.DGCat}

variable {i j k v : A.Obj} {n m : ℤ} {l : Bool}

abbrev HomSeries (A : DG.DGCat) (i j : A.Obj) := Algebra.LaurentSeriesAtInfinity (A.homComplex i j)

abbrev compLinear : (A.homComplex j k) →ₗ[ℂ] (A.homComplex i j) →ₗ[ℂ] A.homComplex i k :=
  (A.comp _ _ _).e

abbrev seriesComp : HomSeries A j k →ₗ[ℂ] HomSeries A i j →ₗ[ℂ] HomSeries A i k :=
  convolution (A.comp _ _ _).e

scoped infixr:70 " ⊚₀ " => compLinear
scoped infixr:70 " ⊚ₛ " => seriesComp

lemma assoc (x : HomSeries A k v) (y : HomSeries A j k) (z : HomSeries A i j) :
    (x ⊚ₛ y) ⊚ₛ z = x ⊚ₛ y ⊚ₛ z :=
  convolution_assoc (fun _ _ _ => (A.assoc' ..).symm) _ _ _

/-- The scalar w to the negative power. -/
def parameterPower (A : DG.DGCat) (i : A.Obj) (n : ℤ) : HomSeries A i i := single n (A.unit i)

lemma parameterPower_left (x : HomSeries A i j) (n k) :
    (parameterPower A j n ⊚ₛ x) k = x (k-n) :=
  (single_convolution ..).trans (A.units.after ..)

lemma parameterPower_right (x : HomSeries A i j) (n k) :
    (x ⊚ₛ parameterPower A i n) k = x (k-n) :=
  (convolution_single ..).trans (A.units.before ..)

lemma parameterPower_central (x : HomSeries A i j) (n) :
    parameterPower A j n ⊚ₛ x = x ⊚ₛ parameterPower A i n :=
  ext fun _ => by rw [parameterPower_left, parameterPower_right]

lemma parameterPower_before (x : HomSeries A i j) : x ⊚ₛ parameterPower A i 0 = x :=
  ext fun _ => by rw [parameterPower_right, sub_zero]

lemma parameterPower_after (x : HomSeries A i j) : parameterPower A j 0 ⊚ₛ x = x :=
  ext fun _ => by rw [parameterPower_left, sub_zero]

lemma parameterPower_prod (n m) :
    parameterPower A i n ⊚ₛ parameterPower A i m = parameterPower A i (n+m) :=
  (single_convolution_single ..).trans (congrArg _ (A.units.after ..))

lemma parameterPower_grd (n) : Homogeneous (-degreeShift n) (parameterPower A i n) :=
  homogeneous_single (by rw [neg_add_cancel]; exact A.units.deg _)

structure Potential (A : DG.DGCat) where
  val (i : A.Obj) : A.homComplex i i
  deg (i : A.Obj) : val i ∈ (A.homComplex i i).G (0, 2)
  closed (i : A.Obj) : (A.homComplex i i).d (val i) = 0
  comm {i j : A.Obj} (x : A.homComplex i j) : val j ⊚₀ x = x ⊚₀ val i

namespace Potential

def zero (A : DG.DGCat) : Potential A where
  val _ := 0
  deg _ := Submodule.zero_mem _
  closed _ := map_zero _
  comm _ := by simp

variable (P : Potential A)

def curvature (i : A.Obj) : HomSeries A i i := single (-1) (P.val i)

lemma W_comm (x : HomSeries A i j) : P.curvature j ⊚ₛ x = x ⊚ₛ P.curvature i :=
  ext fun _ => (single_convolution ..).trans ((P.comm _).trans (convolution_single ..).symm)

lemma W_grd (i) : Homogeneous (step+step) (P.curvature i) :=
  homogeneous_single (P.deg _)

def cls (i : A.Obj) : Morita.Cohomology (A.homComplex i i) := (A.homComplex i i).cl _ (P.closed i)

end Potential

structure TwistingCochain (A : DG.DGCat) (i : A.Obj) where
  val : HomSeries A i i
  grd : Homogeneous step val
  ord : Bound val (-1)

namespace TwistingCochain

def nil (A : DG.DGCat) (i : A.Obj) : TwistingCochain A i :=
  ⟨0, homogeneous_zero, bound_zero⟩

variable (α : TwistingCochain A i) (β : TwistingCochain A j)

lemma int : Bound α.val 0 := α.ord.weaken (by omega)

lemma at_zero : α.val 0 = 0 := α.ord (by omega)

lemma odd : sgn α.val = -α.val := α.grd.sgn_step

def curvatureDefect (P : Potential A) : HomSeries A i i :=
  d α.val + α.val ⊚ₛ α.val - P.curvature i

lemma err_grd (P : Potential A) : Homogeneous (step+step) (α.curvatureDefect P) :=
  (α.grd.d.add (Homogeneous.convolution _ α.grd α.grd)).sub (P.W_grd i)

lemma err_ord (P : Potential A) : Bound (α.curvatureDefect P) (-1) :=
  (α.ord.d.add (Bound.convolution _ α.ord α.int)).sub (bound_single _ _)

def D : HomSeries A i j →ₗ[ℂ] HomSeries A i j :=
  d + seriesComp β.val - (seriesComp.flip α.val).comp sgn

lemma D_eq (x) : α.D β x = d x + β.val ⊚ₛ x - sgn x ⊚ₛ α.val := rfl

lemma D_symbol : Symbol (α.D β) (A.homComplex i j).d := by
  have h := (Symbol.d.add (Symbol.convolutionL (A.comp i j j).e β.int)).sub
    ((Symbol.convolutionR (A.comp i i j).e α.int).comp Symbol.sgn)
  rw [α.at_zero, β.at_zero] at h
  simpa using! h

lemma D_grd {x r} (g : Homogeneous r x) : Homogeneous (r+step) (α.D β x) :=
  (g.d.add (by rw [add_comm]; exact Homogeneous.convolution _ β.grd g)).sub (Homogeneous.convolution _ g.signed α.grd)

private lemma deriv (x : HomSeries A j k) (y : HomSeries A i j) :
    d (x ⊚ₛ y) = d x ⊚ₛ y + sgn x ⊚ₛ d y := d_convolution ..

private lemma parity (x : HomSeries A j k) (y : HomSeries A i j) :
    sgn (x ⊚ₛ y) = sgn x ⊚ₛ sgn y := sgn_convolution ..

lemma D_prod (γ : TwistingCochain A k) (x y) :
    α.D γ (x ⊚ₛ y) = β.D γ x ⊚ₛ y + sgn x ⊚ₛ α.D β y := by
  simp [D_eq, deriv, parity, assoc]
  abel

lemma D_D (P : Potential A) (x) :
    α.D β (α.D β x) = β.curvatureDefect P ⊚ₛ x - x ⊚ₛ α.curvatureDefect P := by
  simp [D_eq, deriv, parity, curvatureDefect, sgn_d, sgn_sgn, d_d, odd, assoc, P.W_comm]
  abel

lemma D_parameterPower (n) : α.D α (parameterPower A i n) = 0 := by
  have s : sgn (parameterPower A i n) = parameterPower A i n := by
    rw [parameterPower, sgn_single, Cochain.parity_G _ (A.units.deg i)]; simp
  rw [D_eq, s, parameterPower_central, add_sub_cancel_right, parameterPower, d_single,
      A.unit_closed, map_zero]

lemma bianchi (P : Potential A) : α.D α (α.curvatureDefect P) = 0 := by
  rw [D_eq, (α.err_grd P).sgn, sign_add]
  have w : d (P.curvature i) = 0 := by rw [Potential.curvature,d_single,P.closed,map_zero]
  simp [curvatureDefect, deriv, odd, d_d, w, P.W_comm, assoc]
  abel

lemma delta_err (α' : TwistingCochain A i) (P : Potential A) :
    α'.curvatureDefect P - α.curvatureDefect P = α.D α' (α'.val - α.val) := by
  simp [curvatureDefect, D_eq, odd]; abel

lemma delta_D (α' : TwistingCochain A i) (β' : TwistingCochain A j) (x x') :
    α'.D β' x' - α.D β x =
      α'.D β' (x'-x) + ((β'.val - β.val) ⊚ₛ x - sgn x ⊚ₛ (α'.val - α.val)) := by
  simp [D_eq]; abel

lemma delta_D_top (α' : TwistingCochain A i) (β' : TwistingCochain A j)
    {x x'} (gx : Homogeneous 0 x) (bx : Bound x 0) (hx : Bound (x' - x) n)
    (ha : Bound (α'.val - α.val) n) (hb : Bound (β'.val - β.val) n) :
    Bound (α'.D β' x' - α.D β x) n ∧
    (α'.D β' x' - α.D β x) n =
      (A.homComplex i j).d ((x'-x) n) +
        ((β'.val - β.val) n ⊚₀ x 0 - x 0 ⊚₀ (α'.val - α.val) n) := by
  rw [delta_D, gx.sgn_zero, add_eq, (α'.D_symbol β').top hx, sub_eq]
  have l := Symbol.convolutionL (A.comp i i j).e bx
  have r := Symbol.convolutionR (A.comp i j j).e bx
  exact ⟨((α'.D_symbol β').bound hx).add ((r.bound hb).sub (l.bound ha)),
    congrArg _ (congrArg₂ (· - ·) (r.top hb) (l.top ha))⟩

end TwistingCochain

structure TwistedObject (P : Potential A) where
  obj : A.Obj
  cochain : TwistingCochain A obj
  mc : cochain.curvatureDefect P = 0

variable {P : Potential A}

def diff (x y : TwistedObject P) : Differential (A.homComplex x.obj y.obj) where
  op := x.cochain.D y.cochain
  symbol := x.cochain.D_symbol y.cochain
  homogeneous _ _ := x.cochain.D_grd y.cochain
  square_zero a := by rw [TwistingCochain.D_D _ _ P,y.mc,x.mc]; simp

abbrev twistedComplex (l : Bool) (x y : TwistedObject P) := (diff x y).chain l

abbrev toSeries {x y : TwistedObject P} : twistedComplex l x y →ₗ[ℂ] HomSeries A x.obj y.obj :=
  (diff x y).raw

abbrev raw_inj {x y : TwistedObject P} : Function.Injective (toSeries (x := x) (y := y) (l := l)) :=
  (diff x y).inj

def parameterCycle (x : TwistedObject P) (hn : l = false → n ≤ 0) : twistedComplex l x x :=
  (diff x x).pack (parameterPower_grd n) (fun h => (bound_single _ _).weaken (hn h))

lemma parameterCycle_closed (x : TwistedObject P) (hn : l = false → n ≤ 0) :
    (twistedComplex l x x).d (parameterCycle x hn) = 0 :=
  (diff x x).closed.mpr (x.cochain.D_parameterPower n)

def Potential.dg (P : Potential A) (l : Bool) : Morita.IndexedCategory (TwistedObject P) where
  homComplex := twistedComplex l
  compPair x y z := (diff y z).pair (diff x y) (diff x z) (A.comp _ _ _)
    (x.cochain.D_prod y.cochain z.cochain)
  assoc a b c := raw_inj (assoc (toSeries a) (toSeries b) (toSeries c)).symm
  id x := parameterCycle x (fun _ => le_refl 0)
  id_degree x := (diff x x).mem.mpr (show Homogeneous 0 (parameterPower A x.obj 0) by
    simpa only [degreeShift_zero, neg_zero] using parameterPower_grd (A := A) (i := x.obj) 0)
  id_closed x := parameterCycle_closed x _
  comp_id _ _ a := raw_inj (parameterPower_before (toSeries a))
  id_comp _ _ a := raw_inj (parameterPower_after (toSeries a))

abbrev Potential.twisted (P : Potential A) (l : Bool) : DGCat := (P.dg l).toCategory

variable {x y z : TwistedObject P}

abbrev cls (l : Bool) (x y : TwistedObject P) := (P.dg l).cohomHom x y

def parameterClass (x : TwistedObject P) (n : ℤ) (hn : l = false → n ≤ 0) : cls l x x :=
  ((P.dg l).homComplex x x).cl _ (parameterCycle_closed x hn)

lemma parameterClass_gr (x : TwistedObject P) (hn : l = false → n ≤ 0) :
    Morita.Homogeneous (-degreeShift n) (parameterClass x n hn) :=
  Cochain.cl_G _ _ ((diff x x).mem_pack _ _)

lemma parameterClass_add (x : TwistedObject P) (hn : l = false → n ≤ 0) (hm : l = false → m ≤ 0) :
    parameterClass x n hn ⋄ parameterClass x m hm = parameterClass x (n+m)
      (fun h => add_nonpos (hn h) (hm h)) := by
  erw [parameterClass, parameterClass, Morita.IndexedCategory.mul, Pairing.H_cl]
  exact Cochain.cl_congr _ (raw_inj (parameterPower_prod n m))

lemma parameterClass_comm (a : cls l x y) (hn : l = false → n ≤ 0) :
    parameterClass y n hn ⋄ a = a ⋄ parameterClass x n hn := by
  obtain ⟨u, c, rfl⟩ := ((P.dg l).homComplex x y).surj a
  erw [parameterClass, parameterClass, Morita.IndexedCategory.mul, Morita.IndexedCategory.mul,
      Pairing.H_cl, Pairing.H_cl]
  exact Cochain.cl_congr _ (raw_inj (parameterPower_central (toSeries u) n))

def Potential.specialize (P : Potential A) : P.twisted false ⟶ A where
  obj := TwistedObject.obj
  map x y := (diff x y).reduce
  map_comp {x y z} a b := Bound.convolution_add _ ((diff y z).bound_zero a) ((diff x y).bound_zero b)
  map_unit x := by
    change parameterPower A x.obj 0 0 = _
    rw [parameterPower, single_eq, ite_eq_left rfl]

def Potential.toLaurent (P : Potential A) : P.twisted false ⟶ P.twisted true where
  obj := id
  map x y := (diff x y).localize
  map_comp _ _ := rfl
  map_unit _ := rfl

abbrev specialize : Hom ((P.dg false).homComplex x y).coh (A.homComplex x.obj y.obj).coh :=
  mapH ((diff x y).reduce)

abbrev specializeH :
    Morita.CohomologyMap ((P.dg false).homComplex x y) (A.homComplex x.obj y.obj) :=
  Morita.CohomologyMap.ofMap (diff x y).reduce

lemma specialize_parameterClass (x : TwistedObject P) (hn : n < 0) :
    specialize (parameterClass x n (fun _ => hn.le)) = 0 :=
  (Cochain.cl_eq0 _ _).mpr ⟨0, by
    change _ = parameterPower A _ _ 0
    rw [map_zero, parameterPower, single_eq, ite_eq_right hn.ne']⟩

section Mul

variable {X Y Z : Cochain}

def left (p : Pairing X Y Z) {a : X} (g : a ∈ X.G 0) (c : X.d a = 0) : Hom Y Z where
  map := p.e a
  preservesDegree _ _ h := by simpa using p.deg g h
  comm b := by rw [p.diff g,c]; simp

def right (p : Pairing X Y Z) {b : Y} (g : b ∈ Y.G 0) (c : Y.d b = 0) : Hom X Z where
  map := p.e.flip b
  preservesDegree _ _ h := by simpa using p.deg h g
  comm a := by
    change _ = Z.d (p.e _ _)
    rw [p.deriv, c, map_zero, add_zero]; rfl

lemma left_h (p : Pairing X Y Z) {a} (g : a ∈ X.G 0) (c : X.d a = 0) (y) :
    mapH (left p g c) y = p.H.e (X.cl a c) y := by
  obtain ⟨_, _, rfl⟩ := Y.surj y; rfl

lemma right_h (p : Pairing X Y Z) {b} (g : b ∈ Y.G 0) (c : Y.d b = 0) (x) :
    mapH (right p g c) x = p.H.e x (Y.cl b c) := by
  obtain ⟨_, _, rfl⟩ := X.surj x; rfl

lemma invh_iff {I : Type} {A : Morita.IndexedCategory I} {j k} (a : A.cohomHom j k) :
    Morita.IsInvertible a ↔ ∀ i, Function.Bijective (fun x : A.cohomHom i j => a ⋄ x) := by
  constructor
  · rintro ⟨b, e, f⟩ i
    exact Function.bijective_iff_has_inverse.mpr ⟨fun x => b ⋄ x,
      fun x => by dsimp only; rw [← Morita.cohomComp_assoc, f, Morita.id_cohomComp],
      fun x => by dsimp only; rw [← Morita.cohomComp_assoc, e, Morita.id_cohomComp]⟩
  · intro h
    obtain ⟨b, hb⟩ := (h k).2 (A.one k)
    dsimp only at hb
    exact ⟨b, hb, (h j).1 (by dsimp only; rw [← Morita.cohomComp_assoc, hb, Morita.id_cohomComp, Morita.cohomComp_id])⟩

end Mul

lemma conservative {a : cls false y z} (g : Morita.Homogeneous 0 a)
    (h : Morita.IsInvertible (A := Morita.IndexedCategory.ofCategory A) (specialize a)) :
      Morita.IsInvertible a := by
  obtain ⟨u, gu, cu, rfl⟩ := Cochain.surj_G _ g
  rw [invh_iff] at h ⊢
  intro x
  rw [show (fun b : cls false x y => ((P.dg false).homComplex y z).cl u cu ⋄ b) =
      ⇑(mapH (left ((P.dg false).compPair x y z) gu cu)) from
    funext fun b => (left_h _ gu cu b).symm]
  let f := left (A.comp x.obj y.obj z.obj)
    ((diff y z).reduce.preservesDegree gu) (map_closed (diff y z).reduce cu)
  have q : Differential.Lift (diff x y) (diff x z) (seriesComp (toSeries u)) f := by
    have gx := (diff y z).mem.mp gu
    refine ⟨Symbol.convolutionL _ ((diff y z).bound_zero u),
      fun {r} {_} k => zero_add r ▸ Homogeneous.convolution (A.comp _ _ _) gx k, fun b => ?_⟩
    change x.cochain.D z.cochain (toSeries u ⊚ₛ b) = _
    have cx : y.cochain.D z.cochain (toSeries u) = 0 := (diff y z).closed.mp cu
    rw [x.cochain.D_prod y.cochain z.cochain, gx.sgn_zero, cx, map_zero,
      LinearMap.zero_apply, zero_add]; rfl
  refine q.quasi ?_ _ (fun _ => rfl)
  change Function.Bijective (⇑(mapH (left ..)))
  rw [funext (left_h _ _ _)]
  exact h x.obj

namespace Potential

def IsZero (P : Potential A) : Prop := ∀ i, P.val i = 0

lemma IsZero.none (A : DG.DGCat) : (zero A).IsZero := fun _ => rfl

def bare (h : P.IsZero) (i : A.Obj) : TwistedObject P :=
  ⟨i, TwistingCochain.nil A
      i, by simp [TwistingCochain.curvatureDefect, TwistingCochain.nil, curvature, h i]⟩

set_option backward.isDefEq.respectTransparency false in
lemma flat (h : P.IsZero) (i j : A.Obj) : (diff (bare h i) (bare h j)).Coefficientwise := by
  intro x; change (TwistingCochain.nil A i).D (TwistingCochain.nil A j) x = _
  simp [TwistingCochain.nil, TwistingCochain.D_eq]
  rfl

def IsZero.entry (h : P.IsZero) (l : Bool) : A ⟶ P.twisted l where
  obj := bare h
  map i j := (flat h i j).const l
  map_comp a b := raw_inj (single_convolution_single (A.comp _ _ _).e 0 a 0 b).symm
  map_unit _ := rfl

end Potential

abbrev mapSeries (f : A ⟶ B) :
    HomSeries A i j →ₗ[ℂ] HomSeries B (f.obj i) (f.obj j) :=
  map (f.map i j).map

lemma mapSeries_prod (f : A ⟶ B) (a : HomSeries A j k) (b : HomSeries A i j) :
    mapSeries f (a ⊚ₛ b) = mapSeries f a ⊚ₛ mapSeries f b :=
  map_convolution (fun _ _ => f.map_comp ..) _ _

lemma mapSeries_parameterPower (f : A ⟶ B) (i n) :
    mapSeries f (parameterPower A i n) = parameterPower B (f.obj i) n :=
  (map_single _ _ _).trans (congrArg _ (f.map_unit i))

def TwistingCochain.map (f : A ⟶ B) (α : TwistingCochain A i) : TwistingCochain B (f.obj i) where
  val := mapSeries f α.val
  grd := α.grd.map (f.map i i)
  ord := α.ord.map _

def PreservesPotential (P : Potential A) (Q : Potential B) (f : A ⟶ B) : Prop :=
  ∀ i, f.map i i (P.val i) = Q.val (f.obj i)

namespace PreservesPotential

variable {Q : Potential B} {f : A ⟶ B}

lemma id (P : Potential A) : PreservesPotential P P (𝟙 A) := fun _ => rfl

lemma comp {C : DG.DGCat} {R : Potential C} {g : B ⟶ C}
    (hf : PreservesPotential P Q f) (hg : PreservesPotential Q R g) : PreservesPotential P R
      (f ≫ g) :=
  fun i => (congrArg (g.map _ _) (hf i)).trans (hg _)

lemma err (hf : PreservesPotential P Q f) (α : TwistingCochain A i) :
    (α.map f).curvatureDefect Q = mapSeries f (α.curvatureDefect P) := by
  have h : mapSeries f (P.curvature i) = Q.curvature (f.obj i) :=
    (map_single _ _ _).trans (congrArg _ (hf i))
  rw [TwistingCochain.curvatureDefect, TwistingCochain.curvatureDefect, map_sub, map_add,
      mapSeries_prod, h, map_d]
  rfl

def give (hf : PreservesPotential P Q f) (x : TwistedObject P) : TwistedObject Q where
  obj := f.obj x.obj
  cochain := x.cochain.map f
  mc := by rw [hf.err, x.mc, map_zero]

lemma lift (hf : PreservesPotential P Q f) (x y : TwistedObject P) :
    Differential.Lift (diff x y) (diff (hf.give x) (hf.give y)) (mapSeries f) (f.map _ _) where
  symbol := Symbol.map _
  homogeneous g := g.map (f.map _ _)
  d a := by
    change TwistingCochain.D _ _ _ = mapSeries f (x.cochain.D y.cochain a)
    erw [TwistingCochain.D_eq, TwistingCochain.D_eq, map_sub, map_add, mapSeries_prod,
        mapSeries_prod, map_d, map_sgn]
    rfl

def func (hf : PreservesPotential P Q f) (l : Bool) : P.twisted l ⟶ Q.twisted l where
  obj := hf.give
  map x y := (diff x y).hom _ (mapSeries f) (fun _ _ => (hf.lift x y).homogeneous)
    (fun _ b e => (hf.lift x y).symbol.bound (b e)) (fun a => ((hf.lift x y).d a).symm)
  map_comp a b := raw_inj (mapSeries_prod f (toSeries a) (toSeries b))
  map_unit x := raw_inj (mapSeries_parameterPower f x.obj 0)

lemma func_ff (hf : PreservesPotential P Q f) {x y : TwistedObject P}
    (h : Function.Bijective (mapH (f.map x.obj y.obj))) (l : Bool) :
    Function.Bijective (mapH ((hf.func l).map x y)) :=
  (hf.lift x y).quasi h _ fun _ => rfl

lemma func_parameterClass (hf : PreservesPotential P Q f) (x : TwistedObject P)
    (hn : l = false → n ≤ 0) :
    mapH ((hf.func l).map x x) (parameterClass x n hn) = parameterClass (hf.give x) n hn :=
  Cochain.cl_congr _ (raw_inj (mapSeries_parameterPower f x.obj n))

end PreservesPotential

lemma TwistedObject.ext (x y : TwistedObject P) (ho : x.obj = y.obj)
    (he : x.cochain.val ≍ y.cochain.val) : x = y := by
  rcases x with ⟨_, ⟨a, _, _⟩, _⟩
  rcases y with ⟨_, ⟨b, _, _⟩, _⟩
  dsimp only at ho; cases ho
  cases (eq_of_heq he : a = b)
  rfl

lemma tw_ext (f g : B ⟶ P.twisted l)
    (ho : ∀ i, (f.obj i).obj = (g.obj i).obj)
    (he : ∀ i, (f.obj i).cochain.val ≍ (g.obj i).cochain.val)
    (ha : ∀ i j a, toSeries (f.map i j a) ≍ toSeries (g.map i j a)) : f = g := by
  have e := funext fun i => TwistedObject.ext _ _ (ho i) (he i)
  rcases f with ⟨u, f, _, _⟩
  rcases g with ⟨v, g, _, _⟩
  cases (e : u = v)
  have k : f = g := by
    apply funext; intro i; apply funext; intro j
    exact CochainMap.eq_of_apply_eq (fun a => raw_inj (eq_of_heq (ha i j a)))
  cases k; rfl

lemma PreservesPotential.func_entry {Q : Potential B} {f : A ⟶ B} (hf : PreservesPotential P Q f)
    (p : P.IsZero) (q : Q.IsZero) (l : Bool) :
    p.entry l ≫ hf.func l = f ≫ q.entry l :=
  tw_ext _ _ (fun _ => rfl)
    (fun i => heq_of_eq (map_zero (mapSeries f (i := i) (j := i))))
    (fun i j a => heq_of_eq (map_single (f.map i j).map 0 a))

end

end OAI.CategoryTheory.BigradedDG.Curved
