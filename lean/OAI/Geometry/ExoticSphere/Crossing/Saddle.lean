import OAI.CategoryTheory.BigradedDG.Morita.TodaBrackets

/-!
A reverse correction to the saddle maps in the crossing triangle has nonzero first-order product.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Crossing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing OAI.CategoryTheory.TwistedComplex

variable {R : Morita.BundledCategory} {X : Cochain}

local infixr:72 " ⊛ " => mul

def Represents (t : X) (x : Morita.Cohomology X) : Prop := ∃ c, X.cl t c = x

namespace Represents
variable {t u : X} {x y : Morita.Cohomology X}

lemma of_rep {d} (v : Morita.Homogeneous.Representative d x) : Represents v.val x := ⟨_, v.class_eq⟩

lemma gr (h : Represents t x) {d} (l : Homogeneous d t) : Morita.Homogeneous d x := by
  obtain ⟨_, rfl⟩ := h
  exact X.cl_G _ l

lemma eq (h : Represents t x) (k : Represents u y)
    (w : X) (e : ∂₀ w = t-u) : x = y := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := k
  exact (X.cl_eq ..).mpr ⟨_, e⟩

lemma neg (h : Represents t x) : Represents (-t) (-x) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨by rw [map_neg, c, neg_zero], map_neg X.onto ⟨_, c⟩⟩

lemma mul {a b c : R} {t : R.homComplex b c} {x : R.cohomology b c} {u : R.homComplex a b}
    {y : R.cohomology a b}
    (h : Represents t x) (k : Represents u y) : Represents (t ⊛ u) (x ⋄ y) := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := k
  rw [Morita.IndexedCategory.mul, Pairing.H_cl]
  exact ⟨_, rfl⟩

end Represents

/-- A chosen primitive of degree d. -/
structure Primitive (d : Degree) (t : X) where
  val : X
  loc : Homogeneous d val
  differential : ∂₀ val = t

private def primitive {t : X} {d} (l : Homogeneous d t) (h : Represents t 0) :
    Primitive (d-step) t := by
  refine Classical.choice ?_
  obtain ⟨c, e⟩ := h
  let p := Morita.primitiveOfEq l (Submodule.zero_mem _) (e.trans (X.cl_zero (map_zero _)).symm)
  exact ⟨⟨p.val, p.degree, p.boundary.trans (sub_zero _)⟩⟩

private def primitiveOfProduct {a b c : R} {x : R.cohomology b c} {y : R.cohomology a b} {p q}
    (t : Morita.Homogeneous.Representative p x) (u : Morita.Homogeneous.Representative q y)
      (h : x ⋄ y = 0) :
    Primitive (p+q-step) (t.val ⊛ u.val) :=
  primitive (homogeneous_mul t.degree u.degree) (h ▸ (Represents.of_rep t).mul
      (Represents.of_rep u))

/-- Arbitrary cycles and one consecutive nullhomotopy at each triangle. -/
structure TriangleReps {A B I J : R} (T : R.Crossing A B I J) where
  i : Morita.Homogeneous.Representative 0 T.i
  j : Morita.Homogeneous.Representative smoothingShift T.j
  t : Morita.Homogeneous.Representative saddleDegree T.t
  k : Morita.Homogeneous.Representative smoothingShift T.k
  a : Morita.Homogeneous.Representative 0 T.a
  s : Morita.Homogeneous.Representative saddleDegree T.s
  m : Primitive (0, -1) (j.val ⊛ i.val)
  n : Primitive (0, -1) (a.val ⊛ k.val)

variable {A B I J : R} {T : R.Crossing A B I J}

def triangleReps (T : R.Crossing A B I J) : TriangleReps T :=
  ⟨T.gr_i.representative, T.gr_j.representative, T.gr_t.representative, T.gr_k.representative,
      T.gr_a.representative, T.gr_s.representative,
   primitiveOfProduct T.gr_j.representative T.gr_i.representative T.ji, primitiveOfProduct T.gr_a.representative T.gr_k.representative T.ak⟩

/-- A degree-(0,2) central potential (without the factor w). -/
structure CentralPotential (R : Morita.BundledCategory) where
  val (x : R) : R.homComplex x x
  loc (x) : Homogeneous (0, 2) (val x)
  closed (x) : ∂₀ (val x) = 0
  central {x y} (t : R.homComplex x y) : val y ⊛ t = t ⊛ val x

namespace CentralPotential

def cls (P : CentralPotential R) (x : R) : R.cohomology x x :=
  (R.homComplex ..).cl _ (P.closed x)

lemma val_represents (P : CentralPotential R) (x : R) : Represents (P.val x) (P.cls x) := ⟨_, rfl⟩

/-- Nullhomotopy of a potential instance. Order-one MC deformation. -/
abbrev Null (P : CentralPotential R) (x : R) :=
  Primitive (-1, 2) (P.val x)

end CentralPotential

variable {P : CentralPotential R}

namespace TriangleReps

private lemma d_rep {x : Morita.Cohomology X} {d} (v : Morita.Homogeneous.Representative d x) :
    ∂₀ v.val = 0 := v.closed

private lemma eps_pos : sign ℂ saddleDegree = 1 := by simp [sign, saddleDegree]

private lemma eps_smoothingShift : sign ℂ smoothingShift = -1 := by simp [sign, smoothingShift]

private lemma eps_plus {q} : sign ℂ (0, q) = 1 := by simp [sign]

private lemma eps_odd {q} : sign ℂ (-1, q) = -1 := by simp [sign]

attribute [local simp] d_rep Primitive.differential CentralPotential.closed eps_pos
  eps_smoothingShift eps_plus eps_odd assoc

variable (C : TriangleReps T) (hB : P.Null B)
local notation "i₀" => C.i.val
local notation "j₀" => C.j.val
local notation "t₀" => C.t.val
local notation "k₀" => C.k.val
local notation "a₀" => C.a.val
local notation "s₀" => C.s.val
local notation "m₀" => C.m.val
local notation "n₀" => C.n.val

def saddle : R.homComplex I J :=
  j₀ ⊛ hB.val ⊛ i₀ + m₀ ⊛ P.val I

lemma saddle_gr : Homogeneous saddleDegree (C.saddle hB) :=
  Submodule.add_mem _
    (homogeneous_mul C.j.degree (homogeneous_mul hB.loc C.i.degree))
    (homogeneous_mul C.m.loc (P.loc I))

lemma d_saddle : ∂₀ (C.saddle hB) = 0 := by
  simp [saddle, d_mul C.j.degree, d_mul hB.loc, d_mul C.m.loc, P.central]

def saddleClass : R.cohomology I J := (R.homComplex ..).cl _ (C.d_saddle hB)

lemma saddle_represents : Represents (C.saddle hB) (C.saddleClass hB) := ⟨_, rfl⟩

lemma saddleClass_degree : Morita.Homogeneous saddleDegree (C.saddleClass hB) :=
  (C.saddle_represents hB).gr (C.saddle_gr hB)

lemma postcomp_saddleClass : ∃ d : ℂ, d ≠ 0 ∧ T.t ⋄ C.saddleClass hB = -(d • P.cls I) := by
  obtain b : Primitive (0, 0) (t₀ ⊛ j₀) := primitiveOfProduct C.t C.j T.tj
  obtain ⟨d, ne, toda⟩ :=
    T.positive_toda_nonzero.scalar T.pureI rfl C.i C.j C.t C.m.loc C.m.differential b.loc
      b.differential
  rw [eps_pos, one_smul] at toda
  refine ⟨d, ne, ?_⟩
  have rhs := ((show Represents _ _ from toda).mul (P.val_represents I)).neg
  rw [map_smul, LinearMap.smul_apply, Morita.id_cohomComp] at rhs
  refine ((Represents.of_rep C.t).mul (C.saddle_represents hB)).eq rhs
    (b.val ⊛ hB.val ⊛ i₀) ?_
  simp [d_mul b.loc, d_mul hB.loc, saddle, P.central]
  abel

/-- [t] precomposition. -/
lemma precomp_saddleClass : ∃ d : ℂ, d ≠ 0 ∧ C.saddleClass hB ⋄ T.t = d • P.cls J := by
  obtain ell : Primitive (-1, 1) (i₀ ⊛ t₀) := primitiveOfProduct C.i C.t T.it
  obtain ⟨d, ne, toda⟩ :=
    T.rotated_toda_nonzero.scalar T.pureJ rfl C.t C.i C.j ell.loc ell.differential C.m.loc
      C.m.differential
  rw [eps_smoothingShift, neg_smul, one_smul, sub_neg_eq_add] at toda
  refine ⟨d, ne, ?_⟩
  have rhs := (show Represents _ _ from toda).mul (P.val_represents J)
  rw [map_smul, LinearMap.smul_apply, Morita.id_cohomComp] at rhs
  refine ((C.saddle_represents hB).mul (Represents.of_rep C.t)).eq rhs
    (j₀ ⊛ hB.val ⊛ ell.val) ?_
  simp [d_mul C.j.degree, d_mul hB.loc, saddle, P.central]
  abel

lemma saddleClass_ne_zero (n : P.cls I ≠ 0) : C.saddleClass hB ≠ 0 := by
  obtain ⟨_, m, e⟩ := C.postcomp_saddleClass hB
  intro h
  rw [h, map_zero] at e
  exact neg_ne_zero.mpr (smul_ne_zero m n) e.symm

/-- One vanishing potential propagates to the other smoothing. -/
lemma potential_vanishes (T : R.Crossing A B I J) (hB : P.Null B) (e : P.cls I = 0) :
    P.cls J = 0 := by
  let C := triangleReps T
  obtain ⟨_, _, l⟩ := C.postcomp_saddleClass hB
  rw [e, smul_zero, neg_zero] at l
  obtain ⟨_, n, r⟩ := C.precomp_saddleClass hB
  obtain ⟨c, f⟩ := T.leadingHom_s.spans (C.saddleClass_degree hB)
  rw [f, map_smul] at l
  rw [f, (smul_eq_zero.mp l).resolve_right T.ts_ne, zero_smul, map_zero,
    LinearMap.zero_apply] at r
  exact (smul_eq_zero.mp r.symm).resolve_left n

/-! ## Product of would-be passages -/

def forward : R.homComplex A B := i₀ ⊛ a₀

def reverse : R.homComplex B A := k₀ ⊛ j₀

lemma forward_represents : Represents C.forward T.negativeToPositive :=
  (Represents.of_rep C.i).mul (Represents.of_rep C.a)

lemma reverse_represents : Represents C.reverse T.positiveToNegative :=
  (Represents.of_rep C.k).mul (Represents.of_rep C.j)

lemma loc_forward : Homogeneous 0 C.forward := homogeneous_mul C.i.degree C.a.degree

lemma loc_reverse : Homogeneous (smoothingShift+smoothingShift) C.reverse :=
  homogeneous_mul C.k.degree C.j.degree

def nullComposite : R.homComplex B B := i₀ ⊛ n₀ ⊛ j₀

lemma loc_nullComposite : Homogeneous (1, -2) C.nullComposite :=
  homogeneous_mul C.i.degree (homogeneous_mul C.n.loc C.j.degree)

lemma d_nullComposite : ∂₀ C.nullComposite = C.forward ⊛ C.reverse := by
  simp [nullComposite, forward, TriangleReps.reverse, d_mul C.i.degree, d_mul C.n.loc]

variable (hA : P.Null A)

abbrev ForwardCorrection := Primitive (-2, 2) (C.forward ⊛ hA.val - hB.val ⊛ C.forward)

abbrev ReverseCorrection := Primitive (0, 0) (C.reverse ⊛ hB.val - hA.val ⊛ C.reverse)

variable (f : C.ForwardCorrection hB hA) (g : C.ReverseCorrection hB hA)

/-- Order-one product after subtracting twisted boundary of the knot as constant homotopy. -/
def firstOrderProduct : R.homComplex B B :=
  f.val ⊛ C.reverse + C.forward ⊛ g.val - (hB.val ⊛ C.nullComposite + C.nullComposite ⊛ hB.val)

def saddlePrimitive : R.homComplex I A :=
  g.val ⊛ i₀ + hA.val ⊛ k₀ ⊛ m₀

lemma saddlePrimitive_degree : Homogeneous 0 (C.saddlePrimitive hB hA g) :=
  Submodule.add_mem _ (homogeneous_mul g.loc C.i.degree) (homogeneous_mul hA.loc
      (homogeneous_mul C.k.degree C.m.loc))

lemma d_saddlePrimitive : ∂₀ (C.saddlePrimitive hB hA g) = k₀ ⊛ C.saddle hB := by
  simp [saddlePrimitive, saddle, d_mul g.loc, d_mul hA.loc, d_mul C.k.degree, TriangleReps.reverse,
      P.central]

def throughEndomorphism : R.homComplex I I :=
  a₀ ⊛ C.saddlePrimitive hB hA g - n₀ ⊛ C.saddle hB

lemma throughEndomorphism_degree : Homogeneous 0 (C.throughEndomorphism hB hA g) :=
  Submodule.sub_mem _
    (homogeneous_mul C.a.degree (C.saddlePrimitive_degree hB hA g))
    (homogeneous_mul C.n.loc (C.saddle_gr hB))

lemma d_throughEndomorphism : ∂₀ (C.throughEndomorphism hB hA g) = 0 := by
  simp [throughEndomorphism, d_mul C.a.degree, d_mul C.n.loc, d_saddlePrimitive, d_saddle]

lemma throughEndomorphism_comp {x} (px : Represents (C.throughEndomorphism hB hA g) x) :
    ∃ d : ℂ, d ≠ 0 ∧ T.s ⋄ x = d • C.saddleClass hB := by
  obtain c : Primitive (-1, 1) (s₀ ⊛ a₀) := primitiveOfProduct C.s C.a T.sa
  obtain ⟨d, n, toda⟩ :=
    T.negative_toda_nonzero.scalar T.pureJ rfl C.k C.a C.s C.n.loc C.n.differential c.loc
      c.differential
  rw [eps_pos, one_smul] at toda
  refine ⟨d, n, ?_⟩
  have rhs := (show Represents _ _ from toda).mul (C.saddle_represents hB)
  rw [map_smul, LinearMap.smul_apply, Morita.id_cohomComp] at rhs
  refine ((Represents.of_rep C.s).mul px).eq rhs (c.val ⊛ C.saddlePrimitive hB hA g) ?_
  simp [throughEndomorphism, d_mul c.loc, d_saddlePrimitive]
  abel

lemma throughEndomorphism_commutes {x} (px : Represents (C.throughEndomorphism hB hA g) x) {v}
    (pv : Represents (C.firstOrderProduct hB hA f g) v) :
    v ⋄ T.i = T.i ⋄ x := by
  refine (pv.mul (Represents.of_rep C.i)).eq ((Represents.of_rep C.i).mul px)
    (-(f.val ⊛ k₀ ⊛ m₀ - hB.val ⊛ i₀ ⊛ n₀ ⊛ m₀)) ?_
  have sign : sign ℂ (-2,2) = 1 := by norm_num [sign]
  simp [throughEndomorphism, firstOrderProduct, forward, TriangleReps.reverse, nullComposite,
      saddlePrimitive, saddle,
    d_mul f.loc, d_mul C.k.degree, d_mul hB.loc, d_mul C.i.degree, d_mul C.n.loc,
    sign, P.central]
  abel

theorem firstOrderProduct_ne (n : P.cls I ≠ 0) {v}
    (pv : Represents (C.firstOrderProduct hB hA f g) v) :
    v ≠ 0 := by
  obtain ⟨x, px⟩ : ∃ x, Represents (C.throughEndomorphism hB hA g) x :=
    ⟨_, C.d_throughEndomorphism hB hA g, rfl⟩
  obtain ⟨c, rfl⟩ := T.pureI.spans (px.gr (C.throughEndomorphism_degree hB hA g))
  obtain ⟨_, d, l⟩ := C.throughEndomorphism_comp hB hA g px
  have r := C.throughEndomorphism_commutes hB hA f g px pv
  rintro rfl
  rw [map_smul, Morita.cohomComp_id, map_zero, LinearMap.zero_apply] at r
  rw [(smul_eq_zero.mp r.symm).resolve_right T.i_ne, zero_smul, map_zero] at l
  exact smul_ne_zero d (C.saddleClass_ne_zero hB n) l.symm

end TriangleReps
end Crossing

end

end OAI.Geometry.ExoticSphere
