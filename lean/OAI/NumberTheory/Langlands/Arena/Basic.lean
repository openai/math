module

public import OAI.NumberTheory.Langlands.CGrade.Grade
public import OAI.NumberTheory.Langlands.Hyper.Signed
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Finite graded Banach algebras
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Hyper

/-- A supercommutative nonnegatively and finitely graded Banach algebra.
Only continuity, not submultiplicativity of norm, is required for multiplication. -/
structure Arena where
  V : Type
  [normed : NormedAddCommGroup V]
  [space : NormedSpace ℂ V]
  [complete : CompleteSpace V]
  gr : CGrade V
  one : V
  mul : V →L[ℂ] V →L[ℂ] V
  one_mul' (x) : mul one x = x
  mul_one' (x) : mul x one = x
  assoc' (x y z) : mul (mul x y) z = mul x (mul y z)
  homog_one' : gr.Homog 0 one
  mult' (t x y) : gr.scale t (mul x y) = mul (gr.scale t x) (gr.scale t y)
  comm' {i j x y} (hx : gr.Homog i x) (hy : gr.Homog j y) :
    mul x y = sgn ℂ (i*j) • mul y x

namespace Arena

attribute [instance] normed space complete

instance : CoeSort Arena Type where coe := V

variable (A : Arena)

instance : Ring A where
  mul x y := A.mul x y
  one := A.one
  left_distrib x := map_add (A.mul x)
  right_distrib x y z := map_add (A.mul.flip z) x y
  zero_mul x := map_zero (A.mul.flip x)
  mul_zero x := map_zero (A.mul x)
  mul_assoc := A.assoc'
  one_mul := A.one_mul'
  mul_one := A.mul_one'

instance : Algebra ℂ A :=
  Algebra.ofModule (fun _ _ y => map_smul (A.mul.flip y) _ _)
    (fun _ x _ => map_smul (A.mul x) _ _)

instance : IsTopologicalRing A where
  continuous_mul :=
    (A.mul.continuous.comp continuous_fst).clm_apply continuous_snd

@[simp] lemma mul_apply (x y) : A.mul x y = x * y := rfl

/-- The underlying signed ℤ-grading. -/
abbrev signed : Signed ℂ A where
  toGrade := A.gr.grade
  homog_one := A.homog_one'
  mult := A.mult'
  comm {i x} hx y := by
    induction y using A.gr.grade.induction with
    | homog j y hy =>
      rw [hy.bend, smul_mul_assoc]
      exact A.comm' hx hy
    | add y z hy hz => rw [mul_add, map_add, add_mul, hy, hz]

variable {i j : ℤ} {x y : A}

lemma homog_one : A.gr.Homog 0 1 := A.homog_one'

lemma homog_mul (hx : A.gr.Homog i x) (hy : A.gr.Homog j y) : A.gr.Homog (i+j) (x*y) :=
  A.signed.homog_mul hx hy

@[simp] lemma scale_one (t) : A.gr.scale t 1 = 1 := A.signed.scale_one' t

lemma mult (t x y) : A.gr.scale t (x*y) = A.gr.scale t x * A.gr.scale t y :=
  A.mult' t x y

lemma comm (hx : A.gr.Homog i x) (hy : A.gr.Homog j y) :
    x*y = sgn ℂ (i*j) • (y*x) := A.comm' hx hy

lemma square_zero (hx : A.gr.Homog 1 x) : x * x = 0 := by
  have h := A.comm hx hx
  rw [one_mul,sgn_one,neg_one_smul] at h
  apply (smul_eq_zero.mp (show (2:ℂ) • (x*x) = 0 from ?_)).resolve_left (by norm_num)
  rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h

lemma central (hx : A.gr.Homog 2 x) (y) : x * y = y * x := by
  induction y using A.gr.induction with
  | homog j y _ _ hy => rw [A.comm hx hy,two_mul,sgn_add,sgn_sq,one_smul]
  | add y z hy hz => rw [mul_add,add_mul,hy,hz]

/-- Morphism (semilinear, to cover signed real structures too). -/
@[ext] structure SHom (σ : ℂ →+* ℂ) (A B : Arena) where
  L : A →SL[σ] B
  one' : L 1 = 1
  mul' (x y : A) : L (x*y) = L x * L y
  pres : A.gr.Pres B.gr L

abbrev Hom (A B : Arena) := SHom (RingHom.id ℂ) A B

namespace SHom

variable {A} {B D : Arena} {σ τ υ : ℂ →+* ℂ}

instance : FunLike (SHom σ A B) A B where
  coe f := f.L
  coe_injective _ _ h := SHom.ext (DFunLike.coe_injective h)

instance : ContinuousSemilinearMapClass (SHom σ A B) σ A B where
  map_add f := map_add f.L
  map_smulₛₗ f := map_smulₛₗ f.L
  map_continuous f := f.L.continuous

instance : RingHomClass (SHom σ A B) A B where
  map_mul f := f.mul'
  map_one f := f.one'

@[ext] lemma ext' {f g : SHom σ A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp] lemma L_coe (f : SHom σ A B) : ⇑f.L = f := rfl

lemma homog (f : SHom σ A B) (hx : A.gr.Homog i x) : B.gr.Homog i (f x) :=
  f.pres hx

lemma scale (f : A.Hom B) (t x) : B.gr.scale t (f x) = f (A.gr.scale t x) :=
  f.pres.eq t x

lemma proj (f : SHom σ A B) (i x) : B.gr.proj i (f x) = f (A.gr.proj i x) :=
  f.pres.proj i x

def id (A : Arena) : A.Hom A :=
  ⟨.id _ _, rfl, fun _ _ => rfl, CGrade.pres_id⟩

@[simp] lemma id_apply (x : A) : id A x = x := rfl

variable [RingHomCompTriple σ τ υ]

def comp (g : SHom τ B D) (f : SHom σ A B) : SHom υ A D where
  L := g.L.comp f.L
  one' := by simp
  mul' := by simp
  pres _ _ hx := g.homog (f.homog hx)

@[simp] lemma comp_apply (g : SHom τ B D) (f : SHom σ A B) (x) :
    g.comp f x = g (f x) := rfl

end SHom

/-- The scaling morphism. -/
def spin (t : ℂˣ) : A.Hom A where
  L := A.gr.scale t
  one' := A.scale_one _
  mul' := A.mult _
  pres := CGrade.pres_of_eq fun _ _ => by rw [← A.gr.scale_mul,← A.gr.scale_mul,mul_comm]

@[simp] lemma spin_apply (t x) : A.spin t x = A.gr.scale t x := rfl

/-- Concentrated in degree zero. -/
def zeroGrade (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : CGrade E where
  height := 0
  scale _ := .id _ _
  generates _ _ hom _ x := hom 0 x (by decide) (by decide) (fun _ => by simp)

/-- Tensor unit. -/
def scalar : Arena where
  V := ℂ
  gr := zeroGrade _
  one := 1
  mul := .mul ℂ _
  one_mul' := one_mul
  mul_one' := mul_one
  assoc' := mul_assoc
  homog_one' _ := by simp [zeroGrade]
  mult' _ _ _ := rfl
  comm' {i j x y} hx _ := by
    by_cases h : i = 0
    · subst i
      simpa using (mul_comm x y)
    · rw [hx.zero (by rw [CGrade.mem_degrees]; change ¬ (0 ≤ i ∧ i ≤ (0:ℕ)); omega)]
      simp

def unitL : ℂ →L[ℂ] A := (ContinuousLinearMap.id _ _).smulRight 1

lemma unitL_apply (z) : A.unitL z = z • (1:A) := rfl

def scalarEquiv : scalar ≃L[ℂ] ℂ := ContinuousLinearEquiv.refl _ ℂ

lemma scalar_smul (x : scalar) : scalarEquiv x • (1:scalar) = x := mul_one (scalarEquiv x)

lemma scalar_homog (x) : scalar.gr.Homog 0 x := by
  conv => arg 3; rw [← scalar_smul x]
  exact scalar.homog_one.smul _

instance (σ) : Subsingleton (SHom σ scalar A) where
  allEq f g := SHom.ext' fun x => by
    rw [← scalar_smul x,map_smulₛₗ,map_smulₛₗ,map_one,map_one]

def ofScalar (σ : ℂ →+* ℂ) [RingHomIsometric σ] : SHom σ scalar A where
  L :=
    let l : ℂ →SL[σ] ℂ := ⟨σ.toSemilinearMap, σ.isometry.continuous⟩
    (A.unitL.comp l).comp scalarEquiv.toContinuousLinearMap
  one' := by change σ 1 • (1:A) = _; simp
  mul' x y := by
    change σ (scalarEquiv x * scalarEquiv y) • (1:A) =
      (σ (scalarEquiv x) • (1:A)) * (σ (scalarEquiv y) • (1:A))
    rw [smul_mul_assoc,one_mul,smul_smul,map_mul]
  pres i x hx := by
    by_cases h : i = 0
    · subst i; exact A.homog_one.smul _
    · rw [hx.zero,map_zero]
      · simp
      rw [CGrade.mem_degrees]; change ¬ (0 ≤ i ∧ i ≤ (0:ℕ)); omega

end Arena
end OAI.NumberTheory.Langlands
