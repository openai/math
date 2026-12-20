module
public import Mathlib.Algebra.Polynomial.Basis
public import OAI.NumberTheory.RankCircuits.EC.Atlas
public import Mathlib.Algebra.QuadraticAlgebra.Defs

/-!
# Affine double covers of the two x-coordinate charts

For `r : Bool`, `Air E A r` is an explicit coordinate ring: if `r = false`,
it is the affine cubic; if `true`, it is the chart at `x ≠ 0` (including
infinity), with coordinates `1/x,` `y/x^2.` We use these rings over arbitrary
base rings `A` and without smoothness assumptions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG
open Polynomial
open RankCircuits.EC (Geo)

variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
variable {E : Geo} {r : Bool}

namespace Air

/-- RHS of y². -/
def curve (E : Geo) (r : Bool) (t : A) : A :=
  match r with
  | false => t^3 + E.a*t + E.b
  | true => t*(1 + E.a*t^2 + E.b*t^3)

lemma map_curve (f : A →+* B) (E : Geo) (r : Bool) (t : A) :
    f (curve E r t) = curve E r (f t) := by cases r <;> simp [curve]

end Air

/-- Coordinate ring for a patch. -/
def Air (E : Geo) (A : Type*) [CommRing A] (r : Bool) :=
  QuadraticAlgebra A[X] (Air.curve E r X) 0

namespace Air

instance : CommRing (Air E A r) := inferInstanceAs (CommRing (QuadraticAlgebra _ _ _))
instance : Algebra A (Air E A r) := inferInstanceAs (Algebra A (QuadraticAlgebra _ _ _))

instance : Algebra A[X] (Air E A r) := inferInstanceAs (Algebra _ (QuadraticAlgebra _ _ _))
instance : IsScalarTower A A[X] (Air E A r) := inferInstanceAs
  (IsScalarTower _ _ (QuadraticAlgebra _ _ _))
instance [Subsingleton A] : Subsingleton (Air E A r) := by unfold Air; infer_instance
instance [Nontrivial A] : Nontrivial (Air E A r) := by unfold Air; infer_instance

def re (s : Air E A r) : A[X] := QuadraticAlgebra.re s
def im (s : Air E A r) : A[X] := QuadraticAlgebra.im s
def mk (a b : A[X]) : Air E A r := ⟨a, b⟩

variable (s t : Air E A r)

@[ext]
lemma ext {s t : Air E A r} (hr : s.re = t.re) (hi : s.im = t.im) : s = t :=
  QuadraticAlgebra.ext hr hi

@[simp] lemma re_mk (a b : A[X]) : (mk a b : Air E A r).re = a := rfl
@[simp] lemma im_mk (a b : A[X]) : (mk a b : Air E A r).im = b := rfl
@[simp] lemma mk_re_im : mk s.re s.im = s := rfl

@[simp]
lemma re_zero : (0 : Air E A r).re = 0 := rfl

@[simp]
lemma im_zero : (0 : Air E A r).im = 0 := rfl

@[simp]
lemma re_one : (1 : Air E A r).re = 1 := rfl

@[simp]
lemma im_one : (1 : Air E A r).im = 0 := rfl

@[simp]
lemma re_add : (s + t).re = s.re + t.re := rfl

@[simp]
lemma im_add : (s + t).im = s.im + t.im := rfl

@[simp]
lemma re_sub : (s - t).re = s.re - t.re := rfl

@[simp]
lemma im_sub : (s - t).im = s.im - t.im := rfl

@[simp]
lemma re_neg : (-s).re = -s.re := rfl

@[simp]
lemma im_neg : (-s).im = -s.im := rfl

@[simp]
lemma re_smul (a : A) : (a • s).re = a • s.re := rfl

@[simp]
lemma im_smul (a : A) : (a • s).im = a • s.im := rfl

@[simp]
lemma re_smul_poly (p : A[X]) : (p • s).re = p * s.re := rfl

@[simp]
lemma im_smul_poly (p : A[X]) : (p • s).im = p * s.im := rfl

@[simp]
lemma re_algebraMap (a : A) : (algebraMap A (Air E A r) a).re = C a := rfl

@[simp]
lemma im_algebraMap (a : A) : (algebraMap A (Air E A r) a).im = 0 := rfl

@[simp]
lemma re_algebraMap_poly (p : A[X]) : (algebraMap A[X] (Air E A r) p).re = p := rfl

@[simp]
lemma im_algebraMap_poly (p : A[X]) : (algebraMap A[X] (Air E A r) p).im = 0 := rfl
@[simp]
lemma re_mul : (s * t).re = s.re * t.re + curve E r X * s.im * t.im := rfl

@[simp]
lemma im_mul : (s * t).im = s.re * t.im + s.im * t.re := by
  change s.re * t.im + s.im * t.re + 0 * s.im * t.im = _
  simp

/-- First patch coordinate (`x` or `1/x`). -/
def x : Air E A r := algebraMap A[X] _ X

/-- Second patch coordinate (`y` or `y/x^2`). -/
def y : Air E A r := mk 0 1

@[simp] lemma re_x : (x : Air E A r).re = X := rfl
@[simp] lemma im_x : (x : Air E A r).im = 0 := rfl
@[simp] lemma re_y : (y : Air E A r).re = 0 := rfl
@[simp] lemma im_y : (y : Air E A r).im = 1 := rfl

@[simp] lemma re_pow_x (n : ℕ) : ((x : Air E A r) ^ n).re = X ^ n := by
  rw [x, ← map_pow, re_algebraMap_poly]

@[simp] lemma im_pow_x (n : ℕ) : ((x : Air E A r) ^ n).im = 0 := by
  rw [x, ← map_pow, im_algebraMap_poly]

lemma equation : (y : Air E A r)^2 = curve E r x := by
  rw [x, ← map_curve, sq]
  apply ext <;> simp

lemma decomp :
    algebraMap A[X] _ s.re + algebraMap A[X] _ s.im * y = s := by
  apply ext <;> simp

def coords : Air E A r ≃ₗ[A] A[X] × A[X] where
  toFun s := (s.re, s.im)
  invFun p := mk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coords_apply : coords s = (s.re, s.im) := rfl

instance : Module.Free A (Air E A r) :=
  Module.Free.of_equiv coords.symm

lemma algebraMap_injective : Function.Injective (algebraMap A (Air E A r)) :=
  fun _ _ h => C_injective (congrArg re h)

lemma regular_x : IsRegular (x : Air E A r) := by
  have l : IsLeftRegular (x : Air E A r) := by
    intro s t h
    apply ext
    · apply isRegular_X.left; simpa using congrArg re h
    · apply isRegular_X.left; simpa using congrArg im h
  exact ⟨l, fun _ _ h => l ((mul_comm _ _).trans (h.trans (mul_comm _ _)))⟩

lemma algebraMap_C (a : A) :
    algebraMap A[X] (Air E A r) (C a) = algebraMap A _ a := rfl

lemma hom_ext {f g : Air E A r →+* B}
    (hc : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a))
    (hx : f x = g x) (hy : f y = g y) : f = g := by
  have hp : f.comp (algebraMap A[X] _) = g.comp (algebraMap A[X] _) :=
    ringHom_ext hc hx
  have h (p : A[X]) : f (algebraMap A[X] _ p) = g (algebraMap A[X] _ p) :=
    DFunLike.congr_fun hp p
  apply DFunLike.ext; intro s
  rw [← s.decomp]
  simp only [map_add, map_mul, h, hy]

section Eval
variable (f : A →+* B) (a b : B)

/-- Substitution into normal form (the equation is *not* required). -/
def subst (s : Air E A r) : B :=
  eval₂RingHom f a s.re + eval₂RingHom f a s.im * b

lemma subst_mul (s t : Air E A r) :
    subst f a b (s * t) =
    subst f a b s * subst f a b t +
    (curve E r a - b^2) * eval₂RingHom f a s.im * eval₂RingHom f a t.im := by
  have h : eval₂RingHom f a (curve E r X) = curve E r a :=
    (map_curve _ _ _ _).trans (by simp)
  simp only [subst, re_mul, im_mul, map_add, map_mul, h]
  ring

lemma subst_add (s t : Air E A r) :
    subst f a b (s + t) = subst f a b s + subst f a b t := by
  simp only [subst, re_add, im_add, map_add]
  ring

lemma subst_smul (s : Air E A r) (c : A) :
    subst f a b (c • s) = f c * subst f a b s := by
  simp only [subst, re_smul, im_smul, smul_eq_C_mul, map_mul]
  simp
  ring

@[simp]
lemma subst_poly (p : A[X]) :
    subst f a b (algebraMap A[X] (Air E A r) p) = eval₂RingHom f a p := by
  simp [subst]

@[simp]
lemma subst_algebraMap (c : A) :
    subst f a b (algebraMap A (Air E A r) c) = f c := by
  rw [← algebraMap_C, subst_poly]
  simp

lemma subst_basis (n : ℕ) (i : Bool) :
    subst f a b ((x : Air E A r)^n * y^i.toNat) = a^n * b^i.toNat := by
  cases i
  · rw [Bool.toNat_false, pow_zero, pow_zero, mul_one, mul_one]
    simp [subst]
  · rw [Bool.toNat_true, pow_one, pow_one]
    simp [subst]

/-- Ring map determined by the images of coefficients and the two coordinates. -/
def eval (h : b^2 = curve E r a) : Air E A r →+* B where
  toFun := subst f a b
  map_zero' := by simp [subst]
  map_one' := by simp [subst]
  map_add' := subst_add f a b
  map_mul' s t := by simpa only [h, sub_self, zero_mul, add_zero] using subst_mul f a b s t

variable (h : b^2 = curve E r a)

lemma eval_apply (s : Air E A r) : eval f a b h s = subst f a b s := rfl

@[simp]
lemma eval_algebraMap (c : A) :
    eval f a b h (algebraMap A (Air E A r) c) = f c :=
  subst_algebraMap ..

@[simp]
lemma eval_poly (p : A[X]) :
    eval f a b h (algebraMap A[X] _ p) = eval₂RingHom f a p :=
  subst_poly ..

@[simp] lemma eval_x : eval f a b h x = a := by simp [x]
@[simp] lemma eval_y : eval f a b h y = b := by simp [eval_apply, subst]
end Eval

section Map
variable (f : A →+* B)

/-- Change the coefficient ring. -/
def map : Air E A r →+* Air E B r :=
  eval ((algebraMap B _).comp f) x y equation

@[simp] lemma map_x : map f (x : Air E A r) = x := eval_x ..
@[simp] lemma map_y : map f (y : Air E A r) = y := eval_y ..

@[simp]
lemma map_algebraMap (a : A) :
    map f (algebraMap A (Air E A r) a) = algebraMap B _ (f a) :=
  eval_algebraMap ..

@[simp]
lemma map_smul_base (a : A) (s : Air E A r) :
    map f (a • s) = f a • map f s := by
  simp [Algebra.smul_def]

@[simp]
lemma map_poly (p : A[X]) :
    map f (algebraMap A[X] (Air E A r) p) = algebraMap B[X] _ (p.map f) := by
  have : ((map f).comp (algebraMap A[X] (Air E A r))) =
      (algebraMap B[X] _).comp (mapRingHom f) := by
    refine ringHom_ext ?_ ?_
    · intro a
      simp [algebraMap_C]
    · simpa only [x, RingHom.comp_apply, coe_mapRingHom, map_X] using
        map_x (E := E) (r := r) f
  exact DFunLike.congr_fun this p

@[simp] lemma re_map (s : Air E A r) : (map f s).re = s.re.map f := by
  conv_lhs => rw [← s.decomp]
  simp

@[simp] lemma im_map (s : Air E A r) : (map f s).im = s.im.map f := by
  conv_lhs => rw [← s.decomp]
  simp

lemma map_injective (hf : Function.Injective f) :
    Function.Injective (map (E := E) (r := r) f) := by
  intro s t h
  apply ext
  · exact Polynomial.map_injective f hf (by rw [← re_map, ← re_map, h])
  · exact Polynomial.map_injective f hf (by rw [← im_map, ← im_map, h])

lemma map_surjective (hf : Function.Surjective f) :
    Function.Surjective (map (E := E) (r := r) f) := by
  intro s
  obtain ⟨a, ha⟩ := Polynomial.map_surjective f hf s.re
  obtain ⟨b, hb⟩ := Polynomial.map_surjective f hf s.im
  exact ⟨mk a b, by apply ext <;> simp [ha, hb]⟩

@[simp] lemma map_id (s : Air E A r) : map (.id A) s = s := by
  apply ext <;> simp

lemma map_map (g : B →+* D) (s : Air E A r) :
    map g (map f s) = map (g.comp f) s := by
  apply ext <;> simp [Polynomial.map_map]
end Map

section Basis
open Module

def pairIndex : (ℕ ⊕ ℕ) ≃ (ℕ × Bool) where
  toFun := Sum.elim (fun i => (i, false)) (fun i => (i, true))
  invFun := fun (i, j) => if j then Sum.inr i else Sum.inl i
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with ⟨i, _|_⟩ <;> rfl

/-- Affine coordinates basis. -/
def basis : Basis (ℕ × Bool) A (Air E A r) :=
  (((basisMonomials A).prod (basisMonomials A)).map coords.symm).reindex pairIndex

lemma basis_apply (i : ℕ × Bool) : basis i = (x : Air E A r)^i.1 * y^i.2.toNat := by
  rw [basis, Basis.reindex_apply, Basis.map_apply, Basis.prod_apply]
  apply coords.injective
  rw [LinearEquiv.apply_symm_apply]
  rcases i with ⟨i, _|_⟩ <;> simp [pairIndex, ← C_mul_X_pow_eq_monomial]

lemma basis_repr_false (n : ℕ) : basis.repr s (n, false) = s.re.coeff n := by
  rw [basis, Basis.repr_reindex_apply, Basis.map_repr, LinearEquiv.trans_apply,
    show pairIndex.symm (n, false) = Sum.inl n from rfl, Basis.prod_repr_inl]; rfl

lemma basis_repr_true (n : ℕ) : basis.repr s (n, true) = s.im.coeff n := by
  rw [basis, Basis.repr_reindex_apply, Basis.map_repr, LinearEquiv.trans_apply,
    show pairIndex.symm (n, true) = Sum.inr n from rfl, Basis.prod_repr_inr]; rfl

lemma map_basis (f : A →+* B) (i : ℕ × Bool) :
    map f (basis i : Air E A r) = basis i := by
  simp [basis_apply]

lemma repr_map (f : A →+* B) (i : ℕ × Bool) :
    basis.repr (map f s) i = f (basis.repr s i) := by
  rcases i with ⟨i, _|_⟩ <;> simp [basis_repr_true, basis_repr_false]

@[elab_as_elim]
lemma mon_induction {P : Air E A r → Prop} (s : Air E A r)
    (mon : ∀ (n : ℕ) (j : Bool), P (x^n * y^j.toNat))
    (add : ∀ a b, P a → P b → P (a+b)) (smul : ∀ (a : A) b, P b → P (a • b)) : P s := by
  have hs : s ∈ Submodule.span A (Set.range basis) := by rw [Basis.span_eq]; trivial
  refine Submodule.span_induction (p := fun s _ => P s) ?_ ?_
    (fun a b _ _ => add a b) (fun a b _ => smul a b) hs
  · rintro _ ⟨⟨n,j⟩,rfl⟩
    rw [basis_apply]
    exact mon n j
  · simpa using smul 0 _ (mon 0 false)
end Basis

end Air
end OAI.NumberTheory.BSD.AG
