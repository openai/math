import OAI.CategoryTheory.GroupoidCoefficients.ShuffleCoproduct

/-!
The coproduct gives shuffle characters a convolution group law that is functorial in the graded
space and target algebra.
-/

/-! Convolution on the shuffle algebra and the group of characters. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct
open _root_.CategoryTheory

open OAI.RepresentationTheory.Graded OAI.Algebra.BigradedComplex SuperAlgebra

variable {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (L : Grading ℂ U) (M : Grading ℂ V) (N : Grading ℂ W)

namespace Shuffle

section Convolution
variable {R S : Type} [Ring R] [_root_.Algebra ℂ R] [Ring S] [_root_.Algebra ℂ S]

irreducible_def tensorEvaluate :
    (shuffle L →ₗ[ℂ] R) →ₗ[ℂ] (shuffle L →ₗ[ℂ] R) →ₗ[ℂ] shuffle L ⊗[ℂ] shuffle L →ₗ[ℂ] R :=
  (TensorProduct.mapBilinear (RingHom.id ℂ) (shuffle L) (shuffle L) R R).compr₂
    (LinearMap.llcomp ℂ _ _ R (TensorProduct.lift (LinearMap.mul ℂ R)))

theorem tensorEvaluate_tmul (f g : shuffle L →ₗ[ℂ] R) (x y) :
    tensorEvaluate L f g (x ⊗ₜ[ℂ] y) = f x * g y := by
  rw [tensorEvaluate]
  rfl

def convolution : (shuffle L →ₗ[ℂ] R) →ₗ[ℂ] (shuffle L →ₗ[ℂ] R) →ₗ[ℂ] (shuffle L →ₗ[ℂ] R) :=
  (tensorEvaluate L).compr₂ ((delta L).lcomp ℂ R)

def convolutionUnit (R : Type) [Ring R] [Algebra ℂ R] : shuffle L →ₗ[ℂ] R :=
  (aug L).lin.smulRight 1

theorem convolutionUnit_apply (x : shuffle L) : convolutionUnit L R x = aug L x • 1 := rfl

theorem convolutionUnit_one : convolutionUnit L R 1 = 1 := by
  rw [convolutionUnit_apply, map_one, one_smul]

theorem convolutionUnit_cons (u x) : convolutionUnit L R (cons L u x) = 0 := by
  rw [convolutionUnit_apply, aug_cons, zero_smul]

variable (f g k : shuffle L →ₗ[ℂ] R)

theorem convolution_apply (x) :
    convolution L f g x = tensorEvaluate L f g (delta L x) := rfl

theorem convolution_one : convolution L f g 1 = f 1 * g 1 := by
  rw [convolution_apply, delta_one, tensorEvaluate_tmul]

theorem convolution_cons (u x) :
    convolution L f g (cons L u x) =
      f 1 * g (cons L u x) + convolution L (f ∘ₗ cons L u) g x := by
  rw [convolution_apply, delta_cons, map_add, tensorEvaluate_tmul, convolution_apply]
  congr 1
  generalize delta L x = t
  induction t <;> simp [*, tensorEvaluate_tmul]

theorem convolution_letter (u) :
    convolution L f g (letter L u) = f 1 * g (letter L u) + f (letter L u) * g 1 := by
  rw [convolution_apply, delta_letter, map_add, tensorEvaluate_tmul, tensorEvaluate_tmul]

theorem convolution_cons' (u) :
    convolution L f g ∘ₗ cons L u =
      LinearMap.mul ℂ R (f 1) ∘ₗ (g ∘ₗ cons L u) +
        convolution L (f ∘ₗ cons L u) g :=
  LinearMap.ext (convolution_cons L f g u)

theorem convolution_left_mul (r : R) :
    convolution L (LinearMap.mul ℂ R r ∘ₗ f) g =
      LinearMap.mul ℂ R r ∘ₗ convolution L f g := by
  apply LinearMap.ext
  intro x
  rw [convolution_apply, LinearMap.comp_apply, convolution_apply]
  generalize delta L x = t
  induction t <;> simp [*, tensorEvaluate_tmul, mul_assoc, mul_add]

theorem convolution_assoc :
    convolution L (convolution L f g) k = convolution L f (convolution L g k) := by
  apply LinearMap.ext
  intro x
  induction x using induction L generalizing f with
  | one => rw [convolution_one, convolution_one, convolution_one, convolution_one, mul_assoc]
  | add => simp [*]
  | smul => simp [*]
  | cons u x ih =>
    rw [convolution_cons, convolution_one, convolution_cons', map_add (convolution L),
      LinearMap.add_apply, LinearMap.add_apply,
      convolution_left_mul, ih,
      convolution_cons, convolution_cons, mul_assoc, mul_add, add_assoc]
    rfl

theorem convolution_unit_left : convolution L (convolutionUnit L R) f = f := by
  apply LinearMap.ext
  intro x
  induction x using induction L with
  | one => rw [convolution_one, convolutionUnit_one, one_mul]
  | add => simp [*]
  | smul => simp [*]
  | cons u =>
    have e : convolutionUnit L R ∘ₗ cons L u = 0 := LinearMap.ext (convolutionUnit_cons L u)
    simp [convolution_cons, convolutionUnit_one, e]

theorem convolution_unit_right : convolution L f (convolutionUnit L R) = f := by
  apply LinearMap.ext
  intro x
  induction x using induction L generalizing f with
  | one => rw [convolution_one, convolutionUnit_one, mul_one]
  | add => simp [*]
  | smul => simp [*]
  | cons _ _ ih => rw [convolution_cons, convolutionUnit_cons, mul_zero, zero_add, ih, LinearMap.comp_apply]

theorem convolution_eq_zero (h : ∀ x y, f x * g y = 0) : convolution L f g = 0 := by
  apply LinearMap.ext
  intro x
  rw [convolution_apply, LinearMap.zero_apply]
  generalize delta L x = t
  induction t <;> simp [*, tensorEvaluate_tmul]

theorem convolution_post (r : R →ₗ[ℂ] S) (hr : ∀ x y, r (x*y) = r x * r y) :
    r ∘ₗ convolution L f g = convolution L (r ∘ₗ f) (r ∘ₗ g) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, convolution_apply, convolution_apply]
  generalize delta L x = t
  induction t <;> simp [*, tensorEvaluate_tmul]

theorem poly_convolution {X : Type} {O : RepresentationTheory.Algebraic.CoordinateRing X}
    {f g : X → shuffle L →ₗ[ℂ] R}
    (hf : ∀ s, RepresentationTheory.Algebraic.IsPolynomial O (fun x => f x s))
    (hg : ∀ s, RepresentationTheory.Algebraic.IsPolynomial O (fun x => g x s))
    (s) : RepresentationTheory.Algebraic.IsPolynomial O (fun x => convolution L (f x) (g x) s) := by
  simp only [convolution_apply]
  generalize delta L s = t
  induction t with
  | add _ _ ih ih' => simp only [map_add]; exact ih.add ih'
  | tmul => simp only [tensorEvaluate_tmul]; exact (hf _).mul (hg _)

attribute [scoped simp] convolution_one convolutionUnit_one convolutionUnit_cons
  convolution_unit_left convolution_unit_right

end Convolution

namespace Split

private inductive EventuallyZero (f : U →ₗ[ℂ] U) : U → Prop
  | zero : EventuallyZero f 0
  | succ {x} : EventuallyZero f (f x) → EventuallyZero f x

variable {f : U →ₗ[ℂ] U} {x y : U}

private theorem EventuallyZero.step (h : EventuallyZero f x) : EventuallyZero f (f x) := by
  cases h with
  | zero => rw [map_zero]; exact .zero
  | succ h => exact h

private theorem EventuallyZero.add (h : EventuallyZero f x) (k : EventuallyZero f y) :
    EventuallyZero f (x+y) := by
  induction h generalizing y with
  | zero => rw [zero_add]; exact k
  | succ _ ih =>
    apply EventuallyZero.succ
    rw [map_add]
    exact ih k.step

private theorem EventuallyZero.smul (c : ℂ) (h : EventuallyZero f x) :
    EventuallyZero f (c • x) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | succ _ ih => apply EventuallyZero.succ; rw [map_smul]; exact ih

private theorem eventuallyZero_bijective (f : U →ₗ[ℂ] U)
    (d : ∀ x, EventuallyZero (LinearMap.id - f) x) :
    Function.Bijective f := by
  constructor
  · refine (injective_iff_map_eq_zero f).mpr ?_
    intro x hx
    induction d x with
    | zero => rfl
    | succ _ ih =>
      rw [LinearMap.sub_apply, hx, sub_zero, LinearMap.id_apply] at ih
      exact ih hx
  intro x
  induction d x with
  | zero => exact ⟨0, map_zero f⟩
  | @succ x _ ih =>
    obtain ⟨t, e⟩ := ih
    exact ⟨t+x, by rw [map_add, e, LinearMap.sub_apply, LinearMap.id_apply, sub_add_cancel]⟩

local notation "S" => shuffle L

def shear : P L ⟶ P L := pair (comul L) (right S S)

theorem shear_tmul (x y : S) :
    shear L (tmul S S x y) = comul L x * right S S y :=
  SuperAlgebra.pair_tmul ..

private theorem onLeft_mul_right (u : U) (t : P L) (y : S) :
    onLeft (cons L u) t * right S S y =
      onLeft (cons L u) (t * right S S y) := by
  have aux (a b : S) : tmul S S a b * right S S y = tmul S S a (b*y) := by
    rw [← left_right, mul_assoc, ← map_mul, left_right]
  induction t using signedTensor_induction with
  | zero => simp
  | add => simp [*, add_mul]
  | tmul => rw [onLeft_tmul, aux, aux, onLeft_tmul]

private theorem shear_onLeft (u : U) (t : P L) :
    shear L (onLeft (cons L u) t) =
      right S S (pair (𝟙 S) (𝟙 S) (onLeft (cons L u) t)) +
      onLeft (cons L u) (shear L t) := by
  induction t using signedTensor_induction with
  | zero => simp
  | add => simp only [map_add, *]; abel
  | tmul =>
    rw [onLeft_tmul, shear_tmul, comul_cons, add_mul, SuperAlgebra.pair_tmul, id_apply, id_apply,
      map_mul, shear_tmul, onLeft_mul_right]

private abbrev gap : P L →ₗ[ℂ] P L := LinearMap.id - (shear L).lin

private theorem gap_apply (t) : gap L t = t - shear L t := rfl

private theorem eventuallyZero_right (x) : EventuallyZero (gap L) (right S S x) := by
  apply EventuallyZero.succ
  rw [gap_apply, shear, pair_right, sub_self]
  exact .zero

private theorem eventuallyZero_onLeft (u : U) {t} (h : EventuallyZero (gap L) t) :
    EventuallyZero (gap L) (onLeft (cons L u) t) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | @succ t _ ih =>
    apply EventuallyZero.succ
    have e : gap L (onLeft (cons L u) t) =
        onLeft (cons L u) (gap L t) +
          right S S (- pair (𝟙 S) (𝟙 S) (onLeft (cons L u) t)) := by
      rw [gap_apply, shear_onLeft, gap_apply, map_sub, map_neg]
      abel
    rw [e]
    exact ih.add (eventuallyZero_right ..)

theorem shear_bijective : Function.Bijective (shear L) := by
  refine eventuallyZero_bijective (shear L).lin fun t => ?_
  induction t using signedTensor_induction with
  | zero => exact .zero
  | add _ _ ih ih' => exact ih.add ih'
  | tmul x y =>
    induction x using induction L with
    | one => exact eventuallyZero_right L y
    | cons u x ih =>
      rw [← onLeft_tmul]
      exact eventuallyZero_onLeft L u ih
    | add _ _ ih ih' =>
      rw [map_add, LinearMap.add_apply]
      exact ih.add ih'
    | smul _ _ ih =>
      rw [map_smul, LinearMap.smul_apply]
      exact EventuallyZero.smul _ ih

def iso : P L ≅ P L := isoOfBijective (shear L) (shear_bijective L)

def secondFactor : P L ⟶ S :=
  (iso L).inv ≫ pair (aug L ≫ (shuffle L).scalar) (𝟙 S)

theorem shear_undo :
    shear L ≫ secondFactor L = pair (aug L ≫ (shuffle L).scalar) (𝟙 S) := by
  unfold secondFactor
  change (iso L).hom ≫ _ = _
  rw [Iso.hom_inv_id_assoc]

end Split

/-- The antipode. -/
def antipode : shuffle L ⟶ shuffle L :=
  left _ _ ≫ Split.secondFactor L

theorem antipode_comul :
    comul L ≫ pair (antipode L) (𝟙 _) = aug L ≫ (shuffle L).scalar := by
  have e := Split.shear_undo L
  rw [Split.shear, pair_comp] at e
  have r : right _ _ ≫ Split.secondFactor L = 𝟙 _ := by
    simpa only [right_pair] using congrArg (right _ _ ≫ ·) e
  have p : pair (antipode L) (𝟙 _) = Split.secondFactor L :=
    signedTensor_ext (left_pair ..) ((right_pair ..).trans r.symm)
  rw [p]
  simpa only [left_pair] using congrArg (left _ _ ≫ ·) e

/-- Characters on shuffle with values in A. -/
def Point (A : SuperAlgebra) := shuffle L ⟶ A

variable {A B C : SuperAlgebra}

section
variable {L}

def Point.hom (p : Point L A) : shuffle L ⟶ A := p

def point (f : shuffle L ⟶ A) : Point L A := f

theorem hom_point (f : shuffle L ⟶ A) : (point f).hom = f := rfl

theorem point_hom (p : Point L A) : point p.hom = p := rfl

theorem Point.ext {p q : Point L A} (h : p.hom = q.hom) : p = q := h

theorem Point.ext_apply {p q : Point L A}
    (h : ∀ x, p.hom x = q.hom x) : p = q :=
  SuperAlgebra.Hom.ext h

theorem Point.ext_lin {p q : Point L A}
    (h : p.hom.lin = q.hom.lin) : p = q := by
  refine Point.ext_apply fun x => ?_
  rw [←Hom.lin_apply, ←Hom.lin_apply, h]

instance : Mul (Point L A) where
  mul p q := point (comul L ≫ pair p.hom q.hom)

instance : One (Point L A) where
  one := point (aug L ≫ A.scalar)

instance : Inv (Point L A) where
  inv p := point (antipode L ≫ p.hom)

variable (p q : Point L A)

theorem hom_mul :
    (p * q).hom = comul L ≫ pair p.hom q.hom := rfl

theorem hom_one :
    (1 : Point L A).hom = aug L ≫ A.scalar := rfl

theorem hom_inv :
    (p⁻¹).hom = antipode L ≫ p.hom := rfl

theorem lin_mul :
    (p * q).hom.lin = convolution L p.hom.lin q.hom.lin := by
  apply LinearMap.ext
  intro x
  rw [hom_mul, Hom.lin_apply, comp_apply, convolution_apply, ← toTensor_comul]
  generalize comul L x = t
  induction t using signedTensor_induction <;> simp [*, SuperAlgebra.pair_tmul, toTensor_tmul, tensorEvaluate_tmul]

theorem one_apply (x : shuffle L) :
    (1 : Point L A).hom x = aug L x • 1 := by
  rw [hom_one, comp_apply, scalar_apply, Algebra.smul_def, mul_one]

theorem lin_one : (1 : Point L A).hom.lin = convolutionUnit L A :=
  LinearMap.ext one_apply

theorem mul_apply (x : shuffle L) :
    (p * q).hom x = convolution L p.hom.lin q.hom.lin x := by
  rw [← Hom.lin_apply, lin_mul]

instance : Group (Point L A) where
  mul_assoc p q r := Point.ext_lin (by simp only [lin_mul, convolution_assoc])
  one_mul p := Point.ext_lin (by rw [lin_mul, lin_one, convolution_unit_left])
  mul_one p := Point.ext_lin (by rw [lin_mul, lin_one, convolution_unit_right])
  inv_mul_cancel p := Point.ext (by
    have e := congrArg (· ≫ p.hom) (antipode_comul L)
    rw [Category.assoc, pair_comp, Category.id_comp, Category.assoc,
      base_unique ((shuffle L).scalar ≫ p.hom)] at e
    rw [hom_mul, hom_inv, hom_one]
    exact e)

theorem mul_letter (u) :
    (p * q).hom (letter L u) = p.hom (letter L u) + q.hom (letter L u) := by
  rw [mul_apply, convolution_letter]
  simp [add_comm]

theorem one_cons (u x) :
    (1 : Point L A).hom (cons L u x) = 0 := by
  rw [one_apply, aug_cons, zero_smul]

theorem one_letter (u) :
    (1 : Point L A).hom (letter L u) = 0 :=
  one_cons u 1

theorem inv_letter (u) :
    (p⁻¹).hom (letter L u) = - p.hom (letter L u) :=
  eq_neg_of_add_eq_zero_left (by rw [← mul_letter, inv_mul_cancel, one_letter])

end

attribute [scoped ext] Point.ext
attribute [scoped simp] hom_point point_hom mul_letter inv_letter one_cons one_letter

/-- Postcomposition of points. -/
def post (f : A ⟶ B) : Point L A →* Point L B where
  toFun p := point (p.hom ≫ f)
  map_one' := Point.ext (by rw [hom_point, hom_one, hom_one, Category.assoc,
    base_unique (A.scalar ≫ f)])
  map_mul' p q := Point.ext (by rw [hom_point, hom_mul, hom_mul, hom_point,
    hom_point, Category.assoc, pair_comp])

/-- Precomposition via an even map on letters. -/
def pre (f : U →ₗ[ℂ] V) (hf : PreservesParity L M f) :
    Point M A →* Point L A where
  toFun p := point (map L M f hf ≫ p.hom)
  map_one' := Point.ext (by rw [hom_point, hom_one, hom_one, ←Category.assoc, map_aug])
  map_mul' p q := Point.ext (by rw [hom_point, hom_mul, hom_mul, hom_point,
    hom_point, ←Category.assoc, map_comul, Category.assoc, signedTensorMap_pair])

theorem hom_post (f : A ⟶ B) (p) :
    (post L f p).hom = p.hom ≫ f := rfl

theorem post_id (p : Point L A) :
    post L (𝟙 _) p = p := rfl

theorem post_comp (f : A ⟶ B) (g : B ⟶ C) (p) :
    post L (f ≫ g) p = post L g (post L f p) := rfl

section
variable (f : U →ₗ[ℂ] V) (hf : PreservesParity L M f)

theorem hom_pre (p : Point M A) :
    (pre L M f hf p).hom = map L M f hf ≫ p.hom := rfl

theorem pre_id (p : Point L A) :
    pre L L .id (.id _) p = p :=
  Point.ext (by rw [hom_pre, map_id, Category.id_comp])

theorem pre_comp (g : V →ₗ[ℂ] W) (hg : PreservesParity M N g) (p : Point N A) :
    pre L N (g ∘ₗ f) (hg.comp hf) p =
      pre L M f hf (pre M N g hg p) :=
  Point.ext (by rw [hom_pre, hom_pre, hom_pre, map_comp _ M _ f hf g hg, Category.assoc])

theorem post_pre (g : A ⟶ B) (p) :
    post L g (pre L M f hf p) = pre L M f hf (post M g p) := rfl

end

attribute [scoped simp] post_id pre_id

variable {X : Type} {L M}

/-- A polynomial family of points. -/
def Family (O : RepresentationTheory.Algebraic.CoordinateRing X) (p : X → Point L A) : Prop :=
  ∀ s, RepresentationTheory.Algebraic.IsPolynomial O (fun x => (p x).hom s)

namespace Family
variable {O : RepresentationTheory.Algebraic.CoordinateRing X}

theorem const (p : Point L A) : Family O (fun _ => p) :=
  fun _ => RepresentationTheory.Algebraic.IsPolynomial.const _

theorem app {p : X → Point L A} {s : X → shuffle L}
    (hp : Family O p) (hs : RepresentationTheory.Algebraic.IsPolynomial O s) :
    RepresentationTheory.Algebraic.IsPolynomial O (fun x => (p x).hom (s x)) :=
  hs.app (l := fun x => (p x).hom.lin) hp

theorem mul {p q : X → Point L A}
    (hp : Family O p) (hq : Family O q) :
    Family O (fun x => p x * q x) := by
  intro s
  simp only [mul_apply]
  exact poly_convolution L (f := fun x => (p x).hom.lin) (g := fun x => (q x).hom.lin) hp hq s

theorem inv {p : X → Point L A} (hp : Family O p) :
    Family O (fun x => (p x)⁻¹) :=
  fun s => hp (antipode L s)

theorem post {p : X → Point L A} {f : X → (A ⟶ B)}
    (hp : Family O p) (hf : ∀ a, RepresentationTheory.Algebraic.IsPolynomial O (fun x => f x a)) :
    Family O (fun x => Shuffle.post L (f x) (p x)) :=
  fun s => (hp s).app (l := fun x => (f x).lin) hf

theorem pre {p : X → Point M A} {f : X → U →ₗ[ℂ] V}
    (hp : Family O p) (hf : ∀ u, RepresentationTheory.Algebraic.IsPolynomial O (fun x => f x u))
    (e : ∀ x, PreservesParity L M (f x)) :
    Family O (fun x => Shuffle.pre L M (f x) (e x) (p x)) :=
  fun s => hp.app (poly_map L M f e hf s)

end Family

end Shuffle

end

end OAI.CategoryTheory.GroupoidCoefficients
