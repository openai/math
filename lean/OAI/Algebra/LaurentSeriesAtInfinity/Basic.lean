import Mathlib.Data.Int.Interval
import OAI.CategoryTheory.BigradedDG.Morita.BimoduleComposition

/-!
A ring of Laurent series with exponents bounded above. Multiplication is given by finite convolution
in each degree.
-/

namespace OAI.Algebra

noncomputable section

def LaurentSeriesAtInfinity.coeffSubmodule (A : Type) [AddCommGroup A] [Module ℂ A] :
    Submodule ℂ (ℤ → A) where
  carrier := {x | ∃ i : ℤ, ∀ ⦃j⦄, i < j → x j = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨i, hx⟩ ⟨j, hy⟩
    exact ⟨max i j, fun k h => by rw [Pi.add_apply, hx (by omega), hy (by omega), add_zero]⟩
  smul_mem' := by
    rintro c x ⟨i, h⟩
    exact ⟨i, fun k hk => by rw [Pi.smul_apply, h hk, smul_zero]⟩

def LaurentSeriesAtInfinity (A : Type) [AddCommGroup A] [Module ℂ A] : Type :=
  LaurentSeriesAtInfinity.coeffSubmodule A

namespace LaurentSeriesAtInfinity
section

variable {A B C D : Type} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  [AddCommGroup D] [Module ℂ D]
variable {i j : ℤ}

instance : AddCommGroup (LaurentSeriesAtInfinity A) :=
  inferInstanceAs (AddCommGroup (coeffSubmodule A))

instance : Module ℂ (LaurentSeriesAtInfinity A) := inferInstanceAs (Module ℂ (coeffSubmodule A))

def coeffFun (x : LaurentSeriesAtInfinity A) : ℤ → A := x.1

instance : CoeFun (LaurentSeriesAtInfinity A) (fun _ => ℤ → A) := ⟨coeffFun⟩

lemma ext {x y : LaurentSeriesAtInfinity A} (h : ∀ i, x i = y i) : x = y :=
  Subtype.ext (funext h)

lemma zero_eq (i) : (0 : LaurentSeriesAtInfinity A) i = 0 := rfl

lemma add_eq (x y : LaurentSeriesAtInfinity A) (i) : (x+y) i = x i + y i := rfl

lemma neg_eq (x : LaurentSeriesAtInfinity A) (i) : (-x) i = -x i := rfl

lemma sub_eq (x y : LaurentSeriesAtInfinity A) (i) : (x-y) i = x i - y i := rfl

lemma smul_eq (c : ℂ) (x : LaurentSeriesAtInfinity A) (i) : (c • x) i = c • x i := rfl

def coeff (i : ℤ) : LaurentSeriesAtInfinity A →ₗ[ℂ] A where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sum_eq {ι : Type*} (s : Finset ι) (f : ι → LaurentSeriesAtInfinity A) (i) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i :=
  map_sum (coeff i) f s

def Bound (x : LaurentSeriesAtInfinity A) (i : ℤ) : Prop :=
  ∀ ⦃k⦄, i < k → x k = 0

lemma bound (x : LaurentSeriesAtInfinity A) : ∃ i, x.Bound i := x.2

lemma Bound.weaken {x : LaurentSeriesAtInfinity A} (hx : x.Bound i) (h : i ≤ j) : x.Bound j :=
  fun _ hk => hx (h.trans_lt hk)

lemma bound_zero : (0 : LaurentSeriesAtInfinity A).Bound i := fun _ _ => rfl

lemma Bound.add {x y : LaurentSeriesAtInfinity A} (hx : x.Bound i) (hy : y.Bound i) :
    (x+y).Bound i :=
  fun k h => by rw [add_eq, hx h, hy h, add_zero]

lemma Bound.neg {x : LaurentSeriesAtInfinity A} (hx : x.Bound i) : (-x).Bound i :=
  fun k h => by rw [neg_eq, hx h, neg_zero]

lemma Bound.sub {x y : LaurentSeriesAtInfinity A} (hx : x.Bound i) (hy : y.Bound i) :
    (x-y).Bound i :=
  fun k h => by rw [sub_eq, hx h, hy h, sub_zero]

lemma Bound.smul {x : LaurentSeriesAtInfinity A} (hx : x.Bound i) (c : ℂ) : (c • x).Bound i :=
  fun k h => by rw [smul_eq, hx h, smul_zero]

def single (i : ℤ) : A →ₗ[ℂ] LaurentSeriesAtInfinity A where
  toFun x := ⟨fun k => if k = i then x else 0, i, fun k h => ite_eq_right h.ne'⟩
  map_add' x y := ext fun k => by erw [add_eq]; dsimp [coeffFun]; split <;> simp
  map_smul' c x := ext fun k => by erw [smul_eq]; dsimp [coeffFun]; split <;> simp

lemma single_eq (i) (x : A) (k) : single i x k = if k = i then x else 0 := rfl

lemma bound_single (i) (x : A) : (single i x).Bound i :=
  fun k h => by rw [single_eq, ite_eq_right h.ne']

lemma Bound.tail {x : LaurentSeriesAtInfinity A} (hx : x.Bound i) (k) :
    (x - ∑ j ∈ Finset.Ioc k i, single j (x j)).Bound k := by
  intro j hj
  simp only [sub_eq, sum_eq, single_eq, Finset.sum_ite_eq, Finset.mem_Ioc]
  split
  · simp
  · rw [hx (by omega), sub_zero]

structure BoundedShift (f : LaurentSeriesAtInfinity A → LaurentSeriesAtInfinity B) : Prop where
  add' (x y) : f (x+y) = f x + f y
  shift_bound : ∃ i, ∀ ⦃j x⦄, Bound x j → Bound (f x) (j+i)

namespace BoundedShift

lemma id : BoundedShift (fun x : LaurentSeriesAtInfinity A => x) :=
  ⟨fun _ _ => rfl, 0, fun _ _ hx => by simpa⟩

variable {f g : LaurentSeriesAtInfinity A → LaurentSeriesAtInfinity B}

lemma comp {g : LaurentSeriesAtInfinity B → LaurentSeriesAtInfinity C} (hg : BoundedShift g)
    (hf : BoundedShift f) :
    BoundedShift (fun x => g (f x)) := by
  obtain ⟨i, h⟩ := hf.shift_bound
  obtain ⟨j, k⟩ := hg.shift_bound
  exact ⟨fun x y => by rw [hf.add', hg.add'], i+j,
    fun _ _ hx => by rw [← add_assoc]; exact k (h hx)⟩

lemma add (hf : BoundedShift f) (hg : BoundedShift g) : BoundedShift (fun x => f x + g x) := by
  obtain ⟨i, h⟩ := hf.shift_bound
  obtain ⟨j, k⟩ := hg.shift_bound
  exact ⟨fun x y => by rw [hf.add', hg.add', add_add_add_comm], max i j,
    fun _ _ hx => ((h hx).weaken (by omega)).add ((k hx).weaken (by omega))⟩

lemma neg (hf : BoundedShift f) : BoundedShift (fun x => -f x) := by
  obtain ⟨i, h⟩ := hf.shift_bound
  exact ⟨fun x y => by rw [hf.add', neg_add], i, fun _ _ hx => (h hx).neg⟩

lemma sub (hf : BoundedShift f) (hg : BoundedShift g) : BoundedShift (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma zero_of_single (hf : BoundedShift f) (h : ∀ i a, f (single i a) = 0)
    (x : LaurentSeriesAtInfinity A) :
    f x = 0 := by
  let F : LaurentSeriesAtInfinity A →+ LaurentSeriesAtInfinity B :=
    ⟨⟨f, by simpa using (hf.add' 0 0).symm⟩, hf.add'⟩
  change F x = 0
  change ∀ i a, F (single i a) = 0 at h
  apply ext; intro k
  obtain ⟨i, q⟩ := hf.shift_bound
  obtain ⟨j, hx⟩ := x.bound
  have w : (F _).Bound _ := q (hx.tail (k-i-1))
  rw [map_sub, map_sum] at w
  simp only [h, Finset.sum_const_zero, sub_zero] at w
  exact w (by omega)

lemma eq_of_single (hf : BoundedShift f) (hg : BoundedShift g)
    (h : ∀ i a, f (single i a) = g (single i a)) (x : LaurentSeriesAtInfinity A) : f x = g x :=
  sub_eq_zero.mp ((hf.sub hg).zero_of_single (fun i a => sub_eq_zero.mpr (h i a)) x)

end BoundedShift

def diagonal (f : ℤ → A →ₗ[ℂ] B) : LaurentSeriesAtInfinity A →ₗ[ℂ] LaurentSeriesAtInfinity B where
  toFun x := ⟨fun i => f i (x i), by
    obtain ⟨i, hx⟩ := x.bound
    exact ⟨i, fun k h => by dsimp only; rw [hx h, map_zero]⟩⟩
  map_add' x y := ext fun k => map_add (f k) _ _
  map_smul' c x := ext fun k => map_smul (f k) _ _

lemma diagonal_eq (f : ℤ → A →ₗ[ℂ] B) (x) (k) : diagonal f x k = f k (x k) := rfl

lemma diagonal_single (f : ℤ → A →ₗ[ℂ] B) (i) (a) :
    diagonal f (single i a) = single i (f i a) :=
  ext fun k => by rw [diagonal_eq, single_eq, single_eq]; split <;> simp_all

lemma Bound.diagonal (f : ℤ → A →ₗ[ℂ] B) {x} (hx : Bound x i) : Bound (diagonal f x) i :=
  fun k h => by rw [diagonal_eq, hx h, map_zero]

def map (f : A →ₗ[ℂ] B) := diagonal (fun _ => f)

lemma map_eq (f : A →ₗ[ℂ] B) (x) (k) : map f x k = f (x k) := rfl

lemma map_single (f : A →ₗ[ℂ] B) (i) (a) :
    map f (single i a) = single i (f a) := diagonal_single _ _ _

lemma Bound.map (f : A →ₗ[ℂ] B) {x} (hx : Bound x i) : Bound (map f x) i :=
  hx.diagonal _

section

variable (f : A →ₗ[ℂ] B →ₗ[ℂ] C)

private def convolutionCoeff (x : LaurentSeriesAtInfinity A) (y : LaurentSeriesAtInfinity B)
    (k : ℤ) :=
  ∑ᶠ p, f (x p) (y (k-p))

private lemma finite_support_convolutionCoeff {x : LaurentSeriesAtInfinity A}
    {y : LaurentSeriesAtInfinity B} (hx : Bound x i) (hy : Bound y j) (k) :
    convolutionCoeff f x y k = ∑ p ∈ Finset.Icc (k-j) i, f (x p) (y (k-p)) := by
  apply finsum_eq_sum_of_support_subset
  intro p hp
  change f (x p) (y (k-p)) ≠ 0 at hp
  rw [Finset.mem_coe, Finset.mem_Icc]
  constructor
  · by_contra h; rw [hy (by omega), map_zero] at hp; contradiction
  · by_contra h; rw [hx (by omega), map_zero, LinearMap.zero_apply] at hp; contradiction

private lemma convolutionCoeff_eq_zero {x : LaurentSeriesAtInfinity A}
    {y : LaurentSeriesAtInfinity B} (hx : Bound x i) (hy : Bound y j) (k)
    (h : i+j < k) : convolutionCoeff f x y k = 0 := by
  rw [finite_support_convolutionCoeff f hx hy, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

lemma bound_pair (x y : LaurentSeriesAtInfinity A) : ∃ i, x.Bound i ∧ y.Bound i :=
  let ⟨i, hx⟩ := x.bound
  let ⟨j, hy⟩ := y.bound
  ⟨max i j, hx.weaken (le_max_left ..), hy.weaken (le_max_right ..)⟩

def convolution :
    LaurentSeriesAtInfinity A →ₗ[ℂ] LaurentSeriesAtInfinity B →ₗ[ℂ] LaurentSeriesAtInfinity C :=
  LinearMap.mk₂ ℂ (fun x y => ⟨convolutionCoeff f x y, by
    obtain ⟨i, hx⟩ := x.bound
    obtain ⟨j, hy⟩ := y.bound
    exact ⟨i+j, convolutionCoeff_eq_zero f hx hy⟩⟩)
  (by
    intros x x' y; apply ext; intro k
    obtain ⟨i, hx, hx'⟩ := bound_pair x x'
    obtain ⟨j, hy⟩ := y.bound
    erw [add_eq]; dsimp [coeffFun]
    rw [finite_support_convolutionCoeff f (hx.add hx') hy, finite_support_convolutionCoeff f hx hy,
        finite_support_convolutionCoeff f hx' hy]
    simp [add_eq, Finset.sum_add_distrib])
  (by
    intros c x y; apply ext; intro k
    obtain ⟨i, hx⟩ := x.bound
    obtain ⟨j, hy⟩ := y.bound
    erw [smul_eq]; dsimp [coeffFun]
    rw [finite_support_convolutionCoeff f (hx.smul _) hy, finite_support_convolutionCoeff f hx hy]
    simp [smul_eq, Finset.smul_sum])
  (by
    intros x y y'; apply ext; intro k
    obtain ⟨i, hx⟩ := x.bound
    obtain ⟨j, hy, hy'⟩ := bound_pair y y'
    erw [add_eq]; dsimp [coeffFun]
    rw [finite_support_convolutionCoeff f hx (hy.add hy'), finite_support_convolutionCoeff f hx hy,
        finite_support_convolutionCoeff f hx hy']
    simp [add_eq, Finset.sum_add_distrib])
  (by
    intros c x y; apply ext; intro k
    obtain ⟨i, hx⟩ := x.bound
    obtain ⟨j, hy⟩ := y.bound
    erw [smul_eq]; dsimp [coeffFun]
    rw [finite_support_convolutionCoeff f hx (hy.smul _), finite_support_convolutionCoeff f hx hy]
    simp [smul_eq, Finset.smul_sum])

lemma convolution_eq (x : LaurentSeriesAtInfinity A) (y : LaurentSeriesAtInfinity B) (k) :
    convolution f x y k = ∑ᶠ p, f (x p) (y (k-p)) := rfl

lemma Bound.convolution_eq {x : LaurentSeriesAtInfinity A} {y : LaurentSeriesAtInfinity B}
    (hx : Bound x i) (hy : Bound y j) (k) :
    convolution f x y k = ∑ p ∈ Finset.Icc (k-j) i, f (x p) (y (k-p)) :=
      finite_support_convolutionCoeff f hx hy k

lemma Bound.convolution_add {x : LaurentSeriesAtInfinity A} {y : LaurentSeriesAtInfinity B}
    (hx : Bound x i) (hy : Bound y j) :
    convolution f x y (i+j) = f (x i) (y j) := by
  rw [Bound.convolution_eq f hx hy]
  simp

lemma Bound.convolution {x : LaurentSeriesAtInfinity A} {y : LaurentSeriesAtInfinity B}
    (hx : Bound x i) (hy : Bound y j) :
    Bound (convolution f x y) (i+j) := convolutionCoeff_eq_zero f hx hy

lemma single_convolution (i) (a : A) (y : LaurentSeriesAtInfinity B) (k) :
    convolution f (single i a) y k = f a (y (k-i)) := by
  rw [convolution_eq, finsum_eq_single _ i]
  · rw [single_eq, ite_eq_left rfl]
  · intro j h
    rw [single_eq, ite_eq_right h, map_zero]; rfl

lemma convolution_single (x : LaurentSeriesAtInfinity A) (j) (b : B) (k) :
    convolution f x (single j b) k = f (x (k-j)) b := by
  rw [convolution_eq, finsum_eq_single _ (k-j)]
  · rw [single_eq, ite_eq_left (by omega)]
  · intro i h
    rw [single_eq, ite_eq_right (by omega), map_zero]

lemma single_convolution_single (i) (a : A) (j) (b : B) :
    convolution f (single i a) (single j b) = single (i+j) (f a b) := by
  apply ext; intro k
  rw [single_convolution, single_eq, single_eq]; simp only [show k-i = j ↔ k = i+j by omega]
  split <;> simp

lemma BoundedShift.convolution₁ {g : LaurentSeriesAtInfinity D → LaurentSeriesAtInfinity A}
    (hg : BoundedShift g) (y) :
    BoundedShift (fun x => convolution f (g x) y) := by
  refine BoundedShift.comp (g := fun x => convolution f x y) ⟨?_, ?_⟩ hg
  · simp
  · obtain ⟨i, hy⟩ := bound y
    exact ⟨i, fun _ _ hx => Bound.convolution _ hx hy⟩

lemma BoundedShift.convolution₂ {g : LaurentSeriesAtInfinity D → LaurentSeriesAtInfinity B}
    (hg : BoundedShift g) (x) :
    BoundedShift (fun y => convolution f x (g y)) := by
  refine BoundedShift.comp (g := convolution f x) ⟨map_add _, ?_⟩ hg
  obtain ⟨i, hx⟩ := bound x
  exact ⟨i, fun _ _ hy => by rw [add_comm]; exact Bound.convolution _ hx hy⟩

end

lemma convolution_flip (f : A →ₗ[ℂ] B →ₗ[ℂ] C) (x y) :
    convolution f.flip y x = convolution f x y := by
  refine BoundedShift.eq_of_single (BoundedShift.id.convolution₂ _ _)
    (BoundedShift.id.convolution₁ _ _) ?_ x
  intro i a; apply ext; intro k
  rw [convolution_single, single_convolution]; rfl

lemma convolution_assoc {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {f : A →ₗ[ℂ] B →ₗ[ℂ] E} {g : E →ₗ[ℂ] C →ₗ[ℂ] D}
    {h : B →ₗ[ℂ] C →ₗ[ℂ] F} {k : A →ₗ[ℂ] F →ₗ[ℂ] D}
    (e : ∀ a b c, g (f a b) c = k a (h b c))
    (x y z) :
    convolution g (convolution f x y) z = convolution k x (convolution h y z) := by
  refine BoundedShift.eq_of_single ((BoundedShift.id.convolution₁ f y).convolution₁ _ _)
    (BoundedShift.id.convolution₁ _ _) ?_ x
  intro i a
  refine BoundedShift.eq_of_single ((BoundedShift.id.convolution₂ _ _).convolution₁ _ _)
    ((BoundedShift.id.convolution₁ _ _).convolution₂ _ _) ?_ y
  intro j b
  apply ext; intro d
  rw [single_convolution_single, single_convolution, single_convolution, single_convolution, e,
      sub_add_eq_sub_sub]

end

variable {A B : Type} [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B] {i j : ℤ}

instance : Mul (LaurentSeriesAtInfinity A) := ⟨fun x y => convolution (LinearMap.mul ℂ A) x y⟩

instance : One (LaurentSeriesAtInfinity A) := ⟨single 0 1⟩

lemma mul_def (x y : LaurentSeriesAtInfinity A) :
    x * y = convolution (LinearMap.mul ℂ A) x y := rfl

lemma mul_eq (x y : LaurentSeriesAtInfinity A) (k) :
    (x * y) k = ∑ᶠ p, x p * y (k-p) := rfl

lemma Bound.mul_eq {x y : LaurentSeriesAtInfinity A} (hx : x.Bound i) (hy : y.Bound j) (k) :
    (x * y) k = ∑ p ∈ Finset.Icc (k-j) i, x p * y (k-p) := Bound.convolution_eq _ hx hy k

lemma Bound.mul_add {x y : LaurentSeriesAtInfinity A} (hx : x.Bound i) (hy : y.Bound j) :
    (x*y) (i+j) = x i * y j := Bound.convolution_add _ hx hy

lemma Bound.mul {x y : LaurentSeriesAtInfinity A} (hx : x.Bound i) (hy : y.Bound j) :
    Bound (x*y) (i+j) := Bound.convolution _ hx hy

lemma one_def : (1 : LaurentSeriesAtInfinity A) = single 0 1 := rfl

lemma one_eq (k) : (1 : LaurentSeriesAtInfinity A) k = if k = 0 then 1 else 0 := rfl

lemma single_mul (i) (a : A) (y : LaurentSeriesAtInfinity A) (k) :
    (single i a * y) k = a * y (k-i) := single_convolution _ _ _ _ _

lemma mul_single (x : LaurentSeriesAtInfinity A) (j b k) :
    (x * single j b) k = x (k-j) * b := convolution_single _ _ _ _ _

lemma single_mul_single (i) (a : A) (j b) :
    single i a * single j b = single (i+j) (a*b) := single_convolution_single _ _ _ _ _

lemma commute {x y : LaurentSeriesAtInfinity A} (h : ∀ i j, x i * y j = y j * x i) :
    x * y = y * x := by
  rw [mul_def y, ← convolution_flip]
  apply ext; intro k; rw [mul_eq, convolution_eq]
  simp [h]

instance : Ring (LaurentSeriesAtInfinity A) where
  __ := (inferInstance : AddCommGroup (LaurentSeriesAtInfinity A))
  left_distrib := by simp [mul_def]
  right_distrib := by simp [mul_def]
  zero_mul := by simp [mul_def]
  mul_zero := by simp [mul_def]
  mul_assoc := convolution_assoc (fun _ _ _ => mul_assoc ..)
  one_mul x := ext fun k => by rw [one_def, single_mul, one_mul, sub_zero]
  mul_one x := ext fun k => by rw [one_def, mul_single, mul_one, sub_zero]

instance : Algebra ℂ (LaurentSeriesAtInfinity A) :=
  Algebra.ofModule (by simp [mul_def]) (by simp [mul_def])

instance {K : Type} [CommRing K] [_root_.Algebra ℂ K] : CommRing (LaurentSeriesAtInfinity K) where
  __ := (inferInstance : Ring (LaurentSeriesAtInfinity K))
  mul_comm _ _ := commute (fun _ _ => mul_comm ..)

def const : A →ₐ[ℂ] LaurentSeriesAtInfinity A :=
  AlgHom.ofLinearMap (single 0) rfl fun a b => by rw [single_mul_single, add_zero]

lemma const_eq (a : A) (k) : const a k = if k = 0 then a else 0 := rfl

lemma bound_const (a : A) : Bound (const a) 0 := bound_single _ _

def mapAlg (f : A →ₐ[ℂ] B) : LaurentSeriesAtInfinity A →ₐ[ℂ] LaurentSeriesAtInfinity B :=
  AlgHom.ofLinearMap (map f.toLinearMap)
    (by rw [one_def, map_single, AlgHom.toLinearMap_apply, map_one, one_def])
    fun x y => by
      obtain ⟨i, hx⟩ := x.bound
      obtain ⟨j, hy⟩ := y.bound
      apply ext; intro k
      rw [map_eq, Bound.mul_eq hx hy, Bound.mul_eq (hx.map _) (hy.map _)]
      simp [map_eq]

lemma mapAlg_eq (f : A →ₐ[ℂ] B) (x) (i) : mapAlg f x i = f (x i) := rfl

lemma mapAlg_single (f : A →ₐ[ℂ] B) (i) (a) :
    mapAlg f (single i a) = single i (f a) := map_single _ _ _

lemma mapAlg_injective (f : A →ₐ[ℂ] B) (hf : Function.Injective f) :
    Function.Injective (mapAlg f) := by
  intro x y h
  exact ext fun i => hf (congrArg (fun z : LaurentSeriesAtInfinity B => z i) h)

lemma mem_range_mapAlg (f : A →ₐ[ℂ] B) (x : LaurentSeriesAtInfinity B) :
    x ∈ (mapAlg f).range ↔ ∀ i, x i ∈ f.range := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, rfl⟩
  intro h
  choose y hy using h
  obtain ⟨i, hx⟩ := x.bound
  refine ⟨⟨(fun k => if i < k then 0 else y k), i, fun k h => ite_eq_left h⟩, ext fun k => ?_⟩
  change f (if i < k then 0 else y k) = x k
  split
  next h => rw [map_zero, hx h]
  exact hy _

end LaurentSeriesAtInfinity

end

end OAI.Algebra
