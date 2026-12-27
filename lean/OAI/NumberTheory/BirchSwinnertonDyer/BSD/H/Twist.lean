module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.WittDepth
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Scalar extension by the integer ring
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField
open scoped TensorProduct

abbrev Twist (R K : Type*) [CommRing R] [Field K] :=
  R ⊗[ℤ] 𝓞 K

namespace Twist

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]

def inc (R : Type*) [CommRing R] : 𝓞 K →+* Twist R K :=
  Algebra.TensorProduct.includeRight.toRingHom

lemma inc_eq (x : 𝓞 K) : inc R x = 1 ⊗ₜ[ℤ] x := rfl

lemma left_eq (r : R) : algebraMap R (Twist R K) r = r ⊗ₜ[ℤ] 1 := rfl

lemma smul_inc (r : R) (x : 𝓞 K) : r • inc R x = r ⊗ₜ[ℤ] x := by
  simp [inc_eq, TensorProduct.smul_tmul']

@[elab_as_elim]
lemma induction {motive : Twist R K → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (simple : ∀ (r : R) (x : 𝓞 K), motive (r • inc R x)) (z : Twist R K) : motive z := by
  obtain ⟨k, r, x, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  refine Finset.sum_induction _ _ add zero ?_
  intro i _
  rw [← smul_inc]
  exact simple (r i) (x i)

variable {ι : Type*}

def coeff (b : Module.Basis ι ℤ (𝓞 K)) (i : ι) :
    Twist R K →ₗ[R] R :=
  (b.baseChange R).coord i

section
variable (b : Module.Basis ι ℤ (𝓞 K))

lemma coeff_inc (i : ι) (x : 𝓞 K) :
    coeff b i (inc R x) = b.repr x i := by
  simp [inc_eq, coeff, Module.Basis.baseChange_repr_tmul]

lemma coeff_ext {x y : Twist R K}
    (h : ∀ i, coeff b i x = coeff b i y) : x = y :=
  (b.baseChange R).repr.injective (Finsupp.ext h)

lemma sum_coeff [Fintype ι] (x : Twist R K) :
    ∑ i, coeff b i x • inc R (b i) = x :=
  by simpa [coeff, inc_eq] using (b.baseChange R).sum_repr x

end

section
variable (K) [NumberField K]
abbrev Ix := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
abbrev basis (R : Type*) [CommRing R] (K : Type*) [Field K] [NumberField K] :
    Module.Basis (Ix K) R (Twist R K) :=
  (RingOfIntegers.basis K).baseChange R
end

section Lift
variable (f : R →+* S) (g : 𝓞 K →+* S)

def lift : Twist R K →+* S :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => .all _ _)).toRingHom

lemma lift_tmul (r : R) (x : 𝓞 K) :
    lift f g (r ⊗ₜ[ℤ] x) = f r * g x :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

lemma lift_left (r : R) :
    lift f g (algebraMap _ _ r) = f r := by
  simp [lift_tmul]

lemma lift_inc (x : 𝓞 K) : lift f g (inc R x) = g x := by
  simp [inc_eq, lift_tmul]

lemma lift_smul (r : R) (x : Twist R K) :
    lift f g (r • x) = f r * lift f g x := by rw [Algebra.smul_def r x, map_mul, lift_left]

def map : Twist R K →+* Twist S K :=
  lift ((algebraMap S _).comp f) (inc S)

lemma map_left (r : R) :
    map f (algebraMap _ (Twist R K) r) = algebraMap _ _ (f r) :=
  lift_left ..

lemma map_inc (x : 𝓞 K) : map f (inc R x) = inc S x :=
  lift_inc ..

lemma map_smul' (r : R) (x : Twist R K) :
    map f (r • x) = f r • map f x := by
  rw [Algebra.smul_def r x, map_mul, map_left, Algebra.smul_def (f r) (map f x)]

lemma coeff_map (b : Module.Basis ι ℤ (𝓞 K)) (i : ι) (x : Twist R K) :
    coeff b i (map f x) = f (coeff b i x) := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x => simp [map_smul', map_inc, coeff_inc]

variable (S) [Algebra R S]

def base : Twist R K →+* Twist S K :=
  map (algebraMap R S)

lemma base_left (r : R) :
    base S (algebraMap _ (Twist R K) r) = algebraMap _ _ r := by
  rw [base, map_left, IsScalarTower.algebraMap_apply R S (Twist S K)]

lemma base_inc (x : 𝓞 K) : base S (inc R x) = inc S x := map_inc ..

lemma base_smul (r : R) (x : Twist R K) :
    base S (r • x) = r • base S x := by
  rw [Algebra.smul_def r x, map_mul, base_left, Algebra.smul_def r (base S x)]

lemma coeff_base (b : Module.Basis ι ℤ (𝓞 K)) (i : ι) (x : Twist R K) :
    coeff b i (base S x) = algebraMap _ _ (coeff b i x) := coeff_map ..

@[simp] lemma base_self (x : Twist R K) : base R x = x := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x => rw [base_smul, base_inc]

variable {S}

lemma smul_eq (r : R) (x : Twist S K) : r • x = algebraMap _ _ r * x :=
  Algebra.smul_def r x

end Lift

section Linear
variable [Algebra R S] [Algebra R T] (f : S →ₗ[R] T)

def mapLinear : Twist S K →ₗ[R] Twist T K :=
  TensorProduct.AlgebraTensorModule.map f .id

lemma mapLinear_simple (s : S) (x : 𝓞 K) :
    mapLinear f (s • inc S x) = f s • inc T x := by
  simp [smul_inc, mapLinear]

lemma mapLinear_left (s : S) :
    mapLinear f (algebraMap _ (Twist S K) s) = algebraMap _ _ (f s) := by
  simp [mapLinear]

lemma coeff_mapLinear (b : Module.Basis ι ℤ (𝓞 K)) (i : ι) (x : Twist S K) :
    coeff b i (mapLinear f x) = f (coeff b i x) := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple s x =>
    rw [mapLinear_simple, map_smul, coeff_inc, map_smul, coeff_inc, smul_eq_mul,
      smul_eq_mul, mul_comm, mul_comm s, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]

lemma mapLinear_inc_mul (x : 𝓞 K) (y : Twist S K) :
    mapLinear f (inc S x * y) = inc T x * mapLinear f y := by
  induction y using induction with
  | zero => simp
  | add _ _ ih jh => simp [mul_add, ih, jh]
  | simple s y =>
    rw [mapLinear_simple, mul_smul_comm, mul_smul_comm, ← map_mul, ← map_mul, mapLinear_simple]


lemma mapLinear_base_mul (x : Twist R K) (y : Twist S K) :
    mapLinear f (base S x * y) = base T x * mapLinear f y := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [add_mul, ih, jh]
  | simple r x =>
    rw [base_smul, base_smul, base_inc, base_inc, smul_mul_assoc, smul_mul_assoc,
      map_smul, mapLinear_inc_mul]

end Linear

section Font

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
variable (j i : ℤ) (σ : K →+* CPlus p)

def eval : Twist (Font p A) K →+* A :=
  lift (Font.ghost j) ((algebraMap (CPlus p) A).comp (σ.comp (algebraMap _ _)))

lemma eval_left (x : Font p A) :
    eval j σ (algebraMap _ (Twist (Font p A) K) x) = Font.ghost j x := lift_left ..

lemma eval_inc (x : 𝓞 K) :
    eval j σ (inc (Font p A) x) = algebraMap _ _ (σ x) := lift_inc ..

lemma eval_smul (x : Font p A) (y : Twist (Font p A) K) :
    eval j σ (x • y) = Font.ghost j x * eval j σ y := lift_smul ..

lemma eval_base [FontFrame p A] (x : Twist (Ink p) K) :
    eval j σ (base (Font p A) x) = algebraMap _ _ (eval j σ x) := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x =>
    rw [base, map_smul', map_inc, eval_smul, eval_inc, Font.ghost_algebraMap, eval_smul,
      eval_inc, Algebra.algebraMap_self_apply, map_mul]


def ph (j : ℤ) : Twist (Font p A) K →+* Twist (Font p A) K :=
  map (Font.phi j).toRingHom

lemma ph_add (x : Twist (Font p A) K) :
    ph (j+i) x = ph j (ph i x) := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x => simp [ph, map_smul', map_inc, Font.phi_add]

lemma ph_zero (x : Twist (Font p A) K) : ph 0 x = x := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x => simp [ph, map_smul', map_inc]

def phi (j : ℤ) : Twist (Font p A) K ≃+* Twist (Font p A) K where
  __ := ph (K := K) (p := p) (A := A) j
  toFun := ph j
  invFun := ph (-j)
  left_inv x := by rw [← ph_add, neg_add_cancel, ph_zero]
  right_inv x := by rw [← ph_add, add_neg_cancel, ph_zero]

variable (x : Twist (Font p A) K)

lemma phi_add : phi (j+i) x = phi j (phi i x) := ph_add ..
@[simp] lemma phi_zero : phi 0 x = x := ph_zero _
lemma phi_symm : (phi j).symm x = phi (-j) x := rfl

lemma phi_inc (x : 𝓞 K) : phi j (inc (Font p A) x) = inc _ x := map_inc ..

lemma phi_left (r : Font p A) :
    phi j (algebraMap _ (Twist (Font p A) K) r) = algebraMap _ _ (Font.phi j r) :=
  map_left ..

lemma phi_smul (r : Font p A) : phi j (r • x) = Font.phi j r • phi j x := map_smul' ..

lemma eval_phi : eval j σ (phi i x) = eval (j+i) σ x := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x => simp [phi_smul, phi_inc, eval_smul, eval_inc, Font.ghost_phi]

lemma coeff_phi (b : Module.Basis ι ℤ (𝓞 K)) (t : ι) :
    coeff b t (phi j x) = Font.phi j (coeff b t x) := coeff_map ..

variable [FontFrame p A]

lemma phi_base (x : Twist (Ink p) K) :
    phi j (base (Font p A) x) = base _ (phi j x) := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x => simp only [base, map_smul', map_inc, phi_smul, phi_inc, Font.phi_algebraMap]

lemma phi_ink_smul (r : Ink p) : phi j (r • x) = Font.phi j r • phi j x := by
  rw [← algebraMap_smul (Font p A), phi_smul, Font.phi_algebraMap, algebraMap_smul]

lemma eval_ink_smul (r : Ink p) :
    eval j σ (r • x) = Font.ghost j r • eval j σ x := by
  rw [← algebraMap_smul (Font p A), eval_smul, Font.ghost_algebraMap, ← Algebra.smul_def]

end Font

section Trace
variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
variable [NumberField K]

lemma ghost_coeff (i : Ix K) (j : ℤ) (x : Twist (Font p A) K) :
    Font.ghost j (coeff (RingOfIntegers.basis K) i x) =
      ∑ σ : K →ₐ[ℚ] CPlus p, σ ((integralBasis K).traceDual i) • eval j σ.toRingHom x := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh, smul_add, Finset.sum_add_distrib]
  | simple r x =>
    simp only [map_smul, coeff_inc, smul_eq_mul, map_mul, map_intCast, eval_smul,
      eval_inc, ← mul_smul_comm, ← Finset.mul_sum]
    congr 1
    have h := (integralBasis K).traceDual.traceDual_repr_apply (algebraMap (𝓞 K) K x) i
    rw [Module.Basis.traceDual_traceDual, integralBasis_repr_apply, Algebra.traceForm_apply,
      mul_comm] at h
    replace h := congrArg (algebraMap ℚ (CPlus p)) h
    rw [trace_eq_sum_embeddings] at h
    simpa [Algebra.smul_def] using congrArg (algebraMap (CPlus p) A) h

lemma ext_eval {x y : Twist (Font p A) K}
    (h : ∀ j σ, eval j σ x = eval j σ y) : x = y := by
  apply coeff_ext (RingOfIntegers.basis K)
  intro i; apply Font.ext_ghost; intro j; simp [ghost_coeff, h]

end Trace
end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
