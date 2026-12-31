module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Multivariate Hensel
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open MvPolynomial IsLocalRing Algebra

variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra R S]

open PreSubmersivePresentation in
lemma away_etale [Finite ι] (P : PreSubmersivePresentation R S ι ι) :
    Etale R (Localization.Away P.jacobian) := by
  let Q := (localizationAway (Localization.Away P.jacobian) P.jacobian).comp P
  have hu : IsUnit (algebraMap S (Localization.Away P.jacobian) P.jacobian) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hQ : IsUnit Q.jacobian := by
    unfold Q
    rw [comp_jacobian_eq_jacobian_smul_jacobian, localizationAway_jacobian, smul_def]
    exact hu.mul hu
  have := (SubmersivePresentation.mk Q hQ).isStandardSmoothOfRelativeDimension
    (n := 0) (Nat.sub_self _)
  infer_instance

variable [IsLocalRing R] [StrictLocal R]

set_option backward.isDefEq.respectTransparency.types false in
lemma lift_jac [Finite ι] (P : PreSubmersivePresentation R S ι ι)
    (x : S →ₐ[R] ResidueField R) (hx : IsUnit (x P.jacobian)) :
    ∃ s : S →ₐ[R] R, ∀ b, residue R (s b) = x b := by
  have : IsLocalHom (algebraMap R (ResidueField R)) := inferInstanceAs (IsLocalHom (residue R))
  have := away_etale P
  have g : ∀ y : Submonoid.powers P.jacobian, IsUnit (x y) := by
    rintro ⟨_, n, rfl⟩
    rw [Subtype.coe_mk, map_pow]
    exact hx.pow _
  obtain ⟨s, hs⟩ := lift_etale
    (IsLocalization.liftAlgHom (S := Localization.Away P.jacobian) g)
  refine ⟨s.comp (IsScalarTower.toAlgHom _ _ _), fun b => ?_⟩
  rw [AlgHom.comp_apply, ← ResidueField.algebraMap_eq, hs, IsScalarTower.toAlgHom_apply,
    IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq g _

lemma solve_present [Fintype ι] [DecidableEq ι] (P : PreSubmersivePresentation R S ι ι)
    (g : MvPolynomial ι R →ₐ[R] ResidueField R)
    (hg : ∀ i, g (P.relation i) = 0)
    (hj : ∀ i j, g (pderiv (P.map i) (P.relation j)) = if i = j then 1 else 0) :
    ∃ x : ι → R, (∀ i, residue R (x i) = g (X i)) ∧ ∀ i, aeval x (P.relation i) = 0 := by
  have surj : Function.Surjective ⇑(aeval P.val (R := R)) :=
    fun b => ⟨P.σ b, P.aeval_val_σ b⟩
  have hker : RingHom.ker (aeval P.val (R := R)) ≤ RingHom.ker g := by
    rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hg i
  let y := AlgHom.liftOfSurjective _ surj g hker
  have hy (p : MvPolynomial ι R) : y (aeval P.val p) = g p :=
    AlgHom.liftOfSurjective_apply ..
  have hunit : IsUnit (y P.jacobian) := by
    rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply, hy]
    let M : Matrix ι ι (MvPolynomial ι R) := P.jacobiMatrix
    have hM : g.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      change g (P.jacobiMatrix i j) = _
      rw [P.jacobiMatrix_apply, hj]
    change IsUnit (g M.det)
    rw [g.map_det, hM, Matrix.det_one]
    exact isUnit_one
  obtain ⟨s, hs⟩ := lift_jac P y hunit
  refine ⟨fun i => s (P.val i), fun i => ?_, fun i => ?_⟩
  · rw [hs, ← hy, aeval_X]
  · rw [← comp_aeval, AlgHom.comp_apply, P.aeval_val_relation, map_zero]

/-- Square polynomial system with identity Jacobian modulo the maximal ideal. -/
lemma solve_identity [Finite ι] [DecidableEq ι] (P : ι → MvPolynomial ι R)
    (hg : ∀ i, aeval (0 : ι → R) (P i) ∈ maximalIdeal R)
    (hj : ∀ i j, residue R (aeval (0 : ι → R) (pderiv i (P j))) = if i = j then 1 else 0) :
    ∃ x : ι → R, (∀ i, x i ∈ maximalIdeal R) ∧ ∀ i, aeval x (P i) = 0 := by
  cases nonempty_fintype ι
  let g := (Algebra.ofId R (ResidueField R)).comp (aeval (0 : ι → R))
  obtain ⟨x, hx, hs⟩ := solve_present
    (PreSubmersivePresentation.naive (v := P) id Function.injective_id) g
    (fun i => (residue_eq_zero_iff _).mpr (hg i)) hj
  refine ⟨x, fun i => ?_, hs⟩
  rw [← residue_eq_zero_iff, hx]
  simp [g]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

/-!
## Bounded error Hensel solver

Solve one polynomial equation valued in an algebra, given directions of
perturbation. Need an a priori finite submodule of possible errors, and
linear terms generating it mod the maximal ideal.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open IsLocalRing

variable {R B ι : Type} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]

section
open MvPolynomial

/-- Polynomial with value at zero and gradient there vanishing modulo maximal ideal. -/
def Low (p : MvPolynomial ι R) : Prop :=
  aeval (0 : ι → R) p ∈ maximalIdeal R ∧
  ∀ i, aeval (0 : ι → R) (pderiv i p) ∈ maximalIdeal R

namespace Low

variable {p q : MvPolynomial ι R}

lemma const {a : R} (ha : a ∈ maximalIdeal R) : Low (C a : MvPolynomial ι R) := by
  simp [Low, ha]

lemma add (hp : Low p) (hq : Low q) : Low (p + q) := by
  unfold Low
  simp only [map_add]
  exact ⟨add_mem hp.1 hq.1, fun i => add_mem (hp.2 i) (hq.2 i)⟩

lemma mul (hp : Low p) (r : MvPolynomial ι R) : Low (p * r) := by
  unfold Low
  simp only [pderiv_mul, map_add, map_mul]
  exact ⟨Ideal.mul_mem_right _ _ hp.1, fun i =>
    add_mem (Ideal.mul_mem_right _ _ (hp.2 i)) (Ideal.mul_mem_right _ _ hp.1)⟩

lemma XX (i j : ι) : Low (X i * X j : MvPolynomial ι R) := by
  simp [Low]

lemma prodX {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ι) :
    Low (∏ i, X (k i) : MvPolynomial ι R) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
  exact (XX ..).mul _

end Low

variable [Fintype ι]

/-- Acceptable higher-order perturbation. -/
def Noise (d : ι → B) (f : (ι → R) → B) : Prop :=
  ∃ p : ι → MvPolynomial ι R, (∀ i, Low (p i)) ∧
    ∀ x : ι → R, f x = ∑ i, aeval x (p i) • d i

namespace Noise

variable {f g : (ι → R) → B} {d : ι → B}

lemma add (hf : Noise d f) (hg : Noise d g) :
    Noise d (fun x => f x + g x) := by
  obtain ⟨p, hp, hp'⟩ := hf
  obtain ⟨q, hq, hq'⟩ := hg
  exact ⟨fun i => p i + q i, fun i => (hp i).add (hq i), fun x => by
    simp only [hp', hq', map_add, add_smul, Finset.sum_add_distrib]⟩

lemma term {p : MvPolynomial ι R} (hp : Low p) {a : B}
    (ha : a ∈ Submodule.span R (Set.range d)) :
    Noise d (fun x : ι → R => aeval x p • a) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp ha
  exact ⟨fun i => p * C (c i), fun i => hp.mul _, fun x => by
    simp [Finset.smul_sum, mul_smul]⟩

lemma congr (hf : Noise d f) (h : ∀ x, f x = g x) : Noise d g :=
  (funext h : f = g) ▸ hf

lemma small {a : B} (ha : a ∈ maximalIdeal R • Submodule.span R (Set.range d))
    (p : MvPolynomial ι R) :
    Noise d (fun x : ι → R => aeval x p • a) := by
  refine Submodule.smul_induction_on ha ?_ ?_
  · intro r hr b hb
    exact (term ((Low.const hr).mul p) hb).congr fun x => by
      rw [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, mul_comm, mul_smul]
  · intro x y hx hy
    exact (hx.add hy).congr fun _ => (smul_add ..).symm

lemma const {a : B} (ha : a ∈ maximalIdeal R • Submodule.span R (Set.range d)) :
    Noise d (fun _ : ι → R => a) :=
  (small ha 1).congr fun x => by rw [map_one, one_smul]

lemma sum {κ : Type} {s : Finset κ} {f : κ → (ι → R) → B}
    (hf : ∀ k ∈ s, Noise d (f k)) : Noise d (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const (zero_mem _)
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self ..)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma solve [StrictLocal R] (h : Noise d (fun x => f x - ∑ i, x i • d i)) :
    ∃ x : ι → R, (∀ i, x i ∈ maximalIdeal R) ∧ f x = 0 := by
  classical
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨x, hx, he⟩ := solve_identity (fun i => p i + X i)
    (fun i => by rw [map_add, aeval_X, Pi.zero_apply, add_zero]; exact (hp i).1)
    (fun i j => by
      rw [map_add, map_add, map_add, (residue_eq_zero_iff _).mpr ((hp j).2 i), zero_add,
        pderiv_X, Pi.single_apply]
      by_cases i = j <;> simp [*, Ne.symm])
  refine ⟨x, hx, ?_⟩
  rw [sub_eq_iff_eq_add.mp (hp' x), ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by
    rw [← add_smul, ← aeval_X (R := R) x i, ← map_add, he, zero_smul]

lemma power (v : ι → B) {n : ℕ} (hn : 2 ≤ n) {a : B}
    (ha : ∀ k : Fin n → ι, a * ∏ i, v (k i) ∈ Submodule.span R (Set.range d)) :
    Noise d (fun x : ι → R => a * (∑ i, x i • v i)^n) := by
  simp only [Fintype.sum_pow, Finset.mul_sum]
  refine sum fun k _ => (term (Low.prodX hn k) (ha k)).congr fun x => ?_
  simp only [map_prod, aeval_X, Algebra.smul_def, Finset.prod_mul_distrib]
  ring

lemma cross {a b : ι → B}
    (ha : ∀ i j, a i * b j ∈ Submodule.span R (Set.range d)) :
    Noise d (fun x : ι → R => -((∑ i, x i • a i) * ∑ j, x j • b j)) := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine sum fun i _ => sum fun j _ =>
    (term (Low.XX i j) (neg_mem (ha i j))).congr fun x => ?_
  simp only [map_mul, aeval_X, Algebra.smul_def]
  ring

end Noise

end

open Polynomial

variable [Fintype ι] [StrictLocal R]

/-- Solve `p(X)=AB−A−B` for small changes along given data `(v,a,b)` per direction. -/
public lemma solve_cross (p : B[X]) (d v a b : ι → B) (W : Submodule R B)
    (hW : W = Submodule.span R (Set.range d))
    (h0 : p.coeff 0 ∈ maximalIdeal R • W)
    (h1 : ∀ i, p.coeff 1 * v i + a i + b i - d i ∈ maximalIdeal R • W)
    (hpow : ∀ n, 2 ≤ n → ∀ k : Fin n → ι, p.coeff n * ∏ i, v (k i) ∈ W)
    (hcross : ∀ i j, a i * b j ∈ W) :
    ∃ x : ι → R, (∀ i, x i ∈ maximalIdeal R) ∧
      p.eval (∑ i, x i • v i) + (∑ i, x i • a i) + (∑ i, x i • b i) -
        (∑ i, x i • a i) * (∑ i, x i • b i) = 0 := by
  subst W
  have hlin : Noise d (fun x : ι → R => ∑ i, x i • (p.coeff 1 * v i + a i + b i - d i)) :=
    Noise.sum fun i _ =>
      (Noise.small (h1 i) (.X i)).congr fun x => by rw [MvPolynomial.aeval_X]
  have htail : Noise d (fun x : ι → R =>
      ∑ n ∈ Finset.Ico 2 (p.natDegree + 2), p.coeff n * (∑ i, x i • v i)^n) :=
    Noise.sum fun n hn => Noise.power _ (Finset.mem_Ico.mp hn).1 (hpow n (Finset.mem_Ico.mp hn).1)
  apply Noise.solve (d := d)
  refine ((((Noise.const h0).add hlin).add htail).add (Noise.cross hcross)).congr fun x => ?_
  rw [eval_eq_sum_range' (n := p.natDegree + 2) (by omega),
      ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ p.natDegree + 2 by omega),
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, mul_one]
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← mul_smul_comm _ (p.coeff 1), ← Finset.mul_sum]
  abel

public lemma solve_poly (p : B[X]) (d v : ι → B) (W : Submodule R B)
    (hW : W = Submodule.span R (Set.range d))
    (h0 : p.coeff 0 ∈ maximalIdeal R • W)
    (h1 : ∀ i, p.coeff 1 * v i - d i ∈ maximalIdeal R • W)
    (hpow : ∀ n, 2 ≤ n → ∀ k : Fin n → ι, p.coeff n * ∏ i, v (k i) ∈ W) :
    ∃ x : ι → R, (∀ i, x i ∈ maximalIdeal R) ∧ p.eval (∑ i, x i • v i) = 0 := by
  simpa using solve_cross p d v 0 0 W hW h0 (by simpa using h1) hpow (by simp)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

/-!
## Small elements of a submodule

Here "small" in W means in I • W.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Small

open Filter

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
variable {I : Ideal R} {V W : Submodule R B} {x y : B}

lemma eventually {ι : Type} {l : Filter ι} {U : ι → Submodule R B}
    (h : ∀ x ∈ V, ∀ᶠ i in l, x ∈ U i) (hx : x ∈ I • V) :
    ∀ᶠ i in l, x ∈ I • U i := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha b hb
    exact (h b hb).mono fun i hi => Submodule.smul_mem_smul ha hi
  · intro x y hx hy
    exact (hx.and hy).mono fun i hi => add_mem hi.1 hi.2

lemma mul (hx : x ∈ I • V) (hy : ∀ z ∈ V, z * y ∈ W) :
    x * y ∈ I • W := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul ha (hy b hb)
  · intro x y hx hy
    rw [add_mul]
    exact add_mem hx hy

lemma map_iff : x ∈ I.map (algebraMap R B) ↔ x ∈ I • (⊤ : Submodule R B) := by
  rw [Ideal.smul_top_eq_map]
  exact Iff.rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Small
