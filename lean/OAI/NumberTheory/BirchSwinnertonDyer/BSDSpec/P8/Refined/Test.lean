module
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Matrix.Composition
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.GroupTheory.Commutator.Finite

/-!
# Detection by determinant tests

We work up from real division algebras, then matrices over them,
then general finite-dimensional semisimple real algebras.

## Detection on real division algebras

For a finite-dimensional real division algebra D, a unit with
determinant one in all complex representations lies in the
commutator subgroup. We give an elementary argument, avoiding
classification.

In the commutative case D embeds into ℂ. Otherwise:
* Take a commutative subalgebra containing both our element and
  some noncentral element. It is isomorphic to ℂ.
* Complex conjugation on this copy of ℂ is induced by conjugation
  by a unit of D (take an additive commutator with i).
* The determinant condition and existence of at least one nonzero
  representation force the norm of our element to be 1.
* Hence our element is w/conj(w), thus a commutator.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.P8.Refined

open scoped ComplexConjugate commutatorElement

variable {D : Type} [DivisionRing D] [Algebra ℝ D] [Module.Finite ℝ D]

open scoped IsMulCommutative in
private lemma embed (R : Type) [Ring R] [IsDomain R] [Algebra ℝ R]
    [Module.Finite ℝ R] [IsMulCommutative R] :
    ∃ f : R →ₐ[ℝ] ℂ, Function.Injective f := by
  let f : R →ₐ[ℝ] ℂ := IsAlgClosed.lift
  let := f.toRingHom.toAlgebra
  have : IsScalarTower ℝ R ℂ := .of_algebraMap_eq (fun x => (f.commutes x).symm)
  exact ⟨f, Algebra.IsAlgebraic.injective_tower_top R (algebraMap ℝ ℂ).injective⟩

private lemma as_complex (R : Subalgebra ℝ D) [IsMulCommutative R]
    (h : R ≠ ⊥) :
    Nonempty (R ≃ₐ[ℝ] ℂ) := by
  obtain ⟨f, inj⟩ := embed R
  have pos : 0 < Module.finrank ℝ R := Module.finrank_pos
  have ne : Module.finrank ℝ R ≠ 1 := mt Subalgebra.finrank_eq_one_iff.mp h
  have le := f.toLinearMap.finrank_le_finrank_of_injective inj
  have eq : Module.finrank ℝ R = Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex] at le ⊢
    omega
  exact ⟨AlgEquiv.ofBijective f ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq (f := f.toLinearMap)).mp inj⟩⟩

private lemma nonreal (d : D) (n : ¬ (∀ x y : D, Commute x y)) :
    ∃ (f : ℂ →ₐ[ℝ] D) (z : ℂ) (b : D), f z = d ∧ ¬ Commute (f Complex.I) b := by
  obtain ⟨a, b, hda, hab⟩ : ∃ a b : D, Commute d a ∧ ¬ Commute a b := by
    by_cases c : ∀ x, Commute d x
    · push Not at n
      obtain ⟨a, b, h⟩ := n
      exact ⟨a, b, c _, h⟩
    · push Not at c
      exact ⟨d, c.choose, .refl _, c.choose_spec⟩
  let R := Algebra.adjoin ℝ ({d, a} : Set D)
  have hd : d ∈ R := Algebra.subset_adjoin (by simp)
  have ha : a ∈ R := Algebra.subset_adjoin (by simp)
  have h : R ≠ ⊥ := by
    intro e
    rw [e, Algebra.mem_bot] at ha
    obtain ⟨x, rfl⟩ := ha
    exact hab (Algebra.commutes x b)
  have : IsMulCommutative R :=
    Algebra.isMulCommutative_adjoin ℝ (Set.pairwise_pair.mpr fun _ => ⟨hda, hda.symm⟩)
  obtain ⟨g⟩ := as_complex R h
  let f := R.val.comp g.symm.toAlgHom
  have e (x : D) (hx : x ∈ R) : f (g ⟨x, hx⟩) = x :=
    congrArg Subtype.val (g.symm_apply_apply ⟨x, hx⟩)
  refine ⟨f, g ⟨d, hd⟩, b, e d hd, fun c => hab ?_⟩
  rw [← e a ha]
  have C (x : ℝ) : Commute (f x) b := by
    change Commute (f (algebraMap ℝ ℂ x)) b
    rw [f.commutes]
    exact Algebra.commutes x b
  rw [← Complex.re_add_im (g _), map_add, map_mul]
  exact (C _).add_left ((C _).mul_left c)

omit [Module.Finite ℝ D] in
private lemma anti (f : ℂ →ₐ[ℝ] D) (b : D) (hb : ¬ Commute (f Complex.I) b) :
    ∃ j : Dˣ, ∀ z : ℂ, (j : D) * f z = f (conj z) * j := by
  let i := f Complex.I
  have hi : i * i = -1 := by
    unfold i
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  let j := Units.mk0 (i * b - b * i) (sub_ne_zero.mpr hb)
  have neg : j.val * f Complex.I = -f Complex.I * j.val := by
    change (i * b - b * i) * i = -i * (_ - _)
    rw [sub_mul, mul_assoc b, hi, neg_mul, mul_sub, ← mul_assoc i i,
      hi, ← mul_assoc i b]
    simp [add_comm]
  have C (x : ℝ) : j.val * f x = f x * j.val := by
    rw [show f x = _ from f.commutes x]
    exact (Algebra.commutes ..).symm
  refine ⟨j, fun z => ?_⟩
  rw [← Complex.re_add_im z, map_add, map_mul, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, map_add, map_mul, map_neg,
    mul_add, C, ← mul_assoc, C, mul_assoc, neg, ← mul_assoc, add_mul]

private lemma norm_one (f : ℂ →ₐ[ℝ] D) (z : ℂ) (j : Dˣ)
    (hj : ∀ z : ℂ, (j : D) * f z = f (conj z) * j)
    (det : ∀ (n : ℕ) (ρ : D →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ),
      (ρ (f z)).det = 1) :
    Complex.normSq z = 1 := by
  let n := Module.finrank ℝ D
  have hn : 0 < n := Module.finrank_pos
  let ρ : D →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (IsScalarTower.toAlgHom ℝ ℝ ℂ).mapMatrix.comp
      (Algebra.leftMulMatrix (Module.finBasis ℝ D))
  have dj : (ρ j).det ≠ 0 := by
    have e : (ρ j).det * (ρ j⁻¹.val).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, Units.mul_inv, map_one, Matrix.det_one]
    exact left_ne_zero_of_mul (e ▸ one_ne_zero)
  have dc : (ρ (f (conj z))).det = 1 := by
    apply mul_right_cancel₀ dj
    rw [← Matrix.det_mul, ← map_mul, ← hj, map_mul, Matrix.det_mul, det, mul_one, one_mul]
  have e : ((Complex.normSq z : ℂ)) ^ n = 1 := by
    have h : (ρ (f (algebraMap ℝ ℂ (Complex.normSq z)))).det = 1 := by
      rw [show algebraMap ℝ ℂ (Complex.normSq z) = _ from (Complex.mul_conj z).symm,
        map_mul, map_mul, Matrix.det_mul, det, dc, mul_one]
    rw [f.commutes, ρ.commutes, IsScalarTower.algebraMap_apply ℝ ℂ,
      Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one] at h
    exact h
  exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg z) hn.ne').mp (by exact_mod_cast e)

private lemma ratio (z : ℂ) (h : Complex.normSq z = 1) :
    ∃ w : ℂ, w ≠ 0 ∧ w = z * conj w := by
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  rw [map_pow] at h
  have k := (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg w) (by decide : 2 ≠ (0 : ℕ))).mp h
  exact ⟨w, fun e => by rw [e, map_zero] at k; exact zero_ne_one k,
    by rw [sq, mul_assoc, Complex.mul_conj, k, Complex.ofReal_one, mul_one]⟩

public theorem division_test (d : Dˣ)
    (det : ∀ (n : ℕ) (ρ : D →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ),
      (ρ d).det = 1) :
    d ∈ commutator Dˣ := by
  by_cases c : ∀ x y : D, Commute x y
  · have : IsMulCommutative D := ⟨⟨c⟩⟩
    obtain ⟨f, inj⟩ := embed D
    let M := Matrix (Fin 1) (Fin 1) ℂ
    have h : (algebraMap ℂ M (f d)).det = 1 :=
      det 1 ((IsScalarTower.toAlgHom ℝ ℂ M).comp f)
    rw [Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one, pow_one] at h
    rw [← map_one f] at h
    rw [show d = 1 from Units.ext (inj h)]
    exact one_mem _
  · obtain ⟨f, z, b, hz, hb⟩ := nonreal d.val c
    obtain ⟨j, hj⟩ := anti f b hb
    obtain ⟨w, ne, e⟩ := ratio z (norm_one f z j hj (by rw [hz]; exact det))
    let u : Dˣ := Units.mk0 (f w) ((map_ne_zero f).mpr ne)
    have h : ⁅u, j⁆ = d := by
      rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
      apply Units.ext
      change f w * j.val = d.val * (j.val * f w)
      rw [hj, ← mul_assoc, ← hz, ← map_mul, ← e]
    rw [← h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end BSDSpec.P8.Refined

/-!
## Generation modulo commutators

Over a division ring with 2 ≠ 0, square matrices modulo
commutators reduce to a single diagonal entry.

We use elementary column reduction (acting by row operations).
Shears allow adding multiples of a chosen row to all other rows;
these are trivial modulo commutators since squaring them is a
conjugation. We can pivot (even reach exactly pivot 1, as long as
there is an extra column) and clear the column.
-/

namespace BSDSpec.P8.Refined

open Matrix Abelianization

variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[expose] public def spot {R : Type} [Ring R] (i : ι) : Rˣ →* (Matrix ι ι R)ˣ :=
  let f : R →* (ι → R) :=
    { toFun := fun r j => if j = i then r else 1
      map_one' := funext fun j => by simp
      map_mul' := fun _ _ => funext fun j => by simp; split <;> simp }
  Units.map ((Matrix.diagonalRingHom ι R).toMonoidHom.comp f)

public lemma spot_val {R : Type} [Ring R] (i : ι) (x : Rˣ) :
    (spot i x).val = diagonal (fun j => if j = i then x.val else 1) := rfl

variable {D : Type} [DivisionRing D]

private def sheer (i : ι) (f : ι → D) : Matrix ι ι D :=
  1 + Matrix.of fun a b => if b = i then f a else 0

private lemma row (i : ι) (f : ι → D) (M : Matrix ι ι D) (a b : ι) :
    (sheer i f * M) a b = M a b + f a * M i b := by
  rw [sheer, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  simp

private lemma sheer_mul (i : ι) (f g : ι → D) (h : g i = 0) :
    sheer i f * sheer i g = sheer i (g + f) := by
  ext a b
  rw [row]
  simp [sheer, h, one_apply]
  by_cases k : b = i
  · simp [k, add_assoc]
  · simp [k, Ne.symm k]

omit [Fintype ι] in
private lemma sheer_zero (i : ι) : sheer i (0 : ι → D) = 1 := by
  ext
  simp [sheer]

private def shear (i : ι) (f : ι → D) (h : f i = 0) : (Matrix ι ι D)ˣ :=
  ⟨sheer i f, sheer i (-f),
    by rw [sheer_mul, neg_add_cancel, sheer_zero]; simp [h],
    by rw [sheer_mul _ _ _ h, add_neg_cancel, sheer_zero]⟩

private lemma square (i : ι) (f : ι → D) (h : f i = 0) (two : (2 : D) ≠ 0) :
    shear i f h * spot i (Units.mk0 2 two) =
    spot i (Units.mk0 2 two) * (shear i f h * shear i f h) := by
  apply Units.ext
  simp only [Units.val_mul, spot_val, shear, Units.val_mk0, sheer_mul _ _ _ h]
  ext a b
  rw [mul_diagonal, diagonal_mul]
  by_cases k : b = i
  · subst b
    by_cases m : a = i <;> simp [sheer, m, h, one_apply, mul_two, one_add_one_eq_two]
  · by_cases m : a = b <;> simp [sheer, one_apply, k, m]

private lemma ab_shear (two : (2 : D) ≠ 0)
    (i : ι) (f : ι → D) (h : f i = 0) : Abelianization.of (shear i f h) = 1 := by
  have e := congrArg Abelianization.of (square i f h two)
  simp only [map_mul] at e
  rw [mul_comm] at e
  exact (mul_left_cancel ((mul_left_cancel e).symm.trans (mul_one _).symm))

private structure Reduced (x : (Matrix ι ι D)ˣ) (s : Finset ι)
    (y : (Matrix ι ι D)ˣ) : Prop where
  eq : Abelianization.of y = Abelianization.of x
  fixed : ∀ j ∈ s, ∀ a, y.val a j = (1 : Matrix ι ι D) a j

private lemma move (two : (2 : D) ≠ 0)
    {s : Finset ι} {x y : (Matrix ι ι D)ˣ} (r : Reduced x s y)
    {i} (hi : i ∉ s) (f : ι → D) (h : f i = (0 : D)) :
    ∃ z, Reduced x s z ∧ ∀ a b,
      z.val a b = y.val a b + f a * y.val i b := by
  refine ⟨shear i f h * y, ⟨?_, ?_⟩, row i f y.val⟩
  · rw [map_mul, ab_shear two, one_mul, r.eq]
  · intro j hj a
    have n : i ≠ j := by rintro rfl; contradiction
    rw [Units.val_mul, shear, row, r.fixed j hj, r.fixed j hj i]
    simp [one_apply, n]

private lemma pivot {s : Finset ι} {x y : (Matrix ι ι D)ˣ} (r : Reduced x s y)
    {j} (hj : j ∉ s) :
    ∃ i ∉ s, y.val i j ≠ 0 := by
  have e (k : ι) : ∑ i, y⁻¹.val j i * y.val i k = (1 : Matrix ι ι D) j k :=
    congrArg (fun M : Matrix ι ι D => M j k) y.inv_val
  have a (i : ι) (hi : i ∈ s) : y⁻¹.val j i = 0 := by
    have n : j ≠ i := by rintro rfl; contradiction
    simpa [r.fixed i hi, one_apply, n] using e i
  by_contra! z
  apply one_ne_zero (α := D)
  rw [← one_apply_eq j, ← e]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i ∈ s
  · rw [a i h, zero_mul]
  · rw [z i h, mul_zero]

private lemma shape (two : (2 : D) ≠ 0)
    {s : Finset ι} {x y : (Matrix ι ι D)ˣ} (r : Reduced x s y)
    {i j} (hi : i ∉ s) (p : y.val i j ≠ 0)
    (v : ι → D) (k : v i = y.val i j) :
    ∃ z, Reduced x s z ∧ ∀ a, z.val a j = v a := by
  obtain ⟨z, m, e⟩ := move two r hi
    (fun a => (v a - y.val a j) * (y.val i j)⁻¹) (by simp [k])
  exact ⟨z, m, fun a => by rw [e, mul_assoc, inv_mul_cancel₀ p, mul_one, add_sub_cancel]⟩

private lemma stage (two : (2 : D) ≠ 0)
    (x : (Matrix ι ι D)ˣ) (k : ι) (s : Finset ι) (hk : k ∉ s) :
    ∃ y, Reduced x s y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x, rfl, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨n, hs⟩ : k ≠ j ∧ k ∉ s := by simpa using hk
    obtain ⟨y, r⟩ := ih hs
    obtain ⟨i, hi, p⟩ := pivot r hj
    -- Fill the column with the pivot entry, then use row k
    -- to make the (j,j)-entry 1.
    obtain ⟨z, q, f⟩ := shape two r hi p (fun _ => y.val i j) rfl
    obtain ⟨u, t, g⟩ := shape two q hs ((f k).trans_ne p)
      (fun a => if a = j then 1 else z.val k j) (_root_.ite_eq_right n)
    have e : u.val j j = 1 := (g j).trans (_root_.ite_eq_left rfl)
    obtain ⟨v, w, l⟩ := shape two t hj (e.trans_ne one_ne_zero)
      (fun a => (1 : Matrix ι ι D) a j) (by simp [e])
    refine ⟨v, w.eq, fun a h => ?_⟩
    rcases Finset.mem_insert.mp h with rfl | h
    · exact l
    · exact w.fixed a h

public theorem to_spot (two : (2 : D) ≠ 0) (x : (Matrix ι ι D)ˣ) (k : ι) :
    ∃ d : Dˣ, Abelianization.of x = Abelianization.of (spot k d) := by
  let s := Finset.univ.erase k
  have hk : k ∉ s := by simp [s]
  obtain ⟨y, r⟩ := stage two x k s hk
  have p : y.val k k ≠ 0 := by
    obtain ⟨i, hi, p⟩ := pivot r hk
    rwa [show i = k by simpa [s] using hi] at p
  let d := Units.mk0 _ p
  obtain ⟨z, t, e⟩ := shape two r hk p (fun a => (spot k d).val a k) (by simp [spot_val, d])
  refine ⟨d, t.eq.symm.trans (congrArg _ (Units.ext ?_))⟩
  ext a b
  by_cases h : b = k
  · subst b; exact e a
  · rw [t.fixed b (by simpa [s] using h), spot_val]
    by_cases g : a = b
    · subst a; simp [h]
    · simp [one_apply, g]

end BSDSpec.P8.Refined

/-!
## Kernel of determinant tests, real semisimple algebras

A test means a representation on a finite-dimensional complex
vector space; apply entrywise, flatten, take determinant.

We prove that in a finite-dimensional semisimple real algebra,
if a matrix unit gives determinant 1 under every test, it lies
in the commutator subgroup (already without stabilization).
Use Artin–Wedderburn decomposition and the elementary argument
over a division algebra.
-/

namespace BSDSpec.P8.Refined

open Matrix

variable {R : Type} [Ring R] [Algebra ℝ R]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

@[expose] public section

def flat (ρ : R →ₐ[ℝ] Matrix κ κ ℂ) :
    Matrix ι ι R →ₐ[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
  (compAlgEquiv _ _ _ _).toAlgHom.comp ρ.mapMatrix

lemma flat_entry (ρ : R →ₐ[ℝ] Matrix κ κ ℂ) (x : Matrix ι ι R)
    (i j : ι × κ) :
    flat ρ x i j = ρ (x i.1 j.1) i.2 j.2 := rfl

def detTest (ρ : R →ₐ[ℝ] Matrix κ κ ℂ) : (Matrix ι ι R)ˣ →* ℂˣ :=
  Units.map (detMonoidHom.comp (flat ρ).toMonoidHom)

lemma detTest_val (ρ : R →ₐ[ℝ] Matrix κ κ ℂ) (x : (Matrix ι ι R)ˣ) :
    (detTest ρ x).val = (flat ρ x.val).det := rfl

end

public lemma flat_diag (ρ : R →ₐ[ℝ] Matrix κ κ ℂ) (d : ι → R) :
    (flat ρ (diagonal d)).det = ∏ i, (ρ (d i)).det := by
  let e := Equiv.prodComm κ ι
  rw [← det_submatrix_equiv_self e,
    ← det_blockDiagonal (fun i => ρ (d i))]
  congr 1
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [submatrix_apply, flat_entry, blockDiagonal_apply]
  change ρ (diagonal d i j) a b = if i = j then _ else _
  by_cases h : i = j
  · subst j; simp
  · simp [h]

public lemma flat_spot (ρ : R →ₐ[ℝ] Matrix κ κ ℂ) (i : ι) (x : Rˣ) :
    (flat ρ (spot i x).val).det = (ρ x.val).det := by
  rw [spot_val, flat_diag, Finset.prod_eq_single i]
  · simp
  · intro j _ ne; simp [ne]
  · simp

public lemma ab_one {G : Type} [Group G] (x : G) :
    Abelianization.of x = 1 ↔ x ∈ commutator G := by
  rw [← Abelianization.ker_of]
  rfl

private lemma map_ab {G H : Type} [Group G] [Group H] (f : G →* H)
    {x} (hx : x ∈ commutator G) : f x ∈ commutator H := by
  have le : (commutator G).map f ≤ commutator H := by
    rw [map_commutator_eq]
    exact Subgroup.commutator_mono le_top le_top
  exact le ⟨x, hx, rfl⟩

private lemma reflect_ab {G H : Type} [Group G] [Group H] (e : G ≃* H)
    {x : G} (hx : e x ∈ commutator H) : x ∈ commutator G := by
  rw [← e.symm_apply_apply x]
  exact map_ab e.symm.toMonoidHom hx

private def Detected (R : Type) [Ring R] [Algebra ℝ R] : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (x : (Matrix ι ι R)ˣ),
    (∀ {κ : Type} [Fintype κ] [DecidableEq κ] (ρ : R →ₐ[ℝ] Matrix κ κ ℂ),
      (flat ρ x.val).det = 1) →
    x ∈ commutator (Matrix ι ι R)ˣ

private lemma division (D : Type) [DivisionRing D] [Algebra ℝ D]
    [Module.Finite ℝ D] : Detected D := by
  intro i _ _ x h
  cases isEmpty_or_nonempty i with
  | inl h =>
    rw [Subsingleton.elim x 1]
    exact one_mem _
  | inr hi =>
    obtain ⟨k⟩ := hi
    have two : (2 : D) ≠ 0 := by
      simpa only [map_ofNat] using (map_ne_zero (algebraMap ℝ D)).mpr (by norm_num : (2 : ℝ) ≠ 0)
    obtain ⟨d, e⟩ := to_spot two x k
    rw [← ab_one, e, ab_one]
    refine map_ab _ (division_test d (fun n ρ => ?_))
    have g : detTest ρ x = detTest ρ (spot k d) :=
      congrArg (Abelianization.lift (detTest ρ)) e
    rw [← flat_spot ρ k d, ← detTest_val, ← g]
    exact h _

private lemma matrix (d : Detected R) :
    Detected (Matrix κ κ R) := by
  intro i _ _ x h
  refine reflect_ab (Units.mapEquiv (compRingEquiv i κ R).toMulEquiv) (d _ ?_)
  intro j _ _ ρ
  have := h (flat (ι := κ) ρ)
  rw [← det_submatrix_equiv_self (Equiv.prodAssoc i κ j)] at this
  exact this

private lemma transport {S : Type} [Ring S] [Algebra ℝ S] (e : S ≃ₐ[ℝ] R)
    (d : Detected R) : Detected S := by
  intro i _ _ x h
  refine reflect_ab (Units.mapEquiv e.mapMatrix.toMulEquiv) (d _ ?_)
  intro j _ _ ρ
  exact h (ρ.comp e.toAlgHom)

private lemma prod {η : Type} [Finite η] (A : η → Type) [∀ p, Ring (A p)]
    [∀ p, Algebra ℝ (A p)] (d : ∀ p, Detected (A p)) :
    Detected (∀ p, A p) := by
  intro i _ _ x h
  let e : (Matrix i i (∀ p, A p))ˣ ≃* ∀ p, (Matrix i i (A p))ˣ :=
    (Units.mapEquiv piRingEquiv.toMulEquiv).trans MulEquiv.piUnits
  apply reflect_ab e
  rw [commutator_def, ← Subgroup.pi_top Set.univ, Subgroup.commutator_pi_pi_of_finite]
  intro p _
  refine d p (e x p) ?_
  intro j _ _ ρ
  exact h (ρ.comp (Pi.evalAlgHom ℝ A p))

public theorem determinant_test [Module.Finite ℝ R] [IsSemisimpleRing R]
    (x : (Matrix ι ι R)ˣ)
    (h : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (ρ : R →ₐ[ℝ] Matrix κ κ ℂ),
      (flat ρ x.val).det = 1) :
    x ∈ commutator (Matrix ι ι R)ˣ := by
  obtain ⟨n, D, d, _, _, _, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite ℝ R
  exact transport e (prod _ (fun p => matrix (division (D p)))) x h

end BSDSpec.P8.Refined

end OAI.NumberTheory.BirchSwinnertonDyer
