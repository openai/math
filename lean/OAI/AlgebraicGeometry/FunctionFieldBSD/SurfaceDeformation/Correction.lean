module
public import OAI.NumberTheory.Transcendence.Henselian.SmoothAlgebra
public import Mathlib.Order.Filter.Finite
import all OAI.NumberTheory.Transcendence.Henselian.SmoothAlgebra


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Correction
open OAI.NumberTheory.Transcendence

variable {R : Type} [CommRing R] {p : R}

/-- An affine algebra smooth off V(p). -/
structure Model (R : Type) [CommRing R] (p : R) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
  [fp : Algebra.FinitePresentation R A]
  [smooth : Algebra.Smooth R (Localization.Away (algebraMap R A p))]

attribute [instance] Model.ring Model.alg Model.fp Model.smooth

section
open MvPolynomial

structure Equations (D : Model R p) where
  ι : Type
  τ : Type
  [fi : Finite ι]
  [ft : Finite τ]
  x : ι → D.A
  f : τ → MvPolynomial ι R
  surj : Function.Surjective (aeval (R := R) x)
  ker : RingHom.ker (aeval x) = Ideal.span (Set.range f)

attribute [instance] Equations.fi Equations.ft

lemma equations (D : Model R p) : Nonempty (Equations D) := by
  obtain ⟨n, a, hs, s, h⟩ := Algebra.FinitePresentation.out (R := R) (A := D.A)
  let x := a ∘ X
  have w : aeval x = a := MvPolynomial.algHom_ext (aeval_X _)
  refine ⟨⟨Fin n, s, x, Subtype.val, by rw [w];exact hs, ?_⟩⟩
  rw [w, Subtype.range_val]
  exact h.symm

variable {D : Model R p} {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

lemma ev_map {ι : Type} (f : A →ₐ[R] B) (x : ι → A) (p : MvPolynomial ι R) :
    aeval (f ∘ x) p = f (aeval x p) := (DFunLike.congr_fun (comp_aeval x f) p).symm

namespace Equations

variable (e : Equations D)

def Zero (x : e.ι → A) : Prop := ∀ i, aeval x (e.f i) = 0

lemma zero : e.Zero e.x := fun i =>
  show e.f i ∈ RingHom.ker (aeval e.x) from e.ker.symm ▸ Ideal.subset_span ⟨i, rfl⟩

lemma map {x : e.ι → A} (hx : e.Zero x) (f : A →ₐ[R] B) : e.Zero (f ∘ x) := by
  intro i
  rw [ev_map, hx, map_zero]

lemma ext (f g : D.A →ₐ[R] A) (h : f ∘ e.x = g ∘ e.x) : f = g := by
  refine AlgHom.ext (e.surj.forall.mpr fun z => ?_)
  rw [← ev_map, ← ev_map, h]

lemma lift {x : e.ι → A} (hx : e.Zero x) : ∃ f : D.A →ₐ[R] A, f ∘ e.x = x := by
  have le : RingHom.ker (aeval (R := R) e.x) ≤ RingHom.ker (aeval x) := by
    rw [e.ker, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hx i
  refine ⟨(aeval e.x).liftOfSurjective e.surj (aeval x) le, funext fun i => ?_⟩
  rw [Function.comp_apply]
  calc
    _ = (aeval e.x).liftOfSurjective e.surj (aeval x) le (aeval (R := R) e.x (X i)) :=
      congrArg _ (aeval_X e.x i).symm
    _ = aeval x (X i) := AlgHom.liftOfSurjective_apply _ _ _ _ _
    _ = x i := aeval_X x i

end Equations
end

variable {D : Model R p}

open Polynomial in
/-- Fixed point property for contractive univariate polynomials. -/
def Solve (p : R) (U : Type*) [CommRing U] [Algebra R U] : Prop :=
  ∀ f : U[X], ∃ z, z = 1 + algebraMap R U p * f.eval z

section
variable {U : Type*} [CommRing U] [Algebra R U]

local notation "V" => Localization.Away (algebraMap R U p)
local notation "j" => algebraMap U V

open Polynomial in
lemma henselian (h : Solve p U) (J : Ideal V) (small : ∀ x ∈ J, x ∈ (j).range) :
    HenselianRing V J := by
  have hp : IsUnit (j (algebraMap R U p)) := by
    exact IsLocalization.Away.algebraMap_isUnit _
  have fix (c) (hc : c ∈ J) (g : Polynomial V) : ∃ t, t = 1 + c * g.eval t := by
    obtain ⟨d, rfl⟩ := hp.dvd (a := c)
    have hd : d ∈ J := by
      obtain ⟨w, e⟩ := hp.exists_left_inv
      simpa [← mul_assoc, e] using J.mul_mem_left w hc
    have l : C d * g ∈ lifts j :=
      (lifts_iff_coeff_lifts ..).mpr (fun n => by
        rw [coeff_C_mul]
        exact small _ (J.mul_mem_right _ hd))
    obtain ⟨f, ef⟩ := (mem_lifts _).mp l
    obtain ⟨z, hz⟩ := h f
    use j z
    nth_rw 1 [hz]
    rw [map_add, map_one, map_mul, ← eval_map_apply, ef, eval_mul, eval_C, mul_assoc]
  refine Henselian.of_fixed J ?_ ?_
  · intro c hc
    refine Ideal.mem_jacobson_bot.mpr (fun y => ?_)
    obtain ⟨t, e⟩ := fix c hc (- C y * X)
    simp only [eval_mul, eval_neg, eval_C, eval_X] at e
    exact isUnit_iff_exists_inv.mpr ⟨t, by linear_combination e⟩
  · intro c hc q
    obtain ⟨t, e⟩ := fix c hc (X^2 * q.comp (C c * X))
    simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_C] at e
    exact ⟨c*t, J.mul_mem_right _ hc, by linear_combination c*e⟩


open MvPolynomial

def Equations.Near (e : Equations D) (n : ℕ) (x : e.ι → U) : Prop :=
  ∀ i, (algebraMap R U p)^n ∣ aeval x (e.f i)

lemma infinitesimal (e : Equations D) (reg : IsRegular (algebraMap R U p))
    (h : Solve p U) (x : e.ι → U) (hx : ∀ n, e.Near n x) :
    ∃ y : e.ι → U, e.Zero y ∧ ∀ i, algebraMap R U p ∣ y i - x i := by
  let I := Ideal.span (Set.range (fun k => aeval x (e.f k)))
  let J := I.map j
  let M := Submonoid.powers (algebraMap R U p)
  have hp : IsUnit (j (algebraMap R U p)) := IsLocalization.Away.algebraMap_isUnit _
  have small (a) (ha : a ∈ J) : a ∈ (j).range := by
    obtain ⟨⟨⟨z, hz⟩, ⟨_, n, rfl⟩⟩, w⟩ := (IsLocalization.mem_map_algebraMap_iff M V).mp ha
    have le : I ≤ Ideal.span {(algebraMap R U p)^n} :=
      Ideal.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact Ideal.mem_span_singleton.mpr (hx n k))
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (le hz)
    change a * j ((algebraMap R U p)^n) = j (_ * b) at w
    rw [map_mul, map_pow, mul_comm a] at w
    exact ⟨b, (hp.pow n).mul_right_inj.mp w.symm⟩
  have := henselian h J small
  let t := IsScalarTower.toAlgHom R U V
  let q := Ideal.Quotient.mkₐ R J
  obtain ⟨f, ef⟩ := e.lift (x := q.comp t ∘ x) (fun k => by
    rw [ev_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem j (show aeval x (e.f k) ∈ I from Ideal.subset_span ⟨k, rfl⟩)))
  have u (z : Submonoid.powers (algebraMap R D.A p)) : IsUnit (f z) := by
    rcases z with ⟨_, n, rfl⟩
    rw [← IsScalarTower.algebraMap_apply] at hp
    simpa using (hp.map q).pow n
  let f' : Localization.Away (algebraMap R D.A p) →ₐ[R] _ := IsLocalization.liftAlgHom u
  obtain ⟨g, eg⟩ := Henselian.smooth_lift J f'
  let g' := g.comp (IsScalarTower.toAlgHom R D.A _)
  have hy (i) : g' (e.x i) - t (x i) ∈ J := by
    rw [← Ideal.Quotient.eq]
    change Ideal.Quotient.mk J (g (algebraMap D.A _ _)) = _
    rw [eg]
    unfold f'
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    exact congrFun ef i
  have mem (i) : ∃ y, t y = g' (e.x i) := by
    obtain ⟨b, w⟩ := small _ (hy i)
    exact ⟨b+x i, by rw [map_add, ← eq_sub_iff_add_eq];exact w⟩
  choose y ey using mem
  refine ⟨y, fun k => ?_, fun i => ?_⟩
  · have inj : Function.Injective t := IsLocalization.injective V
      (show M ≤ _ from Submonoid.powers_le.mpr reg.mem_nonZeroDivisors)
    apply inj
    rw [map_zero, ← ev_map, show t ∘ y = g' ∘ e.x from funext ey]
    exact e.map e.zero g' k
  · obtain ⟨_, ⟨n, rfl⟩, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M V I (y i - x i)).mp
      (show t _ ∈ J from by rw [map_sub, ey];exact hy i)
    have le : I ≤ Ideal.span {algebraMap R U p ^ (n+1)} :=
      Ideal.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact Ideal.mem_span_singleton.mpr (hx _ k))
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (le h)
    rw [pow_succ,mul_assoc] at ha
    exact ⟨a,(reg.pow n).1 ha⟩
end

/-! ### Uniform finite precision -/

open Filter

lemma Solve.quot {U : Type*} [CommRing U] [Algebra R U] (h : Solve p U) (I : Ideal U) :
    Solve p (U ⧸ I) := by
  intro f
  obtain ⟨f, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective f
  obtain ⟨z, hz⟩ := h f
  exact ⟨Ideal.Quotient.mk I z, by
    rw [Polynomial.eval_map_apply]
    exact (congrArg (Ideal.Quotient.mk I) hz).trans (by simp)⟩

lemma Solve.pi {U : ℕ → Type*} [∀ n, CommRing (U n)] [∀ n, Algebra R (U n)] (h : ∀ n, Solve p (U n)) :
    Solve p ((n : ℕ) → U n) := by
  intro f
  let q n := Pi.evalRingHom U n
  choose z hz using fun n => h n (f.map (q n))
  exact ⟨z, funext fun n => by
    change z n = q n (1 + _)
    rw [map_add, map_one, map_mul, ← Polynomial.eval_map_apply]
    exact hz n⟩

open MvPolynomial

universe u

/-- Uniform correction for a sequence of increasingly accurate inputs. -/
lemma correct (e : Equations D) {U : ℕ → Type u} [∀ n, CommRing (U n)] [∀ n, Algebra R (U n)]
    (reg : ∀ n, IsRegular (algebraMap R (U n) p)) (s : ∀ n, Solve p (U n))
    (x : ∀ n, e.ι → U n) (hx : ∀ n, e.Near n (x n)) :
    ∀ᶠ n in atTop, ∃ y, e.Zero y ∧
      ∀ i, (algebraMap R (U n) p) ∣ (y i - x n i) := by
  let I : Ideal (∀ n, U n) :=
    { carrier := {z | ∀ᶠ n in atTop, z n = 0}
      zero_mem' := Eventually.of_forall (fun _ => rfl)
      add_mem' := fun h k => (h.and k).mono fun _ w => by rw [Pi.add_apply, w.1, w.2, add_zero]
      smul_mem' := fun _ _ h => h.mono fun _ e => by rw [smul_eq_mul, Pi.mul_apply, e, mul_zero] }

  let q := Ideal.Quotient.mkₐ R I
  let t := Pi.evalAlgHom R U
  have eq (a b) : q a = q b ↔ ∀ᶠ n in atTop, t n a = t n b := by
    rw [show q a = q b ↔ a - b ∈ I from Ideal.Quotient.eq]
    exact eventually_congr (Eventually.of_forall fun _ => sub_eq_zero)
  have hreg : IsRegular (algebraMap R (_ ⧸ I) p) := by
    rw [Commute.isRegular_iff (.all _)]
    intro a b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I b
    change _ * q a = _ * q b → q a = q b
    rw [← q.commutes, ← map_mul, ← map_mul, eq, eq]
    intro h
    exact h.mono fun n hn => (reg n).1 (by simpa using hn)
  let X i n := x n i
  have hnear (k) : e.Near k (q ∘ X) := by
    intro i
    rw [ev_map, ← q.commutes, ← map_pow]
    choose! b h using (fun n (h : k ≤ n) => (pow_dvd_pow _ h).trans (hx n i))
    refine ⟨q b, ?_⟩
    rw [← map_mul, eq]
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [← ev_map, map_mul, map_pow, AlgHom.commutes]
    exact h n hn
  obtain ⟨y, hy, hk⟩ := infinitesimal e hreg ((Solve.pi s).quot I) _ hnear
  choose Y hY using fun i => Ideal.Quotient.mkₐ_surjective R I (y i)
  obtain rfl : q ∘ Y = y := funext hY
  have sol : ∀ᶠ n in atTop, e.Zero (t n ∘ Y) :=
    eventually_all.mpr (fun i => by
      have z := hy i
      rw [ev_map, ← map_zero q, eq] at z
      simpa only [ev_map, map_zero] using z)
  have bd (i) : ∀ᶠ n in atTop, algebraMap R (U n) p ∣ (t n ∘ Y) i - x n i := by
    obtain ⟨a,g⟩ := hk i
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective R I a
    rw [Function.comp_apply, Function.comp_apply, ← q.commutes,
      ← map_mul, ← map_sub, eq] at g
    filter_upwards [g] with n hn
    rw [map_mul, (t n).commutes, map_sub] at hn
    exact ⟨_,hn⟩
  filter_upwards [sol, eventually_all.mpr bd] with n h g
  exact ⟨_, h, g⟩

lemma correct_uniform (e : Equations D) :
    ∃ n, ∀ (U : Type u) [CommRing U] [Algebra R U],
      IsRegular (algebraMap R U p) → Solve p U →
      ∀ x : e.ι → U, e.Near n x →
        ∃ y, e.Zero y ∧ ∀ i, (algebraMap R U p) ∣ (y i - x i) := by
  by_contra! h
  choose U c a r s x hx bad using h
  obtain ⟨n, y, hy, hy'⟩ := (correct e r s x hx).exists
  obtain ⟨i, hi⟩ := bad n y hy
  exact hi (hy' i)

open Polynomial in
lemma solve {U : Type*} [CommRing U] [Algebra R U] (I : Ideal U) [HenselianRing U I]
    (hp : algebraMap R U p ∈ I) : Solve p U := by
  intro f
  obtain ⟨q,e⟩ := Henselian.taylor2 f 1
  let t := algebraMap R U p
  let d := (derivative f).eval 1
  have : IsUnit (1-t*d) := by
    apply Henselian.isUnit I
    rw [map_sub, map_one, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    simp
  obtain ⟨u,hu⟩ := this.exists_right_inv
  obtain ⟨x, -, hx⟩ := Henselian.solve_finite I (t*f.eval 1*u)
    (by simpa using I.mul_mem_right u (I.mul_mem_right (f.eval 1) hp)) (Polynomial.C (t*u) * q)
  rw [Polynomial.eval_mul,Polynomial.eval_C] at hx
  refine ⟨x+1, ?_⟩
  rw [e]
  change x + 1 = 1 + t * (_ + x*d + _)
  linear_combination (1-t*d) * hx + t * (f.eval 1 + x^2 * q.eval x) * hu

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Correction
