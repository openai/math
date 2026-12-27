module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Linear
public import Mathlib.RingTheory.Valuation.ValuationSubring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Normalization
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
The saturation bound for a full linear system via its normalized section ring.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection
namespace LinSys

variable {K F : Type} [Field K] [Field F] [Algebra K F]

def Dominated (V : LinSys K F) (x : F) : Prop :=
  ∀ v : ValuationSubring F, (∀ z : K, algebraMap K F z ∈ v) →
    ∃ y ∈ V.space, v.valuation x ≤ v.valuation y

open Polynomial


def reesRing (V : LinSys K F) : Subalgebra K F[X] :=
  Algebra.adjoin K ↑(V.space.map ((monomial 1).restrictScalars K))

instance (V : LinSys K F) : Algebra.FiniteType K V.reesRing := by
  rw [← Subalgebra.fg_iff_finiteType]
  obtain ⟨s,hs⟩ := V.fg.map ((monomial 1).restrictScalars K)
  exact ⟨s, by rw [reesRing, ← hs, Algebra.adjoin_span]⟩

variable {V : LinSys K F}

lemma monomial_mem_reesRing {n : ℕ} {x : F} (hx : x ∈ (V ^ n).space) :
    monomial n x ∈ V.reesRing := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    obtain ⟨z,rfl⟩ := Submodule.mem_one.mp hx
    simpa [algebraMap_apply] using V.reesRing.algebraMap_mem z
  | succ n ih =>
    rw [pow_succ, space_mul] at hx
    refine Submodule.mul_induction_on (C := fun x => monomial (n+1) x ∈ V.reesRing) hx ?_ ?_
    · intro x hx y hy
      rw [← monomial_mul_monomial]
      exact mul_mem (ih hx) (Algebra.subset_adjoin ⟨y,hy,rfl⟩)
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy

lemma coeff_mem_of_mem_reesRing {f : F[X]} (hf : f ∈ V.reesRing) (n : ℕ) :
    f.coeff n ∈ (V ^ n).space := by
  unfold reesRing at hf
  induction hf using Algebra.adjoin_induction generalizing n with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    change (monomial 1 y).coeff n ∈ _
    rw [coeff_monomial]
    split
    · subst n; rwa [pow_one]
    · exact zero_mem _

  | algebraMap r =>
    rw [algebraMap_apply, coeff_C]
    split
    · subst n
      rw [pow_zero]
      exact Submodule.mem_one.mpr ⟨r,rfl⟩
    · exact zero_mem _
  | add x y _ _ hx hy =>
    rw [coeff_add]
    exact add_mem (hx _) (hy _)
  | mul x y _ _ hx hy =>
    rw [coeff_mul]
    apply Submodule.sum_mem
    intro ij hij
    rw [← Finset.mem_antidiagonal.mp hij, pow_add]
    exact Submodule.mul_mem_mul (hx _) (hy _)

lemma Full.isFractionRing (h : V.Full) :
    IsFractionRing V.reesRing (FractionRing F[X]) := by
  let R := V.reesRing
  let L := FractionRing F[X]
  let i := algebraMap F[X] L
  have inj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R F[X] L]
    exact (IsFractionRing.injective F[X] L).comp Subtype.val_injective
  let j : FractionRing R →+* L := IsFractionRing.lift inj
  let S := j.fieldRange
  have mem (n : ℕ) (x : F) (hx : x ∈ (V ^ n).space) : i (monomial n x) ∈ S := by
    let t : R := ⟨_, monomial_mem_reesRing hx⟩
    refine ⟨algebraMap R (FractionRing R) t, ?_⟩
    unfold j
    rw [IsFractionRing.lift_algebraMap, IsScalarTower.algebraMap_apply R F[X] L]
    rfl
  have mem' (f : F[X]) : i f ∈ S := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
    | monomial n x =>
      obtain ⟨b,hb,hb0⟩ := (V ^ n).exists_ne
      obtain ⟨m,a,ha,ha0,hax⟩ := h.exists_den (x / b)
      have nz : i (monomial m a) ≠ 0 :=
        (map_ne_zero_iff i (IsFractionRing.injective F[X] L)).mpr
          (mt (monomial_eq_zero_iff ..).mp ha0)
      rw [← mul_div_cancel_right₀ (i (monomial n x)) nz, ← map_mul, monomial_mul_monomial]
      refine S.div_mem (mem _ _ ?_) (mem m a ha)
      rw [show x*a = b * (a * (x / b)) from by field_simp, pow_add]
      exact Submodule.mul_mem_mul hb hax

  let j' : FractionRing R →ₐ[R] L := { j with commutes' := IsFractionRing.lift_algebraMap inj }
  refine IsFractionRing.of_algEquiv (AlgEquiv.ofBijective j' ⟨j'.injective, fun z => ?_⟩)
  change z ∈ S
  obtain ⟨f,g,_,rfl⟩ := IsFractionRing.div_surjective F[X] z
  exact S.div_mem (mem' f) (mem' g)

lemma integral_of_valuations {R L : Type} [CommRing R] [Field L] [Algebra R L] (x : L)
    (h : ∀ v : ValuationSubring L, (∀ r : R, algebraMap R L r ∈ v) → x ∈ v) :
    IsIntegral R x := by
  change x ∈ (integralClosure R L).toSubring
  by_contra hx
  obtain ⟨v,hv,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
  exact hn (h v fun r => hv ((integralClosure R L).algebraMap_mem r))

lemma integral_monomial (n : ℕ) (x : F) (hx : (V ^ n).Dominated x) :
    IsIntegral V.reesRing (algebraMap F[X] (FractionRing F[X]) (monomial n x)) := by
  let R := V.reesRing
  let L := FractionRing F[X]
  let i := algebraMap F[X] L
  apply integral_of_valuations
  intro v hv
  have h (f : F[X]) (hf : f ∈ R) : i f ∈ v := by
    have := hv ⟨f,hf⟩
    rwa [IsScalarTower.algebraMap_apply V.reesRing F[X] L] at this
  let w := v.comap (i.comp C)
  have hw (z : K) : algebraMap K F z ∈ w := h _
    (by simpa [algebraMap_apply] using R.algebraMap_mem z)
  obtain ⟨y,hy,hle⟩ := hx w hw
  obtain ⟨a,rfl⟩ := (w.valuation_le_iff ..).mp hle
  rw [← C_mul_monomial, map_mul]
  exact v.mul_mem _ _ a.property (h _ (monomial_mem_reesRing hy))

lemma exists_conductor (R L : Type) [CommRing R] [Field L] [Algebra R L]
    [IsFractionRing R L] [Module.Finite R (integralClosure R L)] :
    ∃ a : R, a ≠ 0 ∧ ∀ x : L, IsIntegral R x → IsLocalization.IsInteger R (a • x) := by
  have fg : (integralClosure R L).toSubmodule.FG := Module.Finite.iff_fg.mp
    (inferInstanceAs (Module.Finite R (integralClosure R L)))
  obtain ⟨s,hs⟩ := fg
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) s
  refine ⟨a, ?_, ?_⟩
  · have : IsDomain R := Function.Injective.isDomain _ (IsFractionRing.injective R L)
    exact nonZeroDivisors.ne_zero a.prop
  intro x hx
  change x ∈ (integralClosure R L).toSubmodule at hx
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ha x hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    rw [smul_add]
    exact IsLocalization.isInteger_add hx hy
  | smul r y _ hy =>
    rw [smul_comm]
    exact IsLocalization.isInteger_smul hy

/-- Uniform bound on saturation in all degrees. -/
lemma Full.exists_bound (h : V.Full) :
    ∃ a : Fˣ, ∃ m : ℕ, ∀ n : ℕ, ∀ x, (V ^ n).Dominated x →
      (a:F)*x ∈ (V ^ (m+n)).space := by
  have := h.isFractionRing
  let R := V.reesRing
  let L := FractionRing F[X]
  have := finite_normalization K R L
  obtain ⟨p,hp,cond⟩ := exists_conductor R L
  have hp' : (p:F[X]) ≠ 0 := fun h => hp (Subtype.ext h)
  let m := (p:F[X]).natDegree
  refine ⟨Units.mk0 (p.val.coeff m) (leadingCoeff_ne_zero.mpr hp'),m,?_⟩
  intro n x hx
  obtain ⟨q,hq⟩ := cond _ (integral_monomial n x hx)
  have e : (q:F[X]) = p.val * monomial n x := by
    apply IsFractionRing.injective F[X] L
    rw [map_mul]
    simpa only [Algebra.smul_def, IsScalarTower.algebraMap_apply R F[X] L] using! hq
  change p.val.coeff m * x ∈ _
  rw [← coeff_mul_monomial p.val n, ← e]
  exact coeff_mem_of_mem_reesRing q.prop _

end LinSys

open LinSys

theorem rr_finite_impl (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F]
    (V : Submodule K F) [Module.Finite K V] :
    ∃ W : Submodule K F, Module.Finite K W ∧
      ∀ x, (∀ v : ValuationSubring F, (∀ z : K, algebraMap K F z ∈ v) →
        ∃ y ∈ V, v.valuation x ≤ v.valuation y) → x ∈ W := by
  obtain ⟨U,hU⟩ := exists_full K F
  let W : LinSys K F :=
    ⟨U.space ⊔ V, U.fg.sup (Module.Finite.iff_fg.mp inferInstance),
     ne_bot_of_le_ne_bot U.ne le_sup_left⟩
  have hw : W.Full := hU.mono (show U.space ≤ U.space ⊔ V from le_sup_left)
  have le : V ≤ W.space := le_sup_right
  obtain ⟨a,m,h⟩ := hw.exists_bound
  refine ⟨(line K a⁻¹ * W ^ (m+1)).space, inferInstance, ?_⟩
  intro x hx
  rw [mem_line_mul]
  refine ⟨a.val * x, h 1 x ?_, by simp⟩
  rw [pow_one]
  intro v hv
  obtain ⟨y,hy,hxy⟩ := hx v hv
  exact ⟨y,le hy,hxy⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection
