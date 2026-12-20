module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality

/-!
# Scalar representatives for ultrapowers

An ordinary ultrapower (countably incomplete) of a system linear over an algebraically closed
countable field can be given a linear structure over an uncountable extension,
by scalar sequences. Here we provide the field-theory input. Using
the complex field lets us avoid varying the scalar field with the filter.
-/

noncomputable section
open Filter
namespace OAI.NumberTheory.BSD.RADCOM

universe u

/-- Representatives of a field extension in an ultrapower. These suffice
to extend scalars by pointwise operations in suitable ultralimit systems. -/
public structure ScalarReps {ι : Type*} (U : Ultrafilter ι)
    (k K : Type*) [Field k] [Field K] [Algebra k K] where
  rep : K → ι → k
  base (a : k) : ∀ᶠ i in (U : Filter _), rep (algebraMap k K a) i = a
  add (a b : K) : ∀ᶠ i in (U : Filter _), rep (a + b) i = rep a i + rep b i
  mul (a b : K) : ∀ᶠ i in (U : Filter _), rep (a * b) i = rep a i * rep b i

namespace ScalarReps

public section
variable {ι k K : Type*} {U : Ultrafilter ι} [Field k] [Field K]
  [Algebra k K] (r : ScalarReps U k K)

lemma zero : ∀ᶠ i in (U : Filter _), r.rep 0 i = 0 := by simpa using r.base 0

lemma one : ∀ᶠ i in (U : Filter _), r.rep 1 i = 1 := by simpa using r.base 1

/-- Constant scalar representatives for no extension. -/
@[expose]
def const (U : Ultrafilter ι) (k : Type*) [Field k] : ScalarReps U k k where
  rep x _ := x
  base _ := Eventually.of_forall fun _ => rfl
  add _ _ := Eventually.of_forall fun _ => rfl
  mul _ _ := Eventually.of_forall fun _ => rfl
end

section embedding
/- General embedding of a continuum extension. -/
open Cardinal

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {F : Type u} [Field F] [Algebra k F] [IsAlgClosed F]

private lemma embFromBasis {ι : Type} {x : ι → K} {y : ι → F}
    (hx : IsTranscendenceBasis k x) (hy : AlgebraicIndependent k y) :
    Nonempty (K →ₐ[k] F) := by
  let A := Algebra.adjoin k (Set.range x)
  let g : A →ₐ[k] F := (MvPolynomial.aeval y).comp hx.1.aevalEquiv.symm.toAlgHom
  let : Algebra A F := g.toRingHom.toAlgebra
  have hF : Module.IsTorsionFree A F := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (by
      change Function.Injective ((MvPolynomial.aeval y) ∘ _)
      exact Function.Injective.comp hy hx.1.aevalEquiv.symm.injective)
  have talg : Algebra.IsAlgebraic A K := hx.isAlgebraic
  have tower : IsScalarTower k A F :=
    IsScalarTower.of_algebraMap_eq' (by ext; exact (g.commutes _).symm)
  exact ⟨(IsAlgClosed.lift : K →ₐ[A] F).restrictScalars k⟩

private lemma embOfLarge [Countable k] (hK : #K ≤ 𝔠) (hF : 𝔠 ≤ #F) :
    Nonempty (K →ₐ[k] F) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k F
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _
    ht mk_le_aleph0 (aleph0_lt_continuum.trans_le hF)
  rw [lift_id, lift_id] at he
  have hcard : lift.{u} #s ≤ lift.{0} #t := by
    rw [← he]
    exact (lift_le.mpr ((mk_subtype_le _).trans hK)).trans (by simpa using hF)
  obtain ⟨e⟩ := lift_mk_le'.mp hcard
  exact embFromBasis hs (ht.1.comp e e.injective)

end embedding

section germ
variable {ι : Type u} {U : Ultrafilter ι} {k : Type} [Field k]
local notation "k*" => Germ (U : Filter ι) k

open Cardinal

omit [Field k] in
private lemma large [Infinite k] (h : ∃ n : ι → ℕ, Tendsto n U atTop) : 𝔠 ≤ #(k*) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨code, hc⟩ := Countable.exists_injective_nat (List Bool)
  let val (x : ℕ → Bool) (i : ι) : k :=
    Infinite.natEmbedding k <| code <| List.ofFn fun j : Fin (n i) => x j
  have inj : Function.Injective (fun x => (val x : k*)) := by
    intro x y eq
    have ev := Germ.coe_eq.mp eq
    funext j
    obtain ⟨i, hi, hj⟩ := (ev.and (hn.eventually (eventually_gt_atTop j))).exists
    exact congrFun (List.ofFn_injective (hc ((Infinite.natEmbedding k).injective hi))) ⟨j, hj⟩
  simpa [mk_arrow] using lift_mk_le'.mpr ⟨⟨_, inj⟩⟩

open Polynomial

private lemma closed [IsAlgClosed k] : IsAlgClosed (k*) := by
  apply IsAlgClosed.of_exists_root
  intro p mon irr
  let q : (ι → k) →+* (k*) := Germ.coeRingHom _
  have hl : p ∈ Polynomial.lifts q :=
    (lifts_iff_coeff_lifts _).mpr fun _ => Quotient.exists_rep _
  obtain ⟨f, hf, hd, hm⟩ := lifts_and_degree_eq_and_monic hl mon
  let ev (i : ι) := Pi.evalRingHom (fun _ => k) i
  have each (i) := IsAlgClosed.exists_root (f.map (ev i))
    (by rw [hm.degree_map, hd]; exact irr.degree_pos.ne')
  choose x hx using each
  have root : f.eval x = 0 := by
    funext i
    change ev i (f.eval x) = 0
    rw [← eval₂_at_apply, ← eval_map]
    exact hx i
  refine ⟨q x, ?_⟩
  rw [← hf, eval_map, eval₂_at_apply, root, map_zero]

private def diag : k →+* (k*) where
  toFun x := (fun _ => x : ι → k)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Representatives for an algebraic action of the complex numbers. -/
public theorem exists_complex [Countable k] [IsAlgClosed k] [Algebra k ℂ]
    (h : ∃ n : ι → ℕ, Tendsto n U atTop) :
    Nonempty (ScalarReps U k ℂ) := by
  let : Algebra k (k*) := diag.toAlgebra
  have : IsAlgClosed (k*) := closed
  obtain ⟨e⟩ := embOfLarge (k := k) mk_complex.le (large (k := k) h)
  have repr (z : ℂ) : ∃ f : ι → k, (f : k*) = e z := Quotient.exists_rep _
  choose rep hr using repr
  refine ⟨⟨rep, ?_, ?_, ?_⟩⟩
  · intro x
    change rep _ =ᶠ[(U : Filter ι)] fun _ => x
    exact Germ.coe_eq.mp ((hr _).trans (e.commutes x))
  · intro a b
    change rep _ =ᶠ[(U : Filter ι)] rep a + rep b
    apply Germ.coe_eq.mp
    rw [hr, map_add, ← hr, ← hr]
    rfl
  · intro a b
    change rep _ =ᶠ[(U : Filter ι)] rep a * rep b
    apply Germ.coe_eq.mp
    rw [hr, map_mul, ← hr, ← hr]
    rfl

end germ
end ScalarReps
end OAI.NumberTheory.BSD.RADCOM
