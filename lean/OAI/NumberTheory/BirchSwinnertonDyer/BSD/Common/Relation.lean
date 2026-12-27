module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Law
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CyclicInertia
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Character relations among Artin representations

* `Combo`: an integral linear relation
* `Conj`: complex conjugation

Given either relation, it persists for traces on any subgroup invariants,
via finite averaging.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Module
open scoped ComplexConjugate BigOperators

namespace BSD.Common

section Trace

variable {G Q V : Type*} [Group G] [Group Q] [Fintype Q]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Character on subgroup invariants via any suitable finite quotient and
section. -/
theorem trace_inertia (ρ : Representation ℂ G V) (H : Subgroup G) (φ : H →* Q)
    (h : φ.ker ≤ ρ.ker.comap H.subtype) (s : Q → H) (hs : Function.RightInverse s φ)
    (g : Subgroup.normalizer (H : Set G)) :
    (inertiaRep ρ H).character g = 𝔼 x, ρ.character ((g : G) * s x) := by
  have he (x y : H) (hx : φ x = φ y) : ρ x = ρ y := by
    have hxy : x * y⁻¹ ∈ φ.ker := by simp [hx]
    have hρ : ρ (x * y⁻¹ : H) = 1 := h hxy
    rw [← mul_one (ρ x), ← map_one ρ, ← inv_mul_cancel (y : G),
      map_mul, ← mul_assoc, ← map_mul]
    simpa using congrArg (· * ρ y) hρ
  let P := (Fintype.card Q : ℂ)⁻¹ • ∑ x, ρ (s x)
  have hHP (y : H) : ρ y * P = P := by
    dsimp [P]
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft (φ y))
    intro x
    rw [← map_mul]
    exact he (y * s x) _ (by rw [map_mul, hs, hs]; rfl)
  let i := (inertiaSpace ρ H).subtype
  let p := (inertiaRep ρ H g) ∘ₗ P.codRestrict (inertiaSpace ρ H)
    (fun v y => DFunLike.congr_fun (hHP y) v)
  have hp : p ∘ₗ i = inertiaRep ρ H g := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change ρ g (P v) = ρ g v
    congr 1
    have hv (x : Q) : ρ (s x) v = v := v.2 (s x)
    simp [P, LinearMap.sum_apply, hv]
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (NeZero.ne _)]
  rw [Representation.character, ← hp, LinearMap.trace_comp_comm']
  change LinearMap.trace ℂ V (ρ g * P) = _
  simp [P, Finset.mul_sum, Fintype.expect_eq_sum_div_card,
    Representation.character, div_eq_inv_mul]

end Trace

namespace ArtinRep

variable {K ι : Type} [Field K]

/-- Simultaneous averaging for a finite family. -/
theorem trace_sample [CharZero K] [Finite ι] (A : ι → ArtinRep K)
    (H : Subgroup (GalAbs K)) (g : Subgroup.normalizer (H : Set (GalAbs K))) :
    ∃ (Q : Type) (_ : Fintype Q) (s : Q → H), ∀ i,
      (inertiaRep (A i).ρ H).character g = 𝔼 x, (A i).character ((g : GalAbs K) * s x) := by
  let φ : H →* ∀ i, (A i).Image :=
    MonoidHom.pi fun i => (QuotientGroup.mk' (A i).ρ.ker).comp H.subtype
  let : ∀ i, Finite (A i).Image := fun i => (A i).finite_image
  let := Fintype.ofFinite φ.range
  obtain ⟨s, hs⟩ := φ.rangeRestrict_surjective.hasRightInverse
  refine ⟨φ.range, inferInstance, s, fun i => trace_inertia _ _ φ.rangeRestrict ?_ s hs g⟩
  intro x hx
  have h : φ x = 1 := congrArg Subtype.val (show φ.rangeRestrict x = 1 from hx)
  change (x : GalAbs K) ∈ (A i).ρ.ker
  exact (QuotientGroup.eq_one_iff _).mp (congrFun h i)

variable [Fintype ι]

/-- Character relation with integer coefficients. -/
def Combo (A : ArtinRep K) (B : ι → ArtinRep K) (c : ι → ℤ) : Prop :=
  ∀ g, A.character g = ∑ i, (c i : ℂ) * (B i).character g

/-- Conjugate characters. -/
def Conj (A B : ArtinRep K) : Prop :=
  ∀ g, A.character g = conj (B.character g)

@[simp] lemma character_one (A : ArtinRep K) :
    A.character 1 = A.dim :=
  A.ρ.char_one

lemma invDim_eq (A : ArtinRep K) :
    A.invDim = finrank ℂ (inertiaSpace A.ρ ⊤) := by
  have he : inertiaSpace A.ρ ⊤ = A.ρ.invariants := by
    ext
    rw [mem_inertiaSpace]
    exact ⟨fun h g => h g trivial, fun h g _ => h g⟩
  rw [he]

namespace Combo

variable {A : ArtinRep K} {B : ι → ArtinRep K} {c : ι → ℤ}

lemma dim (h : Combo A B c) : (A.dim : ℤ) = ∑ i, c i * (B i).dim := by
  apply Int.cast_injective (α := ℂ)
  simpa using h 1

variable [CharZero K]

theorem inertia (h : Combo A B c) (H : Subgroup (GalAbs K))
    (g : Subgroup.normalizer (H : Set (GalAbs K))) :
    (inertiaRep A.ρ H).character g =
      ∑ i, (c i : ℂ) * (inertiaRep (B i).ρ H).character g := by
  obtain ⟨Q, _, s, hs⟩ := trace_sample (fun i => Option.elim i A B) H g
  have hi (i : ι) : (inertiaRep (B i).ρ H).character g =
      𝔼 x, (B i).character ((g : GalAbs K) * s x) := hs (some i)
  refine (hs none).trans ?_
  unfold Combo at h
  simp_rw [Option.elim_none, h, Finset.expect_sum_comm, hi, Finset.mul_expect]

lemma inertiaDim (h : Combo A B c) (H : Subgroup (GalAbs K)) :
    (finrank ℂ (inertiaSpace A.ρ H) : ℤ) =
      ∑ i, c i * finrank ℂ (inertiaSpace (B i).ρ H) := by
  apply Int.cast_injective (α := ℂ)
  simpa [Representation.char_one] using h.inertia H 1

lemma invDim (h : Combo A B c) : (A.invDim : ℤ) = ∑ i, c i * (B i).invDim := by
  simp_rw [invDim_eq]
  exact h.inertiaDim _

end Combo

namespace Conj

variable {A B : ArtinRep K}

lemma symm (h : Conj A B) : Conj B A := by
  intro g
  rw [h g, starRingEnd_self_apply]

lemma dim (h : Conj A B) : A.dim = B.dim := by
  simpa using h 1

variable [CharZero K]

theorem inertia (h : Conj A B) (H : Subgroup (GalAbs K))
    (g : Subgroup.normalizer (H : Set (GalAbs K))) :
    (inertiaRep A.ρ H).character g = conj ((inertiaRep B.ρ H).character g) := by
  obtain ⟨Q, _, s, hs⟩ := trace_sample (fun i => cond i A B) H g
  refine (hs true).trans (Eq.trans ?_ (congrArg _ (hs false).symm))
  unfold Conj at h
  simp [h, Fintype.expect_eq_sum_div_card]

lemma inertiaDim (h : Conj A B) (H : Subgroup (GalAbs K)) :
    finrank ℂ (inertiaSpace A.ρ H) = finrank ℂ (inertiaSpace B.ρ H) := by
  simpa [Representation.char_one] using h.inertia H 1

lemma invDim (h : Conj A B) : A.invDim = B.invDim := by
  rw [invDim_eq, invDim_eq]
  exact h.inertiaDim _

end Conj

lemma conj_dual [CharZero K] (A : ArtinRep K) : Conj A.dual A :=
  A.character_dual

lemma invDim_le (A : ArtinRep K) : A.invDim ≤ A.dim :=
  Submodule.finrank_le _

@[simp] lemma invDim_triv : (triv K).invDim = 1 := by
  have : (triv K).ρ.invariants = ⊤ := eq_top_iff.mpr fun _ _ _ => rfl
  rw [FiniteRep.invDim, this, finrank_top]
  exact dim_triv

lemma invDim_eq_dim_iff (A : ArtinRep K) :
    A.invDim = A.dim ↔ A.ρ = Representation.trivial _ _ _ := by
  constructor
  · intro h
    have h : A.ρ.invariants = ⊤ := Submodule.eq_top_of_finrank_eq h
    ext g x
    exact (show x ∈ A.ρ.invariants by simp [h]) g
  · intro h
    have : A.ρ.invariants = ⊤ := by
      rw [h]; exact eq_top_iff.mpr fun _ _ _ => rfl
    rw [FiniteRep.invDim, this, finrank_top]

end ArtinRep

end BSD.Common

namespace BSD.Common

variable {K E : Type} [Field K] [Field E] [Algebra K E]
    [Normal K E] [FiniteDimensional K E]

namespace FiniteRep

variable (U : FiniteRep ℂ Gal(E/K))

theorem character_inertia_artin (i : E →ₐ[K] AlgebraicClosure K)
    (H : Subgroup (GalAbs K)) (g : Subgroup.normalizer (H : Set (GalAbs K))) :
    (inertiaRep U.artin.ρ H).character g =
      (Law.coset (H.map (GalAbs.quotient i).toMonoidHom) (GalAbs.quotient i g)).expect
        U.character := by
  let φ := (GalAbs.quotient i).toMonoidHom
  let Q := H.map φ
  let q : H →* Q := (φ.comp H.subtype).codRestrict Q (fun x => ⟨x, x.2, rfl⟩)
  have hq : Function.Surjective q := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x,hx⟩, rfl⟩
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  have he (x : Q) : GalAbs.quotient i (s x) = x := congrArg Subtype.val (hs x)
  have hk : q.ker ≤ U.artin.ρ.ker.comap H.subtype := by
    intro x hx
    have hi : (x : GalAbs K) ∈ (GalAbs.quotient i).ker :=
      show φ x = 1 from congrArg Subtype.val (show q x = 1 from hx)
    rw [GalAbs.quotient_ker_eq i IsAlgClosed.lift] at hi
    change U.ρ (GalAbs.quotient IsAlgClosed.lift x) = 1
    rw [show GalAbs.quotient _ _ = 1 from hi, map_one]
  let := Fintype.ofFinite Q
  rw [trace_inertia _ _ q hk s hs]
  change _ = (Law.coset Q _).expect U.character
  rw [Law.expect_coset, Fintype.expect_eq_sum_div_card]
  simp_rw [← show U.artin.character = U.artin.ρ.character from rfl,
    U.character_artin i, map_mul, he]
  simp [Complex.real_smul, Nat.card_eq_fintype_card, div_eq_inv_mul]

theorem invDim_artin : U.artin.invDim = U.invDim := by
  change finrank ℂ U.artin.ρ.invariants = finrank ℂ U.ρ.invariants
  apply congrArg (fun S : Submodule ℂ U => finrank ℂ S)
  ext x
  constructor
  · intro h σ
    obtain ⟨g, rfl⟩ := GalAbs.quotient_surjective IsAlgClosed.lift σ
    exact h g
  · intro h g
    exact h _

end FiniteRep

namespace Irr

variable (r : Irr Gal(E/K))

theorem character_inertia_artin (i : E →ₐ[K] AlgebraicClosure K)
    (H : Subgroup (GalAbs K)) (g : Subgroup.normalizer (H : Set (GalAbs K))) :
    (inertiaRep r.artin.ρ H).character g =
      (Law.coset (H.map (GalAbs.quotient i).toMonoidHom) (GalAbs.quotient i g)).expect
        r.char := by
  rw [← r.character_rep]
  exact (FiniteRep.of r.rep).character_inertia_artin i H g

theorem invDim_artin [Decidable (r = 1)] :
    r.artin.invDim = if r = 1 then 1 else 0 := by
  classical
  rw [artin, FiniteRep.invDim_artin]
  apply Nat.cast_injective (R := ℂ)
  change (finrank ℂ r.rep.invariants : ℂ) = _
  let := Fintype.ofFinite Gal(E/K)
  rw [← Representation.character_invariants_dim, character_rep]
  by_cases h : r = 1
  · simp [h]
  · simpa [h] using orthogonality r 1

end Irr

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
