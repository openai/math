module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pieces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Instance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FixedField
import Mathlib.FieldTheory.IsSepClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace

/-!
# Trace input hypotheses; field degrees and conjugate characters

Basic operations for working with `Quality`. In particular, in the
semisimple setting one can subtract a direct summand (if it satisfies
the same hypotheses).
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

public section

namespace BSDSpec.Trace.Transfer

open BSD Filter NumberField
open scoped Abelian

variable {K : Type} [Field K] [NumberField K] [Places K]
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    {V W U : Rho (GalAbs K)} {E : IntermediateField ℚ ℂ} {α β : ℝ}

namespace Quality

lemma iso (h : Quality (standard K) ℓ E α V) (e : V.Iso W) :
    Quality (standard K) ℓ E α W :=
  ⟨h.finite, h.nonneg, e.char_eq ▸ h.weak,
    h.unram.mono fun _ hv => hv.trans_eq e.ker_eq, e.char_eq ▸ h.small⟩

lemma weaken (h : Quality (standard K) ℓ E α V) (hle : α ≤ β) :
    Quality (standard K) ℓ E β V := by
  obtain ⟨C, hC, hs⟩ := h.small
  refine ⟨h.finite, h.nonneg.trans hle, h.weak, h.unram, C, hC,
    hs.mono fun v hv => ⟨hv.1, hv.2.1, fun σ => (hv.2.2 σ).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (FPlace.one_lt_q v).le) hle) hC.le

lemma sub_piece (h : Quality (standard K) ℓ E α V) (hw : Quality (standard K) ℓ E α W)
    (e : V.Iso (W.prod U)) : Quality (standard K) ℓ E α U := by
  have hc (g) : U.char g = V.char g - W.char g := by
    rw [e.char_eq, Rho.char_prod]
    abel
  obtain ⟨C, hC, hs⟩ := h.small
  obtain ⟨D, hD, ht⟩ := hw.small
  refine ⟨h.finite, h.nonneg, (h.weak.sub hw.weak).congr (fun _ => (hc _).symm),
    ?_, C + D, by positivity, ?_⟩
  · refine h.unram.mono fun v hv => ?_
    rw [e.ker_eq, Rho.ker_prod] at hv
    exact hv.trans inf_le_right
  · filter_upwards [hs, ht] with v hv hv'
    rw [Function.comp_apply, hc]
    refine ⟨E.sub_mem hv.1 hv'.1, hv.2.1.sub hv'.2.1, fun σ => ?_⟩
    rw [map_sub, add_mul]
    exact (norm_sub_le ..).trans (add_le_add (hv.2.2 σ) (hv'.2.2 σ))

lemma tprod (h : Quality (standard K) ℓ E α V) (hw : Quality (standard K) ℓ E β W) :
    Quality (standard K) ℓ E (α + β) (V.tprod W) := by
  obtain ⟨C, hC, hs⟩ := h.small
  obtain ⟨D, hD, ht⟩ := hw.small
  refine ⟨h.finite, add_nonneg h.nonneg hw.nonneg,
    (h.weak.mul hw.weak).congr (fun _ => (V.char_tprod W _).symm),
    (h.unram.and hw.unram).mono (fun _ hv => (le_inf hv.1 hv.2).trans (V.le_ker_tprod W)),
    C * D, by positivity, ?_⟩
  filter_upwards [hs, ht] with v hv hv'
  rw [Function.comp_apply, Rho.char_tprod]
  refine ⟨E.mul_mem hv.1 hv'.1, hv.2.1.mul hv'.2.1, fun σ => ?_⟩
  have hq : 0 < ((standard K).q v : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (FPlace.one_lt_q v)
  rw [map_mul, norm_mul, Real.rpow_add hq, mul_mul_mul_comm]
  exact mul_le_mul (hv.2.2 σ) (hv'.2.2 σ) (by positivity) (by positivity)

lemma artin (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (hE : FiniteDimensional ℚ E)
    (hv : V.Artin) (hc : ∀ g, V.char g ∈ E) :
    Quality (standard K) ℓ E 0 V := by
  have := hv.finite_quotient
  refine ⟨hE, le_rfl, (hv.soft ℓ).char, FPlace.eventually_inertia_le hv,
    V.dim + 1, by positivity, Eventually.of_forall fun v => ?_⟩
  refine ⟨hc _, V.isIntegral_char _, fun σ => (V.norm_map_char_le _ σ).trans ?_⟩
  simp

lemma line_tate (K : Type) [Field K] [NumberField K] [Places K]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (hE : FiniteDimensional ℚ E) (n : ℕ) :
    Quality (standard K) ℓ E n (Rho.line (cyclo K ℓ ^ n)) := by
  have hf : ∀ᶠ v : FPlace K in cofinite, v.p ≠ ℓ :=
    FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ)
  refine ⟨hE, by positivity, ((cyclo_weak K ℓ).pow n).congr (fun _ => (Rho.char_line (cyclo K ℓ ^ n) _).symm),
    ?_, 1, by norm_num, ?_⟩
  · refine hf.mono fun v hv => ?_
    rw [Rho.ker_line]
    intro g hg
    simp [cyclo_inertia v hv hg]
  · refine hf.mono fun v hv => ?_
    rw [Function.comp_apply, Rho.char_line, MonoidHom.pow_apply, cyclo_frob v hv]
    refine ⟨pow_mem (natCast_mem ..) _, (isIntegral_natCast (R := ℤ) _).pow _, fun σ => ?_⟩
    change ‖_‖ ≤ 1 * (v.q : ℝ) ^ (n : ℝ)
    simp

lemma twist_tate (h : Quality (standard K) ℓ E 0 V) (n : ℕ) :
    Quality (standard K) ℓ E n (V.twist (cyclo K ℓ ^ n)) := by
  simpa only [zero_add] using (h.tprod (line_tate K ℓ h.finite n)).iso (V.tprod_line _)

end Quality

end BSDSpec.Trace.Transfer
end

/-!
# Changing coefficients, and the budget for class functions

In particular: every conjugate of an irreducible character is again
irreducible. The bound by group order for a single character, where we
charge its field degree as well as the square of its dimension, thus
follows by counting the distinct conjugates.
-/

namespace BSDSpec.Trace

variable {G : Type} [Group G]

namespace Rho

section
variable (V : Rho G) (σ : ℂ ≃+* ℂ)

open Matrix
open scoped Matrix

private abbrev basis := Module.finBasis ℂ V

private def mats : G →* Matrix (Fin V.dim) (Fin V.dim) ℂ :=
  (LinearMap.toMatrixAlgEquiv (basis V)).toAlgHom.toMonoidHom.comp V.ρ

public def transform : Rho G :=
  of (Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp
    ((σ.toRingHom.mapMatrix).toMonoidHom.comp (mats V)))

public lemma char_transform (g : G) :
    (V.transform σ).char g = σ (V.char g) := by
  change LinearMap.trace _ _ ((σ.toRingHom.mapMatrix (mats V g)).toLin') = σ (LinearMap.trace _ _ _)
  rw [LinearMap.trace_eq_matrix_trace ℂ (basis V)]
  simp
  simp [trace]
  rfl

public lemma dim_transform : (V.transform σ).dim = V.dim := by
  simpa using V.char_transform σ 1

public lemma roots_transform (g : G) :
    (V.transform σ).roots g = (V.roots g).map σ := by
  apply BSD.Common.eq_of_power_sums
  intro n
  rw [sum_roots_pow, char_transform, ← sum_roots_pow, map_multiset_sum]
  simp

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

public def transformEquiv : V ≃ₛₗ[(σ : ℂ →+* ℂ)] (V.transform σ) :=
  (basis V).equivFun.trans <| show (Fin V.dim → ℂ) ≃ₛₗ[(σ : ℂ →+* ℂ)] (Fin V.dim → ℂ) from
  { toFun f i := σ (f i)
    invFun f i := σ.symm (f i)
    left_inv _ := funext fun _ => σ.symm_apply_apply _
    right_inv _ := funext fun _ => σ.apply_symm_apply _
    map_add' _ _ := funext fun _ => map_add σ _ _
    map_smul' _ _ := funext fun _ => map_mul σ _ _ }

public lemma transform_comm (g : G) (x : V) :
    V.transformEquiv σ (V.ρ g x) = (V.transform σ).ρ g (V.transformEquiv σ x) := by
  change σ ∘ (basis V).repr (V.ρ g x) =
    (σ.toRingHom.mapMatrix (mats V g)) *ᵥ (σ ∘ (basis V).repr x)
  rw [← LinearMap.toMatrix_mulVec_repr (basis V)]
  exact funext (σ.toRingHom.map_mulVec _ _)

public lemma iso_transform (W : Rho G) (f : V ≃ₛₗ[(σ : ℂ →+* ℂ)] W)
    (h : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) :
    W.Iso (V.transform σ) := by
  refine .symm ⟨.ofLinearEquiv ((V.transformEquiv σ).symm.trans f) ?_⟩
  intro g y
  obtain ⟨x, rfl⟩ := (V.transformEquiv σ).surjective y
  rw [← V.transform_comm]; simp [h]

private def transformSubs :
    Subrepresentation V.ρ ≃o Subrepresentation (V.transform σ).ρ :=
  let e := Submodule.orderIsoMapComap (V.transformEquiv σ)
  { toFun P := ⟨e P.toSubmodule, fun g _ ⟨x, hx, he⟩ =>
      ⟨V.ρ g x, P.apply_mem_toSubmodule g hx, by rw [← he]; exact V.transform_comm σ g x⟩⟩
    invFun Q := ⟨e.symm Q.toSubmodule, fun g x hx =>
      show V.transformEquiv σ _ ∈ Q.toSubmodule from by
        rw [V.transform_comm]
        exact Q.apply_mem_toSubmodule g hx⟩
    left_inv _ := Subrepresentation.toSubmodule_injective (e.symm_apply_apply _)
    right_inv _ := Subrepresentation.toSubmodule_injective (e.apply_symm_apply _)
    map_rel_iff' := e.le_iff_le }

public lemma Semisimple.transform {V : Rho G} (h : V.Semisimple) :
    (V.transform σ).Semisimple :=
  (V.transformSubs σ).complementedLattice_iff.mp h

public lemma Irred.transform {V : Rho G} (h : V.Irred) :
    (V.transform σ).Irred :=
  (V.transformSubs σ).symm.isSimpleOrder

end

end Rho

namespace Transfer

open BSD.Common
open scoped BigOperators

variable {E : IntermediateField ℚ ℂ}

public lemma char_mem_compositum (E : IntermediateField ℚ ℂ) (θ : Rho G) (g : G) :
    θ.char g ∈ compositum E θ :=
  (le_sup_right : _ ≤ compositum E θ) (IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩)

/-- The degree-of-field bill times the squared dimension, charged
against the full group order. We apply the sum of squares to all
conjugates over ℚ. For `budget_card` it would also suffice
to use conjugates over E and charge degree of compositum
over E. -/
private lemma orbit [Finite G] (θ : Rho G) (hθ : θ.Irred) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range θ.char)) * θ.dim ^ 2 ≤
      Nat.card G := by
  classical
  let F := IntermediateField.adjoin ℚ (Set.range θ.char)
  have : FiniteDimensional ℚ F := θ.finite_charField
  choose σ hσ using fun i : F →ₐ[ℚ] ℂ =>
    exists_aut_of_joint F.val i
  let r (i : F →ₐ[ℚ] ℂ) : Irr G := Irr.of _ (hθ.transform (σ i))
  have hc (i g) : (r i).char g = σ i (θ.char g) := θ.char_transform _ _
  have hd (i) : (r i).d = θ.dim := by simpa using hc i 1
  have hi : Function.Injective r := by
    intro i j he
    have h (g) : σ i (θ.char g) = σ j (θ.char g) := by rw [← hc, he, hc]
    refine IntermediateField.adjoin_algHom_ext ℚ ?_
    rintro _ ⟨g, rfl⟩
    rw [← hσ i, ← hσ j]
    exact h g
  rw [← Irr.sum_d_sq]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset
    (Finset.subset_univ (Finset.univ.image r)))
  rw [Finset.sum_image hi.injOn]
  simp [hd, AlgHom.card, F]

public lemma Impl.budget_card [Fintype G] (b : G → ℂ) :
    Budget E b (Module.finrank ℚ E * Fintype.card G) := by
  intro θ hθ _
  refine (Nat.mul_le_mul_right _ (IntermediateField.finrank_sup_le ..)).trans ?_
  rw [mul_assoc, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_left _ (orbit θ hθ)

public lemma Impl.finite_compositum [Finite G] (h : FiniteDimensional ℚ E) (θ : Rho G) :
    FiniteDimensional ℚ (compositum E θ) := by
  have := θ.finite_charField
  exact IntermediateField.finiteDimensional_sup _ _

/-- To prove a linear property for a class function it suffices to
check it on irreducible characters occurring. -/
public lemma ClassFn.induction [Fintype G] {b : G → ℂ} (hb : ClassFn b)
    {P : (G → ℂ) → Prop} (zero : P 0) (add : ∀ a c, P a → P c → P (a + c))
    (smul : ∀ (z : ℂ) a, P a → P (z • a))
    (char : ∀ θ : Rho G, θ.Irred → (𝔼 g, b g * θ.char g⁻¹) ≠ 0 → P θ.char) :
    P b := by
  let S : Submodule ℂ (G → ℂ) :=
    { carrier := {a | P a}
      add_mem' := add _ _
      zero_mem' := zero
      smul_mem' := smul }
  have he : ∑ r : Irr G, r.coeff b • r.char = b := by
    ext g
    simpa using Irr.central_inversion hb g
  change b ∈ S
  rw [← he]
  refine S.sum_mem fun r _ => ?_
  by_cases h : r.coeff b = 0
  · simp [h]
  have hc : r.char = (Rho.of r.rep).char := r.character_rep.symm
  rw [hc]
  rw [Irr.coeff_eq_expect, hc] at h
  exact smul _ _ (char _ r.rep_irreducible h)

end Transfer

end BSDSpec.Trace

end OAI.NumberTheory.BirchSwinnertonDyer
