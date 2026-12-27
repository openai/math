module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Brauer.Brauer

/-!
# Artin integrality

`inertia` proves that a finite-dimensional complex representation of inertia
with open kernel has integral conductor exponent. Factor through a finite
quotient and pass to the inertia-fixed field to reduce to a totally ramified
extension. Brauer induction then reduces the jump sum to induced characters
of degree-one representations. Integrality for lines and the divisibility
of the sum of jumps outside the inducing subgroup (`diff`) give the result.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty

/-! ## Diff: Different sum in a subtower -/

section Diff

open LocalFld Herbrand

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K]
  [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
  [FiniteDimensional K L] [IsGalois K L]

open IntermediateField WithZero
open scoped Classical LocalNorm

local notation "j" => jump (localLower K L)

theorem diff (h : ∀ σ, σ ∈ localLower K L 0)
    (H : Subgroup Gal(L/K)) [Fintype H] :
    ∃ d : ℤ, (∑ σ, (j σ : ℤ)) = (∑ σ : H, (j σ : ℤ)) + Nat.card H * d := by
  have hH : H ≤ localLower K L 0 := fun σ _ ↦ h σ
  obtain ⟨x,hx⟩ := val_surjective (fixedField H) (exp (-1))
  have hx' : val L (x : L) = exp (-(Nat.card H : ℤ)) := by
    rw [show (x : L) = algebraMap _ _ x from rfl, val_algebraMap, localRam_fixed _ _ H hH,
      hx, ← exp_nsmul, nsmul_eq_mul, mul_neg_one]
  let fix := (mem_fixedField_iff H _).mp x.2
  let c : Gal(L/K) ⧸ H := ↑(1 : Gal(L/K))
  let f (q : Gal(L/K) ⧸ H) := if q = c then 1 else q.out x - (x : L)
  have hf (g : Gal(L/K)) (hg : g ∈ H) (q) : g (f q) = f (g • q) := by
    have hgc : g • c = c := by
      change (↑(g * 1) : Gal(L/K) ⧸ H) = c
      exact QuotientGroup.eq.mpr (by simpa using hg)
    dsimp only [f]
    split
    · rename_i he; rw [he, hgc, _root_.ite_eq_left rfl, map_one]
    · rename_i he
      rw [_root_.ite_eq_right (fun hf ↦ he (MulAction.injective g (hf.trans hgc.symm))),
        map_sub, fix g hg]
      have e : (↑(g • q).out : Gal(L/K) ⧸ H) = ↑(g * q.out) := by
        change _ = g • (↑q.out : Gal(L/K) ⧸ H)
        simp
      congr 1
      simpa using congrArg (g • q).out (fix _ (QuotientGroup.eq.mp e))
  let y : fixedField H := ⟨∏ q, f q, (mem_fixedField_iff ..).mpr fun g hg ↦ by
    rw [map_prod]
    exact Fintype.prod_equiv (MulAction.toPerm g) _ _ (hf g hg)⟩
  refine ⟨-log (LocalFld.val (fixedField H) y), ?_⟩
  let e : (Gal(L/K) ⧸ H) × H ≃ Gal(L/K) :=
    Equiv.ofBijective (fun p ↦ p.1.out * p.2.1) (by
      refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,
        Fintype.card_congr Subgroup.groupEquivQuotientProdSubgroup.symm⟩
      intro σ
      let q : Gal(L/K) ⧸ H := σ
      exact ⟨(q, ⟨q.out⁻¹ * σ, QuotientGroup.eq.mp q.out_eq⟩), mul_inv_cancel_left _ _⟩)
  rw [← e.sum_comp, Fintype.sum_prod_type,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  change (∑ σ : H, (j (c.out * σ.1) : ℤ)) +
    (∑ q ∈ Finset.univ.erase c, ∑ σ : H, (j (q.out * σ.1) : ℤ)) = _
  congr 1
  · have hc : c.out ∈ H := by simpa using QuotientGroup.eq.mp (show ↑c.out = c from c.out_eq)
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨c.out, hc⟩ : H)) _ _ (fun _ ↦ rfl)
  · rw [mul_neg, ← nsmul_eq_mul, ← log_pow, ← localRam_fixed _ _ H hH, ← val_algebraMap,
      neg_eq_iff_eq_neg.symm]
    rw [← log_exp (-_)]
    congr 1
    change _ = val L (∏ q, f q)
    rw [← Finset.sum_neg_distrib, exp_int_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
      show f c = 1 by simp [f], one_mul, map_prod]
    refine Finset.prod_congr rfl (fun q hq ↦ ?_)
    have hne := (Finset.mem_erase.mp hq).1
    have hm : q.out ∉ H := fun he ↦ hne ((show ↑q.out = q from q.out_eq).symm.trans
      (QuotientGroup.eq.mpr (by simpa using he)))
    rw [← Nat.cast_sum, sum_jump_coset K L _ (h _) H hH hm x x.2 hx']
    simp only [f, _root_.ite_eq_right hne]

end Diff

/-! ## Base: Base change within a finite Galois layer -/

section Base

open LocalFld Herbrand

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K]
  [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
  [FiniteDimensional K L] [IsGalois K L]

open IntermediateField
open scoped LocalNorm

variable (H : Subgroup Gal(L/K))

/-- Galois group after changing base to a fixed field. -/
def gal : Gal(L/fixedField H) ≃* H :=
  (fixedField H).fixingSubgroupEquiv.symm.trans
    (MulEquiv.subgroupCongr (fixingSubgroup_fixedField H))

theorem lower_gal (σ : Gal(L/fixedField H)) (n : ℕ) :
    σ ∈ localLower (fixedField H) L n ↔ (gal H σ).val ∈ localLower K L n := Iff.rfl

theorem jump_gal (σ : Gal(L/fixedField H)) :
    jump (localLower (fixedField H) L) σ = jump (localLower K L) (gal H σ).val := by
  change sInf _ = sInf _
  exact congrArg sInf (by ext; rfl)

theorem total_gal (h : H ≤ localLower K L 0) (σ : Gal(L/fixedField H)) :
    σ ∈ localLower (fixedField H) L 0 :=
  (lower_gal H σ 0).mpr (h (gal H σ).property)

local notation "I" => localLower K L 0

theorem upper_gal (r : ℝ) (σ : Gal(L/fixedField I)) :
    σ ∈ localUpperOver (fixedField I) L r ↔ (gal I σ).val ∈ localUpperOver K L r := by
  let f := (I).subtype.comp (gal I).toMonoidHom
  have e n : (localLower (fixedField I) L n).map f = localLower K L n := by
    ext g
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (lower_gal I a n).mp ha
    · intro hg
      obtain ⟨a,ha⟩ := (gal I).surjective ⟨g, (isLower_localLower _ _).anti (Nat.zero_le _) hg⟩
      refine ⟨a, ?_, congrArg Subtype.val ha⟩
      apply (lower_gal I a n).mpr
      rwa [ha]
  have einj : Function.Injective f :=
    (I).subtype_injective.comp (gal I).injective
  have epsi : psi (localLower K L) r = psi (localLower (fixedField I) L) r := by
    simp only [psi, phi, ← e, Subgroup.card_map_of_injective einj]
  rw [localUpperOver, upper_eq, lower_gal, localUpperOver, upper_eq, epsi]

end Base

/-! ## Total: Conductors in a totally ramified layer -/

section Total

open LocalFld Herbrand

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K]
  [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
  [FiniteDimensional K L] [IsGalois K L]

open MeasureTheory IntermediateField _root_.Representation Representation
open scoped Classical LocalNorm

local notation "G" => Gal(L/K)
local notation "D" => localLower K L
local notation "j" => jump D

private def fair : AddSubgroup (G → ℂ) where
  carrier := {θ | ∃ z : ℤ, ∑ g, j g * (θ 1 - θ g) = (Nat.card G : ℂ) * z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨z,hz⟩ ⟨w,hw⟩
    refine ⟨z + w, ?_⟩
    simp only [Pi.add_apply, add_sub_add_comm, mul_add, Finset.sum_add_distrib, Int.cast_add,
      hz, hw]
  neg_mem' := by
    rintro a ⟨z,hz⟩
    refine ⟨-z, ?_⟩
    simp only [Pi.neg_apply, ← neg_sub', mul_neg, Finset.sum_neg_distrib, Int.cast_neg, hz]

private theorem fee_eq (h : ∀ σ, σ ∈ D 0) (V : FiniteRep ℂ G) :
    ∑ g, j g * (V.character 1 - V.character g) =
      Nat.card G * ((∫ r in Set.Ioi (-1 : ℝ), fee V (localUpperOver K L r) : ℝ) : ℂ) := by
  rw [jump_fee _ (isLower_localLower _ _), show D 0 = ⊤ from top_unique (fun _ _ ↦ h _),
    Subgroup.card_top]
  rfl

omit [FiniteDimensional K L] in
private theorem central (x y : G) : (j (y⁻¹ * x * y) : ℂ) = j x := by
  have e i : y⁻¹ * x * y ∈ D i ↔ x ∈ D i :=
    ⟨fun h ↦ by simpa [mul_assoc] using (normal_localLower K L i).conj_mem _ h y,
      fun h ↦ (normal_localLower K L i).conj_mem' _ h y⟩
  simp [jump, e]

private theorem line (h : ∀ σ, σ ∈ D 0)
    (H : Subgroup G) [Fintype H] (V : FiniteRep ℂ H) (hd : V.dim = 1) :
    ∃ z : ℤ, (∑ g, (j g : ℂ)) - ∑ g : H, j g * V.character g = Nat.card H * z := by
  let W := V.pull (gal H).toMonoidHom
  obtain ⟨m,hm⟩ := integral_over_line W hd
  have e := fee_eq (total_gal H (fun g _ ↦ h g)) W
  have hc : W.character 1 = 1 :=
    W.ρ.char_one.trans (by change (V.dim : ℂ) = _; simp [hd])
  have e' : ∑ g : H, j g * (1 - V.character g) = Nat.card H * (m : ℂ) := by
    rw [← (gal H).toEquiv.sum_comp]
    rw [hc, hm, Complex.ofReal_natCast, Nat.card_congr (gal H).toEquiv] at e
    simp_rw [jump_gal] at e
    exact e
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib] at e'
  obtain ⟨d,hdiff⟩ := diff h H
  apply_fun ((↑) : ℤ → ℂ) at hdiff
  push_cast at hdiff
  refine ⟨m + d, ?_⟩
  rw [hdiff, add_sub_right_comm, e', Int.cast_add, Int.cast_natCast, mul_add]

private theorem all (h : ∀ σ, σ ∈ D 0) (V : FiniteRep ℂ G) : V.character ∈ fair := by
  refine Brauer.mem _ ?_ V
  intro J _ _ φ hφ U hd
  let := Fintype.ofFinite J
  let e := MonoidHom.ofInjective hφ
  obtain ⟨z,hz⟩ := line h φ.range (U.pull e.symm.toMonoidHom) hd
  have val : (∑ g, (j g : ℂ)) - ∑ x, j (φ x) * U.ρ.character x = Nat.card φ.range * z := by
    rw [← hz]
    refine congrArg (_ - ·) (Fintype.sum_equiv e.toEquiv _ _ (fun x ↦ ?_))
    change _ = j (φ x) * U.ρ.character (e.symm (e x))
    rw [e.symm_apply_apply]
  refine ⟨z,?_⟩
  unfold FiniteRep.dim at hd
  simp_rw [mul_sub, char_one, finrank_coindV _ _ hφ, hd, mul_one]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, character_coind _ _ hφ,
    sum_mul_induceCharacter φ hφ _ _ central, mul_comm _ (φ.range.index : ℂ), ← mul_sub,
    val, ← mul_assoc, ← Nat.cast_mul, Subgroup.index_mul_card]

theorem integral_total (h : ∀ σ, σ ∈ D 0) (V : FiniteRep ℂ G) :
    ∃ z : ℤ, (∫ r in Set.Ioi (-1 : ℝ), fee V (localUpperOver K L r)) = z := by
  obtain ⟨z,hz⟩ := all h V
  rw [fee_eq h, mul_right_inj' (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hz
  exact ⟨z,by exact_mod_cast hz⟩

end Total

/-! ## Absolute: Conductors on inertia -/

public section Absolute

open LocalFld Herbrand

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K]
  [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
  [FiniteDimensional K L] [IsGalois K L]

open MeasureTheory IntermediateField
open scoped Classical LocalNorm

/-- The profile has integral area above -1. -/
structure Whole (f : ℝ → ℝ) : Prop where
  integrable : IntegrableOn f (Set.Ioi (-1))
  area : ∃ z : ℤ, (∫ r in Set.Ioi (-1), f r) = z

theorem Whole.nat {f : ℝ → ℝ} (h : Whole f) (hf : ∀ r, 0 ≤ f r) :
    ∃ n : ℕ, (∫ r in Set.Ioi (-1), f r) = n := by
  obtain ⟨z,hz⟩ := h.area
  have he : 0 ≤ z := by exact_mod_cast hz ▸ integral_nonneg hf
  exact ⟨z.toNat, by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg he).symm⟩

local notation "I" => localInertia K
local notation "U" r => Subgroup.subgroupOf (localUpper K r) I
local notation "J" => localLower K L 0

private theorem level (V : FiniteRep ℂ I)
    (i : L →ₐ[K] AlgebraicClosure K)
    (hk : ∀ g : I, GalAbs.quotient i g.1 = 1 → V.ρ g = 1) :
    Whole (fun r ↦ fee V (U r)) := by
  let q := GalAbs.quotient i
  have hIq : (I).map q.toMonoidHom = J := by
    rw [← localUpper_nonpos _ le_rfl, map_localUpper, localUpperOver_nonpos _ _ le_rfl]
  let f : I →* J := ((q.toMonoidHom).comp (I).subtype).codRestrict _
    (fun g ↦ hIq.le ⟨g,g.2,rfl⟩)
  have sf : Function.Surjective f := fun g ↦ by
    obtain ⟨σ,hσ,he⟩ := hIq.ge g.2
    exact ⟨⟨σ,hσ⟩,Subtype.ext he⟩
  obtain ⟨ρ,hρ⟩ := exists_factor_of_surjective f sf V.ρ
    (fun g he ↦ hk g (congrArg Subtype.val (show f g = 1 from he)))
  let W := FiniteRep.of ρ
  have e := congrArg FiniteRep.of hρ
  change V = W.pull f at e
  let N := W.pull (gal J).toMonoidHom
  have h : Whole (fun r ↦ fee N (localUpperOver (fixedField J) L r)) :=
    ⟨(isLower_localLower _ _).isUpper.integrableOn_Ioi _ (fee_bot _) _,
      integral_total (total_gal J le_rfl) N⟩
  convert h using 1
  ext r
  rw [e, fee_map]
  unfold N
  rw [fee_map]
  congr 1
  ext σ
  obtain ⟨g,rfl⟩ := (gal J).surjective σ
  change _ ↔ (gal J).toMonoidHom g ∈ _
  rw [Subgroup.mem_map_iff_mem (f := (gal J).toMonoidHom) (gal J).injective, upper_gal, ← map_localUpper i]
  constructor
  · rintro ⟨a,ha,e⟩; exact ⟨a,ha,congrArg Subtype.val e⟩
  · rintro ⟨a,ha,e⟩; exact ⟨⟨a,localUpper_le_inertia _ _ ha⟩,ha,Subtype.ext e⟩

theorem inertia (V : FiniteRep ℂ I) (h : IsOpen (V.ρ.ker : Set I)) :
    Whole (fun r ↦ fee V (U r)) := by
  obtain ⟨s,hs,e⟩ := isOpen_induced_iff.mp h
  obtain ⟨L,hL⟩ := GalAbs.exists_quotient_ker_subset (hs.mem_nhds (e.ge V.ρ.ker.one_mem))
  exact level V L.val (fun g hg ↦ e.le (show g ∈ _ from hL hg))

theorem on_inertia (V : FiniteRep ℂ (GalAbs K)) (r : ℝ) :
    fee (V.pull (I).subtype) (U r) = fee V (localUpper K r) := by
  rw [fee_map, Subgroup.map_subgroupOf_eq_of_le (localUpper_le_inertia K r)]

theorem absolute (V : FiniteRep ℂ (GalAbs K)) (h : IsOpen (V.ρ.ker : Set (GalAbs K))) :
    Whole (fun r ↦ fee V (localUpper K r)) := by
  simp_rw [← on_inertia]
  exact inertia _ (h.preimage continuous_subtype_val)

end Absolute

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty
