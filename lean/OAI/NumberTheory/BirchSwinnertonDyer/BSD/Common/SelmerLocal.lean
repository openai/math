module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Selmer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LocalCompletion

/-!
# Kummer and bounded points at finite places

The bounded Kummer injection contains all torsion in H¹. For auxiliary
coefficients (p a unit), bounded Kummer cocycles split rationally; for
residue characteristic p, a point with such a splitting has logarithm zero.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Function Filter

namespace GS

variable {K : Type} [Field K] [CharZero K]
    {F : Type} [NontriviallyNormedField F] [LocalFld F] [Algebra K F]
    (G : GS K) [G.IsSemiAV] (p : Nat.Primes) (n : ℕ)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)

lemma kummerPowBounded_injective : Injective (G.kummerPowBounded p n i) :=
  (G.kummerPowLoc_injective p n i).comp
    ((G.bc (algebraMap K F)).modPow_bounded_injective p n)

lemma kummerBounded_injective : Injective (G.kummerBounded p i) :=
  (G.kummerLocCompletion_injective p i).comp
    ((G.bc (algebraMap K F)).completion_bounded_injective p)

private lemma pow_mem_of_smul_mem {A : Type*} [AddCommGroup A] [Module ℤ_[p] A]
    (U : Submodule ℤ_[p] A) {a : ℤ_[p]} (ha : a ≠ 0)
    (x : A) (hx : a • x ∈ U) :
    p.val ^ a.valuation • x ∈ U := by
  rw [PadicInt.unitCoeff_spec ha, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hx
  have h := U.smul_mem (↑(PadicInt.unitCoeff ha)⁻¹ : ℤ_[p]) hx
  rwa [← mul_smul, Units.inv_mul, one_smul] at h

lemma smul_mem_range_kummerBounded {a : ℤ_[p]} (ha : a ≠ 0)
    (c : ((G.TpRep p).res (GalAbs.restrict i)).H1) :
    a • c ∈ (G.kummerBounded p i).range ↔ c ∈ (G.kummerBounded p i).range := by
  refine ⟨fun hc => ?_, (G.kummerBounded p i).range.smul_mem _⟩
  let H := G.bc (algebraMap K F)
  have hc' : c ∈ (G.kummerLocCompletion p i).range := by
    let e := CRep.h1Congr (G.resTpRep p i)
    have h : e c ∈ (H.kummerCompletion p).range := by
      obtain ⟨x, hx⟩ := G.range_kummerBounded_le p i hc
      rw [← H.smul_mem_range_kummerCompletion p ha, ← map_smul, ← hx]
      exact ⟨x, (G.kummerLocCompletion_res p i x).symm⟩
    obtain ⟨x, hx⟩ := h
    exact ⟨x, e.injective ((G.kummerLocCompletion_res p i x).trans hx)⟩
  obtain ⟨x, rfl⟩ := hc'
  have hx : x ∈ (PadicCompletion.map p H.bounded.subtype).range := by
    apply PadicCompletion.map_sat p _ _ a.valuation
    · obtain ⟨y, hy⟩ := pow_mem_of_smul_mem p _ ha _ hc
      refine ⟨y, G.kummerLocCompletion_injective p i ?_⟩
      rw [map_nsmul]
      exact hy
    · rw [AddSubgroup.range_subtype]
      intro k
      exact H.mem_bounded_of_nsmul_mem _ (pow_ne_zero k p.prop.ne_zero)
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, congrArg (G.kummerLocCompletion p i) hy⟩

omit [CharZero K] in
lemma exists_p_pow_smul_zero_of_away (hp : ‖(p.val : F)‖ = 1)
    (x : PadicCompletion p (G.boundedOver F)) :
    ∃ n : ℕ, p.val ^ n • x = 0 := by
  have : Finite (PadicCompletion p (G.boundedOver F)) :=
    (G.bc (algebraMap K F)).finite_bounded_completion p hp
  let := Fintype.ofFinite (PadicCompletion p (G.boundedOver F))
  let a : ℤ_[p] := Fintype.card (PadicCompletion p (G.boundedOver F))
  have ha : a ≠ 0 := by unfold a; exact_mod_cast Fintype.card_pos.ne'
  refine ⟨a.valuation, pow_mem_of_smul_mem p ⊥ ha x ?_⟩
  rw [show a = ↑_ from rfl, Nat.cast_smul_eq_nsmul]
  exact card_nsmul_eq_zero

lemma subsingleton_tpInv_loc :
    Subsingleton ((G.TpRep p).res (GalAbs.restrict i)).invariants := by
  have : Finite (AddCommGroup.torsion (G.pts F)) :=
    (G.bc (algebraMap K F)).finite_local_torsion
  have : Subsingleton (Tate p (G.pts F)) := Tate.subsingleton_of_torsion_finite
  exact (G.locTpInvEquiv p i).symm.toEquiv.subsingleton

lemma subsingleton_vpInv_loc :
    Subsingleton ((G.VpRep p).res (GalAbs.restrict i)).invariants := by
  have := G.subsingleton_tpInv_loc p i
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  exact Subtype.ext (((G.TpRep p).res (GalAbs.restrict i)).fixedQp_eq_zero _ (x-y).prop)

/-- The invariants of p-power torsion locally are p-power torsion
of the bounded completion. -/
lemma card_torsInv_loc :
    Nat.card ((G.torsGalP p n).res (GalAbs.restrict i)).invariants =
      Nat.card (ntors (PadicCompletion p (G.boundedOver F)) (p.val ^ n)) := by
  let H := G.bc (algebraMap K F)
  refine Nat.card_congr <| (G.locTorsInvEquiv p i n).symm.toEquiv.trans <|
    (Equiv.ofBijective _ (H.ntors_bounded_bijective _ (pow_ne_zero n p.prop.ne_zero))).symm.trans
      (Equiv.ofBijective _ (PadicCompletion.ntors_map_of_bijective p n
        (H.boundedPTorsion_bounded p)))

lemma eventually_subsingleton_torsInv_loc :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ n,
      Subsingleton ((G.torsGalP p n).res (GalAbs.restrict i)).invariants := by
  filter_upwards [(G.bc (algebraMap K F)).eventually_subsingleton_bounded_completion]
    with p hp n
  have : Subsingleton (PadicCompletion p (G.boundedOver F)) := hp
  apply (Nat.card_eq_one_iff_unique.mp _).1
  rw [card_torsInv_loc, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, inferInstance⟩

open scoped TensorProduct

/-- For fixed finite place, bounded Kummer cocycles eventually split integrally. -/
lemma eventually_split_tp :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (x : G.boundedOver F) (z), G.IsKummerLoc p i x.val z →
        ∃ t, ∀ σ, z σ = G.ρT p (GalAbs.restrict i σ) t - t := by
  filter_upwards [(G.bc (algebraMap K F)).eventually_subsingleton_bounded_completion]
    with p hp x z h
  have : Subsingleton (PadicCompletion p (G.boundedOver F)) := hp
  rw [h.coboundary_iff, ← kummerBounded_of, Subsingleton.elim (PadicCompletion.of p x) 0,
    map_zero]

variable {G p i} {x : G.boundedOver F} {z : GalAbs F → G.Tp p}

/-- Away from the residue characteristic, every bounded Kummer cocycle
splits rationally. -/
lemma IsKummerLoc.split_vp (h : G.IsKummerLoc p i x.val z) (hp : ‖(p.val : F)‖ = 1) :
    ∃ t : G.Vp p, ∀ σ,
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z σ = G.ρV p (GalAbs.restrict i σ) t - t := by
  rw [h.rational_coboundary_iff, ← kummerBounded_of]
  obtain ⟨n, hn⟩ := G.exists_p_pow_smul_zero_of_away p hp (PadicCompletion.of p x)
  exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩

section
variable {H : GS F} [H.IsSemiAV] {y : H.bounded}

lemma padicLog_eq_zero_of_kummer (hp : ‖(p.val : F)‖ < 1)
    (h : p.val ^ n • H.kummer p y.val = 0) :
    H.padicLog y = 0 := by
  have h₁ : PadicCompletion.of p (p.val ^ n • y) = 0 := by
    apply H.completion_bounded_injective p
    apply H.kummerCompletion_injective p
    rw [map_zero, map_zero, map_nsmul, map_nsmul, map_nsmul,
      PadicCompletion.map_of, kummerCompletion_of]
    exact h
  have h₂ := H.padicLog_eq_zero_of_of_eq_zero p hp _ h₁
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul F] at h₂
  exact (smul_eq_zero.mp h₂).resolve_left (by exact_mod_cast pow_ne_zero n p.prop.ne_zero)

lemma IsKummer.padicLog_eq_zero {c : GalAbs F → H.Tp p}
    (h : H.IsKummer p y.val c) (hp : ‖(p.val : F)‖ < 1)
    (t : H.Vp p) (ht : ∀ σ, (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c σ = H.ρV p σ t - t) :
    H.padicLog y = 0 := by
  obtain ⟨n, hn⟩ := h.rational_coboundary_iff.mp ⟨t, ht⟩
  exact padicLog_eq_zero_of_kummer n hp hn

end

lemma IsKummerLoc.padicLog_eq_zero (h : G.IsKummerLoc p i x.val z)
    (hp : ‖(p.val : F)‖ < 1)
    (t : G.Vp p) (ht : ∀ σ,
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z σ = G.ρV p (GalAbs.restrict i σ) t - t) :
    G.padicLogOver F x = 0 := by
  obtain ⟨n, hn⟩ := h.rational_coboundary_iff.mp ⟨t, ht⟩
  apply padicLog_eq_zero_of_kummer n hp
  rw [← G.kummerLoc_res p i, ← map_nsmul, hn, map_zero]

end GS

namespace CRep

variable {K : Type} [Field K] [NumberField K] [Places K]
    {G : GS K} [G.IsSemiAV] {s : Set Nat.Primes} {p : Nat.Primes} {n : ℕ}
    (M : CRep ℤ_[p] (GalRam K s))

lemma kummerBounded_injective (e : M.absGal ≅ G.TpRep p) (r : Ref K) (v : FPlace K) :
    Injective (M.kummerBounded e r v) :=
  (h1Congr _).symm.injective.comp (G.kummerBounded_injective p _)

lemma kummerPowBounded_injective (e : M.absGal ≅ G.torsGalP p n) (r : Ref K) (v : FPlace K) :
    Injective (M.kummerPowBounded e r v) :=
  (h1Congr _).symm.injective.comp (G.kummerPowBounded_injective p n _)

lemma smul_mem_range_kummerBounded (e : M.absGal ≅ G.TpRep p) (r : Ref K) (v : FPlace K)
    {a : ℤ_[p]} (ha : a ≠ 0) (c : (M.loc r (.finite v)).H1) :
    a • c ∈ (M.kummerBounded e r v).range ↔ c ∈ (M.kummerBounded e r v).range := by
  refine ⟨?_, (M.kummerBounded e r v).range.smul_mem _⟩
  let l := h1Congr (M.inflateLocIso e r (.finite v))
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := (G.smul_mem_range_kummerBounded p _ ha (l c)).mp
    ⟨x, (M.kummerBounded_inflate e r v x).symm.trans
      ((congrArg l hx).trans (l.map_smul _ _))⟩
  exact ⟨y, l.injective ((M.kummerBounded_inflate e r v y).trans hy)⟩

lemma subsingleton_loc_invariants (e : M.absGal ≅ G.TpRep p) (r : Ref K) (v : FPlace K) :
    Subsingleton (M.loc r (.finite v)).invariants := by
  have : Subsingleton ((G.TpRep p).res (r.loc (.finite v))).invariants :=
    G.subsingleton_tpInv_loc p (r (.finite v))
  exact (invCongr (M.inflateLocIso e r _)).toEquiv.subsingleton

lemma card_loc_invariants (e : M.absGal ≅ G.torsGalP p n) (r : Ref K) (v : FPlace K) :
    Nat.card (M.loc r (.finite v)).invariants =
      Nat.card (ntors (PadicCompletion p (G.boundedOver v.Completion)) (p.val ^ n)) :=
  (Nat.card_congr (invCongr (M.inflateLocIso e r (.finite v))).toEquiv).trans
    (G.card_torsInv_loc p n (r (.finite v)))

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
