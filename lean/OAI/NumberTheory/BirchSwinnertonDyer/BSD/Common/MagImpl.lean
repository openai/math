module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MagFlow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Spot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP.Nakayama

/-!
# Magnitude: amplitude and sizes via Euler characteristics

At finite coefficients (discrete, admissible):

* D = plusComplex (global relative archimedean) is concentrated in
  degrees 1 and 2. Indeed the degree-2 map global to archimedean is
  surjective, by compensation at any one finite place.
* Euler formula for D: compare the two localization sequences.
  The compact Euler characteristic is one; D thus has the Euler
  characteristic of the finite places, the inverse order of M.

At finite-free integral coefficients (module topology, residue characteristic in S):

* Amplitude via finite generation and reduction.
* Rank formula via slopes in the universal coefficient formula.
* Gap formula and criterion via Nakayama.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep
open Function

open _root_.CategoryTheory CategoryTheory _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {A : Type} [CommRing A] {S : Finset Nat.Primes}

section Euler
open CochainComplex.mappingFiber

private lemma pair_card {B C D : ModuleCat A} {f : B ⟶ C} {g : C ⟶ D}
    (e : ExactPair f g) :
    Nat.card C = Nat.card f.hom.range * Nat.card g.hom.range := by
  have h : g.hom.ker = f.hom.range := Submodule.ext e.ex
  rw [← h, ← Nat.card_congr g.hom.quotKerEquivRange.toEquiv,
    ← Submodule.card_eq_card_quotient_mul_card]

private lemma image_trivial {B C : ModuleCat A} (f : B ⟶ C)
    (z : f = 0) : Nat.card f.hom.range = 1 := by
  subst f
  have : Subsingleton ((0 : B ⟶ C).hom.range) :=
    ⟨by rintro ⟨_, _, rfl⟩ ⟨_, _, rfl⟩; rfl⟩
  exact Nat.card_unique

private abbrev size (X : CochainComplex (ModuleCat A) ℤ) (i : ℤ) := Nat.card (X.homology i)

private lemma relative_euler {X Y : CochainComplex (ModuleCat A) ℤ}
    (f : X ⟶ Y) (z : Subsingleton ((mappingFiber f).homology 0)) (u : Surjective (δ f 2)) :
    (size X 0 * size X 2) * size Y 1 * (size (mappingFiber f) 1 * size (mappingFiber f) 3)
      = size X 1 * (size Y 0 * size Y 2) * size (mappingFiber f) 2 := by
  have a : homologyMap (π f) 0 = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mpr z).eq_of_src ..
  have b : homologyMap (π f) 3 = 0 :=
    (exact₁ f 2).epi_iff.mp ((ModuleCat.epi_iff_surjective _).mpr u)
  unfold size
  rw [pair_card (exact₂ f 0), pair_card (exact₂ f 1), pair_card (exact₂ f 2),
    pair_card (exact₃' f 0 1 rfl), pair_card (exact₃' f 1 2 rfl), pair_card (exact₃' f 2 3 rfl),
    pair_card (exact₁' f 0 1 rfl), pair_card (exact₁' f 1 2 rfl), pair_card (exact₁' f 2 3 rfl),
    image_trivial _ a, image_trivial _ b, one_mul, mul_one]
  ac_rfl
end Euler

variable (M : CRep A (GalS ℚ S))
local notation "r" => Ref.canon ℚ
local notation "B" => M.leftArch
private abbrev Fq (q : S) := M.loc r (SPlace.rat q q.prop)
private abbrev F (i : ℤ) := ∀ q : S, (Fq M q).H i

private def splitPi (i : ℤ) :
    (∀ v : SPlace ℚ S, (M.loc r v).H i) ≃ (B).H i × F M i :=
  (Equiv.piCongrLeft' _ (SPlace.ratEquiv S).symm).trans Equiv.piOptionEquivProd

private def splitHF (i : ℤ) : M.localH r i ≃ (B).H i × F M i :=
  (M.localHEquiv r i).toEquiv.trans (splitPi M i)

private lemma splitHF_locH_fst (i : ℤ) (x : M.H i) :
    (splitHF M i (M.locH r i x)).1 = homologyMap M.toLeft i x :=
  M.localHEquiv_locH r i x (SPlace.arch S)

variable [DiscreteTopology M]

private lemma global_of_family (h : Admissible S M)
    (p : S) (a : (B).H 2) (y : F M 2) :
    ∃ x : M.H 2, homologyMap M.toLeft 2 x = a ∧
      ∀ q : S, q ≠ p → M.locAtH r (SPlace.rat q q.prop) 2 x = y q := by
  obtain ⟨w, hw⟩ := (splitPi M 2).surjective (a, y)
  obtain ⟨x, hx⟩ := M.exists_global_away h r (ratPlace p) p.prop w
  refine ⟨x, (hx (SPlace.arch S) ?_).trans (congrArg Prod.fst hw), fun q hq =>
    (hx (SPlace.rat q q.prop) ?_).trans (congrArg (fun t => t.2 q) hw)⟩
  · exact (SPlace.ratEquiv S).injective.ne (show none ≠ some p by simp)
  · exact (SPlace.ratEquiv S).injective.ne (show some q ≠ some p by simpa)

lemma exists_plus_away_impl (h : Admissible S M)
    (p : S) (y : ∀ q : S, (M.loc r (SPlace.rat q q.prop)).H 2) :
    ∃ d : M.plusH 2, ∀ q : S, q ≠ p →
      homologyMap (M.locAt r (SPlace.rat q q.prop)) 2
        (homologyMap (mappingFiber.π M.toLeft) 2 d) = y q := by
  obtain ⟨x, hx, hq⟩ := global_of_family M h p 0 y
  obtain ⟨d, rfl⟩ := ((mappingFiber.exact₂ M.toLeft 2).ex x).mp hx
  exact ⟨d, hq⟩

private lemma arch_two (h : Admissible S M) : Surjective (homologyMap M.toLeft 2) := by
  intro a
  by_cases hp : S.Nonempty
  · obtain ⟨p, hp⟩ := hp
    obtain ⟨x, hx, -⟩ := global_of_family M h ⟨p, hp⟩ a 0
    exact ⟨x, hx⟩
  · have hm : Nat.card M = 1 :=
      SupportedOn.induction (P := fun n => n=1) rfl (fun q _ hq => (hp ⟨q, hq⟩).elim) h.supported
    have hk : KilledBy 1 B := hm ▸ KilledBy.card M
    have := ((B).killedBy_H hk 2).subsingleton
    exact ⟨0, Subsingleton.elim ..⟩

variable [Finite M]

private lemma arch_high (h : Admissible S M) (i) (hi : 2 < i) :
    Bijective (homologyMap M.toLeft i) := by
  have (q : S) : Subsingleton ((Fq M q).H i) :=
    subsingleton_H_local (F := ℚ_[q.val]) _ _ hi
  have hfst : Bijective (Prod.fst : (B).H i × F M i → _) :=
    ⟨fun _ _ h => Prod.ext h (Subsingleton.elim ..), fun a => ⟨(a, 0), rfl⟩⟩
  rw [← show Prod.fst ∘ splitHF M i ∘ M.locH r i = homologyMap M.toLeft i
    from funext (splitHF_locH_fst M i)]
  exact (hfst.comp ((splitHF M i).bijective.comp (M.bijective_locH r h i hi)))

lemma finite_plusH (h : Admissible S M) (i) : Finite (M.plusH i) :=
  finite_of_exactPair (mappingFiber.exact₁' M.toLeft (i-1) i (by omega))
    (finite_H_arch ratInf B _) (M.finite_H_global h i)

lemma plus_amp (h : Admissible S M) (i) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    Subsingleton (M.plusH i) := by
  rcases le_or_gt i 0 with hi | hi
  · exact M.plus_nonpos i hi
  unfold plusH plusComplex
  rw [← ModuleCat.isZero_iff_subsingleton, ← exactAt_iff_isZero_homology,
    mappingFiber.exactAt_iff _ (i-1) i (by omega),
    ModuleCat.epi_iff_surjective, ModuleCat.mono_iff_injective]
  refine ⟨?_, (arch_high M h i (by omega)).1⟩
  rcases (show 2 ≤ i-1 by omega).eq_or_lt with he | he
  · rw [← he]; exact arch_two M h
  exact (arch_high M h _ he).2

private lemma prod_norms {n : ℕ} (h : SupportedOn S n) :
    ∏ q : S, ‖(n : ℚ_[q.val])‖ = (n : ℝ)⁻¹ := by
  refine SupportedOn.induction (P := fun n => ∏ q : S, ‖(n : ℚ_[q.val])‖ = (n : ℝ)⁻¹) (by simp) ?_ h
  intro q k hq _ ih
  simp only [Nat.cast_mul, norm_mul, Finset.prod_mul_distrib, ih, mul_inv]
  rw [Finset.prod_eq_single_of_mem (⟨q, hq⟩ : S) (Finset.mem_univ _), Padic.norm_p]
  intro p _ hne
  exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.val.prop q.prop).mpr
    (fun he => hne (Subtype.ext (Subtype.ext he))))

private lemma local_euler (h : Admissible S M) :
    Nat.card M * (Nat.card (F M 0) * Nat.card (F M 2)) = Nat.card (F M 1) := by
  have eul (q : S) : (Nat.card ((Fq M q).H 0) : ℝ) * Nat.card ((Fq M q).H 2) =
      ‖(Nat.card M : ℚ_[q.val])‖ * Nat.card ((Fq M q).H 1) := by
    have :=
      euler_local (F := ℚ_[q.val]) (Fq M q) q.val
    rw [Module.finrank_self, pow_one] at this; exact this
  apply (Nat.cast_inj (R := ℝ)).mp
  simp only [F, Nat.card_pi, Nat.cast_mul, Nat.cast_prod]
  rw [← Finset.prod_mul_distrib]
  simp_rw [eul, Finset.prod_mul_distrib, prod_norms h.supported]
  exact mul_inv_cancel_left₀ (by exact_mod_cast Nat.card_pos.ne') _

local notation "g" => size M.cochains
local notation "b" => size M.leftArch.cochains

/-- The compact Euler characteristic is one. Cancelling it
and the finite places leaves the global Euler formula
truncated against the archimedean one. -/
private lemma truncated (h : Admissible S M) :
    g 0 * g 2 * b 1 * Nat.card M = g 1 * (b 0 * b 2) := by
  have e := relative_euler (M.locMap r)
    (M.subsingleton_Hc_nonpos r 0 le_rfl) (M.surjective_toCompact_two r h)
  have hc : size (M.compact r) 1 * size (M.compact r) 3 = size (M.compact r) 2 :=
    M.euler_compact r h
  rw [hc] at e
  have := M.finite_Hc r h 2
  have e := Nat.eq_of_mul_eq_mul_right (show 0 < size (M.compact r) 2 from Nat.card_pos) e
  have split (i) : size (M.localCochains r) i = b i * Nat.card (F M i) :=
    (Nat.card_congr (splitHF M i)).trans (Nat.card_prod ..)
  rw [split, split, split, ← local_euler M h] at e
  have hp (i) : 0 < Nat.card (F M i) :=
    have (q : S) : Finite ((Fq M q).H i) := finite_H_local (F := ℚ_[q.val]) _ _
    Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (hp 0) (hp 2))
  exact (Eq.trans (by ac_rfl) e).trans (by ac_rfl)

lemma plus_euler (h : Admissible S M) :
    Nat.card M.Pr = Nat.card M * Nat.card (M.plusH 2) := by
  rw [Nat.card_congr M.prEquiv.toEquiv]
  have := plus_amp M h 3 (by decide) (by decide)
  have endd : Surjective (mappingFiber.δ M.toLeft 2) :=
    fun _ => ⟨0, Subsingleton.elim (α := M.plusH 3) ..⟩
  have e := relative_euler M.toLeft (M.plus_nonpos 0 le_rfl) endd
  have he : size (mappingFiber M.toLeft) 3 = 1 := Nat.card_unique (α := M.plusH 3)
  rw [he, mul_one, ← truncated M h, mul_assoc _ (Nat.card M)] at e
  have hp (i) : 0 < g i := have := M.finite_H_global h i; Nat.card_pos
  have hp' : 0 < b 1 := have := finite_H_arch ratInf B 1; Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos (hp 0) (hp 2)) hp') e

lemma finite_pr (h : Admissible S M) : Finite M.Pr :=
  have := finite_plusH M h 1
  Finite.of_equiv _ M.prEquiv.symm.toEquiv

end BSD.Common.CRep

namespace BSD.Common
open Function

open _root_.CategoryTheory CategoryTheory _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Module hiding Finite

variable {p : Nat.Primes}
local notation "R" => ℤ_[p]

namespace FGP

variable (p) (M : Type*) [AddCommGroup M] [Module ℤ_[p] M]

omit [Module ℤ_[p] M] in
private lemma mk_inj_iff (n : ℕ) :
    Injective (ModPow.mk p n (A := M)) ↔ ∀ x : M, p.val ^ n • x = 0 := by
  rw [injective_iff_map_eq_zero]
  simp_rw [ModPow.mk_eq_zero]
  exact ⟨fun h x => h _ ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ => hx.symm.trans (h x)⟩


private lemma kill_of_le [Finite M] {n : ℕ} (h : alog p M ≤ n) (x : M) :
    p.val ^ n • x = 0 := by
  rw [← Nat.sub_add_cancel h, ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow,
    pow_add, mul_smul, pow_alog_smul, smul_zero]

lemma alog_modPow_of_le [Finite M] {n : ℕ} (h : alog p M ≤ n) :
    alog p (ModPow p n M) = alog p M := by
  refine (alog_congr p (.ofBijective _ ⟨(mk_inj_iff p M n).mpr ?_, ModPow.mk_surjective p n⟩)).symm
  exact kill_of_le p M h

lemma short_modPow [Module.Finite ℤ_[p] M] {n : ℕ}
    (h : alog p (ModPow p n M) < n) :
    Finite M ∧ alog p (ModPow p n M) = alog p M := by
  obtain _|n := n
  · omega
  have lift (x : M) : ∃ y : M, p.val ^ (n+1) • y = p.val ^ n • x := by
    rw [← ModPow.mk_eq_zero, map_nsmul, kill_of_le p _ (Nat.lt_succ_iff.mp h)]
  have step (k) (x : M) : ∃ y : M, p.val ^ k • y = p.val ^ n • x := by
    induction k generalizing x with
    | zero => exact ⟨_, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := lift x
      obtain ⟨z, hz⟩ := ih y
      exact ⟨z, by rw [← hy, pow_succ', mul_smul, hz, pow_succ', mul_smul]⟩
  have hi : Injective (ModPow.mk p (n+1) (A := M)) := by
    rw [mk_inj_iff]
    intro x
    rw [pow_succ, mul_smul]
    exact sep p _ (fun k => (ModPow.mk_eq_zero ..).mpr (step k _))
  exact ⟨Finite.of_injective _ hi,
    (alog_congr p (.ofBijective _ ⟨hi, ModPow.mk_surjective p _⟩)).symm⟩

end FGP

section
open CochainComplex.mappingFiber
variable {X X' Y : CochainComplex (ModuleCat ℤ_[p]) ℤ}

lemma IsReduction.subsingleton (i) {f : X ⟶ X'} (h : IsReduction 1 f)
    (fg : Module.Finite R (X.homology i)) (s : Subsingleton (X'.homology i)) :
    Subsingleton (X.homology i) := by
  have := (h.incl_injective i).subsingleton
  have hv := alog_unique p (ModPow p 1 (X.homology i))
  obtain ⟨hh, hv'⟩ := FGP.short_modPow p (X.homology i) (n := 1) (by omega)
  exact (FGP.alog_zero_iff p _).mp (hv'.symm.trans hv)

lemma fg_fiber (f : X ⟶ Y)
    (hx : ∀ i, Module.Finite R (X.homology i)) (hy : ∀ i, Module.Finite R (Y.homology i)) (i) :
    Module.Finite R ((mappingFiber f).homology i) :=
  have h : Exact (δ' f (i-1) i (by omega)).hom (homologyMap (π f) i).hom :=
    (exact₁' f (i-1) i (by omega)).ex
  Module.Finite.of_exact h.linearMap_rangeRestrict (homologyMap (π f) i).hom.surjective_rangeRestrict

end

private lemma alog_free (X : Type) [AddCommGroup X] [Module R X]
    [Module.Finite R X] [Module.IsTorsionFree R X] (n) :
    alog p (ModPow p n X) = n * finrank R X := by
  have : Subsingleton (FGP.tors p n X) :=
    subsingleton_of_forall_eq 0 fun x => Subtype.ext
      ((smul_eq_zero.mp ((Submodule.mem_torsionBy_iff ..).mp x.prop)).resolve_left
        (pow_ne_zero n (by exact_mod_cast p.prop.ne_zero)))
  rw [FGP.alog_modPow, alog_unique, add_zero]

namespace CRep

variable {S : Finset Nat.Primes} (M : CRep ℤ_[p] (GalS ℚ S))
  [Module.Finite ℤ_[p] M] [IsModuleTopology ℤ_[p] M]

private lemma admissible_mod (hp : p ∈ S) (n) : Admissible S (M.modPow n) :=
  KilledBy.admissible ModPow.nsmul_eq_zero ((SupportedOn.prime hp).pow n)

lemma finite_pr_mod (hp : p ∈ S) (n) : Finite (M.modPow n).Pr :=
  finite_pr _ (admissible_mod M hp n)

variable [Module.IsTorsionFree ℤ_[p] M]

lemma plus_reduction (n : ℕ) : IsReduction n (M.toModPow n).plusComplex :=
  (M.cochains_reduction n).mappingFiber (M.leftArch.cochains_reduction n)
    M.toLeft (M.modPow n).toLeft ((leftRes R S).naturality (M.toModPow n))

variable (hp : p ∈ S)
include hp

lemma fg_plus (i) : Module.Finite R (M.plusH i) :=
  fg_fiber M.toLeft (M.fg_H_global hp) M.leftArch.fg_H_local _

lemma fg_pr : Module.Finite R M.Pr :=
  have := M.fg_plus hp 1
  Module.Finite.equiv M.prEquiv.symm

lemma window_plus (i : ℤ) (h1 : i ≠ 1) (h2 : i ≠ 2) : Subsingleton (M.plusH i) :=
  (M.plus_reduction 1).subsingleton i (M.fg_plus hp i)
    (plus_amp _ (admissible_mod M hp _) i h1 h2)

lemma alog_pr (n) :
    alog p (M.modPow n).Pr = n * finrank R M + alog p (ModPow p n (M.plusH 2)) := by
  have := M.window_plus hp (2+1) (by decide) (by decide)
  have := finite_plusH _ (admissible_mod M hp n) 2
  have he : alog p (M.modPow n).Pr =
      alog p (M.modPow n) + alog p ((M.modPow n).plusH 2) := by
    unfold alog
    rw [plus_euler _ (admissible_mod M hp n), padicValNat.mul Nat.card_pos.ne' Nat.card_pos.ne']
  exact he.trans (congrArg₂ (· + ·) (alog_free M n)
    (alog_congr p (.ofBijective _ ((M.plus_reduction n).incl_bijective 2))).symm)

lemma rank_pr : finrank R M.Pr = finrank R M + finrank R (M.plusH 2) := by
  have := M.fg_plus hp
  obtain ⟨n, h, h'⟩ := ((IsReduction.slope M.plus_reduction 1).and
    (FGP.eventually_alog_modPow p (M.plusH 2))).exists
  change alog p ((M.modPow (n+1)).plusH 1) =
    alog p ((M.modPow n).plusH 1) + finrank R (M.plusH 1) at h
  rw [← alog_congr p (M.modPow (n+1)).prEquiv.toEquiv,
      ← alog_congr p (M.modPow n).prEquiv.toEquiv,
      M.alog_pr hp, M.alog_pr hp, h', Nat.add_mul, one_mul] at h
  rw [M.prEquiv.finrank_eq]
  omega

lemma ok_pr : M.PrOK ↔ Finite (M.plusH 2) := by
  have := M.fg_plus hp 2
  rw [FGP.finite_iff p, PrOK, M.rank_pr hp]
  omega

lemma gap_pr (n) : M.gapPr n = alog p (ModPow p n (M.plusH 2)) := by
  rw [gapPr, M.alog_pr hp, Nat.add_sub_cancel_left]

lemma count_pr (n) : alog p (M.modPow n).Pr = n * finrank R M + M.gapPr n := by
  rw [M.gap_pr hp, M.alog_pr hp]

lemma small_pr {n} (h : M.gapPr n < n) : M.gapPr n = M.shortfall := by
  have := M.fg_plus hp 2
  rw [M.gap_pr hp] at h ⊢
  exact (FGP.short_modPow p _ h).2

lemma criterion_pr {n} : M.gapPr n < n ↔ M.PrOK ∧ M.shortfall < n := by
  have := M.fg_plus hp 2
  rw [M.gap_pr hp, M.ok_pr hp, shortfall]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := FGP.short_modPow p _ h
    exact ⟨h1, h2 ▸ h⟩
  · rintro ⟨h1, h2⟩
    rwa [FGP.alog_modPow_of_le p _ h2.le]

end CRep
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
