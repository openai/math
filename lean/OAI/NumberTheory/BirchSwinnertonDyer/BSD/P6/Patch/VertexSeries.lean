module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Series manipulation

* `MPS.cut`: curry multivariate power series with a partitioned set of variables.
* Noetherian, Tight (scoped to Patch).
* Decomposition by cones; uniqueness of ring maps to Noetherian local rings.
* Primality of variables and of constant primes.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open MvPowerSeries IsLocalRing

variable {ρ σ τ R : Type} [CommRing R]

scoped instance [IsDomain R] : IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _

namespace MPS

section Cut
open Finsupp
variable (e : σ ⊕ τ ≃ ρ)

def blend : ((σ →₀ ℕ) × (τ →₀ ℕ)) ≃+ (ρ →₀ ℕ) :=
  sumFinsuppAddEquivProdFinsupp.symm.trans (Finsupp.domCongr e)

def cutRaw : MvPowerSeries ρ R ≃ MvPowerSeries σ (MvPowerSeries τ R) where
  toFun f x y := coeff (blend e (x,y)) f
  invFun g z := coeff ((blend e).symm z).2 (coeff ((blend e).symm z).1 g)
  left_inv f := by
    ext z
    change coeff (blend e ((blend e).symm z)) f = _
    rw [AddEquiv.apply_symm_apply]
  right_inv g := by
    ext x y
    change coeff ((blend e).symm (blend e (x,y))).2 (coeff _ g) = _
    rw [AddEquiv.symm_apply_apply]
    rfl

lemma coeff_cutRaw (f : MvPowerSeries ρ R) (x y) :
    coeff y (coeff x (cutRaw e f)) = coeff (blend e (x,y)) f := rfl

def cut : MvPowerSeries ρ R ≃+* MvPowerSeries σ (MvPowerSeries τ R) where
  __ := cutRaw e
  map_add' _ _ := rfl
  map_mul' f g := by
    classical
    change cutRaw e _ = cutRaw e f * cutRaw e g
    ext x y
    simp_rw [coeff_cutRaw, coeff_mul, map_sum, coeff_mul, coeff_cutRaw]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_equiv ((Equiv.prodProdProdComm ..).trans
      (Equiv.prodCongr (blend e).toEquiv (blend e).toEquiv)) ?_ (fun _ _ => rfl)
    rintro ⟨⟨a,b⟩, c,d⟩
    simp only [Finset.mem_product, Finset.mem_antidiagonal]
    change (_ ∧ _) ↔ blend e (a,c) + blend e (b,d) = _
    rw [← map_add, (blend e).injective.eq_iff, Prod.ext_iff]
    rfl

lemma cut_monomial (x y) (a : R) : cut e (monomial (blend e (x,y)) a) =
    monomial x (monomial y a) := by
  classical
  ext v w
  change coeff (blend e (v,w)) (monomial _ a) = _
  simp only [coeff_monomial, (blend e).injective.eq_iff, Prod.mk.injEq]
  by_cases v = x <;> simp [*, coeff_monomial]

lemma cut_C (a : R) : cut e (C a) = C (C a) := by
  simpa [Prod.mk_zero_zero] using cut_monomial e 0 0 a

lemma blend_apply (x y) (j) :
    blend e (x,y) (e j) = Sum.elim x y j := by
  cases j <;> simp [blend, Finsupp.domCongr]

lemma cut_X_l (i) : cut e (X (e (.inl i)) : MvPowerSeries ρ R) = X i := by
  classical
  have h : blend e (single i 1, 0) = single (e (.inl i)) 1 := by
    ext j; obtain ⟨j, rfl⟩ := e.surjective j
    cases j <;> simp [blend_apply, single_apply]
  simpa [h] using! cut_monomial e (single i 1) 0 (1 : R)

lemma cut_X_r (i) : cut e (X (e (.inr i)) : MvPowerSeries ρ R) = C (X i) := by
  classical
  have h : blend e (0, single i 1) = single (e (.inr i)) 1 := by
    ext j; obtain ⟨j, rfl⟩ := e.surjective j
    cases j <;> simp [blend_apply, single_apply]
  simpa [h] using! cut_monomial e 0 (single i 1) (1 : R)

end Cut

/-- Constants if no variables. -/
def noVars [IsEmpty σ] : R ≃+* MvPowerSeries σ R where
  __ := C
  invFun := constantCoeff
  left_inv _ := constantCoeff_C _
  right_inv f := by
    ext x
    have : x = 0 := Subsingleton.elim ..
    simp [this]

/-- Variables except one. -/
abbrev Rest (t : σ) := {x // x ≠ t}

/-- Singling out a variable. -/
def firstVar (t : σ) : Unit ⊕ Rest t ≃ σ := by
  classical
  let e : Unit ≃ {x // x = t} := ⟨fun _ => ⟨t,rfl⟩, fun _ => (), fun _ => rfl,
    fun x => Subtype.ext x.property.symm⟩
  exact (Equiv.sumCongr e (Equiv.refl (Rest t))).trans (Equiv.sumCompl (· = t))

lemma rest_smaller [Finite σ] (t : σ) : Nat.card (Rest t) < Nat.card σ := by
  rw [← Nat.card_congr (firstVar t), Nat.card_sum]
  simp

lemma varsInduction (P : Type → Prop)
    (nil : ∀ (σ : Type) [IsEmpty σ], P σ)
    (step : ∀ (σ : Type) [Finite σ] (t : σ), P (Rest t) → P σ)
    (σ : Type) [Finite σ] : P σ := by
  induction h : Nat.card σ using Nat.strong_induction_on generalizing σ with
  | h n ih =>
    rcases isEmpty_or_nonempty σ with _|⟨⟨t⟩⟩
    · exact nil _
    exact step σ t (ih _ (h ▸ rest_smaller t) (Rest t) rfl)

/-- Viewing as a power series in one of the variables. -/
def atVar (t : σ) : MvPowerSeries σ R ≃+* PowerSeries (MvPowerSeries (Rest t) R) :=
  cut (firstVar t)

lemma atVar_C (t : σ) (a : R) :
    atVar t (C a) = PowerSeries.C (C a) := cut_C (firstVar t) a

lemma atVar_self (t : σ) :
    atVar t (X (R := R) t) = PowerSeries.X := cut_X_l (firstVar t) ()

lemma atVar_rest (t : σ) (i : Rest t) :
    atVar t (X (R := R) i.val) = PowerSeries.C (X i) := cut_X_r (firstVar t) i

end MPS

scoped instance [Finite σ] [IsNoetherianRing R] : IsNoetherianRing (MvPowerSeries σ R) :=
  MPS.varsInduction (fun τ => IsNoetherianRing (MvPowerSeries τ R))
    (fun _ _ => isNoetherianRing_of_ringEquiv _ MPS.noVars)
    (fun _ _ t _ => isNoetherianRing_of_ringEquiv _ (MPS.atVar t).symm)
    σ

open scoped MvPowerSeries.WithPiTopology

scoped instance [Finite σ] [TopologicalSpace R] [Tight R] :
    Tight (MvPowerSeries σ R) where
  compactSpace := inferInstanceAs (CompactSpace ((σ →₀ ℕ) → R))

namespace MPS

/-- Split a series into pieces supported on coordinate cones. -/
lemma cones {ι : Type} [Fintype ι] (x : ι → σ) (f : MvPowerSeries σ R)
    (h : ∀ d, coeff d f ≠ 0 → ∃ i, d (x i) ≠ 0) :
    ∃ g : ι → MvPowerSeries σ R, f = ∑ i, X (x i) * g i := by
  classical
  choose k hk using h
  let p (i : ι) : MvPowerSeries σ R := fun d =>
    if e : coeff d f ≠ 0 then (if i = k d e then coeff d f else 0) else 0
  have pd (i : ι) : X (x i) ∣ p i := by
    rw [X_dvd_iff]; intro d hd
    change p i d = 0
    unfold p
    split
    · rename_i he
      rw [_root_.ite_eq_right]
      rintro rfl
      exact hk d he hd
    · rfl
  choose g hg using pd
  refine ⟨g, ?_⟩
  simp_rw [← hg]
  ext d
  rw [map_sum]
  change coeff d f = ∑ i, p i d
  by_cases he : coeff d f = 0
  · simp [p, he]
  · simp [p, he]

lemma decompose [Fintype σ] (f : MvPowerSeries σ R) :
    ∃ g : σ → MvPowerSeries σ R, f = C (constantCoeff f) + ∑ i, X i * g i := by
  simp_rw [← sub_eq_iff_eq_add']
  apply cones id
  intro d h
  by_contra! e
  have : d = 0 := Finsupp.ext e
  simp [this] at h

lemma ker_killCompl [Finite σ] (e : τ ↪ σ) :
    RingHom.ker (killCompl (R := R) e) = Ideal.span (X '' (Set.range e)ᶜ) := by
  classical
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    let s := (Set.range e)ᶜ
    let := Fintype.ofFinite s
    obtain ⟨g, hg⟩ := cones (fun i : s => i.1) f (by
      intro d hd
      by_contra! h
      have : d ∈ Set.range (Finsupp.embDomain e) :=
        (Finsupp.mem_range_embDomain_iff e d).mpr fun i hi =>
          by_contra fun hn => Finsupp.mem_support_iff.mp hi (h ⟨i, hn⟩)
      obtain ⟨z, rfl⟩ := this
      rw [← coeff_killCompl, hf, map_zero] at hd
      contradiction)
    rw [hg]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, i.2, rfl⟩)
  · rw [Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩
    exact RingHom.mem_ker.mpr (killCompl_X_eq_zero hi)

def restEmb (t : σ) : Rest t ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩

lemma ker_rest [Finite σ] (t : σ) :
    RingHom.ker (killCompl (R := R) (restEmb t)) = Ideal.span {X t} := by
  have e : (Set.range (restEmb t))ᶜ = {t} := by ext; simp [restEmb, Rest]
  rw [ker_killCompl, e, Set.image_singleton]

variable {S : Type} [CommRing S]

/-- Two maps agreeing on coefficients and variables coincide, provided that each
variable maps into the maximal ideal of the target. -/
lemma hom_ext_local [Finite σ] [IsLocalRing S] [IsNoetherianRing S]
    (f g : MvPowerSeries σ R →+* S)
    (hC : ∀ a, f (C a) = g (C a)) (hX : ∀ i, f (X i) = g (X i))
    (h : ∀ i, g (X i) ∈ maximalIdeal S) : f = g := by
  let := Fintype.ofFinite σ
  refine RingHom.ext fun z => sub_eq_zero.mp ?_
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal S)
    (Ideal.IsMaximal.ne_top inferInstance), Ideal.mem_iInf]
  intro n
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    obtain ⟨w,e⟩ := decompose z
    rw [e, map_add, map_add, hC, add_sub_add_left_eq_sub, map_sum, map_sum,
      ← Finset.sum_sub_distrib, pow_succ']
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul, map_mul, hX, ← mul_sub]
    exact Ideal.mul_mem_mul (h i) (ih _)

lemma X_mem_maximal [IsLocalRing R] (t : σ) :
    X t ∈ maximalIdeal (MvPowerSeries σ R) := by
  change ¬ _; simp [isUnit_iff_constantCoeff]

lemma hom_ext [Finite σ] [TopologicalSpace R] [Tight R] [TopologicalSpace S] [Tight S]
    (f g : MvPowerSeries σ R →+* S)
    (hC : ∀ a, f (C a) = g (C a)) (hX : ∀ i, f (X i) = g (X i)) : f = g := by
  have := Tight.isLocalHom g
  exact hom_ext_local f g hC hX fun i u => X_mem_maximal i (IsLocalHom.map_nonunit _ u)

lemma X_ne_zero [Nontrivial R] (t : σ) : X (R := R) t ≠ 0 := by
  classical
  intro e
  simpa [coeff_X] using congrArg (coeff (Finsupp.single t 1)) e

lemma prime_X [Finite σ] [IsDomain R] (t : σ) : Prime (X (R := R) t) := by
  rw [← Ideal.span_singleton_prime (X_ne_zero t), ← ker_rest]
  exact RingHom.ker_isPrime _

lemma C_dvd {f : MvPowerSeries σ R} {a : R} : C a ∣ f ↔ ∀ d, a ∣ coeff d f := by
  constructor
  · rintro ⟨g,rfl⟩ d; rw [coeff_C_mul]; exact dvd_mul_right ..
  · intro h
    choose b hb using h
    refine ⟨b, ?_⟩
    ext d
    rw [coeff_C_mul]
    exact hb d

lemma dvd_iff_map (φ : R →+* S) {a} (h : RingHom.ker φ = Ideal.span {a})
    (f : MvPowerSeries σ R) : C a ∣ f ↔ map φ f = 0 := by
  rw [C_dvd]
  simp [← Ideal.mem_span_singleton, ← h, MvPowerSeries.ext_iff, coeff_map]

lemma prime_C {a : R} (ha : Prime a) : Prime (C (σ := σ) a) := by
  let I := Ideal.span {a}
  have : I.IsPrime := (Ideal.span_singleton_prime ha.ne_zero).2 ha
  have h : Ideal.span {C (σ := σ) a} =
      RingHom.ker (map (Ideal.Quotient.mk I)) :=
    Ideal.ext fun f => by
      rw [Ideal.mem_span_singleton, RingHom.mem_ker]
      exact dvd_iff_map _ Ideal.mk_ker _
  have nz : C (σ := σ) a ≠ 0 := fun e =>
    ha.ne_zero (by simpa using congrArg constantCoeff e)
  rw [← Ideal.span_singleton_prime nz, h]
  exact RingHom.ker_isPrime _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.MPS
