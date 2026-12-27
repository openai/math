module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP.FGPBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeronModPow


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable (p : Nat.Primes) (n : ℕ)

namespace ModPow

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Map an additive equivalence to reductions. -/
def mapEquiv (e : A ≃+ B) : ModPow p n A ≃ₗ[ℤ_[p]] ModPow p n B :=
  { map p n e with
    invFun := map p n e.symm
    left_inv := fun x ↦ by
      change map _ _ _ (map _ _ _ x) = x
      induction x
      simp
    right_inv := fun x ↦ by
      change map _ _ _ (map _ _ _ x) = x
      induction x
      simp }

@[simp] lemma mapEquiv_mk (e : A ≃+ B) (x : A) :
    mapEquiv p n e (mk p n x) = mk p n (e x) :=
  map_mk p n (e : A →+ B) x

/-- Uniqueness of a quotient with kernel range p^n. -/
def equivOfExact [Module ℤ_[p] B] (f : A →+ B)
    (hs : Function.Surjective f)
    (he : Function.Exact (fun x ↦ p.val ^ n • x) f) :
    ModPow p n A ≃ₗ[ℤ_[p]] B :=
  LinearEquiv.ofBijective (liftₗ p n f
    (fun x ↦ by rw [← map_nsmul]; exact (he _).mpr ⟨x, rfl⟩)) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      induction x
      rw [liftₗ_mk, mk_eq_zero]
      exact (he _).mp
    · intro y
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨mk p n x, liftₗ_mk ..⟩

@[simp] lemma equivOfExact_mk [Module ℤ_[p] B] (f : A →+ B) hs he (x : A) :
    equivOfExact p n f hs he (mk p n x) = f x := by
  simp [equivOfExact]

variable (A B)

/-- Binary products commute with reduction. -/
def prodEquiv :
    ModPow p n (A × B) ≃ₗ[ℤ_[p]] ModPow p n A × ModPow p n B := by
  refine equivOfExact p n
    { toFun := fun x ↦ (mk p n x.1, mk p n x.2)
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp } ?_ ?_
  · rintro ⟨x, y⟩
    induction x; induction y
    exact ⟨(_, _), rfl⟩
  · rintro ⟨x, y⟩
    change ((mk p n x, mk p n y) = (0,0)) ↔ ∃ z, p.val ^ n • z = (x, y)
    simp [mk_eq_zero]

@[simp] lemma prodEquiv_mk (x : A × B) :
    prodEquiv p n A B (mk p n x) = (mk p n x.1, mk p n x.2) := by
  rw [prodEquiv, equivOfExact_mk]
  rfl

/-- Products commute with reduction. -/
def piEquiv {ι : Type*} (X : ι → Type*) [∀ i, AddCommGroup (X i)] :
    ModPow p n ((i : ι) → X i) ≃ₗ[ℤ_[p]] ((i : ι) → ModPow p n (X i)) := by
  refine equivOfExact p n
    { toFun := fun x i ↦ mk p n (x i)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp } ?_ ?_
  · intro y
    choose x hx using fun i ↦ mk_surjective p n (y i)
    exact ⟨x, funext hx⟩
  · intro x
    change ((fun i ↦ mk p n (x i)) = 0) ↔ ∃ z, p.val ^ n • z = x

    simp [funext_iff, mk_eq_zero, Classical.skolem]

@[simp] lemma piEquiv_mk {ι : Type*} (X : ι → Type*) [∀ i, AddCommGroup (X i)]
    (x : (i : ι) → X i) :
    piEquiv p n X (mk p n x) = fun i ↦ mk p n (x i) := by
  rw [piEquiv, equivOfExact_mk]
  rfl

end ModPow

namespace ModPow

/-- Reducing twice gives the smaller precision. -/
def twiceEquiv (m : ℕ) (A : Type*) [AddCommGroup A] :
    ModPow p n (ModPow p m A) ≃ₗ[ℤ_[p]] ModPow p (min n m) A := by
  refine equivOfExact p n (desc (min_le_right n m)).toAddMonoidHom
    (desc_surjective (min_le_right ..)) ?_
  intro x
  change desc (min_le_right ..) x = 0 ↔ ∃ y, p.val ^ n • y = x
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := mk_surjective p m x
    rw [desc_mk] at h
    rcases le_total n m with h'|h'
    · rw [min_eq_left h', mk_eq_zero] at h
      obtain ⟨y, rfl⟩ := h
      exact ⟨mk p m y, (map_nsmul ..).symm⟩
    · rw [min_eq_right h'] at h
      exact ⟨0, by rw [h, smul_zero]⟩
  · rintro ⟨y, rfl⟩
    rw [map_nsmul]
    exact nsmul_eq_zero_of_le _ (min_le_left ..)

@[simp] lemma twiceEquiv_mk (m : ℕ) (A : Type*) [AddCommGroup A] (x : ModPow p m A) :
    twiceEquiv p n m A (mk p n x) = desc (min_le_right ..) x := by
  rw [twiceEquiv, equivOfExact_mk]
  rfl

end ModPow

namespace FGP

open Module hiding Finite

/-- Cyclic identification by quotient generator. -/
def modPowEquivCyc : ModPow p n ℤ_[p] ≃ₗ[ℤ_[p]] cyc p n := by
  refine ModPow.equivOfExact p n (Submodule.mkQ _).toAddMonoidHom
    (Submodule.mkQ_surjective _) ?_
  intro x
  change Submodule.Quotient.mk x = 0 ↔ ∃ y, p.val ^ n • y = x
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  simp [smul_eq_mul, mul_comm, nsmul_eq_mul]

lemma alog_modPow_self : alog p (ModPow p n ℤ_[p]) = n :=
  (alog_congr p (modPowEquivCyc p n).toEquiv).trans (cyc_alog ..)

lemma alog_modPow_cyc (m : ℕ) :
    alog p (ModPow p n (cyc p m)) = min n m :=
  (alog_congr p
    ((ModPow.mapEquiv p n (modPowEquivCyc p m).symm.toAddEquiv).trans
      (ModPow.twiceEquiv p n m ℤ_[p])).toEquiv).trans (alog_modPow_self ..)

variable (A : Type*) [AddCommGroup A] [Module ℤ_[p] A]

lemma alog_modPow_of_finite [Finite A] :
    alog p (ModPow p n A) = alog p (tors p n A) := by
  let f := ((p : ℤ_[p]) ^ n) • (LinearMap.id : A →ₗ[ℤ_[p]] A)
  have hf : LinearMap.ker f = tors p n A := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_torsionBy_iff]
    rfl
  rw [← hf]
  have h₁ : Function.Exact (LinearMap.ker f).subtype f.rangeRestrict := by
    intro x
    rw [Subtype.ext_iff]
    change f x = 0 ↔ x ∈ f.ker.subtype.range
    rw [Submodule.range_subtype]
    exact (LinearMap.mem_ker).symm
  have h₂ : Function.Exact (LinearMap.range f).subtype (ModPow.mk p n) := by
    intro x
    change _ ↔ x ∈ f.range.subtype.range
    rw [ModPow.mk_eq_zero, Submodule.range_subtype, LinearMap.mem_range]
    simp [f, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have : Module.Finite ℤ_[p] A := .of_finite
  have e₁ := alog_exact p h₁ (Submodule.injective_subtype _) (LinearMap.surjective_rangeRestrict f)
  have e₂ := alog_exact p h₂ (Submodule.injective_subtype _) (ModPow.mk_surjective p n)
  omega

lemma alog_modPow [Module.Finite ℤ_[p] A] :
    alog p (ModPow p n A) = n * finrank ℤ_[p] A + alog p (tors p n A) := by
  obtain ⟨e⟩ := splitting p A
  rw [alog_congr p (ModPow.mapEquiv p n e.toAddEquiv).toEquiv,
    alog_congr p (ModPow.prodEquiv ..).toEquiv, alog_prod,
    alog_modPow_of_finite, alog_tors_torsion,
    alog_congr p (ModPow.piEquiv ..).toEquiv, alog_pi]
  simp [alog_modPow_self, mul_comm, add_comm]

/-- The limiting slope stabilizes. -/
lemma eventually_alog_modPow [Module.Finite ℤ_[p] A] :
    ∀ᶠ n in Filter.atTop, alog p (ModPow p (n+1) A) =
      alog p (ModPow p n A) + finrank ℤ_[p] A := by
  filter_upwards [Filter.eventually_ge_atTop (alog p (Submodule.torsion ℤ_[p] A))] with n hn
  rw [alog_modPow, alog_modPow, add_mul, one_mul, tors_of_le p hn,
    tors_of_le p (hn.trans (Nat.le_succ n)), add_right_comm]

/-- Multiplicity of the elementary divisor with exponent n (zero for n=0).
We define this by second differences and prove it counts cyclic summands. -/
def mult (p : Nat.Primes) (A : Type*) [AddCommGroup A] [Module ℤ_[p] A] : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * alog p (tors p (n+1) A) -
           (alog p (tors p n A) + alog p (tors p (n+2) A))

variable {A} [Module.Finite ℤ_[p] A]

section
variable {ι : Type*} [Fintype ι] (d : ι → ℕ)
  (e : Submodule.torsion ℤ_[p] A ≃ₗ[ℤ_[p]] ((i : ι) → cyc p (d i)))
include e

lemma alog_tors_formula :
    alog p (tors p n A) = ∑ i, min n (d i) := by
  rw [← alog_tors_torsion, ← alog_modPow_of_finite,
    alog_congr p (ModPow.mapEquiv p n e.toAddEquiv).toEquiv,
    alog_congr p (ModPow.piEquiv ..).toEquiv, alog_pi]
  simp only [alog_modPow_cyc]

private lemma second_difference_aux :
    2 * alog p (tors p (n+1) A) =
       Fintype.card {i // d i = n+1} + alog p (tors p n A) + alog p (tors p (n+2) A) := by
  simp only [alog_tors_formula p _ d e, Fintype.card_subtype, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  split_ifs <;> omega

lemma mult_eq :
    mult p A (n+1) = Fintype.card {i // d i = n+1} := by
  rw [mult, second_difference_aux p n d e]; omega

end

variable (A)

lemma second_difference :
    2 * alog p (tors p (n+1) A) =
       mult p A (n+1) + alog p (tors p n A) + alog p (tors p (n+2) A) := by
  obtain ⟨ι, i, d, ⟨e⟩⟩ := decomposition p (Submodule.torsion ℤ_[p] A) Submodule.torsion_isTorsion
  rw [second_difference_aux p n d e, mult_eq p n d e]

lemma eventually_mult_zero : ∀ᶠ n in Filter.atTop, mult p A n = 0 := by
  filter_upwards [Filter.eventually_ge_atTop (alog p (Submodule.torsion ℤ_[p] A) + 1)]
    with _ h
  rename_i m
  cases m with
  | zero => rfl
  | succ m =>
    rw [mult]
    repeat rw [tors_of_le p (by omega)]
    omega

lemma torsion_reconstruction : Nonempty
    (Submodule.torsion ℤ_[p] A ≃ₗ[ℤ_[p]]
      ((n : ℕ) → Fin (mult p A n) → cyc p n)) := by
  obtain ⟨ι, i, d, ⟨e⟩⟩ := decomposition p (Submodule.torsion ℤ_[p] A) Submodule.torsion_isTorsion
  let e₁ : Submodule.torsion ℤ_[p] A ≃ₗ[ℤ_[p]]
      ((m : ℕ) → (j : {j // d j = m}) → cyc p (d j)) :=
    e.trans <| (LinearEquiv.piCongrLeft _ _ (Equiv.sigmaFiberEquiv d)).symm.trans
      (LinearEquiv.piCurry ℤ_[p] (fun m (j : {j // d j = m}) ↦ cyc p (d j)))

  refine ⟨e₁.trans (LinearEquiv.piCongrRight fun m ↦ ?_)⟩
  refine (LinearEquiv.piCongrRight
    (ψ := fun _ ↦ cyc p m) fun j ↦ ?_).trans (?_ : _ ≃ₗ[ℤ_[p]] _)
  · rw [j.prop]
  · cases m with
    | zero =>
      haveI : Subsingleton (cyc p 0) :=
        (Nat.card_eq_one_iff_unique.mp (by rw [cyc_card, pow_zero])).1
      exact LinearEquiv.ofSubsingleton _ _
    | succ m =>
      exact LinearEquiv.piCongrLeft ℤ_[p] (fun _ ↦ cyc p (m+1))
        (Fintype.equivFinOfCardEq (mult_eq p m d e).symm)

/-- Rank and multiplicities recover the module. Despite indexing over all
exponents, the product has only finitely many nontrivial factors (`eventually_mult_zero`). -/
lemma reconstruction : Nonempty
    (A ≃ₗ[ℤ_[p]] (((n : ℕ) → Fin (mult p A n) → cyc p n) ×
      (Fin (finrank ℤ_[p] A) → ℤ_[p]))) := by
  obtain ⟨e⟩ := splitting p A
  obtain ⟨f⟩ := torsion_reconstruction p A
  exact ⟨e.trans (LinearEquiv.prodCongr f (LinearEquiv.refl ..))⟩

lemma iso_of_invariants (B : Type*) [AddCommGroup B] [Module ℤ_[p] B] [Module.Finite ℤ_[p] B]
    (hr : finrank ℤ_[p] A = finrank ℤ_[p] B) (hm : ∀ n, mult p A n = mult p B n) :
    Nonempty (A ≃ₗ[ℤ_[p]] B) := by
  have h := reconstruction p A
  rw [hr, funext hm] at h
  exact ⟨h.some.trans (reconstruction p B).some.symm⟩

end FGP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
