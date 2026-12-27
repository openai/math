module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.JetModel.JetModelExists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodRings

/-!
# De Rham jets

Use `algebraMap` for the projection from B_dR^+ to `Jet p n`,
and similarly for the maps from A_inf, A_cris, B_cris^+, constants.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

@[no_expose] def jetModel (p : Nat.Primes) (n : ℕ) : JetModel p n :=
  Classical.choice (JetModel.nonempty p n)

/-- B_dR^+/t^n. -/
abbrev Jet (p : Nat.Primes) (n : ℕ) := (jetModel p n).J

namespace Jet

variable {p : Nat.Primes} {m n : ℕ}

instance : Algebra ℚ_[p] (Jet p n) :=
  Algebra.compHom _ (algebraMap _ (BDRPlus p))

instance : IsScalarTower ℚ_[p] (BDRPlus p) (Jet p n) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : Algebra ℤ_[p] (Jet p n) :=
  Algebra.compHom _ (algebraMap _ (BDRPlus p))

instance : IsScalarTower ℤ_[p] (BDRPlus p) (Jet p n) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : Algebra (PadicAlgCl p) (Jet p n) :=
  Algebra.compHom _ (algebraMap _ (BDRPlus p))

instance : IsScalarTower (PadicAlgCl p) (BDRPlus p) (Jet p n) :=
  .of_algebraMap_eq (fun _ => rfl)

instance (K : Embedded p) : Algebra K (Jet p n) :=
  Algebra.compHom _ (algebraMap _ (BDRPlus p))

instance (K : Embedded p) : IsScalarTower K (BDRPlus p) (Jet p n) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : Algebra (AInf p) (Jet p n) :=
  Algebra.compHom _ (algebraMap _ (BDRPlus p))

instance : IsScalarTower (AInf p) (BDRPlus p) (Jet p n) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : Algebra (ACris p) (Jet p n) :=
  Algebra.compHom _ (algebraMap _ (BDRPlus p))

instance : IsScalarTower (ACris p) (BDRPlus p) (Jet p n) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : Algebra (BCrisPlus p) (Jet p n) :=
  Algebra.compHom _ (algebraMap _ (BDRPlus p))

instance : IsScalarTower (BCrisPlus p) (BDRPlus p) (Jet p n) :=
  .of_algebraMap_eq (fun _ => rfl)

instance (priority := 10) tower (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra R (BDRPlus p)] [Algebra S (BDRPlus p)]
    [Algebra R (Jet p n)] [Algebra S (Jet p n)]
    [IsScalarTower R S (BDRPlus p)]
    [IsScalarTower R (BDRPlus p) (Jet p n)]
    [IsScalarTower S (BDRPlus p) (Jet p n)] :
    IsScalarTower R S (Jet p n) :=
  .to₁₂₄ _ _ (BDRPlus p) _

instance : NormedAlgebra ℚ_[p] (Jet p n) where
  norm_smul_le x y := by
    rw [Algebra.smul_def]
    exact ((jetModel p n).norm_scalar x y).le

lemma surjective (p : Nat.Primes) (n : ℕ) :
    Function.Surjective (algebraMap (BDRPlus p) (Jet p n)) :=
  (jetModel p n).surj

lemma eq_zero (n : ℕ) (x : BDRPlus p) :
    algebraMap _ (Jet p n) x = 0 ↔ BDRPlus.t p ^ n ∣ x :=
  (jetModel p n).eq_zero x

lemma ainf_eq_zero (n : ℕ) (x : AInf p) :
    algebraMap _ (Jet p n) x = 0 ↔ AInf.xi p 0 ^ n ∣ x := by
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), eq_zero,
    ← BDRPlus.xi_pow_dvd, (BDRPlus.t_associated_xi p).pow_pow.dvd_iff_dvd_left]

lemma unitBall (x : Jet p n) :
    ‖x‖ ≤ 1 ↔ ∃ y : AInf p, algebraMap _ _ y = x :=
  (jetModel p n).unitBall x

lemma norm_ainf_le (n : ℕ) (x : AInf p) :
    ‖algebraMap _ (Jet p n) x‖ ≤ 1 :=
  (unitBall _).mpr ⟨x,rfl⟩

lemma continuous_ainf (p : Nat.Primes) (n : ℕ) :
    Continuous (algebraMap (AInf p) (Jet p n)) :=
  (jetModel p n).continuous_ainf

lemma algebraMap_smul (n : ℕ) (g : Gp p) (x : BDRPlus p) :
    algebraMap _ (Jet p n) (g • x) = g • algebraMap _ (Jet p n) x :=
  (jetModel p n).algebraMap_smul g x

lemma norm_mem (x : Jet p n) : ∃ y : ℚ_[p], ‖x‖ = ‖y‖ :=
  (jetModel p n).norm_mem x

instance : SMulCommClass (Gp p) ℚ_[p] (Jet p n) where
  smul_comm g c x := by
    obtain ⟨x,rfl⟩ := surjective p n x
    rw [← algebraMap.smul, ← algebraMap_smul, smul_comm, algebraMap.smul,
      algebraMap_smul]

instance : SMulCommClass ℚ_[p] (Gp p) (Jet p n) := .symm ..

/-- A norm bound for a linear map out of a jet ring, by testing on A_inf. -/
lemma norm_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℚ_[p] Y]
    (f : Jet p n →ₗ[ℚ_[p]] Y) {C : ℝ}
    (h : ∀ y : AInf p, ‖f (algebraMap _ _ y)‖ ≤ C)
    (x : Jet p n) : ‖f x‖ ≤ C * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨c,hc⟩ := norm_mem x
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨y,hy⟩ := (unitBall (c⁻¹ • x)).mp (by
    rw [norm_smul, norm_inv, ← hc, inv_mul_cancel₀ hx'.ne'])
  have h' := h y
  rwa [hy, map_smul, norm_smul, norm_inv, ← hc, ← div_eq_inv_mul, div_le_iff₀ hx'] at h'

section Lift
variable {R S : Type*} [CommRing R] [CommRing S]
  [Algebra R (BDRPlus p)] [Algebra R (Jet p n)] [IsScalarTower R (BDRPlus p) (Jet p n)]
  [Algebra R S]

def lift (f : BDRPlus p →ₐ[R] S) (h : f (BDRPlus.t p ^ n) = 0) :
    Jet p n →ₐ[R] S :=
  AlgHom.liftOfSurjective (IsScalarTower.toAlgHom R (BDRPlus p) (Jet p n)) (surjective p n)
    f (by
      intro x hx
      obtain ⟨a,rfl⟩ := (eq_zero n _).mp hx
      change f _ = 0
      rw [map_mul, h, zero_mul])

lemma lift_algebraMap (f : BDRPlus p →ₐ[R] S) (h : f (BDRPlus.t p ^ n) = 0)
    (x : BDRPlus p) :
    lift f h (algebraMap _ _ x) = f x :=
  AlgHom.liftOfSurjective_apply (IsScalarTower.toAlgHom R (BDRPlus p) (Jet p n)) _ f _ x

end Lift

def trunc (h : m ≤ n) : Jet p n →ₐ[BDRPlus p] Jet p m :=
  lift (IsScalarTower.toAlgHom _ _ _) ((eq_zero m _).mpr (pow_dvd_pow _ h))

lemma trunc_no_loss (h : m ≤ n) (x : Jet p n) : ‖trunc h x‖ ≤ ‖x‖ := by
  rw [← one_mul ‖x‖]
  refine norm_bound ((trunc h).restrictScalars ℚ_[p]).toLinearMap (fun y => ?_) x
  change ‖(trunc h) _‖ ≤ _
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply]
  exact norm_ainf_le m y

lemma continuous_trunc (p : Nat.Primes) (h : m ≤ n) :
    Continuous (trunc (p := p) h) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun x =>
    (trunc_no_loss h x).trans (one_mul _).symm.le)

section Positive

variable [NeZero n]

def θ : Jet p n →ₐ[PadicAlgCl p] Cp p :=
  lift BDRPlus.θ (by rw [map_pow, BDRPlus.θ_t, zero_pow (NeZero.ne n)])

lemma θ_algebraMap (x : BDRPlus p) :
    θ (algebraMap _ (Jet p n) x) = BDRPlus.θ x :=
  lift_algebraMap ..

lemma θ_surjective (p : Nat.Primes) : Function.Surjective (θ (p := p) (n := n)) := by
  intro x
  obtain ⟨x,rfl⟩ := BDRPlus.θ_surjective p x
  exact ⟨_, θ_algebraMap x⟩

instance : Nontrivial (Jet p n) := (θ_surjective p).nontrivial

instance : CharZero (Jet p n) :=
  charZero_of_injective_ringHom (algebraMap ℚ_[p] (Jet p n)).injective

lemma θ_smul (g : Gp p) (x : Jet p n) : θ (g • x) = g • θ x := by
  obtain ⟨x,rfl⟩ := surjective p n x
  rw [← algebraMap_smul, θ_algebraMap, θ_algebraMap, BDRPlus.θ_smul]

lemma norm_θ_le (x : Jet p n) : ‖θ x‖ ≤ ‖x‖ := by
  rw [← one_mul ‖x‖]
  refine norm_bound (θ.restrictScalars ℚ_[p]).toLinearMap (fun y => ?_) x
  change ‖θ _‖ ≤ _
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), θ_algebraMap]
  exact (drModel p).norm_θ_i y

lemma continuous_θ (p : Nat.Primes) : Continuous (θ (p := p) (n := n)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun x =>
    (norm_θ_le x).trans (one_mul _).symm.le)

instance : NormOneClass (Jet p n) where
  norm_one := le_antisymm
    ((unitBall _).mpr ⟨1, map_one _⟩)
    (by simpa using norm_θ_le (1 : Jet p n))

end Positive

lemma t_dvd_iff (x : BDRPlus p) : BDRPlus.t p ∣ x ↔ BDRPlus.θ x = 0 := by
  rw [← BDRPlus.mem_maximalIdeal_iff, ← BDRPlus.span_t,
    Ideal.mem_span_singleton]

lemma last_eq_zero (n : ℕ) (x : BDRPlus p) :
    algebraMap _ (Jet p (n+1)) (BDRPlus.t p ^ n * x) = 0 ↔ BDRPlus.θ x = 0 := by
  rw [eq_zero, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero n (BDRPlus.irreducible_t p).ne_zero), t_dvd_iff]

variable (p n)

private lemma exists_last :
    ∃ f : Cp p →ₗ[PadicAlgCl p] Jet p (n+1),
      ∀ x, f (BDRPlus.θ x) = algebraMap _ _ (BDRPlus.t p ^ n * x) := by
  obtain ⟨s,hs⟩ := BDRPlus.θ.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (BDRPlus.θ_surjective p))
  refine ⟨(IsScalarTower.toAlgHom (PadicAlgCl p) _ _).toLinearMap.comp
    ((LinearMap.mulLeft _ (BDRPlus.t p ^ n)).comp s), fun x => ?_⟩
  change algebraMap _ _ (_ * s (BDRPlus.θ x)) = _
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, last_eq_zero, map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun hs _)

/-- Identify C_p with the top step of the filtration on jets via tⁿ. -/
@[no_expose] def last : Cp p →ₗ[PadicAlgCl p] Jet p (n+1) :=
  (exists_last p n).choose

lemma last_of_θ (x : BDRPlus p) :
    last p n (BDRPlus.θ x) = algebraMap _ _ (BDRPlus.t p ^ n * x) :=
  (exists_last p n).choose_spec x

lemma last_injective : Function.Injective (last p n) := by
  refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
  obtain ⟨x,rfl⟩ := BDRPlus.θ_surjective p x
  rwa [last_of_θ, last_eq_zero] at hx

lemma last_θ (x : Jet p (n+1)) :
    last p n (θ x) = algebraMap _ _ (BDRPlus.t p ^ n) * x := by
  obtain ⟨x,rfl⟩ := surjective p (n+1) x
  rw [θ_algebraMap, last_of_θ, map_mul]

lemma last_mul (x : Cp p) (y : Jet p (n+1)) :
    last p n (x * θ y) = last p n x * y := by
  obtain ⟨x,rfl⟩ := θ_surjective (n := n+1) p x
  rw [← map_mul, last_θ, last_θ, mul_assoc]

lemma mem_range_last (x : Jet p (n+1)) :
    x ∈ Set.range (last p n) ↔ trunc (Nat.le_succ n) x = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := BDRPlus.θ_surjective p x
    rw [last_of_θ, AlgHom.commutes, eq_zero]
    exact dvd_mul_right ..
  · obtain ⟨x,rfl⟩ := surjective p (n+1) x
    rw [AlgHom.commutes, eq_zero]
    rintro ⟨x,rfl⟩
    exact ⟨_,last_of_θ p n x⟩

lemma isQuotientMap_θ [NeZero n] :
    Topology.IsQuotientMap (θ (p := p) (n := n)) := by
  let f : Jet p n →L[ℚ_[p]] Cp p :=
    ⟨(θ.restrictScalars ℚ_[p]).toLinearMap, continuous_θ p⟩
  exact (f.isOpenMap (θ_surjective p)).isQuotientMap f.continuous (θ_surjective p)

lemma continuous_last : Continuous (last p n) := by
  rw [(isQuotientMap_θ p (n+1)).continuous_iff, Function.comp_def]
  simp only [last_θ]
  exact continuous_const.mul continuous_id

lemma isClosedEmbedding_last : Topology.IsClosedEmbedding (last p n) := by
  have hr : IsClosed (Set.range (last p n)) := by
    rw [show Set.range (last p n) = {x | trunc (Nat.le_succ n) x = 0}
      by ext x; exact mem_range_last p n x]
    exact isClosed_eq (continuous_trunc p _) continuous_const
  let f : Cp p →L[ℚ_[p]] Jet p (n+1) :=
    ⟨(last p n).restrictScalars _, continuous_last p n⟩
  obtain ⟨_,h⟩ := f.antilipschitz_of_injective_of_isClosed_range (last_injective p n) hr
  exact h.isClosedEmbedding f.uniformContinuous

lemma θ_injective_one : Function.Injective (θ (p := p) (n := 1)) := by
  intro x y h
  have h' := congrArg (last p 0) h
  simpa only [last_θ, pow_zero, map_one, one_mul] using h'

lemma continuous_algebraMap (K : Embedded p) :
    Continuous (algebraMap K (Jet p n)) :=
  (IsScalarTower.toAlgHom ℚ_[p] K (Jet p n)).toLinearMap.continuous_of_finiteDimensional

instance (K : Embedded p) : ContinuousSMul K (Jet p n) where
  continuous_smul := by
    simp only [Algebra.smul_def]
    exact ((continuous_algebraMap p n K).comp continuous_fst).mul continuous_snd

end Jet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
