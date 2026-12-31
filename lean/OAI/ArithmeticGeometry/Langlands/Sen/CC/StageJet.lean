module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Specialize

/-!
# Stage image on jets

It is the truncated polynomial algebra over the level cyclotomic field.
The image w of Y/ζ is 1 plus a nilpotent; it lies in this jet algebra
because a high power does (by exponentiating a multiple of t). Conversely,
w lies in the stage image since a high power does; so we get ζ as well.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF Filter Topology IntermediateField

variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

def cycloField : Coeff p where
  carrier := level p n
  finite := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

variable {p n}

namespace Jet

variable [PeriodRings] (K : Coeff p) (J : ℕ)

def image : Subalgebra ℚ_[p] (Trunc p J) :=
  ((val K J).restrictScalars ℚ_[p]).range

instance : FiniteDimensional ℚ_[p] (image K J) :=
  FiniteDimensional.of_surjective
    (((val K J).restrictScalars ℚ_[p]).rangeRestrict.toLinearMap)
    (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)

instance : FiniteDimensional ℚ_[p] (image K J).toSubmodule :=
  inferInstanceAs (FiniteDimensional ℚ_[p] (image K J))

lemma image_le (S : Subalgebra ℚ_[p] (Trunc p J))
    (hk : ∀ x, algebraMap K _ x ∈ S) (ht : Trunc.t p J ∈ S) :
    image K J ≤ S :=
  let U : Subalgebra K (Trunc p J) := { S with algebraMap_mem' := hk }
  have h : (val K J).range ≤ U := by
    rw [range_val]; exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
  h

lemma t_mem : Trunc.t p J ∈ image K J := ⟨_, val_t K J⟩

end Jet

lemma mul_cancel_mem {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (S : Subalgebra K A) [FiniteDimensional K S]
    {x y : A} (hx : x ∈ S) (hu : IsUnit x) (h : x*y ∈ S) : y ∈ S := by
  let L := LinearMap.mulLeft K (⟨x, hx⟩ : S)
  have sur := L.surjective_of_injective (fun _ _ e ↦ Subtype.ext
    (hu.mul_right_inj.mp (congrArg Subtype.val e)))
  obtain ⟨z, e⟩ := sur ⟨_, h⟩
  have ez : z.val = y := hu.mul_right_inj.mp (congrArg Subtype.val e)
  exact ez ▸ z.property

variable [Theory] [Theta] [PeriodRings] [PeriodRingModel] [PeriodRealization] (b : Band p)

namespace Band

open RingTheory.Langlands

variable (n) (J : ℕ)

/-- Image of Y/ζ, near 1. -/
def w : Trunc p J :=
  b.trunc J (Y p b.I n) * algebraMap _ _ (zeta p n)⁻¹

lemma w_rel : b.w n J * algebraMap _ _ (zeta p n) = b.trunc J (Y p b.I n) := by
  rw [w, mul_assoc, ← map_mul, inv_mul_cancel₀, map_one, mul_one]
  exact (zeta_primitive ..).ne_zero (pow_ne_zero _ hp.out.ne_zero)

lemma w_nil : IsNilpotent (b.w n J - 1) := by
  let x := b.period (Y p b.I n) * algebraMap _ _ (zeta p n)⁻¹
  have d : BdRPlus.t p ∣ x - 1 := by
    rw [← (BdRPlus.dvr p).eq_zero_iff]
    dsimp only [x]
    rw [map_sub, map_one, map_mul, BdRPlus.theta_bar, period, AlgHom.comp_apply,
      BdRPlus.theta_ofCircle, center, res_Y]
    rw [Y, show te p .unit (E p n) = B.teich p .unit (E p n) from rfl]
    rw [theta_teich, E_sharp, ← map_mul, mul_inv_cancel₀, map_one, sub_self]
    exact (zeta_primitive ..).ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have he : b.w n J = Trunc.proj p J x := (map_mul (Trunc.proj p J) _ _).symm
  rw [he, ← map_one (Trunc.proj p J), ← map_sub]
  exact ⟨J, by rw [← map_pow, Trunc.proj_eq_zero]; exact pow_dvd_pow_of_dvd d _⟩

lemma w_pow : b.w n J ^ (p^n) = b.trunc J (Y p b.I 0) := by
  rw [w, mul_pow, ← map_pow, ← map_pow, inv_pow, (zeta_primitive ..).pow_eq_one, inv_one, map_one,
    mul_one]
  simpa using congrArg (b.trunc J) (Y_add p b.I 0 n)

variable [TLaws] [Estimates]

lemma high_power (hn : High p b.I n) (K : Coeff p) :
    ∃ k : ℕ, b.trunc J ((Y p b.I 0) ^ (p^k)) ∈ Jet.image K J := by
  have hy : ‖Y p b.I 0 - 1‖ < 1 := by
    rw [← Y_add p b.I 0 n, zero_add]
    exact norm_pow_sub_one_lt_one hn.norm_T _
  obtain ⟨k, hk⟩ := ((tendsto_pow_p_pow p hy).eventually
    (Metric.ball_mem_nhds _ (pExpRadius_pos p))).exists
  rw [dist_eq_norm] at hk
  refine ⟨k, ?_⟩
  let U := (Jet.image K J).comap (b.trunc J)
  have closed : IsClosed (U : Set b.R) := b.closed_preimage J (Jet.image K J).toSubmodule
  have ht : t p (Cp p) b.I ∈ U := by
    dsimp only [U]
    rw [Subalgebra.mem_comap, b.trunc_t]
    exact Jet.t_mem ..
  let L := pLog ((Y p b.I 0) ^ (p^k))
  have hl : L ∈ U := by
    dsimp only [L]
    have eq : E p 0 = eps p (Cp p) := by simpa using E_eps (p := p) 0
    rw [pLog_pow p hy, Y, eq]
    exact U.toSubmodule.toAddSubmonoid.nsmul_mem ht _
  have hs := hasSum_exp_sub_one p (x := L) (by unfold L; rwa [norm_pLog p hk])
  change (Y p b.I 0) ^ (p^k) ∈ U
  rw [← exp_pLog p hk, ← sub_add_cancel (NormedSpace.exp (pLog _)) 1]
  exact U.add_mem (closed.mem_of_tendsto hs (Eventually.of_forall fun _ ↦
    U.sum_mem fun _ _ ↦ U.toSubmodule.smul_mem _ (U.pow_mem hl _))) U.one_mem

lemma y_image (hn : High p b.I n) :
    b.trunc J (Y p b.I n) ∈ Jet.image (cycloField p n) J := by
  obtain ⟨k, hk⟩ := b.high_power n J hn (cycloField p n)
  rw [← b.w_rel]
  refine (Jet.image ..).mul_mem (mem_of_pow _ (b.w_nil n J)
    (pow_ne_zero (n+k) hp.out.ne_zero) ?_) ?_
  · rwa [pow_add, pow_mul, b.w_pow, ← map_pow]
  · let z : cycloField p n := ⟨_, zeta_mem p n⟩
    exact (Jet.val _ J).range.algebraMap_mem z

def short : (stage p b.I n) →ₐ[ℚ_[p]] Trunc p J :=
  (b.trunc J).comp (stage p b.I n).val

lemma short_le (hn : High p b.I n) :
    (b.short n J).range ≤ Jet.image (cycloField p n) J := by
  let S := Jet.image (cycloField p n) J
  rintro _ ⟨x, rfl⟩
  apply stage_top p b.I n (S.comap (b.short n J)) _ (b.y_image n J hn) _ x
  · exact (b.closed_preimage J S.toSubmodule).preimage continuous_subtype_val
  · have e := congrArg (b.short n J) hn.ti_rel
    rw [map_mul, map_one, map_sub, map_one] at e
    exact mul_cancel_mem S (S.sub_mem (b.y_image n J hn) S.one_mem)
      (IsUnit.of_mul_eq_one _ e) (e.symm ▸ S.one_mem)

lemma short_eq (hn : High p b.I n) :
    (b.short n J).range = Jet.image (cycloField p n) J := by
  let S := (b.short n J).range
  have le : S ≤ Jet.image (cycloField p n) J := b.short_le n J hn
  have : FiniteDimensional ℚ_[p] S :=
    FiniteDimensional.of_injective (Subalgebra.inclusion le).toLinearMap
      (fun _ _ e ↦ Subtype.ext (congrArg (fun x : Jet.image _ _ ↦ x.val) e))
  have hy : b.trunc J (Y p b.I n) ∈ S := ⟨y p b.I n, rfl⟩
  have hw : b.w n J ∈ S := by
    apply mem_of_pow S (b.w_nil n J) (pow_ne_zero n hp.out.ne_zero)
    rw [b.w_pow, ← Y_add p b.I 0 n, zero_add, map_pow]
    exact S.pow_mem hy _
  have hu : IsUnit (b.w n J) := by
    simpa using (b.w_nil n J).isUnit_one_add
  have hz : algebraMap _ _ (zeta p n) ∈ S := mul_cancel_mem S hw hu (by rwa [b.w_rel])
  refine le.antisymm (Jet.image_le _ _ S ?_ ?_)
  · let f := IsScalarTower.toAlgHom ℚ_[p] (QpBar p) (Trunc p J)
    have h : (level p n).toSubalgebra ≤ S.comap f := by
      rw [level, adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic _)]
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hz)
    exact fun x ↦ h x.property
  · exact ⟨τ p b.I n, (congrArg _ hn.val_τ).trans (b.trunc_t J)⟩

variable (hn : High p b.I n)

/-- Projection onto jets. -/
def jet : (stage p b.I n) →ₐ[ℚ_[p]] Jet (cycloField p n) J :=
  (AlgEquiv.ofInjective ((Jet.val _ J).restrictScalars ℚ_[p])
    (Jet.val_injective ..)).symm.toAlgHom.comp ((b.short n J).codRestrict
      (Jet.image (cycloField p n) J) (fun x ↦ b.short_le n J hn ⟨x, rfl⟩))

lemma val_jet (x) : Jet.val _ J (b.jet n J hn x) = b.trunc J x.val := by
  let e := AlgEquiv.ofInjective ((Jet.val (cycloField p n) J).restrictScalars ℚ_[p])
    (Jet.val_injective ..)
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_, b.short_le n J hn ⟨x, rfl⟩⟩)

lemma jet_surjective : Function.Surjective (b.jet n J hn) := by
  intro y
  have hy : Jet.val _ J y ∈ (b.short n J).range :=
    (b.short_eq n J hn).ge ⟨y, rfl⟩
  obtain ⟨x, e⟩ := hy
  exact ⟨x, Jet.val_injective _ _ ((b.val_jet n J hn x).trans e)⟩

lemma jet_res {I} (h : I ≤ J) (x) :
    Jet.res _ h (b.jet n J hn x) = b.jet n I hn x := by
  apply Jet.val_injective
  rw [Jet.val_res, val_jet, val_jet]
  exact Trunc.res_proj _ _ _

lemma jet_closed : IsClosed {x | b.jet n J hn x = 0} := by
  have e : {x | b.jet n J hn x = 0} = {x : stage p b.I n | b.trunc J x.val = 0} :=
    Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [← b.val_jet n J hn, map_eq_zero_iff _ (Jet.val_injective ..)]
  rw [e]
  exact (b.closed_kernel J).preimage continuous_subtype_val

end Band
end OAI.ArithmeticGeometry.Langlands.Sen.CC
