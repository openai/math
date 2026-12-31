module

public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.Module.FiniteDimension
public import OAI.NumberTheory.Langlands.PadicLocalField
import OAI.ArithmeticGeometry.Langlands.PadicBanachLog

/-! Exponentiate a small full lattice and add a valuation factor. -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open ArithmeticGeometry.Langlands RingTheory.Langlands

open Function Filter Topology NormedSpace

variable {L : Type} [NontriviallyNormedField L] [LocalFld L]

private theorem finite_quot (S : AddSubgroup (Additive Lˣ)) (op : IsOpen (S : Set (Additive Lˣ)))
    {u : Additive Lˣ} (hu : u ∈ S) (hn : 1 < ‖(u.toMul : L)‖) :
    Finite ((Additive Lˣ) ⧸ S) := by
  let r := ‖(u.toMul : L)‖
  let f : Additive Lˣ → L := fun x => x.toMul
  let A := {x | ‖f x‖ ∈ Set.Icc 1 r}
  have cpt : IsCompact A := by
    rw [(show IsEmbedding f from Units.isEmbedding_val₀).isCompact_iff,
      show f '' A = Norm.norm ⁻¹' Set.Icc 1 r from by
        ext x
        refine ⟨by rintro ⟨_,hx,rfl⟩; exact hx, fun h => ?_⟩
        exact ⟨.ofMul (Units.mk0 x (norm_pos_iff.mp (one_pos.trans_le h.1))), h, rfl⟩]
    exact (isCompact_closedBall (0 : L) r).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) (fun _ h => mem_closedBall_zero_iff.mpr h.2)
  have := QuotientAddGroup.discreteTopology_iff.mpr op
  refine Set.finite_univ_iff.mp ((cpt.image QuotientAddGroup.continuous_mk).finite_of_discrete.subset ?_)
  rintro ⟨x⟩ _
  obtain ⟨n,h₁,h₂⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.toMul.ne_zero) hn
  refine ⟨x - n • u, ?_, QuotientAddGroup.eq.mpr ?_⟩
  · change ‖((x.toMul / u.toMul ^ n : Lˣ) : L)‖ ∈ Set.Icc 1 r
    have hr := one_pos.trans hn
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow]
    rw [zpow_add₀ hr.ne', zpow_one, mul_comm] at h₂
    exact ⟨(one_le_div (zpow_pos hr _)).mpr h₁, (div_le_iff₀ (zpow_pos hr _)).mpr h₂.le⟩
  · simpa using S.zsmul_mem hu n

variable [IsUltrametricDist L]
variable (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] L]

private theorem exponentiate {X : Type} [AddCommGroup X] (j : X →+ L)
    (ji : Injective j) (jo : Set.range j ∈ 𝓝 (0 : L)) (js : ∀ x, ‖j x‖ < pExpRadius q)
    {u : L} (hu : 1 < ‖u‖) :
    ∃ i : ℤ × X →+ Additive Lˣ, Injective i ∧ Finite ((Additive Lˣ) ⧸ i.range) ∧
      ∀ (f : L →+* L), Continuous f → f u = u →
      ∀ (x y : X), j y = f (j x) →
      ∀ n, ((i (n, y)).toMul : L) = f (i (n, x)).toMul := by
  have nu : u ≠ 0 := norm_pos_iff.mp (one_pos.trans hu)
  have ej (x) : ‖exp (j x)‖ = 1 := by
    have h : ‖exp (j x) - 1‖ < ‖(1:L)‖ := by
      rw [norm_exp_sub_one q (js x), norm_one]
      exact (js x).trans (pExpRadius_lt_one q)
    rw [← sub_add_cancel (exp (j x)) 1,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le, norm_one]
  have ej' x : exp (j x) ≠ 0 := norm_ne_zero_iff.mp (by rw [ej]; simp)
  let i : ℤ × X →+ Additive Lˣ := {
    toFun z := .ofMul (Units.mk0 (u ^ z.1 * exp (j z.2)) (mul_ne_zero (zpow_ne_zero _ nu) (ej' _)))
    map_zero' := by
      apply Additive.toMul.injective
      ext
      simp
    map_add' := by
      rintro ⟨n,x⟩ ⟨m,y⟩
      apply Additive.toMul.injective
      ext
      simp [zpow_add₀ nu, exp_add_of_mem_ball
        (mem_pExpRadius q (js x)) (mem_pExpRadius q (js y))]
      ring
  }
  refine ⟨i, ?_, finite_quot _ ?_ (u := i (1,0)) ⟨_,rfl⟩ (by simpa [i]), ?_⟩
  · rintro ⟨n,x⟩ ⟨m,y⟩ h
    have e : u ^ n * exp (j x) = u ^ m * exp (j y) :=
      congrArg (fun z => (z.toMul : L)) h
    have en : n = m := (zpow_right_strictMono₀ hu).injective (by
      simpa [norm_mul, ej] using congrArg Norm.norm e)
    subst m
    refine Prod.ext rfl (ji ?_)
    rw [← pLog_exp q (js x), mul_left_cancel₀ (zpow_ne_zero _ nu) e, pLog_exp q (js y)]
  · apply AddSubgroup.isOpen_of_mem_nhds (g := 0)
    obtain ⟨r, hr, hrj⟩ := Metric.mem_nhds_iff.mp jo
    have cont : Tendsto (fun z : Additive Lˣ => (z.toMul : L)) (𝓝 0) (𝓝 1) :=
      Units.continuous_val.continuousAt (x := 1)
    refine mem_of_superset (cont (Metric.ball_mem_nhds _ (lt_min hr (pExpRadius_pos q)))) ?_
    intro z hz
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm_sub, lt_min_iff] at hz
    obtain ⟨hr', hq⟩ := hz
    have hmem : pLog (z.toMul : L) ∈ Metric.ball (0 : L) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_pLog q hq]
      exact hr'
    obtain ⟨x,hx⟩ := hrj hmem
    refine ⟨(0,x), Additive.toMul.injective (Units.ext ?_)⟩
    change u ^ (0:ℤ) * exp (j x) = _
    rw [hx, exp_pLog q hq, zpow_zero, one_mul]
  · intro f fc fu x y e n
    simp [i, e, fu, map_exp_of_mem_ball f fc _ (mem_pExpRadius q (js x))]

/-- Multiplicative exponential lattice, functorial for integral-basis transports. -/
theorem exponential_lattice {I : Type} [Finite I]
    (b : (I → ℚ_[q]) ≃ₗ[ℚ_[q]] L) :
    ∃ i : ℤ × (I → ℤ_[q]) →+ Additive Lˣ, Injective i ∧ Finite ((Additive Lˣ) ⧸ i.range) ∧
      ∀ (f : L →ₐ[ℚ_[q]] L) (x y : I → ℤ_[q]),
        b (fun t => y t) = f (b (fun t => x t)) →
        ∀ n, ((i (n, y)).toMul : L) = f (i (n, x)).toMul := by
  cases nonempty_fintype I
  have hb : Tendsto b (𝓝 0) (𝓝 0) := by
    simpa using b.toContinuousLinearEquiv.continuous.tendsto 0
  obtain ⟨r, hr, hb'⟩ := Metric.mem_nhds_iff.mp (hb (Metric.ball_mem_nhds _ (pExpRadius_pos q)))
  obtain ⟨a, ha, ha'⟩ := NormedField.exists_norm_lt ℚ_[q] hr
  let e := (LinearEquiv.smulOfNeZero _ _ a (norm_pos_iff.mp ha)).trans b
  let c : (I → ℤ_[q]) →+ (I → ℚ_[q]) := {
    toFun x t := x t
    map_add' _ _ := rfl
    map_zero' := rfl
  }
  let j := e.toLinearMap.toAddMonoidHom.comp c
  have ji : Injective j :=
    fun x y h => funext fun _ => Subtype.ext (congrFun (e.injective h) _)
  have jo : Set.range j ∈ 𝓝 (0 : L) := by
    rw [← e.map_zero]
    have op : IsOpenMap e := e.toContinuousLinearEquiv.isOpenMap
    apply mem_of_superset (op.image_mem_nhds (Metric.closedBall_mem_nhds _ one_pos))
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hx
    exact ⟨fun i => ⟨_, hx i⟩, rfl⟩
  have js x : ‖j x‖ < pExpRadius q := by
    rw [← mem_ball_zero_iff]
    change a • c x ∈ b ⁻¹' Metric.ball 0 (pExpRadius q)
    apply hb'
    rw [mem_ball_zero_iff, norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ha.le
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun t => (x t).2)) ha'
  obtain ⟨u, hu⟩ := NormedField.exists_lt_norm ℚ_[q] 1
  rw [← norm_algebraMap' L] at hu
  obtain ⟨i,hi,fin,eq⟩ := exponentiate q j ji jo js hu
  refine ⟨i,hi,fin, fun f x y h => ?_⟩
  let : FiniteDimensional ℚ_[q] L := b.finiteDimensional
  refine eq f.toRingHom f.toLinearMap.continuous_of_finiteDimensional (f.commutes _) x y ?_
  change b (a • c y) = f.toLinearMap (b (a • c x))
  rw [map_smul, map_smul, map_smul]
  exact congrArg _ h
