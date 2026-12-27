module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ThickDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Universal


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
open Common Filter Module CategoryTheory
open scoped TensorProduct Topology

private theorem grid (x : ℝ) :
    Tendsto (fun n : ℕ => (⌊x * n⌋ : ℝ) / n) atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℕ => x - 1 / n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by positivity
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Approximation of real coefficients by rationals in a form
which preserves all integral-linear relations in a finitely
generated lattice of values. Also clears denominators. -/
private theorem approximate {V : Type} [AddCommGroup V] [Module.Finite ℤ V] [Free ℤ V]
    (h : V →ₗ[ℤ] ℝ) (m : Matrix ι ι V) (hd : (m.map h).det ≠ 0) :
    ∃ f : V →ₗ[ℤ] ℤ, (m.map f).det ≠ 0 := by
  let b := finBasis ℤ V
  let g (n : ℕ) := b.constr ℤ (fun i => ⌊h (b i) * n⌋)
  have ht (x : V) : Tendsto (fun n => (g n x : ℝ) / n) atTop (𝓝 (h x)) := by
    rw [← b.sum_repr x]
    simp only [map_sum, map_smul, zsmul_eq_mul, g, Basis.constr_basis,
      Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (grid _)
  let M (n : ℕ) := (n : ℝ)⁻¹ • ((m.map (g n)).map (Int.cast : ℤ → ℝ))
  have hm : Tendsto M atTop (𝓝 (m.map h)) := by
    change Tendsto (fun (n : ℕ) i j => (n : ℝ)⁻¹ * (g n (m i j))) atTop (𝓝 (fun i j => h (m i j)))
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp_rw [← div_eq_inv_mul]
    exact ht _
  have hd' : Tendsto (fun n => (M n).det) atTop (𝓝 (m.map h).det) :=
    (continuous_id.matrix_det.tendsto _).comp hm
  obtain ⟨n, hn⟩ := (hd'.eventually_ne hd).exists
  refine ⟨g n, fun H => hn ?_⟩
  unfold M
  rw [Matrix.det_smul, ← Int.cast_det, H, Int.cast_zero, mul_zero]

variable {M : Type} [AddCommGroup M]

private theorem integral [Module.Finite ℤ M] (h : M →ₗ[ℤ] M →ₗ[ℤ] ℝ)
    (v : ι → M) (hd : (Matrix.of fun i j => h (v i) (v j)).det ≠ 0) :
    ∃ b : LinearMap.BilinForm ℤ M, (Matrix.of fun i j => b (v i) (v j)).det ≠ 0 ∧
      ∀ x y z w, h x y = h z w → b x y = b z w := by
  let L := TensorProduct.lift h
  let m := Matrix.of fun i j => L.rangeRestrict (v i ⊗ₜ v j)
  obtain ⟨f, hf⟩ := approximate L.range.subtype m hd
  refine ⟨(TensorProduct.lift.equiv _ _ _ _).symm (f.comp L.rangeRestrict), hf, ?_⟩
  intro x y z w H
  change f (L.rangeRestrict (x ⊗ₜ y)) = f (L.rangeRestrict (z ⊗ₜ w))
  exact congrArg f (Subtype.ext H)

private theorem large (d : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, d < p.val :=
  Subtype.val_injective.tendsto_cofinite.eventually
    (by rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop _)

private theorem reduction (b : LinearMap.BilinForm ℤ M) (n : ℕ) :
    ∃ c : LinearMap.BilinForm (ZMod n) (Modn n M),
      ∀ x y, c (Modn.mk n x) (Modn.mk n y) = b x y := by
  let f (x : M) := Modn.liftₗ n ((Int.castAddHom (ZMod n)).comp (b x).toAddMonoidHom)
  have hf (x y) : f (x + y) = f x + f y := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨z, rfl⟩ := Modn.mk_surjective _ z
    change (b (x + y) z : ZMod n) = (b x z : ZMod n) + (b y z : ZMod n)
    rw [map_add, LinearMap.add_apply, Int.cast_add]
  exact ⟨Modn.liftₗ n (AddMonoidHom.mk' _ hf), fun _ _ => rfl⟩

private theorem residual [Module.Finite ℤ M] (h : M →ₗ[ℤ] M →ₗ[ℤ] ℝ)
    {r : ℕ} {v : Fin r → M} (hv : IsMWBasis v)
    (hd : (Matrix.of fun i j => h (v i) (v j)).det ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, (∀ x : M, p.val • x = 0 → x = 0) →
      ∃ c : LinearMap.BilinForm (ZMod p.val) (Modn p.val M), LinearMap.Nondegenerate c ∧
        ∀ x y z w, h x y = h z w →
          c (Modn.mk _ x) (Modn.mk _ y) = c (Modn.mk _ z) (Modn.mk _ w) := by
  obtain ⟨b, hb, he⟩ := integral h v hd
  let m := Matrix.of fun i j => b (v i) (v j)
  filter_upwards [large m.det.natAbs] with p hp hx
  obtain ⟨e, he'⟩ := hv.exists_basis_modn hx
  obtain ⟨c, hc⟩ := reduction b p.val
  refine ⟨c, (LinearMap.nondegenerate_iff_det_ne_zero e).mpr ?_, ?_⟩
  · have hm : LinearMap.toMatrix₂ e e c = m.map Int.cast := by
      ext i j
      rw [LinearMap.toMatrix₂_apply, he', he', hc]
      rfl
    rw [hm, ← Int.cast_det, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact fun hdvd => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hdvd)
  · intro x y z w hxy
    rw [hc, hc, he x y z w hxy]

theorem direction (A : AV ℚ) (P : Biext A.toGS A.toGS)
    (hu : P.Universal) (hs : P.IsAdjoint P.flip (𝟙 _) (𝟙 _)) :
    ∀ᶠ p : Nat.Primes in cofinite,
      (∀ x : A.pts ℚ, p.val • x = 0 → x = 0) → A.Direction P p := by
  let j := algebraMap ℚ ℚ
  have := A.mordellWeil ℚ
  let H := P.heightFacts j
  let v : A.poincare.Universal := A.poincare_isDuality.1
  let e := GS.isoPt (hu.compare v) j
  let h : A.pts ℚ →ₗ[ℤ] A.pts ℚ →ₗ[ℤ] ℝ :=
    (A.heightBilin j).compl₂ e.toIntLinearEquiv.toLinearMap
  have he (x y) : P.height j x y = h x y :=
    (A.poincare.heightFacts j).adjoint (hu.compare_hom v) x y
  obtain ⟨w, hw⟩ := A.exists_isMWBasis
  have hd : (Matrix.of fun i k => h (w i) (w k)).det ≠ 0 := by
    have hp := A.regulator_pos
    rw [A.regulator_eq hw (hw.map e), abs_pos] at hp
    exact hp
  filter_upwards [residual h hw hd] with p hres hx
  obtain ⟨c, hc, hc'⟩ := hres hx
  refine ⟨c, hc, ?_, ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := Modn.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Modn.mk_surjective _ y
    apply hc'
    rw [← he, ← he]
    exact (H.adjoint hs x y).symm.trans (H.flip y x)
  · intro u
    exact ⟨_, hu.isAdjoint P u, fun x y => by
      obtain ⟨x, rfl⟩ := Modn.mk_surjective _ x
      obtain ⟨y, rfl⟩ := Modn.mk_surjective _ y
      rw [Modn.map_mk, Modn.map_mk]
      apply hc'
      rw [← he, ← he]
      exact H.adjoint (hu.isAdjoint P u) x y⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
