module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Weighing.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.LocalVolume.LocalVolume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import Mathlib.RingTheory.Complex

/-!
# Non-principal period example: factors, lattice and period
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Weighing

open Module Common BSDSpec.Abelian

@[expose] def ω : E.spec.LieBasis 1 := Lie.ofBasis E.toGS e
@[expose] def η : B.spec.LieBasis 1 := Lie.ofBasis B.toGS b

private lemma generates_det (A : AV K) (u : Basis (Fin 1) K A.toGS.Lie)
    (Y : LocalVolume.Family A (Lie.ofBasis A.toGS u)) (v : FPlace K) :
    Generates (A.locAV v) ((Y v).M.det • A.toGS.lieExtend v.Completion (u 0)) := by
  let p := (LocalVolume.basis A (F := v.Completion) (Y v).N (Y v).basis)
  have eq : p 0 = (Y v).M.det • A.toGS.lieExtend v.Completion (u 0) := by
    apply (Lie.chart A.toGS (Lie.ofBasis A.toGS u)).injective
    rw [map_smul]
    have h := (LocalVolume.eqn A _ _ _ _ _ _).mp ((Y v).eqn 0)
    unfold p
    rw [h]
    ext i
    fin_cases i
    rw [Pi.smul_apply, Lie.chart_lieExtend, Lie.basis_ofBasis]
    simp
  rw [← eq, Generates]
  have h := LocalVolume.span_basis A _ (Y v).N (Y v).basis
  rw [Set.range_unique] at h
  exact h.symm

lemma finite_E (Y : LocalVolume.Family E ω) (v : FPlace K) :
    LocalVolume.term E ω Y v = 1 := by
  rw [LocalVolume.term, (e_gen v).norm ?_ (generates_det E e Y v), one_pow]
  rw [← GS.lieBasisOver_apply]
  exact Basis.ne_zero _ _

lemma correction (Y : LocalVolume.Family B η) :
    LocalVolume.term B η Y v5 = 5 := by
  have h := minimal_norm _ _ (generates_det B b Y v5)
  rw [v5_norm] at h
  rw [LocalVolume.term, v5_deg]
  linarith

lemma elsewhere (Y : LocalVolume.Family B η) {v : FPlace K} (h : v ≠ v5) :
    LocalVolume.term B η Y v = 1 := by
  have k := minimal_norm _ _ (generates_det B b Y v)
  rw [norm_away v h, mul_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)] at k
  rw [LocalVolume.term, k, one_pow]

lemma finite_B (Y : LocalVolume.Family B η) :
    ∏ᶠ v, LocalVolume.term B η Y v = 5 :=
  (finprod_eq_single _ _ (fun _ h => elsewhere Y h)).trans (correction Y)

lemma local_lattice (v : FPlace K) (x : v.Completion) :
    x • B.toGS.lieExtend v.Completion (b 0) ∈ (B.locAV v).localLie ↔
    ‖x‖ ^ 2 * ‖(5 : v.Completion)‖ ≤ 1 := by
  let Y : LocalVolume.Family B η := fun _ => (LocalVolume.ex _ _ _).some
  let c := (Y v).M.det
  have gen : Generates _ (c • _) := generates_det B b Y v
  have eq := minimal_norm v _ gen
  have n : c ≠ 0 := by intro h; simp [h] at eq
  have n' : c • B.toGS.lieExtend v.Completion (b 0) ≠ 0 := by
    rw [← GS.lieBasisOver_apply]
    exact smul_ne_zero n (Basis.ne_zero _ _)
  obtain ⟨r, rfl⟩ : ∃ r, x = r * c := ⟨_, (div_mul_cancel₀ x n).symm⟩
  rw [mul_smul, gen.mem_iff n', norm_mul, mul_pow, mul_assoc, eq, mul_one,
    pow_le_one_iff_of_nonneg (norm_nonneg _) (by decide)]

/-- The fractional ideal 𝔭⁻¹, specified by valuations via (5)=𝔭². -/
@[expose] def invP : Set K := {x | IsIntegral ℤ (x ^ 2 * 5)}

lemma mem_invP {x : K} :
    x ∈ invP ↔ ∀ v : FPlace K,
      ‖algebraMap K v.Completion x‖ ^ 2 * ‖(5 : v.Completion)‖ ≤ 1 := by
  simp [invP, integral_iff, map_ofNat]

lemma lie_lattice (x : K) : x • b 0 ∈ B.integralLieZ ↔ x ∈ invP := by
  rw [B.mem_integralLieZ, mem_invP]
  refine forall_congr' (fun v => ?_)
  have g : B.toGS.lieExtend v.Completion (x • b 0) =
      algebraMap K v.Completion x • B.toGS.lieExtend v.Completion (b 0) :=
    (B.toGS.lieBaseChange _).map_smulₛₗ ..
  rw [g]
  exact local_lattice _ _

lemma integral_sqrt (x : K) :
    IsIntegral ℤ (t * algebraMap K H x) ↔ x ∈ invP := by
  change _ ↔ IsIntegral ℤ _
  rw [← isIntegral_algebraMap_iff (A := K) (B := H), map_mul, map_pow, map_ofNat,
    ← t_sq, mul_comm _ (t ^ 2), ← mul_pow, integral_iff, integral_iff]
  refine forall_congr' (fun w => ?_)
  rw [map_pow, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (by decide)]

lemma anti (y : H) :
    IsIntegral ℤ y ∧ τ y = -y ↔ ∃ x ∈ invP, y = t * algebraMap K H x := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨x, e⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (y/t)).mpr (by
      intro σ
      rcases either σ with rfl|rfl
      · rfl
      · rw [map_div₀, g, τ_t, neg_div_neg_eq])
    have e' : y = t * algebraMap K H x := by rw [e, mul_div_cancel₀ _ t_ne]
    exact ⟨x, (integral_sqrt x).mp (e' ▸ h), e'⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨(integral_sqrt x).mpr h, by rw [map_mul, τ_t, neg_mul, AlgEquiv.commutes]⟩

open NumberField

lemma contains {x : K} (h : IsIntegral ℤ x) : x ∈ invP :=
  (h.pow 2).mul (by simpa using isIntegral_algebraMap (A := K) (x := (5 : ℤ)))

private lemma sharp (v : FPlace K) : ∃ x ∈ invP,
    ‖algebraMap K v.Completion x‖ ^ 2 * ‖(5 : v.Completion)‖ = 1 := by
  by_cases e : v = v5
  · subst v
    have eq : (D / 5) ^ 2 * 5 = -7 := by rw [div_pow, D_sq]; norm_num
    refine ⟨D/5, ?_, ?_⟩
    · change IsIntegral ℤ _
      rw [eq]
      simpa using isIntegral_algebraMap (A := K) (x := (-7 : ℤ))
    · rw [← norm_pow, ← map_pow, ← norm_mul, ← map_ofNat (algebraMap K v5.Completion) 5,
        ← map_mul, eq, map_neg, map_ofNat, norm_neg,
        ← Nat.cast_ofNat, ← map_natCast (algebraMap ℚ_[v5.p] v5.Completion) 7, norm_algebraMap',
        Padic.norm_natCast_eq_one_iff, v5_p]
      decide
  · exact ⟨1, contains isIntegral_one, by simp [norm_away v e]⟩

/-- In particular the Lie lattice itself, not just the local bases,
exhibits non-principality. -/
lemma not_principal :
    ¬ ∃ x ∈ invP, ∀ y ∈ invP, ∃ c : 𝓞 K, y = c * x := by
  rintro ⟨x, hx, h⟩
  have n : x ≠ 0 := by
    rintro rfl
    obtain ⟨c,e⟩ := h 1 (contains isIntegral_one)
    simp at e
  apply no_uniformizer x⁻¹ (inv_ne_zero n)
  intro v
  rw [map_inv₀, norm_inv, inv_pow]
  apply inv_eq_of_mul_eq_one_right
  refine le_antisymm (mem_invP.mp hx v) ?_
  obtain ⟨y, hy, eq⟩ := sharp v
  obtain ⟨c, rfl⟩ := h y hy
  rw [map_mul, norm_mul, mul_pow, mul_assoc] at eq
  exact eq.ge.trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) ((integral_iff _).mp c.2 v)))

/-! ### Exponential lattice area -/

open scoped Analytic
abbrev F := arch.Completion

local instance : RCLike F := arch.rclike

@[expose] def embed : F ≃ₐ[ℝ] ℂ := arch.equivComplex (complex arch)

private lemma surj_exp (G : GS F) [G.IsSmooth] [G.GeomConnected] :
    Function.Surjective G.exp := by
  let i := embed.toRingEquiv.toRingHom
  have ct : Continuous i := (arch.isometry_equivComplex (complex arch)).continuous
  intro y
  obtain ⟨z,h⟩ := (G.bc i).surjective_exp_complex (G.map (g := i) i rfl y)
  obtain ⟨x,rfl⟩ := G.lieMap_surjective (f := .id F) (g := i) i rfl embed.surjective z
  refine ⟨x, G.map_injective (f := .id F) (g := i) i rfl ?_⟩
  rw [G.baseChange_exp i ct]
  exact h

abbrev PairBasis (A : AV K) := Basis (Fin 2) ℝ (A.LieOver F)

@[expose] def Periods (A : AV K) (P : PairBasis A) : Prop :=
  Submodule.span ℤ (Set.range P) = (A.toGS.bc (algebraMap K F)).lattice

/-- Complex coordinate given by the differential taking value one on the basis. -/
@[expose] def coord (A : AV K) (u : A.spec.LieBasis 1) (x : A.LieOver F) : ℂ :=
  embed (Lie.chart A.toGS u x 0)

@[expose] def area (A : AV K) (u : A.spec.LieBasis 1) (P : PairBasis A) : ℝ :=
  |(coord A u (P 0)).re * (coord A u (P 1)).im -
   (coord A u (P 0)).im * (coord A u (P 1)).re|

private lemma vol (A : AV K) (u : A.spec.LieBasis 1) (P : PairBasis A) :
    Volume.vol (ArchVolume.form A u F) P = 2 * area A u P := by
  have eq (x y : A.LieOver F) :
      ArchVolume.form A u F x y = 2 * (coord A u x * coord A u y).re := by
    rw [ArchVolume.form, LinearMap.BilinForm.comp_apply, Volume.traceDot_apply,
      ← Algebra.trace_eq_of_algEquiv embed, Algebra.trace_complex_apply, Fin.sum_univ_one, map_mul]
    rfl
  have det : (LinearMap.BilinForm.toMatrix P (ArchVolume.form A u F)).det =
      -(2 * area A u P)^2 := by
    rw [Matrix.det_fin_two, area, mul_pow, sq_abs]
    simp only [LinearMap.BilinForm.toMatrix_apply, eq, Complex.mul_re]
    ring
  rw [Volume.vol, det, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq]
  unfold area
  positivity

private lemma pair (A : AV K) (u : A.spec.LieBasis 1) (Y : InfData F u) :
    ∃ P : PairBasis A, Periods A P ∧ archFactor F Y = Volume.vol (ArchVolume.form A u F) P := by
  let G := A.toGS.bc (algebraMap K F)
  have one : (A.toGS.expOver F).range.index = 1 :=
    AddSubgroup.index_eq_one.mpr (AddMonoidHom.range_eq_top.mpr (surj_exp G))
  let c : Fin Y.n ≃ Fin 2 := Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_basis (ArchVolume.basis A u F Y),
      (ArchVolume.chart A u F).finrank_eq, Module.finrank_pi_fintype, embed.toLinearEquiv.finrank_eq]
    simp)
  exact ⟨(ArchVolume.basis A u F Y).reindex c,
    by rw [Periods, Basis.coe_reindex, EquivLike.range_comp, ArchVolume.span_basis],
    by rw [ArchVolume.factor A, one, Nat.cast_one, mul_one, Volume.vol_reindex]⟩

lemma periods_E : ∃ P, Periods E P := by
  obtain ⟨P,h,_⟩ := pair E ω (ArchVolume.ex E ω F).some
  exact ⟨P,h⟩

lemma arch_area (A : AV K) (u : A.spec.LieBasis 1) (Y : ArchVolume.Family A u)
    {P : PairBasis A} (h : Periods A P) :
    ArchVolume.term A u Y arch = 2 * area A u P := by
  obtain ⟨Q',h',e'⟩ := pair A u (Y arch)
  change archFactor F (Y arch) = _
  let G := A.toGS.bc (algebraMap K F)
  have eq : |P.det Q'| = 1 := by
    rw [← BSD.Common.Neron.volumeRatio_spec G.lattice G.lattice Q' P h' h,
      BSD.Common.Neron.volumeRatio_spec G.lattice G.lattice P P h h, Basis.det_self, abs_one]
  rw [e', Volume.vol_eq _ P Q', eq, mul_one, vol]

/-- Compare the exponential lattices in the common coordinate. -/
lemma match_pair {P : PairBasis E} (h : Periods E P) :
    ∃ Q' : PairBasis B, Periods B Q' ∧ ∃ d : ℂ, d ^ 2 = 5 ∧
      ∀ j, coord E ω (P j) = d * coord B η (Q' j) := by
  have := IsAlgClosed.of_ringEquiv ℂ F embed.symm.toRingEquiv
  let g : H →ₐ[K] F := IsAlgClosed.lift
  obtain ⟨i,hi⟩ := transport (algebraMap K F) g g.comp_algebraMap.symm
  let l := (GS.lieEquiv i).restrictScalars ℝ
  refine ⟨P.map l.symm, ?_, embed (g t), by rw [← map_pow, ← map_pow, t_sq, map_ofNat, map_ofNat], ?_⟩
  · rw [Periods, BSD.Common.Neron.span_basis_map, h]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (i.inv.onLattice ⟨y,hy⟩).property
    · exact fun hx => ⟨l x, (i.hom.onLattice ⟨x,hx⟩).property, l.symm_apply_apply x⟩
  · have k (x : B.LieOver F) :
        coord E ω (GS.lieEquiv i x) = embed (g t) * coord B η x := by
      let bb := B.toGS.lieBasisOver F b
      obtain ⟨c,rfl⟩ : ∃ c : F, c • B.toGS.lieExtend F (b 0) = x := by
        refine ⟨bb.repr x 0, ?_⟩
        rw [← GS.lieBasisOver_apply]
        simpa using bb.sum_repr x
      change GS.lieEquiv i (B.toGS.lieExtend F (b 0)) =
        g t • E.toGS.lieExtend F (e 0) at hi
      simp [map_smul, hi, coord, ω, η, Lie.chart_lieExtend, Lie.basis_ofBasis, mul_comm]
    intro j
    rw [Basis.map_apply, ← k]
    exact (congrArg _ (l.apply_symm_apply (P j))).symm

lemma arch_B (Y : ArchVolume.Family B η) {P : PairBasis E} (h : Periods E P) :
    ArchVolume.term B η Y arch = 2 * area E ω P / 5 := by
  obtain ⟨Q',h',d,s,u⟩ := match_pair h
  have n : Complex.normSq d = 5 := by rw [← Complex.sq_norm, ← norm_pow, s]; norm_num
  have a : area E ω P = 5 * area B η Q' := by
    unfold area
    rw [u, u, ← abs_of_pos (show (0 : ℝ) < 5 by norm_num), ← abs_mul, ← n]
    congr 1
    rw [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [arch_area _ _ _ h', a]; ring

/-! ### Assembly -/

private lemma assemble (A : AV K) (u : A.spec.LieBasis 1)
    (D : LocalVolume.Family A u) (Y : ArchVolume.Family A u) :
    (Real.sqrt 35)⁻¹ * ArchVolume.term A u Y arch *
      (∏ᶠ v, LocalVolume.term A u D v) = A.period := by
  have h := LocalVolume.period A u D Y
  rw [discr_K, finprod_eq_single _ arch
      (fun v hv => False.elim (hv (Subsingleton.elim _ _)))] at h
  norm_num at h
  exact h

lemma data (A : AV K) (u : A.spec.LieBasis 1) :
    Nonempty (LocalVolume.Family A u) ∧ Nonempty (ArchVolume.Family A u) :=
  ⟨⟨fun _ => (LocalVolume.ex _ _ _).some⟩, ⟨fun v => by
    letI := v.rclike
    exact (ArchVolume.ex A u v.Completion).some⟩⟩

theorem period {P : PairBasis E} (h : Periods E P) :
    B.period = E.period ∧ E.period = 2 / Real.sqrt 35 * area E ω P := by
  obtain ⟨⟨d⟩,⟨y⟩⟩ := data E ω
  obtain ⟨⟨d'⟩,⟨y'⟩⟩ := data B η
  rw [← assemble E ω d y, ← assemble B η d' y', finite_B, arch_B _ h, arch_area _ _ _ h]
  simp only [finite_E, finprod_one]
  constructor <;> ring

/-- Omitting the single finite correction above 5
(remaining finite product = 1 by 'elsewhere'). -/
theorem omitting (Y : ArchVolume.Family B η) :
    (Real.sqrt 35)⁻¹ * ArchVolume.term B η Y arch = B.period / 5 := by
  rw [← assemble B η (data B η).1.some Y, finite_B]; ring

/-- The covolume ratio of Néron lattice to reference lattice.
Such ℤ-bases exist by ArchVolume.basis_exists. -/
lemma covolume (z : Basis (Volume.Index K 1) ℚ B.toGS.Lie)
    (hz : B.IsNeronBasis z) :
    |((ArchVolume.reference B η).det z : ℝ)| = 1/5 := by
  have g := LocalVolume.product B η (data B η).1.some z hz
  rw [finite_B] at g
  linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Weighing
