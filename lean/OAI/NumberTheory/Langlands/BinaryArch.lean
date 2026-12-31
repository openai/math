module

public import OAI.NumberTheory.Langlands.RS.Binary.BinaryLocal
public import OAI.NumberTheory.Langlands.RS.ArchPadTheory.ArchPadAPI
public import OAI.NumberTheory.Langlands.ArchIndMap
public import OAI.NumberTheory.Langlands.ArchIndCell
public import OAI.NumberTheory.Langlands.RS.LocalTest
import OAI.NumberTheory.Langlands.HilbRep.IsIso.Iso
import OAI.NumberTheory.Langlands.HilbRep.SmoothTwist
import OAI.NumberTheory.Langlands.HilbRep.TensorOps
import OAI.LieTheory.Langlands.Conv
import OAI.LieTheory.Langlands.Bump
import OAI.NumberTheory.Langlands.Blocks.Volume

/-! Archimedean packet for padding via smooth induction. -/

public section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands
open _root_.MeasureTheory _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]

theorem exists_smooth_coset_cutoff {P : Subgroup G} (hP : IsClosed (P : Set G))
    (U : Set G) (hU : IsOpen U) (hU' : ∀ (p : P) g, g ∈ U → p.val * g ∈ U)
    (x) (hx : x ∈ U) :
    ∃ t : G → ℝ, Smooth t ∧ (∀ (p : P) g, t (p.val * g) = t g) ∧
      (∀ g, t g ≠ 0 → g ∈ U) ∧ t x ≠ 0 := by
  obtain ⟨f, hf, hs, hsub, hpos, hfx⟩ := exists_smooth_tsupport_local (hU.mem_nhds hx)
  borelize G
  have : LocallyCompactSpace P := hP.locallyCompactSpace
  have he : IsClosedEmbedding (Subtype.val : P → G) := hP.isClosedEmbedding_subtypeVal
  let μ : Measure P := MeasureTheory.Measure.haar
  have : IsFiniteMeasureOnCompacts (μ.map Subtype.val) := by
    constructor
    intro s hc
    rw [he.measurableEmbedding.map_apply]
    exact (he.isCompact_preimage hc).measure_lt_top
  refine ⟨fun g => ∫ p : P, f (p.val⁻¹ * g) ∂μ, ?_, ?_, ?_, ?_⟩
  · convert hf.measConv (μ := μ.map Subtype.val) hs using 1
    ext g
    exact (he.measurableEmbedding.integral_map (fun p => f (p⁻¹ * g))).symm
  · intro p g
    dsimp only
    rw [← integral_mul_left_eq_self (fun q : P => f (q.val⁻¹ * (p.val * g))) p]
    simp [mul_assoc]
  · intro g
    contrapose!
    intro hg
    have z (p : P) : f (p.val⁻¹ * g) = 0 := by
      by_contra h
      exact hg <| by simpa using hU' p _ (hsub (subset_closure h))
    simp [z]
  · have emb : IsClosedEmbedding (fun p : P => p.val⁻¹ * x) :=
      (Homeomorph.mulRight x).isClosedEmbedding.comp ((Homeomorph.inv G).isClosedEmbedding.comp he)
    exact (integral_pos_of_integrable_nonneg_nonzero (x := 1) (hf.continuous.comp emb.continuous)
      ((hf.continuous.comp emb.continuous).integrable_of_hasCompactSupport
        (hs.comp_isClosedEmbedding emb))
      (fun p => (hpos _).1) (by simp [hfx.self_of_nhds])).ne'

theorem IndSpec.eval_multiplier {P M : Type} [Group P] [Group M]
    [TopologicalSpace M] [IsMatrixLie M] (s : IndSpec G P M) [s.Sound]
    (τ : HilbRep M) {t : G → ℝ} (ht : Smooth t)
    (ht' : ∀ p g, t (s.emb p * g) = t g) (x : (s.ind τ).Smooth) :
    ∃ y, ∀ g, s.eval τ ((s.ind τ).sρ g y) =
      (t g : ℂ) • s.eval τ ((s.ind τ).sρ g x) := by
  let f (g : G) := (t g : ℂ) • s.sect τ x g
  have hf : Smooth f := by
    simp only [f, Complex.coe_smul]
    exact ht.smul (smooth_sect τ x)
  have h : s.Transforms τ f := by
    intro p g
    dsimp only [f]
    rw [ht', sect_emb, map_smul, smul_comm]
  obtain ⟨y, hy⟩ := exists_sect τ f hf h
  exact ⟨y, fun g => HilbRep.Smooth.ext (congrFun hy g)⟩

namespace RS.Binary

open RepresentationTheory.Langlands

variable {a b : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

private noncomputable abbrev shifts (a b : ℕ) (z : ℝ) : Bool → ℂ :=
  bin (left b z) (right a)

private noncomputable abbrev eta (K : Type) [NontriviallyNormedField K] [LocalFld K]
    (a b : ℕ) (z : ℝ) :=
  (blocks a b).leviChar (fun i => LocalChar.normPow K (shifts a b z i))

private theorem normPow_det_real {n : ℕ} (g : MGL n K) (z : ℝ) :
    (LocalChar.normPow K z (MGL.det g) : ℂ) = ((MGL.detNorm g ^ z : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos (MGL.detNorm_pos g), mul_comm, Complex.ofReal_exp,
    Complex.ofReal_mul]
  rfl

private theorem half_eta (z : ℝ) (p : par a b K) :
    (((blocks a b).lowerSpec K).half p : ℂ) *
      eta K a b z ((blocks a b).lowerProj p) = weight z p := by
  rw [Blocks.lowerSpec_half, Blocks.delta_bin, Blocks.leviChar_apply,
    Fintype.prod_bool, Units.val_mul]
  have l : shifts a b z false = ((-z + b / 2 : ℝ) : ℂ) := by push_cast; rfl
  have r : shifts a b z true = ((-(a:ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [l, r, normPow_det_real, normPow_det_real, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  suffices ∀ x y : ℝ, 0 < x → 0 < y →
      (√(x ^ b / y ^ a))⁻¹ * (y ^ (-(a:ℝ) / 2) * x ^ (-z + b / 2)) = x ^ (-z)
    from this _ _ (MGL.detNorm_pos _) (MGL.detNorm_pos _)
  intro x y hx hy
  rw [Real.sqrt_div (pow_pos hx _).le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul hx.le, ← Real.rpow_natCast_mul hy.le,
    mul_one_div, mul_one_div, Real.rpow_add hx, neg_div, Real.rpow_neg hy.le]
  field_simp

variable [IsArch K] (τ : HilbRep (MGL a K)) (σ : HilbRep (MGL b K)) (z : ℝ)
open HilbRep

private noncomputable abbrev archPairInd :=
  (blocks a b).lowerInd ((tensor (archPair τ σ)).twist (eta K a b z))

private theorem untwist_act {H : Type} [Group H] [TopologicalSpace H] [IsMatrixLie H]
    (ρ : HilbRep H) (χ : H →ₜ* ℂˣ) (g x) :
    (ρ.sTwistEquiv χ).symm ((ρ.twist χ).sρ g x) =
      (χ g : ℂ) • ρ.sρ g ((ρ.sTwistEquiv χ).symm x) := by
  obtain ⟨y, rfl⟩ := (ρ.sTwistEquiv χ).surjective x
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply (ρ.sTwistEquiv χ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul]
  exact sρ_sTwist ..

private theorem evaluates_archPairInd [HasArchCell] :
    Evaluates τ.archFiber σ.archFiber (archTarget τ σ) z
      (archPairInd τ σ z).archFiber := by
  let s := (blocks a b).lowerSpec K
  let ρ := tensor (archPair τ σ)
  let ω := ρ.twist (eta K a b z)
  let e := (ρ.sTwistEquiv (eta K a b z)).symm
  refine ⟨e.toContinuousLinearMap.comp (s.eval ω), {
    continuous := (archPairInd τ σ z).continuous_sρ_apply continuous_fst continuous_snd
    discrete := fun {_} => (not_isArch K inferInstance).elim
    equivariant := ?_
    lift := ?_
    lift_fixed := fun {_} => (not_isArch K inferInstance).elim
    cutoffs := ?_
  }⟩
  · intro p
    refine ⟨(weight z p : ℂ) • ρ.sρ (s.proj p), ?_, ?_⟩
    · intro x
      change e (s.eval ω ((s.ind ω).sρ (s.emb p) x)) =
        (weight z p : ℂ) • ρ.sρ (s.proj p) (e (s.eval ω x))
      rw [s.eval_emb, map_smul, untwist_act, smul_smul, ← half_eta]
      rfl
    intro u w
    change (weight z p : ℂ) • ρ.sρ (s.proj p)
      (smoothTensorPure (archPair τ σ) (bin u w)) =
      (weight z p : ℂ) • smoothTensorPure (archPair τ σ)
        (bin (τ.sρ (first p) u) (σ.sρ (second p) w))
    rw [sρ_smoothTensorPure]
    congr 2
    funext i
    cases i <;> rfl
  · intro u w
    exact (e.surjective.comp (((blocks a b).cellProps K).eval_surjective ω)) _
  · intro U hU hU' g hg
    obtain ⟨t, ht, hi, hs, hn⟩ :=
      exists_smooth_coset_cutoff (blocks a b).isClosed_lower U hU hU' g hg
    refine ⟨t, ht.continuous, hi, hs, hn, ?_⟩
    intro x
    obtain ⟨y, hy⟩ := s.eval_multiplier ω ht hi x
    exact ⟨y, fun g => (congrArg e (hy g)).trans (map_smul e _ _)⟩

private theorem smoothTo_archPairInd [HasArchMap] :
    ((blocks a b).parInd (fun i =>
      (archPair τ σ i).detTwist (LocalChar.normPow K (shifts a b z i)))).SmoothTo
        (archPairInd τ σ z) := by
  apply Blocks.lowerInd_smoothTo
  apply IsIso.smoothTo
  apply isIso_tensor_twist
  intro g
  rw [Blocks.leviChar_apply, Fintype.prod_bool, Fintype.prod_bool]
  rfl

open Arch ArchRS

theorem archPacket [MeasurableSpace K] [BorelSpace K]
    [HasArchMap] [HasArchCell] [PrincipalDense] [PrincipalWh]
    [IntegralFE] [ArchPadTheory K] : ArchPacket K := by
  intro d a b _ _ π τ σ z
  let Q : (i : Bool) → HilbDual (MGL ((blocks a b).size i) K) := bin τ σ
  obtain ⟨χ, hd, hg⟩ := ArchPadTheory.pad (blocks a b) Q (shifts a b z)
  have he : archPair τ.rep σ.rep = fun i => (Q i).rep := by
    funext i
    cases i <;> rfl
  have h : (principal χ).SmoothTo (archPairInd τ.rep σ.rep z) := by
    apply SmoothTo.trans _ (smoothTo_archPairInd ..)
    rw [he]
    exact hd
  refine ⟨_, evaluates_archPairInd .., fun _ => whUnique_arch h, ?_⟩
  have eq : binaryGamma π τ σ z = rawGamma (rawData π.rep) χ := by
    rw [hg, Fintype.prod_bool, mul_comm, binaryGamma, pairGamma_arch, pairGamma_arch]
  rw [eq]
  exact pairTest_arch d (smoothTo_rawData π) h

end RS.Binary
end OAI.NumberTheory.Langlands
