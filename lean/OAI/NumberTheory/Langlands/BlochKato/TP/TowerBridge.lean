module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sign
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FinPlace.RowSource
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Support in two tower modes

Zero support for the trivial and cubic-sign modes. Follow uniqueness of the
explicit formula as elsewhere (cf. `ArithmeticIntersections.Sign`). To relate the
arithmetic spectral measure to Dirichlet data we use an Artin level
containing cube roots of unity, so its single-prime coefficients are given
by the Frobenius rule. Push along the straight transition transports the
conclusion about support.
-/

set_option autoImplicit false

open MeasureTheory Filter Complex NumberField Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP.TowerBridge

open ArithmeticIntersections FundamentalCurve


open FiniteGaloisIntermediateField in
lemma exists_gfield_root : ∃ (F : GField) (z : F), IsPrimitiveRoot z 3 := by
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure ℚ) 3
  let E := adjoin ℚ {w}
  let L : LField := ⟨E.toIntermediateField,E.finiteDimensional⟩
  let F : GField := ⟨L,L.isGalois_subfield.mp E.isGalois⟩
  have hw' : w ∈ F.subfield := subset_adjoin ℚ {w} rfl
  obtain ⟨z,e⟩ := LField.mem_subfield.mp hw'
  rw [← e] at hw
  exact ⟨F,z,hw.of_map_of_injective F.emb.injective⟩

lemma root_frob (F : GField) (v : FinPlace F) {n : ℕ} [NeZero n] {z : F}
    (hz : IsPrimitiveRoot z n) (hp : Nat.Coprime v.p.val n) :
    v.arFrob ℚ z = z ^ v.p.val := by
  let w : 𝓞 F := ⟨z,hz.isIntegral (NeZero.pos n)⟩
  let x : 𝓞 F := v.arFrob ℚ • w
  let y := w ^ v.p.val
  have hw : w ^ n = 1 := RingOfIntegers.coe_injective (by
    rw [map_pow,map_one]
    exact hz.pow_eq_one)
  have hx : x ^ n = 1 := by simp [x, ← smul_pow', hw]
  have hy : y ^ n = 1 := by unfold y; rw [pow_right_comm, hw,one_pow]
  let a := rootsOfUnity.mkOfPowEq x hx
  let b := rootsOfUnity.mkOfPowEq y hy

  have hc : Nat.Coprime v.q n := by rw [v.q_eq]; exact hp.pow_left _
  have hab : a = b := by
    apply Ideal.rootsOfUnityMapQuot_injective n v.one_lt_q.ne' hc
    ext
    change Ideal.Quotient.mk _ (v.arFrob ℚ • w) = Ideal.Quotient.mk _ (w ^ v.p.val)
    rw [v.mk_arFrob, map_pow]
  have hxy : x = y := congrArg (fun u ↦ u.val.val) hab
  change (x : F) = (w : F) ^ v.p.val
  rw [hxy]
  simp [y]

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

lemma law_frob [Arith.HaveGroupingKit] (F : GField) {z : F} (hz : IsPrimitiveRoot z 3) :
    ∀ᶠ p in cofinite, ∀ᵐ g ∂(B.artin F).law p, g z = z ^ p.val := by
  filter_upwards [eventually_cofinite_ne (⟨3,by decide⟩ : Nat.Primes)] with p hp
  have hm : Measurable ((B.artin F).h p) :=
    ((B.isLocallyConstant_sector p F).comp (fun v ↦ v.arFrob ℚ)).continuous.measurable
  rw [(B.artin F).law_eq_map p hm.aemeasurable]
  apply (ae_map_iff hm.aemeasurable (Set.toFinite _).measurableSet).mpr
  refine .of_forall fun e ↦ ?_
  rw [B.artin_h]
  have hc : Nat.Coprime (B.sector p e F).p.val 3 := by
    rw [B.p_sector]
    exact (Nat.coprime_primes p.prop (by decide)).mpr (fun h ↦ hp (Subtype.ext h))
  simpa using root_frob F (B.sector p e F) hz hc

variable [HaveWave] [ArtinLevelAPI] (ρ : UDual T.K) {t : ℝ}

lemma support (F : GField) (σ : UDual F.G)
    (he : ∀ k, ρ.char k = σ.char (GalCompact.artin T.K F k))
    (ht : t ∈ (Wave.freq ρ).support) :
    t ∈ (modeMeasure (B.artin F).retainedᶜ (B.artin F).law σ).support := by
  have hl := ArtinLevelAPI.level B F
  let : Wave F.G := (B.artin F).toWave
  have hm := (HaveWave.proj hl (T.proj_artin F)).freq_eq ρ σ he
  rw [hm, HaveLevelWave.freq_level] at ht
  rw [Measure.mem_support_iff] at ht ⊢
  refine ht.mono fun u hu ↦ ?_
  contrapose! hu
  simp [modeZ, nonpos_iff_eq_zero.mp hu]

public theorem gap (hρ : ∀ k, ρ.ρ k = 1) : 0 ∉ (Wave.freq ρ).support := by
  intro ht
  exact (HaveLevelWave.level (ArtinLevelAPI.level B ⊥)).spectrum.gap
    (support T ρ ⊥ 1 (by simp [char_one_of_trivial ρ hρ]) ht)

public theorem zeros [Arith.HaveGroupingKit] [Explicit.Uniqueness] [EulerData.ResidueTheory]
    (hρ : ∀ k, (∀ z : AlgClosure ℚ, z^3 = 1 → GalCompact.gal T.K k z = z) → ρ.ρ k = 1)
    (ht : t ∈ (Wave.freq ρ).support) :
    completedRiemannZeta (1/2 + I*t) = 0 ∨ chi3.completedLFunction (1/2 + I*t) = 0 := by
  obtain ⟨F,z,hz⟩ := exists_gfield_root
  let φ := (GalCompact.artin T.K F).toMonoidHom
  have hker (k) (e : φ k z = z) : ρ.ρ k = 1 := by
    refine hρ k (fun w hw ↦ ?_)
    obtain ⟨i,_,rfl⟩ := (hz.map_of_injective F.emb.injective).eq_pow_of_pow_eq_one hw
    have : GalCompact.gal T.K k (F.emb z) = F.emb z :=
      (F.emb_proj _ _).symm.trans (congrArg F.emb e)
    rw [map_pow,this]
  have hs := (HaveLevelWave.level (ArtinLevelAPI.level B F)).spectrum
  rcases signOfRoot_dichotomy hz φ ρ hker with h|h
  · exact .inl (zeta_zero hs 1 (support T ρ F 1 (by simp [h]) ht) (by simp))
  right
  let χ : F.G →ₜ* ℂ := ⟨signOfRoot hz,continuous_of_discreteTopology⟩

  let σ := UDual.line χ (fun g ↦ by
    change ‖signOfRoot hz g‖ = 1
    rcases signOfRoot_values hz g with hg|hg <;> simp [hg])
  have hσ (g) : σ.char g = signOfRoot hz g := UDual.char_line χ _ _
  refine dirichlet_zero hs σ (support T ρ F σ (fun k ↦ (h k).trans (hσ _).symm) ht)
    chi3_primitive (T := ∅) (hasSum_fintype _).summable ?_
  filter_upwards [law_frob (B := B) F hz] with p hp _ _
  filter_upwards [hp] with g hg
  exact (hσ g).trans (signOfRoot_frob hz hg)

end OAI.NumberTheory.Langlands.BlochKato.TP.TowerBridge
