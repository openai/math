module

public import OAI.NumberTheory.Langlands.Arch.Rect.Cutoff
import OAI.LieTheory.Langlands.DominatedJets.Parametric
import OAI.LieTheory.Langlands.Ops
import OAI.Analysis.Langlands.ClosedGraph
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete

/-!
# Producing induced sections from frame tests

Average a scalar test against translates of a vector of the inducing
representation. On compact subsets of the frame locus a compact set of
translations suffices, giving smoothness by parameter-dependent integration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands LieTheory.Langlands

open _root_.MeasureTheory MGL Set _root_.Topology
open scoped ContDiff SchwartzMap Matrix.Norms.Elementwise

section Parameter

variable {E F Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z]

lemma jet_post [NormedSpace ℝ Z] (T : F →L[ℝ] Z) (f : 𝓢(E,F)) {k i n : ℕ}
    (hk : k ≤ n) (hi : i ≤ n) (x : E) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ i (T ∘ f) x‖ ≤ ‖T‖ * schwartzBound n f := by
  rw [T.iteratedFDeriv_comp_left (f:=f) (i:=i) f.smooth'.contDiffAt (by exact_mod_cast (show (i : ℕ∞) ≤ ⊤ from le_top))]
  apply le_trans (mul_le_mul_of_nonneg_left (T.norm_compContinuousMultilinearMap_le _) (by positivity))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (seminorm_le_schwartzBound hk hi f)) (norm_nonneg _)
  exact f.le_seminorm ℝ k i x

private lemma smooth_integral [FiniteDimensional ℝ E] [NormedSpace ℝ Z] [CompleteSpace Z]
    {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {D : Set X} (d : IsCompact D)
    {t : X → F →L[ℝ] Z} {f : X → 𝓢(E,F)} (ct : Continuous t) (cf : Continuous f) :
    ContDiff ℝ ∞ (fun y => ∫ x in D, t x (f x y) ∂μ) := by
  suffices h : DominatedJets (μ.restrict D) ∞ (fun x => (t x) ∘ (f x)) from
    h.contDiff_integral (by simp)
  refine ⟨.of_forall fun x => (t x).contDiff.comp (f x).smooth',
    fun y => (ct.clm_apply ((schwartzEval y).continuous.comp cf)).aestronglyMeasurable, ?_⟩
  intro n hn y
  exact ⟨_,Filter.univ_mem,_,(ct.norm.mul ((continuous_schwartzBound n).comp cf)).continuousOn.integrableOn_compact d,
    .of_forall fun x z _ i hi => by simpa using jet_post (t x) (f x) (Nat.zero_le n) hi z⟩

end Parameter

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K] {m : ℕ}
    (σ : HilbRep (MGL m K)) (χ : LocalChar K)

/-- Average of a frame test with coefficient vector; section in descent notation. -/
def send (Φ : Test m K) (v : σ) (X : Mat m K) : σ :=
  ∫ h, Φ ((h⁻¹).val * X) • cost m χ h • σ.ρ h v ∂(localHaar m K)

omit [MeasurableSpace K] [BorelSpace K] in
lemma Valid.compact_left_inv {Φ : Test m K} (h : Valid Φ) {X} (hx : X ∈ locus m K) :
    HasCompactSupport (fun r : MGL m K => Φ ((r⁻¹).val * X)) :=
  (h.compact_left hx).comp_homeomorph (Homeomorph.inv _)

lemma send_integrable {Φ : Test m K} (h : Valid Φ) (v : σ) {X} (hx : X ∈ locus m K) :
    Integrable (fun r => Φ ((r⁻¹).val * X) • cost m χ r • σ.ρ r v) (localHaar m K) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ((h.compact_left_inv hx).smul_right)
  refine Continuous.smul ?_ ((continuous_twist ..).smul (σ.continuous_ρ v))
  fun_prop


lemma send_left {Φ : Test m K} (h : Valid Φ) (v : σ) {X} (hx : X ∈ locus m K)
    (k : MGL m K) :
    send σ χ Φ v (k.val * X) = cost m χ k • σ.ρ k (send σ χ Φ v X) := by
  unfold send
  rw [← integral_mul_left_eq_self _ k, ← (σ.ρ k).integral_comp_comm (send_integrable σ χ h v hx),
    ← integral_smul]
  congr 1
  funext r
  rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_rev, inv_mul_cancel_right,
    map_mul,map_mul, map_smul,map_smul,mul_smul, smul_comm (cost m χ k) (Φ _)]
  rfl

omit [MeasurableSpace K] [BorelSpace K] in
lemma compact_transport_inv {C D : Set (Mat m K)}
    (hC : IsCompact C) (c : C ⊆ locus m K) (hD : IsCompact D) (d : D ⊆ locus m K) :
    ∃ S : Set (MGL m K), IsCompact S ∧
      ∀ r : MGL m K, ∀ X ∈ C, (r⁻¹).val * X ∈ D → r ∈ S := by
  obtain ⟨S,s,h⟩ := compact_transport hC c hD d
  exact ⟨_,s.image continuous_inv,fun r X hx hr => ⟨_,h _ _ hx hr,inv_inv _⟩⟩

lemma smooth_send {Φ : Test m K} (h : Valid Φ) (v : σ) {X} (hx : X ∈ locus m K) :
    ContDiffAt ℝ ∞ (send σ χ Φ v) X := by
  obtain ⟨C,c,cn,cs⟩ := exists_compact_subset isOpen_locus hx
  obtain ⟨D,d,p⟩ := compact_transport_inv c cs h.compact h.sub
  let t r : ℂ →L[ℝ] σ :=
    (ContinuousLinearMap.lsmul ℝ ℂ).flip (cost m χ r • σ.ρ r v)
  have ct : Continuous t := (ContinuousLinearMap.lsmul ℝ ℂ).flip.continuous.comp
    ((continuous_twist ..).smul (σ.continuous_ρ v))
  have cf : Continuous (fun r => pull r 1 Φ) :=
    continuous_pull continuous_id continuous_const continuous_const
  refine (smooth_integral (localHaar m K) d ct cf).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp cn] with Y hy
  change _ = ∫ r in D, pull r 1 Φ Y • cost m χ r • σ.ρ r v ∂(localHaar m K)
  simp only [pull_apply, Units.val_one, Matrix.mul_one]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
  have z : Φ ((r⁻¹).val * Y) = 0 := by
    by_contra he
    exact hr (p r _ hy (subset_closure he))
  rw [z,zero_smul]

variable [HasArchRecur]

lemma exists_send {Φ : Test m K} (h : Valid Φ) (v : σ) :
    ∃ f : (lift σ χ).Smooth, sec σ χ f = fun g => zeta m χ g • send σ χ Φ v (rows g) := by
  have hs : Smooth (fun g => send σ χ Φ v (rows g)) := isC_iff_isCAt.mpr fun g =>
    (smooth_rows.isCAt g).postcomp (smooth_send σ χ h v (rows_mem g))
  refine IndSpec.exists_sect (extendLast σ χ) _ ((smooth_twist χ ((m : ℂ)/2)).smul hs) ?_
  intro p g
  change zeta m χ (p.val * g) • send σ χ Φ v (rows (p.val * g)) =
    (((lastBlocks m).lowerSpec K).half p : ℂ) • (χ (det (tail p)) : ℂ) •
      σ.ρ (top p) (zeta m χ g • send σ χ Φ v (rows g))
  rw [rows_lower,send_left σ χ h v (rows_mem g),map_mul, map_smul,
    ← mul_smul (((lastBlocks m).lowerSpec K).half p : ℂ), weights, mul_smul,mul_smul,
    smul_comm (cost m χ (top p)) (zeta m χ g)]

/-- Section produced by a valid test. -/
def packetSection {Φ : Test m K} (h : Valid Φ) (v : σ) : (lift σ χ).Smooth :=
  (exists_send σ χ h v).choose

lemma sec_packet {Φ : Test m K} (h : Valid Φ) (v : σ) (g : MGL (m+1) K) :
    sec σ χ (packetSection σ χ h v) g = zeta m χ g • send σ χ Φ v (rows g) :=
  congrFun (exists_send σ χ h v).choose_spec g

omit [MeasurableSpace K] [BorelSpace K] in
lemma sec_inj : Function.Injective (sec σ χ) :=
  ((lastBlocks m).lowerSpec K).sect_injective (extendLast σ χ)

omit [MeasurableSpace K] [BorelSpace K] [HasArchRecur] in
def secCLM (g : MGL (m+1) K) : (lift σ χ).Smooth →L[ℂ] σ :=
  ((lastBlocks m).lowerSpec K).sectAt (extendLast σ χ) g

omit [MeasurableSpace K] [BorelSpace K] [HasArchRecur] in
lemma sec_smul (c : ℂ) (f) (g) : sec σ χ (c • f) g = c • sec σ χ f g :=
  map_smul (secCLM σ χ g) _ _

omit [MeasurableSpace K] [BorelSpace K] [HasArchRecur] in
lemma sec_sρ (k) (f) (g) : sec σ χ ((lift σ χ).sρ k f) g = sec σ χ f (g*k) :=
  ((lastBlocks m).lowerSpec K).sect_sρ (extendLast σ χ) k f g

lemma sρ_packet {Φ : Test m K} (h : Valid Φ) (v : σ) (k) :
    (lift σ χ).sρ k (packetSection σ χ h v) =
      zeta m χ k • packetSection σ χ (h.pull 1 k) v := by
  refine sec_inj σ χ (funext fun g => ?_)
  rw [sec_sρ,sec_packet,sec_smul,sec_packet,map_mul,
    mul_smul, smul_comm (zeta m χ k) (zeta m χ g),rows_mul]
  simp [send, pull_apply, Matrix.mul_assoc]

section

omit [MeasurableSpace K] [BorelSpace K] [HasArchRecur]

/-- Multiply a test by a fixed test. -/
def mask (β : Test m K) : Test m K →L[ℂ] Test m K :=
  SchwartzMap.smulLeftCLM ℂ β

lemma mask_apply (β Φ : Test m K) (X) : mask β Φ X = β X * Φ X :=
  SchwartzMap.smulLeftCLM_apply_apply β.hasTemperateGrowth Φ X

lemma mask_nonzero {β Φ : Test m K} {X} (h : mask β Φ X ≠ 0) :
    β X ≠ 0 ∧ Φ X ≠ 0 :=
  mul_ne_zero_iff.mp (by rwa [mask_apply] at h)

lemma Valid.mask {β : Test m K} (b : Valid β) (Φ) : Valid (mask β Φ) :=
  b.smaller _ fun _ h => subset_closure (mask_nonzero h).1

end

omit [HasArchRecur] in
lemma continuous_send_mask {β : Test m K} (b : Valid β) (v : σ) {X} (hx : X ∈ locus m K) :
    Continuous (fun Φ => send σ χ (mask β Φ) v X) := by
  unfold send
  have hk := b.compact_left_inv hx
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support hk ?_ ?_)
  · apply Continuous.continuousOn
    unfold Function.uncurry
    refine Continuous.smul ?_ (((continuous_twist ..).smul (σ.continuous_ρ v)).comp continuous_snd)
    exact ((mask β).continuous.comp continuous_fst).eval (by fun_prop)
  · intro Φ r _ hr
    have z : mask β Φ ((r⁻¹).val * X) = 0 := by
      by_contra he
      exact hr (subset_closure (mask_nonzero he).1)
    rw [z,zero_smul]

omit [HasArchRecur] in
lemma send_mask_clm {β : Test m K} (b : Valid β) (v : σ) {X} (hx : X ∈ locus m K) :
    ∃ T : Test m K →L[ℂ] σ, ∀ Φ, T Φ = send σ χ (mask β Φ) v X := by
  have i Φ := send_integrable σ χ (b.mask Φ) v hx
  refine ⟨⟨⟨⟨_,?_⟩,?_⟩, continuous_send_mask σ χ b v hx⟩,fun _ => rfl⟩
  · intro Φ Ψ
    rw [map_add]
    simp only [add_apply, add_smul]
    exact integral_add (i Φ) (i Ψ)
  · intro z Φ
    dsimp only
    rw [map_smul]
    simp only [smul_apply, smul_eq_mul, mul_smul, integral_smul]
    rfl

/-- With a fixed cutoff the construction is continuous linear. -/
lemma packet_clm {β : Test m K} (b : Valid β) (v : σ) :
    ∃ T : Test m K →L[ℂ] (lift σ χ).Smooth,
      ∀ Φ, T Φ = packetSection σ χ (b.mask Φ) v := by
  choose L hL using fun g => send_mask_clm σ χ b v (rows_mem g)
  let J := ContinuousLinearMap.pi (fun g => zeta m χ g • L g)
  have e Φ : sec σ χ (packetSection σ χ (b.mask Φ) v) = J Φ := by
    funext g
    rw [sec_packet, ← hL]
    rfl
  have : BaireSpace (Test m K) := by
    have : (uniformity (Test m K)).IsCountablyGenerated := by
      rw [uniformity_eq_comap_nhds_zero_swapped]
      infer_instance
    let := UniformSpace.pseudoMetricSpace (Test m K)
    infer_instance
  obtain ⟨T,hT⟩ := closedGraph_factor (ContinuousLinearMap.pi (secCLM σ χ))
    (sec_inj σ χ) J (fun Φ => ⟨_,e Φ⟩)
  exact ⟨T,fun Φ => sec_inj σ χ ((hT Φ).trans (e Φ).symm)⟩

end OAI.NumberTheory.Langlands.Arch.Rect
