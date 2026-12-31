module

public import OAI.GroupTheory.Langlands.CompactGroupFejer
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.PeterWeylDual

/-!
# Construction of Fejér kernels

Take normalized powers of a squared character with strict peaking off a
given neighborhood; characters decompose with nonnegative multiplicities.
-/

public section
namespace OAI.GroupTheory.Langlands

open MeasureTheory.Langlands NumberTheory.Langlands
open _root_.MeasureTheory Set Filter
open scoped Topology ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G]

private lemma charExpansion [DecidableEq (UDual G)] (X : URep.Class G) (g : G) :
    X.char g = ∑ ρ ∈ X.terms.toFinset, X.mult ρ * ρ.char g := by
  have e := X.sum_terms
  rw [Finset.sum_multiset_map_count] at e
  have h := congrArg (URep.Class.charHom G) e.symm
  rw [map_sum] at h
  simp only [map_nsmul, URep.Class.charHom_apply, URep.Class.count_terms] at h
  rw [h, Finset.sum_apply]
  simp [UDual.char, nsmul_eq_mul]

private lemma re_bound (X : URep.Class G) (g : G) :
    |(X.char g).re| ≤ (X.char 1).re := by
  simpa using (Complex.abs_re_le_norm _).trans (X.norm_char_le g)

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

private lemma separates {K : Set G} (hc : IsCompact K) (ho : (1:G) ∉ K) :
    ∃ X : URep.Class G, ∀ g ∈ K, (X.char g).re < (X.char 1).re := by
  refine hc.induction_on (p := fun t => ∃ X : URep.Class G,
    ∀ g ∈ t, (X.char g).re < (X.char 1).re)
    ⟨0, by simp⟩ (fun _ _ h ⟨X,e⟩ => ⟨X, fun g a => e g (h a)⟩) ?_ ?_
  · rintro s t ⟨X,hX⟩ ⟨Y,hY⟩
    refine ⟨X+Y, fun g h => ?_⟩
    simp only [X.char_add, Pi.add_apply, Complex.add_re]
    rcases h with h|h
    · exact add_lt_add_of_lt_of_le (hX g h) (le_of_abs_le (re_bound Y g))
    · exact add_lt_add_of_le_of_lt (le_of_abs_le (re_bound X g)) (hY g h)
  · intro g hg
    have : ∃ X : URep.Class G, (X.char g).re < (X.char 1).re := by
      by_contra! hh
      have e (X : URep.Class G) : X.char 1 = X.char g := by
        have h := (le_of_abs_le (re_bound X g)).antisymm (hh X)
        rw [X.char_one_group] at h ⊢
        refine Complex.ext h.symm ?_
        have he := pow_le_pow_left₀ (norm_nonneg _) (X.norm_char_le g) 2
        rw [Complex.sq_norm, Complex.normSq_apply, h] at he
        rw [Complex.natCast_re] at he
        simp only [Complex.natCast_im]
        nlinarith
      exact ho ((isConj_one_right.mp (isConj_of_char_eq 1 g (fun ρ => e ρ.val))) ▸ hg)
    obtain ⟨X,hX⟩ := this
    exact ⟨{x | (X.char x).re < (X.char 1).re}, mem_nhdsWithin_of_mem_nhds
      ((Complex.continuous_re.comp X.continuous_char).continuousAt (gt_mem_nhds hX)),
      X, fun _ h => h⟩

private lemma positivePeak {K : Set G} (hc : IsCompact K) (ho : (1:G) ∉ K) :
    ∃ (X : URep.Class G) (f : G → ℝ), Continuous f ∧ (∀ g, X.char g = f g) ∧
      (∀ g, 0 < f g) ∧ ∀ g ∈ K, f g < f 1 := by
  obtain ⟨X,hX⟩ := separates hc ho
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * X.dim : ℝ)
  refine ⟨X + X.dual + n, fun g => 2 * (X.char g).re + n, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul
      (Complex.continuous_re.comp X.continuous_char)).add continuous_const
  · intro g
    have e : (n : URep.Class G).char = n := map_natCast (URep.Class.charHom G) n
    simp [e, X.char_inv, Complex.add_conj]
  · intro g
    have h := re_bound X g
    simp only [X.char_one_group, Complex.natCast_re, abs_le] at h
    linarith [h.1]
  · exact fun g h => by linarith [hX g h]

variable [MeasurableSpace G] [BorelSpace G]

lemma exists_fejer_off {U : Set G} (hU : U ∈ 𝓝 (1:G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : FejerKernel G, ∀ g ∉ U, k.density g ≤ ε := by
  classical
  obtain ⟨V,hV,hVo,hV1⟩ := mem_nhds_iff.mp hU
  have hc := hVo.isClosed_compl.isCompact
  obtain ⟨X,f,hf,eX,fp,pk⟩ := positivePeak hc (not_not.mpr hV1)
  obtain ⟨c,c0,c1,bc⟩ : ∃ c, 0 ≤ c ∧ c < f 1 ∧ ∀ g ∈ Vᶜ, f g ≤ c := by
    rcases Vᶜ.eq_empty_or_nonempty with e|ne
    · exact ⟨0, le_rfl, fp 1, by simp [e]⟩
    obtain ⟨g,hg,m⟩ := hc.exists_isMaxOn ne hf.continuousOn
    exact ⟨f g, (fp g).le, pk g hg, fun _ h => m h⟩
  obtain ⟨b, cb, b1⟩ := exists_between c1
  have b0 := lt_of_le_of_lt c0 cb
  let W := {g | b < f g}
  have wo : IsOpen W := isOpen_lt continuous_const hf
  let w := (haarProb G).real W
  have wp : 0 < w := ENNReal.toReal_pos
    (wo.measure_pos _ ⟨1,b1⟩).ne' (measure_ne_top _ _)
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg c0 b0.le)
    ((div_lt_one b0).mpr cb)).eventually (ge_mem_nhds (mul_pos hε wp)) |>.exists
  let q := ∫ g, f g^n ∂haarProb G
  have fn : Integrable (fun g => f g^n) (haarProb G) :=
    (hf.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ql : w * b^n ≤ q := by
    calc
      _ = ∫ _ in W, b^n ∂haarProb G := (setIntegral_const _).symm
      _ ≤ ∫ g in W, f g^n ∂haarProb G := setIntegral_mono_on (integrable_const _)
        fn.integrableOn wo.measurableSet (fun g (h : b < f g) =>
          pow_le_pow_left₀ b0.le h.le _)
      _ ≤ q := setIntegral_le_integral fn (Eventually.of_forall fun g =>
        pow_nonneg (fp g).le _)
  have qp := lt_of_lt_of_le (mul_pos wp (pow_pos b0 n)) ql
  let Y := X^n
  have ex g : Y.char g = f g^n := by simp [Y,eX]
  refine ⟨{
    density := fun g => f g^n / q
    continuous := (hf.pow n).div_const q
    nonneg := fun g => div_nonneg (pow_nonneg (fp g).le _) qp.le
    prob := by rw [integral_div]; exact div_self qp.ne'
    indices := Y.terms.toFinset
    weight := fun ρ => Y.mult ρ / q / ρ.dim
    weight_nonneg := fun _ => by positivity
    weight_off := ?_
    expansion := ?_
  }, ?_⟩
  · intro ρ h
    rw [Multiset.mem_toFinset, URep.Class.mem_terms] at h
    simp [Nat.eq_zero_of_not_pos h]
  · intro g
    push_cast
    rw [← ex, charExpansion, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [div_mul_cancel₀ _ (by exact_mod_cast ρ.dim_pos.ne')]
    ring
  · intro g hg
    apply (div_le_iff₀ qp).mpr
    change (c/b)^n ≤ ε*w at hn
    rw [div_pow, div_le_iff₀ (by positivity), mul_assoc] at hn
    exact (pow_le_pow_left₀ (fp g).le (bc g (compl_subset_compl.mpr hV hg)) n).trans
      (hn.trans (mul_le_mul_of_nonneg_left ql hε.le))

variable (G) in
theorem exists_fejerApprox [FirstCountableTopology G] :
    ∃ k : ℕ → FejerKernel G, IsFejerApprox k := by
  obtain ⟨V,hV⟩ := (𝓝 (1:G)).exists_antitone_basis
  obtain ⟨u, _, up, ut⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose k hk using fun n => exists_fejer_off (hV.mem_iff.mpr ⟨n, subset_rfl⟩) (up n)
  refine ⟨k, fun U hU ε hε => ?_⟩
  obtain ⟨m, hm⟩ := hV.mem_iff.mp hU
  filter_upwards [eventually_ge_atTop m, ut.eventually (ge_mem_nhds hε)] with n hn hu g hg
  exact (hk n g (fun h => hg (hm (hV.antitone hn h)))).trans hu

end OAI.GroupTheory.Langlands
