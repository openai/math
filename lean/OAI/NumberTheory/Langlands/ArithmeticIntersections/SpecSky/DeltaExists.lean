module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Delta
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.PeterWeyl
import OAI.NumberTheory.Langlands.PeterWeylDual
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Two soft approximate identities

One is truly tiny (support shrinking to identity) with finite energy; one
is bright (smooth finite-mode).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

open Analysis.Langlands MeasureTheory.Langlands Langlands

open scoped Frobenius Topology ContDiff Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h}
variable [T2Space G] [SecondCountableTopology G]

lemma smooth_prob {U : Set ℝ} (hu : U ∈ 𝓝 0) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ 0 ≤ u ∧
      support u ⊆ U ∧ (∫ x, u x) = 1 := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hu
  let b : ContDiffBump (0 : ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  exact ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed,
    by rw [b.support_normed_eq]; exact h, b.integral_normed⟩

lemma tiny_exists (s : SpecSky E S h) :
    ∃ d : ℕ → Profile G, Tiny d ∧ ∀ n, E (d n) ≠ ⊤ := by
  have key (U : Set (TimeGroup G)) (hu : U ∈ 𝓝 1) :
      ∃ f : Profile G, f.mass = 1 ∧ support f ⊆ U ∧ E f ≠ ⊤ := by
    obtain ⟨V,hv,ho,h1⟩ := mem_nhds_iff.mp hu
    obtain ⟨u,uc,_,uk,us,ue,un,_,uf⟩ := s.input.cutoff {1} V isCompact_singleton ho
      (Set.singleton_subset_iff.mpr h1)
    let f : Profile G := ⟨u,.of_continuous uc uk,un⟩
    have he : u 1 = 1 := (show ∀ᶠ x in 𝓝 1, u x = 1 by simpa using ue).self_of_nhds
    have hp : 0 < f.mass :=
      integral_pos_of_integrable_nonneg_nonzero uc f.integrable un (he.symm ▸ one_ne_zero)
    let c : ℝ≥0 := ⟨(f.mass)⁻¹,by positivity⟩
    refine ⟨c • f, ?_, fun z hz ↦ hv (us (subset_tsupport u ?_)), ?_⟩
    · rw [Profile.mass_smul]; exact inv_mul_cancel₀ hp.ne'
    · exact fun h ↦ hz (by simp [f, h])
    · rw [Profile.coe_smul, s.input.smul f.isSignal f.nonneg]
      exact ENNReal.mul_ne_top (by finiteness) uf
  obtain ⟨U,hU⟩ := (𝓝 (1:TimeGroup G)).exists_antitone_basis
  choose d dp ds de using fun n ↦ key _ (hU.mem n)
  refine ⟨d,⟨dp,fun V hv ↦ ?_⟩,de⟩
  obtain ⟨m,hm⟩ := hU.mem_iff.mp hv
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (ds n).trans ((hU.antitone hn).trans hm)


omit [SecondCountableTopology G] in
private lemma label_prob {V : Set G} (hv : V ∈ 𝓝 1) :
    ∃ g : C(G,ℝ), (∀ x, 0 ≤ g x) ∧ support g ⊆ V ∧ (∫ x, g x ∂haarProb G) = 1 := by
  obtain ⟨U,hu,ho,h1⟩ := mem_nhds_iff.mp hv
  obtain ⟨g,he,hs,hk,hb⟩ := exists_continuous_one_zero_of_isCompact isCompact_singleton
    ho.isClosed_compl (Set.disjoint_singleton_left.mpr (not_not.mpr h1))
  have he : g 1 = 1 := he rfl
  have hp : 0 < ∫ x, g x ∂haarProb G :=
    integral_pos_of_integrable_nonneg_nonzero g.continuous
      (g.continuous.integrable_of_hasCompactSupport hk) (fun x ↦ (hb x).1) (he.symm ▸ one_ne_zero)
  refine ⟨(∫ x, g x ∂haarProb G)⁻¹ • g, fun x ↦ mul_nonneg (inv_nonneg.mpr hp.le) (hb x).1, ?_, ?_⟩
  · intro x hx
    apply hu
    by_contra h
    exact hx (by simp [show g x = 0 from hs h])
  · simp [integral_const_mul, hp.ne']

omit [SecondCountableTopology G] in
private lemma approx_label (g : C(G,ℝ)) (hg : (∫ x, g x ∂haarProb G) = 1) {ε : ℝ}
    (he : 0 < ε) :
    ∃ a : C(G,ℝ), (∀ x, (1-ε)*g x ≤ a x) ∧ (∫ x, a x ∂haarProb G) = 1 ∧
      ∃ b : C(G,ℂ), b ∈ trig G ∧ ∀ x, b x = a x := by
  let w : C(G,ℂ) := ⟨fun x ↦ ↑((1-ε)*g x),by fun_prop⟩
  obtain ⟨b,hb,hd⟩ := (dense_trig G).exists_dist_lt w (half_pos he)
  let h : C(G,ℝ) := ⟨fun x ↦ (b x).re,by fun_prop⟩
  have ht (x) : |(1-ε)*g x - h x| ≤ ε/2 := by
    have := (ContinuousMap.dist_apply_le_dist x).trans hd.le
    rw [dist_eq_norm] at this
    simpa [w,h] using (Complex.abs_re_le_norm _).trans this
  have hi : Integrable h (haarProb G) := h.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have gi : Integrable g (haarProb G) := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let c := 1-∫ x, h x ∂haarProb G
  have hc : ε/2 ≤ c := by
    have := integral_mono hi ((gi.const_mul (1-ε)).add (integrable_const (ε/2)))
      (fun x ↦ by dsimp; linarith [(abs_le.mp (ht x)).1])
    rw [integral_add' (gi.const_mul _) (integrable_const _), integral_const_mul, hg] at this
    simp at this
    unfold c
    linarith
  refine ⟨⟨fun x ↦ h x + c, by fun_prop⟩, fun x ↦ ?_, ?_, ?_⟩
  · change _ ≤ h x + c
    linarith [(abs_le.mp (ht x)).2]
  · change (∫ x, h x + c ∂haarProb G) = _
    rw [integral_add hi (integrable_const _)]
    simp [c]
  · refine ⟨(2:ℂ)⁻¹ • (b + star b) + (c:ℂ) • 1, (trig G).add_mem
      ((trig G).smul_mem _ ((trig G).add_mem hb (star_mem_trig hb)))
      ((trig G).smul_mem _ one_mem_trig), ?_⟩
    simp [h, Complex.re_eq_add_conj]
    intro; ring

omit [SecondCountableTopology G] in
private lemma bright_pair {U : Set ℝ} {V : Set G} (hu : U ∈ 𝓝 0) (hv : V ∈ 𝓝 1)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ d a : Profile G, Bright d ∧ d.mass = 1 ∧ a.mass = 1 ∧
      (∀ z ∈ support d, z.1.toAdd ∈ U) ∧
      (∀ z ∈ support a, z.1.toAdd ∈ U ∧ z.2 ∈ V) ∧ dist d a ≤ 2*ε := by
  obtain ⟨u,ud,uk,un,us,um⟩ := smooth_prob hu
  obtain ⟨g,gn,gs,gm⟩ := label_prob hv
  obtain ⟨k,lk,km,b,hb,bk⟩ := approx_label g gm he
  have kn (x) := (mul_nonneg (sub_nonneg.mpr he') (gn x)).trans (lk x)
  have hp : IsProperMap (fun z : TimeGroup G ↦ z.1.toAdd) :=
    isProperMap_fst_of_compactSpace
  have hs : IsSignal (fun z : TimeGroup G ↦ u z.1.toAdd) :=
    .of_continuous (ud.continuous.comp continuous_fst.toAdd)
      (.of_support_subset_isCompact (hp.isCompact_preimage uk) (fun _ h ↦ subset_tsupport u h))
  let p (l : C(G,ℝ)) (h : ∀ x, 0 ≤ l x) : Profile G :=
    ⟨_,hs.mul_continuous (l.continuous.comp continuous_snd),
      fun _ ↦ mul_nonneg (un _) (h _)⟩

  have pm (l : C(G,ℝ)) (h) : (p l h).mass = ∫ x, l x ∂haarProb G := by
    change (∫ z : ℝ × G, u z.1 * l z.2 ∂volume.prod (haarProb G)) = _
    rw [integral_prod_mul, um, one_mul]
  have md := (pm k kn).trans km
  have ma := (pm g gn).trans gm
  refine ⟨p k kn, p g gn, ?_, md, ma, ?_, ?_, ?_⟩
  · rw [Bright, show color (p k kn) = sep (fun t ↦ (u t:ℂ)) b by funext; simp [p,sep,bk,color_apply]]
    exact Fine.separated (Complex.ofRealCLM.contDiff.comp ud)
      (uk.comp_left (by simp : ((0:ℝ):ℂ) = 0)) hb
  · intro z hz
    have hx : u z.1.toAdd * k z.2 ≠ 0 := hz
    exact us (mul_ne_zero_iff.mp hx).1
  · intro z hz
    have hx : u z.1.toAdd * g z.2 ≠ 0 := hz
    exact ⟨us (mul_ne_zero_iff.mp hx).1, gs (mul_ne_zero_iff.mp hx).2⟩
  · let c : ℝ≥0 := ⟨1-ε, sub_nonneg.mpr he'⟩
    have la : c • p g gn ≤ p g gn := fun z ↦
      mul_le_of_le_one_left ((p g gn).nonneg z) (sub_le_self _ he.le)
    have ld : c • p g gn ≤ p k kn := by
      intro z
      change (1-ε)*(u _*g _) ≤ u _*k _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (lk _) (un _)
    refine (dist_triangle _ (c • p g gn) _).trans ?_
    rw [dist_comm, Profile.dist_of_le ld, Profile.dist_of_le la, Profile.mass_smul, md, ma]
    change 1 - (1-ε)*1 + _ ≤ _
    exact le_of_eq (show 1 - (1-ε)*1 + (1-(1-ε)*1) = _ by ring)

lemma bright_delta :
    ∃ d : ℕ → Profile G, Delta d ∧ ∀ n, Bright (d n) := by
  obtain ⟨U,hU⟩ := (𝓝 (0:ℝ)).exists_antitone_basis
  obtain ⟨V,hV⟩ := (𝓝 (1:G)).exists_antitone_basis
  choose d a db dm am ds hs hd using fun n ↦
    bright_pair (hU.mem n) (hV.mem n) (ε := 1 / ((n:ℕ)+1:ℝ)) (by positivity)
      ((div_le_iff₀ (by positivity)).mpr (by simp))
  refine ⟨d,⟨dm, ?_, a, ⟨am, ?_⟩, ?_⟩,db⟩
  · intro W hw
    obtain ⟨m,hm⟩ := hU.mem_iff.mp hw
    filter_upwards [eventually_ge_atTop m] with n hn z hz
    exact hm (hU.antitone hn (ds n z hz))
  · intro W hw
    change W ∈ 𝓝 ((1,1) : Multiplicative ℝ × G) at hw
    rw [nhds_prod_eq] at hw
    obtain ⟨A,hA,B,hB,h⟩ := mem_prod_iff.mp hw
    obtain ⟨m,hm⟩ := hU.mem_iff.mp (show {t | Multiplicative.ofAdd t ∈ A} ∈ 𝓝 0 from hA)
    obtain ⟨k,hk⟩ := hV.mem_iff.mp hB
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop k] with n hm' hk' z hz
    exact h ⟨hm (hU.antitone hm' (hs n z hz).1), hk (hV.antitone hk' (hs n z hz).2)⟩
  · exact squeeze_zero (fun _ ↦ dist_nonneg) hd (by simpa using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
