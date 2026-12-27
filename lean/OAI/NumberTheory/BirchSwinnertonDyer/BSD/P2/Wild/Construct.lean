module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Kakutani.Kakutani
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Test.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementBasic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Construct the simultaneous representation
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
variable {E : Type*} [CostSpace E]

structure Hall (S : Scores E) where
  μ : Measure Sample
  prob : IsProbabilityMeasure μ
  read : Lp ℝ 1 μ →ₗᵢ[ℝ] E
  pos (f) : read f⁺ = (read f)⁺
  mean (f) : cost (read f) = ∫ ω, f ω ∂μ
  coin_mem (F w) : S.coin F w ∈ range read
  score_mem (F g) : S.D F g ∈ range read

lemma hall (S : Scores E) : Nonempty (Hall S) := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let dense (F : Level) := denseSeq (Lp ℝ 1 (gammaTotal F))
  let generators : (Σ F : Level, Place F ⊕ (ℕ × Bool)) → E
    | ⟨F, .inl w⟩ => S.coin F w
    | ⟨F, .inr (n,true)⟩ => (S.D F (dense F n))⁺
    | ⟨F, .inr (n,false)⟩ => (S.D F (dense F n))⁻
  obtain ⟨e,he⟩ := exists_surjective_nat (Σ F : Level, Place F ⊕ (ℕ × Bool))
  have nn : ∀ i, 0 ≤ generators i := by
    rintro ⟨_, w|⟨n,_|_⟩⟩
    exact S.coin_nonneg ..
    exact negPart_nonneg _
    exact posPart_nonneg _
  have nz : ∃ i, generators (e i) ≠ 0 := by
    let F : Level := Classical.ofNonempty
    let w : Place F := .infinite Classical.ofNonempty
    obtain ⟨i,hi⟩ := he ⟨F,.inl w⟩
    use i
    rw [hi]
    intro (h : S.coin F w = 0)
    exact (F.mass_pos w).ne' (by rw [← S.coin_cost, h, map_zero])
  obtain ⟨μ,r,hμ,hc,hp,hr⟩ := Kakutani.representation (fun i => nn (e i)) nz
  have hm (i) : generators i ∈ r.range := by
    obtain ⟨j,rfl⟩ := he i
    exact hr j
  refine ⟨μ,hμ,r,hp,hc,fun F w => hm ⟨F,.inl w⟩,fun F g => ?_⟩
  refine (denseRange_denseSeq _).induction_on g
    (r.isometry.isClosedEmbedding.isClosed_range.preimage (S.D F).continuous) ?_
  intro n
  rw [← posPart_sub_negPart (S.D F _)]
  exact r.range.sub_mem (hm ⟨F,.inr (n,true)⟩) (hm ⟨F,.inr (n,false)⟩)

namespace Hall
variable {S : Scores E} (H : Hall S)

def pull (F : Level) : Lp ℝ 1 (gammaTotal F) →L[ℝ] Lp ℝ 1 H.μ :=
  H.read.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((S.D F).codRestrict H.read.range (H.score_mem F))

lemma read_pull (F f) : H.read (H.pull F f) = S.D F f :=
  congrArg Subtype.val (H.read.equivRange.apply_symm_apply ⟨_, H.score_mem F f⟩)

lemma nonneg {f} (h : 0 ≤ H.read f) : 0 ≤ f :=
  posPart_eq_self.mp (H.read.injective (by rw [H.pos, posPart_eq_self.mpr h]))

lemma mono (F) : Monotone (H.pull F) := by
  intro f g h
  rw [← sub_nonneg]
  apply H.nonneg
  rw [map_sub, read_pull, read_pull]
  exact sub_nonneg.mpr (S.D_mono F h)

def coin (F : Level) (w : Place F) : Lp ℝ 1 H.μ := (H.coin_mem F w).choose

lemma read_coin (F w) : H.read (H.coin F w) = S.coin F w := (H.coin_mem F w).choose_spec

lemma coin_nonneg (F w) : ∀ᵐ ω ∂H.μ, 0 ≤ H.coin F w ω := by
  have h : 0 ≤ H.coin F w := H.nonneg (by rw [read_coin]; exact S.coin_nonneg ..)
  filter_upwards [(Lp.coeFn_le _ _).mpr h, Lp.coeFn_zero ℝ 1 H.μ] with ω hω e
  exact e.symm.trans_le hω

lemma coin_disjoint {F v w} (h : v ≠ w) :
    ∀ᵐ ω ∂H.μ, H.coin F v ω ⊓ H.coin F w ω = 0 := by
  have e : H.coin F v ⊓ H.coin F w = 0 := by
    apply H.read.injective
    rw [inf_eq_sub_posPart_sub, map_sub, H.pos, map_sub, read_coin, read_coin,
      ← inf_eq_sub_posPart_sub, S.coin_disjoint h, map_zero]
  filter_upwards [Lp.coeFn_inf (H.coin F v) (H.coin F w), Lp.coeFn_zero ℝ 1 H.μ]
    with ω hω z
  rw [e, z] at hω
  exact hω.symm

lemma sum {ι : Type*} (s : Finset ι) (g : ι → Lp ℝ 1 H.μ) :
    ∀ᵐ ω ∂H.μ, (∑ i ∈ s, g i) ω = ∑ i ∈ s, g i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact Lp.coeFn_zero ..
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (g i) (∑ j ∈ s, g j), ih] with ω e hy
    rw [e, Pi.add_apply, hy]

lemma coin_below {F L : Level} (h : F ≤ L) (w : Place F) :
    ∀ᵐ ω ∂H.μ, H.coin F w ω = ∑ᶠ v ∈ {v | Level.below h v = w}, H.coin L v ω := by
  have fin := Level.finite_below h w
  have e : H.coin F w = ∑ v ∈ fin.toFinset, H.coin L v := by
    apply H.read.injective
    rw [map_sum]
    simp_rw [read_coin]
    rw [S.coin_below h, finsum_mem_eq_finite_toFinset_sum _ fin]
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ fin, e]
  exact H.sum ..

def Clean (ω : Sample) : Prop :=
  (∀ F w, 0 ≤ H.coin F w ω) ∧
  (∀ F v w, v ≠ w → H.coin F v ω ⊓ H.coin F w ω = 0) ∧
  (∀ (F L : Level) (h : F ≤ L) (w : Place F),
    H.coin F w ω = ∑ᶠ v ∈ {v | Level.below h v = w}, H.coin L v ω)

lemma clean : ∀ᵐ ω ∂H.μ, H.Clean ω := by
  simp_rw [Clean, eventually_and, ae_all_iff]
  exact ⟨H.coin_nonneg, fun _ _ _ => H.coin_disjoint, fun _ _ => H.coin_below⟩

lemma kernel (F : Level) : ∃ ξ : Kernel Sample F.Time,
    (∀ ω K, Good K → ξ ω K < ⊤) ∧ (∀ ω, ξ ω {1} = 0) ∧ ξ ∘ₘ H.μ = gammaTotal F ∧
    ∀ g (hg : Integrable g (gammaTotal F)),
      (H.pull F (hg.toL1 _) : Sample → ℝ) =ᵐ[H.μ] (fun ω => ∫ x, g x ∂ξ ω) := by
  let s := ({1} : Set F.Time)ᶜ
  have ne : s.Nonempty := ⟨⟨1,1⟩, fun (e : (⟨1,1⟩ : F.Time) = 1) =>
    one_ne_zero (congrArg TimeType.t e)⟩
  obtain ⟨ξ,lf,full,avg,repr⟩ := Test.kernelOn isClosed_singleton.isOpen_compl ne
    (compl_mem_ae_iff.mpr (gammaTotal_one F))
    (fun K c h => gammaTotal_lt_top F c (fun h' => h h' rfl))
    (H.pull F) (H.mono F) (fun g => by rw [← H.mean, read_pull, S.D_cost])
  refine ⟨ξ, fun ω K h => lf ω K h.1 ?_, by simpa using full, avg,
    fun _ hg => repr _ _ hg.coeFn_toL1⟩
  rintro x hx (rfl : x = 1)
  exact h.2 hx

end Hall

public theorem Scores.construct_impl (S : Scores E) :
    ∃ C : Casting, Nonempty (Record S C) := by
  classical
  obtain ⟨H⟩ := hall S
  choose ξ lf full avg repr using H.kernel
  obtain ⟨bad,hb,m,n⟩ := exists_measurable_superset_of_null (ae_iff.mp H.clean)
  have clean (ω) (h : ω ∉ bad) : H.Clean ω := by
    by_contra hc
    exact h (hb hc)
  let e (F : Level) (w : Place F) (ω : Sample) :=
    if ω ∈ bad then 0 else H.coin F w ω
  have he (F w) : (H.coin F w : Sample → ℝ) =ᵐ[H.μ] e F w := by
    filter_upwards [compl_mem_ae_iff.mpr n] with ω hω
    exact (_root_.ite_eq_right hω).symm
  let C : Casting :=
    { P := H.μ
      prob := H.prob
      e := e
      xi := ξ
      e_nonneg := by
        intro F w ω
        by_cases h : ω ∈ bad
        · simp [e,h]
        · simpa [e,h] using (clean ω h).1 F w
      e_measurable := fun F w => Measurable.ite m measurable_const
        (Lp.stronglyMeasurable _).measurable
      e_integrable := fun F w => (L1.integrable_coeFn _).congr (he F w)
      e_mean := fun F w => by
        rw [← integral_congr_ae (he F w), ← H.mean, H.read_coin, S.coin_cost]
      e_disjoint := by
        intro F v w hv ω
        by_cases h : ω ∈ bad
        · simp [e,h]
        · simpa [e,h] using (clean ω h).2.1 F v w hv
      e_below := by
        intro F L le w ω
        by_cases h : ω ∈ bad
        · simp [e,h]
        · simpa [e,h] using (clean ω h).2.2 F L le w
      xi_finite := fun {F} ω {I} => lf F ω I
      xi_one := full
      mean := avg }
  refine ⟨C,H.read,H.pos,H.mean,?_,?_⟩
  · intro F w
    refine Eq.trans ?_ (H.read_coin F w)
    exact congrArg H.read (Lp.ext ((C.e_integrable F w).coeFn_toL1.trans (he F w).symm))
  · intro F g hg
    refine Eq.trans ?_ (H.read_pull ..)
    exact congrArg H.read (Lp.ext ((C.integrable_xi hg).coeFn_toL1.trans (repr F g hg).symm))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
