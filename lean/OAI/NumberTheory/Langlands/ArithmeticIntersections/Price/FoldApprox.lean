module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Fold
import OAI.NumberTheory.Langlands.StepOn.Approx

/-!
# Fold sampling approximation

Approximate three profiles simultaneously, preserving a step upper bound
on the sum and not increasing any of the masses.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
open Set Filter Real TimeGroup _root_.MeasureTheory Topology

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)
local notation "G" => Gal(K/ℚ)

instance : Countable (Lane v) := Function.Injective.countable
  (f := fun p : Lane v => (p.j,p.g))
  (fun _ _ h => Lane.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

lemma ae_lane_iff (P : TimeGroup G → Prop) :
    (∀ᵐ z ∂kappa G, P z) ↔
      ∀ᵐ t ∂volume.restrict (domain v), ∀ p : Lane v, P (p.point t) := by
  constructor
  · intro h
    refine ae_restrict_of_ae (ae_all_iff.mpr fun p => ?_)
    have hx := (preserving_ofAdd.comp
      (measurePreserving_add_right volume (p.j * logPrime v.p))).quasiMeasurePreserving
    filter_upwards [hx.tendsto_ae.eventually (Measure.ae_ae_of_ae_prod h)] with t ht
    have hh := (isClosed_discrete _).closure_subset (Measure.dense_of_ae ht p.g)
    exact hh
  · intro h
    have hp (p : Lane v) : MeasurePreserving (fun z => z.1.toAdd + -(p.j * logPrime v.p))
        (kappa G) volume :=
      (measurePreserving_add_right volume _).comp (preserving_toAdd.comp measurePreserving_fst)
    rw [ae_restrict_iff' measurableSet_Ioc] at h
    filter_upwards [ae_all_iff.mpr fun p => (hp p).quasiMeasurePreserving.tendsto_ae.eventually h]
      with z hz
    obtain ⟨p,t,ht,rfl⟩ := Lane.point_exists v z
    specialize hz p
    have e : (p.point t).1.toAdd + -(p.j * logPrime v.p) = t := by
      simp [Lane.point,Lane.time]
    rw [e] at hz
    exact hz ht p


variable {ι : Type}

private lemma shrink_one (u : ℕ → ℝ) (w : ℝ)
    (hu : ∀ n, 0 ≤ u n)
    (h : Tendsto u atTop (𝓝 w)) (hz : w = 0 → ∀ n, u n = 0) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧ ∀ n, 0 < c n ∧ c n * u n ≤ w := by
  rcases (ge_of_tendsto' h hu).eq_or_lt with rfl|hw
  · exact ⟨fun _ => 1,tendsto_const_nhds, fun n => by simp [hz rfl]⟩
  refine ⟨fun n => w / max (u n) w, ?_, ?_⟩
  · simpa [hw.ne'] using! (tendsto_const_nhds (x := w)).div
      (h.max (tendsto_const_nhds (x := w))) (by simp [hw.ne'])
  · intro n
    have hn := hw.trans_le (le_max_right (u n) w)
    have hp := div_pos hw hn
    exact ⟨hp, (mul_le_mul_of_nonneg_left (le_max_left ..) hp.le).trans_eq
      (div_mul_cancel₀ _ hn.ne')⟩

private lemma shrink (u : ι → ℕ → ℝ) (w : ι → ℝ)
    (hu : ∀ i n, 0 ≤ u i n)
    (h : ∀ i, Tendsto (u i) atTop (𝓝 (w i)))
    (hz : ∀ i, w i = 0 → ∀ n, u i n = 0) (s : Finset ι) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧
      (∀ n, 0 < c n ∧ c n ≤ exp (-((1/2)^n))) ∧
      ∀ i ∈ s, ∀ n, c n * u i n ≤ w i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun n => exp (-((1/2)^n)), ?_,fun n => ⟨exp_pos _,le_rfl⟩, by simp⟩
    simpa only [neg_zero, exp_zero] using! (Real.continuous_exp.tendsto _).comp (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).neg
  | insert i s _ ih =>
    obtain ⟨c, hc, hc₁, hc₂⟩ := ih
    obtain ⟨d, hd, hd'⟩ := shrink_one _ _ (hu i) (h i) (hz i)
    refine ⟨fun n => min (c n) (d n), by simpa using hc.min hd,
      fun n => ⟨lt_min (hc₁ n).1 (hd' n).1,(min_le_left ..).trans (hc₁ n).2⟩, ?_⟩
    intro j hj n
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (hu j n)).trans (hd' n).2
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (hu j n)).trans (hc₂ j hj n)


private lemma choose_samples [Fintype ι] {m : Profile G} (hm : m.Step)
    (f : ι → Profile G) (hle : ∀ i, f i ≤ m)
    (P : TimeGroup G → Prop) (hP : ∀ᵐ z ∂kappa G, P z) :
    ∃ σ : ℕ → ℝ → ℝ, (∀ n, StepOn (σ n) (domain v)) ∧
      (∀ n, ∀ x ∈ domain v, σ n x ∈ domain v ∧ dist x (σ n x) ≤ (1/2)^n ∧
        ∀ p : Lane v, m (p.point (σ n x)) = m (p.point x) ∧ P (p.point (σ n x))) ∧
      ∀ᵐ x ∂volume.restrict (domain v), ∀ i (p : Lane v),
        Tendsto (fun n => f i (p.point (σ n x))) atTop (𝓝 (f i (p.point x))) := by
  obtain ⟨s,hs⟩ := Lane.finite_active v m
  have st : StepOn (fun x (p : s) => m (p.val.point x)) (domain v) :=
    StepOn.pi (fun _ => Lane.step_point _ hm)
  have meas : Measurable (fun x i (p : s) => f i (p.val.point x)) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun p =>
      (f i).measurable.comp (?_ : Measurable (p.val.point))
    exact (preserving_ofAdd.measurable.comp
      (measurable_id.add measurable_const)).prodMk measurable_const

  obtain ⟨σ,hsσ,he,ht⟩ := st.sample_ae
    (good := {x | ∀ p : Lane v, P (p.point x)}) ((ae_lane_iff v P).mp hP) meas
  have zero (p : Lane v) (hp : p ∉ s) (x) (hx : x ∈ domain v) :
      m (p.point x) = 0 := of_not_not fun h => hp (hs p x hx h)
  refine ⟨σ, hsσ, ?_, ?_⟩
  · intro n x hx
    obtain ⟨⟨hm,hp⟩,hd,he⟩ := he n x hx
    refine ⟨hm, hd.le, fun p => ⟨?_,hp p⟩⟩
    by_cases h : p ∈ s
    · exact congrFun he ⟨p,h⟩
    · rw [zero p h _ hm, zero p h x hx]
  filter_upwards [ht, ae_restrict_mem measurableSet_Ioc] with x ht hx i p
  by_cases h : p ∈ s
  · exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) ⟨p,h⟩
  have z (y) (hy : y ∈ domain v) : f i (p.point y) = 0 :=
    le_antisymm ((hle i _).trans_eq (zero p h y hy)) ((f i).nonneg _)
  rw [z x hx]
  exact tendsto_const_nhds.congr (fun n => (z _ (he n x hx).1.1).symm)

variable {v} in
structure FoldApprox (S : ℕ → Fold v) (a : Profile G) (g : ℕ → Profile G) : Prop where
  has (n) : (S n).Has a (g n)
  step (n) : (g n).Step
  mass (n) : (g n).mass ≤ a.mass
  limit : Tendsto g atTop (𝓝 a)

lemma fold_approx [Fintype ι] {m : Profile G} (hm : m.Step)
    (f : ι → Profile G) (hle : ∀ i, f i ≤ m)
    (P : TimeGroup G → Prop) (hP : ∀ᵐ z ∂kappa G, P z) :
    ∃ S : ℕ → Fold v, Tendsto (fun n => (S n).c) atTop (𝓝 1) ∧
      (∀ n (p : Lane v) x, x ∈ domain v →
        m (p.point ((S n).σ x)) = m (p.point x) ∧ P (p.point ((S n).σ x))) ∧
      ∀ i, ∃ g, FoldApprox S (f i) g := by
  have hz : ∀ᵐ z ∂kappa G, ∀ i, (f i).mass = 0 → f i z = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun h => ((f i).mass_eq_zero_iff).mp h
  obtain ⟨σ,hs,he,ht⟩ := choose_samples v hm f hle _ (hP.and hz)
  have build (i : ι) (n : ℕ) :
      ∃ a : Profile G, a.Step ∧ ∀ (p : Lane v) x, x ∈ domain v →
        a (p.point x) = f i (p.point (σ n x)) := by
    obtain ⟨s,h⟩ := Lane.finite_active v (f i)

    exact profile_of_lanes s (fun p x => f i (p.point (σ n x)))
      (fun p => (hs n).map (fun y => f i (p.point y)))
      (fun _ _ _ => (f i).nonneg _)
      (fun p hp x hx => of_not_not fun h₀ => hp (h p _ (he n x hx).1 h₀))
  choose u hu hu' using build
  have hz (i : ι) (hi : (f i).mass = 0) (n) : (u i n).mass = 0 := by
    rw [Profile.mass_eq_zero_iff]
    refine Eventually.of_forall fun z => ?_
    obtain ⟨p,x,hx,rfl⟩ := Lane.point_exists v z
    rw [hu' i n p x hx]
    exact ((he n x hx).2.2 p).2.2 i hi
  have hlim (i) : Tendsto (u i) atTop (𝓝 (f i)) := by
    refine Profile.tendsto_of_dominated m ?_ ?_
    · rw [ae_lane_iff v]
      filter_upwards [ht, ae_restrict_mem measurableSet_Ioc] with x ht hx p
      exact (ht i p).congr fun n => (hu' i n p x hx).symm
    · refine Eventually.of_forall fun n z => ?_
      obtain ⟨p,x,hx,rfl⟩ := Lane.point_exists v z
      rw [hu' i n p x hx, ← ((he n x hx).2.2 p).1]
      exact hle i _
  obtain ⟨c, hc, hc₁, hc₂⟩ := shrink (fun i n => (u i n).mass) (fun i => (f i).mass)
    (fun _ _ => Profile.mass_nonneg _) (fun i => (Profile.continuous_mass.tendsto _).comp (hlim i))
    hz Finset.univ

  let S (n) : Fold v := {
    σ := σ n
    δ := (1/2)^n
    maps := fun x hx => (he n x hx).1
    close := fun x hx => (he n x hx).2.1
    c := c n
    pos := (hc₁ n).1
    small := (hc₁ n).2
    le_one := (hc₁ n).2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  }
  refine ⟨S, hc, fun n p x hx => ⟨((he n x hx).2.2 p).1, ((he n x hx).2.2 p).2.1⟩,
    fun i => ?_⟩
  let c' (n) : NNReal := ⟨c n, (hc₁ n).1.le⟩
  refine ⟨fun n => c' n • u i n, ?_, fun n => (hu i n).smul _, ?_, ?_⟩
  · intro n p x hx
    rw [Profile.smul_apply,hu' i n p x hx]
    rfl
  · intro n
    rw [Profile.mass_smul]
    exact hc₂ i (Finset.mem_univ _) n
  · have hc' : Tendsto c' atTop (𝓝 1) := NNReal.tendsto_coe.mp hc
    simpa only [one_smul] using hc'.smul (hlim i)

lemma fold_triple {m a b d : Profile G} (hm : m.Step) (hle : d+a+b ≤ m) :
    ∃ (S : ℕ → Fold v) (f g h : ℕ → Profile G),
      Tendsto (fun n => (S n).c) atTop (𝓝 1) ∧
      FoldApprox S d f ∧ FoldApprox S a g ∧ FoldApprox S b h ∧
      (∀ n, f n + g n + h n ≤ m) ∧
      ((a ⊓ b).mass = 0 → ∀ n, Disjoint (g n) (h n)) := by
  let P := fun z => (a ⊓ b).mass = 0 → (a ⊓ b) z = 0
  have hP : ∀ᵐ z ∂kappa G, P z := ae_all_iff.mpr fun h => ((a ⊓ b).mass_eq_zero_iff).mp h
  let F (i : Fin 3) := if i = 0 then d else if i = 1 then a else b
  have hF (i) : F i ≤ m := by
    refine le_trans ?_ hle
    unfold F
    split_ifs
    · exact le_trans (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_right bot_le)
    · exact le_trans (le_add_of_nonneg_left bot_le) (le_add_of_nonneg_right bot_le)
    · exact le_add_of_nonneg_left bot_le
  obtain ⟨S, hc, he, hF⟩ := fold_approx v hm F hF P hP
  obtain ⟨f,hf⟩ : ∃ f, FoldApprox S d f := hF 0
  obtain ⟨g,hg⟩ : ∃ g, FoldApprox S a g := hF 1
  obtain ⟨h,hh⟩ : ∃ h, FoldApprox S b h := hF 2

  refine ⟨S, f,g,h,hc,hf,hg,hh,?_,?_⟩
  · intro n z
    obtain ⟨p,x,hx,rfl⟩ := Lane.point_exists v z
    rw [Profile.add_apply,Profile.add_apply,hf.has n _ _ hx,hg.has n _ _ hx,hh.has n _ _ hx,
      ← mul_add, ← mul_add]
    exact (mul_le_of_le_one_left ((d+a+b).nonneg _) (S n).le_one).trans
      ((hle _).trans_eq (he n p x hx).1)
  · intro hm n
    rw [disjoint_iff]
    change _ = 0
    ext z
    obtain ⟨p,x,hx,rfl⟩ := Lane.point_exists v z
    have h := (he n p x hx).2 hm
    rw [Profile.inf_apply] at h ⊢
    rw [hg.has n _ _ hx,hh.has n _ _ hx, ← mul_min_of_nonneg _ _ (S n).pos.le,h]
    simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
