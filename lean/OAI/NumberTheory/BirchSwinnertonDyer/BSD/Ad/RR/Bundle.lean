module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.RSCore
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# A norm estimate by compactness

If a bundle on a compact surface has no sections, an approximate section
in bounded gauge has norm at most a constant times the errors.
Also works with normalizing zeros, e.g. scalar functions vanishing at
a specified point. This estimate is used both to set up the acyclicity
construction and to control kernels.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open RS Set Filter Topology Metric

variable {X : Type} [TopologicalSpace X] [Surface X]

section Montel

variable {ι : Type*} {l : Filter ι} [l.NeBot]

private lemma montel_aux {f : ι → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hh : ∀ i, DifferentiableOn ℂ (f i) U)
    {C : ℝ} (hb : ∀ i z, z ∈ U → ‖f i z‖ ≤ C)
    (hl : ∀ z ∈ U, Tendsto (fun i => f i z) l (𝓝 (g z))) :
    TendstoLocallyUniformlyOn f g l U := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  obtain ⟨r,hr,hU⟩ := Metric.isOpen_iff.mp ho x hx
  have h i y (hy : y ∈ ball x r) :
      dist (f i y) (f i x) ≤ (C+C)/r * dist y x := by
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hh i).mono hU) ?_ hy
    intro z hz
    exact (dist_le_norm_add_norm ..).trans (add_le_add (hb i _ (hU hz)) (hb i _ hx))
  have hg y (hy : y ∈ ball x r) : dist (g y) (g x) ≤ (C+C)/r * dist y x :=
    le_of_tendsto' ((hl y (hU hy)).dist (hl _ hx)) (fun i => h i y hy)
  have hne : ∀ᶠ y in 𝓝 x, (C+C)/r * dist y x < ε/3 := by
    apply (isOpen_lt (by fun_prop) continuous_const).mem_nhds
    simpa using show 0 < ε/3 by positivity
  refine ⟨_, nhdsWithin_le_nhds (inter_mem (ball_mem_nhds x hr) hne), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hl x hx) (ε/3) (by positivity)] with i hi
  rintro y ⟨hy,h'⟩
  change (C+C)/r * dist y x < ε/3 at h'
  refine (dist_triangle4 _ (g x) (f i x) _).trans_lt ?_
  rw [dist_comm (g x), dist_comm (f i x) (f i y)]
  linarith [hg y hy, h i y hy]

lemma montel {x : X} {f : ι → X → ℂ} {g : X → ℂ} {U : Set X} (hx : U ∈ 𝓝 x)
    (hh : ∀ i, HolOn (f i) U)
    {C : ℝ} (hb : ∀ i z, z ∈ U → ‖f i z‖ ≤ C)
    (hl : ∀ z ∈ U, Tendsto (fun i => f i z) l (𝓝 (g z))) :
    HolAt g x ∧ ∀ y : ι → X, Tendsto y l (𝓝 x) →
      Tendsto (fun i => f i (y i)) l (𝓝 (g x)) := by
  obtain ⟨c,hc⟩ := exists_chart x
  have hz := c.map_target hc
  obtain ⟨s,hs,ho,hm⟩ := _root_.mem_nhds_iff.mp (inter_mem (c.source_mem_nhds hz)
    ((c.continuousAt hz).preimage_mem_nhds (t := U) (by simpa [c.right_inv hc])))
  have hd i : DifferentiableOn ℂ (f i ∘ c) s := by
    intro z hz
    apply AnalyticAt.differentiableWithinAt
    exact (holAt_chart c (hs hz).1).mp (hh i _ (hs hz).2)
  have hu := montel_aux (g := g ∘ c) ho hd
    (fun i z hz => hb i _ (hs hz).2) (fun z hz => hl _ (hs hz).2)
  have ha := (hu.differentiableOn (.of_forall hd) ho).analyticAt (ho.mem_nhds hm)
  refine ⟨(holAt_chart_symm c hc).mpr ha, ?_⟩
  intro y hy
  have ht := hu.tendsto_comp (g := c.symm ∘ y) ha.continuousAt.continuousWithinAt hm
    (by rw [ho.nhdsWithin_eq hm]; exact (c.symm.continuousAt hc).tendsto.comp hy)
  simp only [Function.comp_apply, c.right_inv hc] at ht
  refine ht.congr' ?_
  filter_upwards [hy.eventually (c.target_mem_nhds hc)] with i hi
  exact congrArg (f i) (c.right_inv hi)

end Montel

/-- Bundle regularity locally equivalent to ordinary holomorphy through a bounded
change of gauge. Used also on the trivial bundle. -/
@[expose] def RegularGauge (R : (X → ℂ) → X → Prop) : Prop :=
  ∀ x, ∃ g : X → ℂ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
    ‖g y‖ ≤ C ∧ 1 ≤ C * ‖g y‖ ∧ ∀ f, (R f y ↔ HolAt (g*f) y)

lemma regularGauge_hol : RegularGauge (X:=X) HolAt := by
  intro x
  exact ⟨1, 1, by norm_num, .of_forall fun y => by simp⟩

namespace RegularGauge

variable {R : (X → ℂ) → X → Prop} {f : X → ℂ} {x : X}

lemma smul (h : RegularGauge R) (hf : R f x) (c : ℂ) :
    R (c • f) x := by
  obtain ⟨g,_,_,hg⟩ := h x
  have h₀ := hg.self_of_nhds.2.2
  rw [h₀] at *
  simpa [mul_smul_comm] using show HolAt (c • (g * f)) x from
    (holAt_complex.mpr (show AnalyticAt ℂ (fun z => c * z) _ from
      analyticAt_const.mul analyticAt_id)).comp hf

private lemma bounded (h : RegularGauge R) (hf : R f x) :
    ∃ K : ℝ, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ K := by
  obtain ⟨g,C,hC,hg⟩ := h x
  let K := ‖(g*f) x‖ + 1
  refine ⟨C*K, ?_⟩
  have hc := ((hg.self_of_nhds.2.2 f).mp hf).continuousAt.norm
  filter_upwards [hg, hc.eventually (gt_mem_nhds (by simp [K] : ‖(g*f) x‖ < K))]
    with y hy h'
  calc
    ‖f y‖ ≤ (C * ‖g y‖) * ‖f y‖ := le_mul_of_one_le_left (by positivity) hy.2.1
    _ ≤ C*K := by rw [mul_assoc, ← norm_mul]; gcongr; exact h'.le

variable {ι : Type*}

/-- Local approximation with errors bounded by M on cover patches. -/
@[expose] def Fits (R : (X → ℂ) → X → Prop) (U : ι → Set X) (f : X → ℂ) (M : ℝ) : Prop :=
  ∀ i, ∃ g, (∀ x ∈ U i, R g x) ∧ ∀ x ∈ U i, ‖f x - g x‖ ≤ M

variable {U : ι → Set X} {M : ℝ}

private lemma fits_bdd [CompactSpace X] (h : RegularGauge R)
    (hc : ∀ x, ∃ i, U i ∈ 𝓝 x) (hf : Fits R U f M) :
    BddAbove (range fun x => ‖f x‖) := by
  suffices BddAbove ((fun x => ‖f x‖) '' univ) by simpa
  refine isCompact_univ.induction_on (by simp)
    (fun s t h h' => h'.mono (image_mono h)) ?_ ?_
  · intros; rw [image_union]; exact BddAbove.union ‹_› ‹_›
  intro x _
  obtain ⟨i,hi⟩ := hc x
  obtain ⟨g,hg,he⟩ := hf i
  obtain ⟨K,hK⟩ := h.bounded (hg _ (mem_of_mem_nhds hi))
  refine ⟨_, nhdsWithin_le_nhds (inter_mem hi hK), M + K, ?_⟩
  rintro _ ⟨y,⟨hy,hy'⟩,rfl⟩
  exact (norm_le_norm_sub_add (f y) (g y)).trans (add_le_add (he _ hy) hy')

private lemma limit {α : Type*} {l : Filter α} [l.NeBot] {f : α → X → ℂ}
    {F : X → ℂ} {m : α → ℝ} (h : RegularGauge R)
    (hc : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (hf : ∀ n, Fits R U (f n) (m n)) (hb : ∀ n x, ‖f n x‖ ≤ 1)
    (hm : Tendsto m l (𝓝 0)) (h₁ : ∀ n, m n ≤ 1)
    (hl : ∀ x, Tendsto (fun n => f n x) l (𝓝 (F x))) (x : X) :
    R F x ∧ (F x = 0 → ∀ y : α → X, Tendsto y l (𝓝 x) →
      Tendsto (fun n => f n (y n)) l (𝓝 0)) := by
  obtain ⟨p,C,hC,s,hs,hg⟩ := show ∃ p : X → ℂ, ∃ C : ℝ, 0 < C ∧ ∃ s ∈ 𝓝 x,
      ∀ y ∈ s, ‖p y‖ ≤ C ∧ 1 ≤ C * ‖p y‖ ∧ ∀ f, (R f y ↔ HolAt (p*f) y) by
    obtain ⟨p,C,hC,h⟩ := h x
    exact ⟨p,C,hC,_,h,fun _ h => h⟩
  obtain ⟨i,hi⟩ := hc x
  choose g hr he using fun n => hf n i
  have herr (y : α → X) (hy : ∀ᶠ n in l, y n ∈ U i) :
      Tendsto (fun n => f n (y n) - g n (y n)) l (𝓝 0) :=
    squeeze_zero_norm' (hy.mono fun n h => he n _ h) hm
  have hlim y (hy : y ∈ s ∩ U i) : Tendsto (fun n => g n y) l (𝓝 (F y)) := by
    simpa using (hl y).sub (herr (fun _ => y) (.of_forall fun _ => hy.2))
  obtain ⟨hhol,hd⟩ := montel (f := fun n => p * g n) (g := p * F)
    (C := C*(1+1)) (inter_mem hs hi)
    (fun n y hy => ((hg _ hy.1).2.2 _).mp (hr n y hy.2))
    (fun n y hy => by
      rw [Pi.mul_apply, norm_mul]
      have hnorm := norm_le_norm_sub_add (g n y) (f n y)
      rw [norm_sub_rev] at hnorm
      exact mul_le_mul (hg _ hy.1).1 (hnorm.trans (add_le_add
        ((he n y hy.2).trans (h₁ n)) (hb n y))) (norm_nonneg _) hC.le)
    (fun y hy => (hlim y hy).const_mul _)
  refine ⟨((hg x (mem_of_mem_nhds hs)).2.2 F).mpr hhol, ?_⟩
  intro hz y hy
  have hpd := hd y hy
  rw [Pi.mul_apply p F, hz, mul_zero] at hpd
  have hh : Tendsto (fun n => g n (y n)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => C*‖(p*g n) (y n)‖) ?_ ?_
    · filter_upwards [hy.eventually hs] with n hy
      rw [Pi.mul_apply, norm_mul, ← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) (hg _ hy).2.1
    · simpa using hpd.norm.const_mul C
  simpa using (herr y (hy.eventually hi)).add hh

private lemma converge {Y : Type*} [TopologicalSpace Y] {s : Set Y} (hs : IsCompact s)
    (l : Ultrafilter ℕ) (y : ℕ → Y) (hy : ∀ n, y n ∈ s) :
    ∃ b, Tendsto y (l : Filter ℕ) (𝓝 b) := by
  obtain ⟨b,_,hb⟩ := hs.ultrafilter_le_nhds (l.map y) (le_principal_iff.mpr
    (mem_map.mpr (Eventually.of_forall hy)))
  exact ⟨b,hb⟩

/-- Uniform norm estimate for a compact surface, bundle regularity R,
cover by interiors, and distinguished anchors at which to vanish. -/
lemma estimate [CompactSpace X] (h : RegularGauge R)
    (hc : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (s : Set X) (hz : ∀ f, (∀ x, R f x) → (∀ x ∈ s, f x = 0) → ∀ x, f x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → ℂ) (M : ℝ), Fits R U f M →
      (∀ x ∈ s, f x = 0) → ∀ x, ‖f x‖ ≤ C*M := by
  by_contra! hbad
  have step (n : ℕ) : ∃ f, Fits R U f (1/(n+1)) ∧ (∀ x ∈ s, f x = 0) ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ ∃ x, 1/2 ≤ ‖f x‖ := by
    obtain ⟨f,M,hf,hv,x,hx⟩ := hbad (n+1) (by positivity)
    have : Nonempty X := ⟨x⟩
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hM : 0 ≤ M := by
      obtain ⟨i,hi⟩ := hc x
      obtain ⟨g,_,he⟩ := hf i
      exact (norm_nonneg _).trans (he x (mem_of_mem_nhds hi))
    let D := ⨆ y, ‖f y‖
    have hb y : ‖f y‖ ≤ D := le_ciSup (h.fits_bdd hc hf) y
    have hD := hx.trans_le (hb x)
    have hd : 0 < D := lt_of_le_of_lt (mul_nonneg hn.le hM) hD
    let c : ℂ := (D:ℂ)⁻¹
    have hcn : ‖c‖ = D⁻¹ := by simp [c, abs_of_pos hd]
    refine ⟨c • f, ?_, fun y hy => by simp [hv y hy], ?_, ?_⟩
    · intro i
      obtain ⟨g,hr,he⟩ := hf i
      refine ⟨c • g, fun y hy => h.smul (hr _ hy) _, ?_⟩
      intro y hy
      rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, hcn,
        inv_mul_le_iff₀ hd, ← mul_div_assoc, mul_one, le_div_iff₀ hn, mul_comm]
      exact (mul_le_mul_of_nonneg_left (he _ hy) hn.le).trans hD.le
    · intro y
      rw [Pi.smul_apply, norm_smul, hcn, inv_mul_le_iff₀ hd, mul_one]
      exact hb y
    · obtain ⟨y,hy⟩ := exists_lt_of_lt_ciSup (half_lt_self hd)
      refine ⟨y, ?_⟩
      rw [Pi.smul_apply, norm_smul, hcn, le_inv_mul_iff₀ hd, ← mul_div_assoc, mul_one]
      exact hy.le
  choose f hf hv hb y hy using step
  let l := Ultrafilter.of (atTop (α := ℕ))
  obtain ⟨x,hx⟩ := converge isCompact_univ l y (by simp)
  choose F hl using fun z => converge (isCompact_closedBall (0:ℂ) 1) l (fun n => f n z)
    (fun n => by simpa using hb n z)
  have hlim := h.limit hc hf hb
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _))
    (fun n => (div_le_one (by positivity)).mpr (by simp)) hl
  have hv' z (h : z ∈ s) : F z = 0 := tendsto_nhds_unique (hl z) (by simp [hv _ z h])
  have hdiag := (hlim x).2 (hz F (fun z => (hlim z).1) hv' x) y hx
  have hcontra := ge_of_tendsto' hdiag.norm hy
  norm_num at hcontra

end RegularGauge

lemma hol_constant [CompactSpace X] [ConnectedSpace X] {f : X → ℂ}
    (hf : ∀ x, HolAt f x) (x y : X) : f x = f y := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.norm.continuousOn
  have ho : IsOpen {x | f x = f a} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨c,hz'⟩ := exists_chart z
    obtain ⟨w,hw,rfl⟩ : ∃ w ∈ c.source, c w = z := ⟨_, c.map_target hz', c.right_inv hz'⟩
    change f (c w) = f a at hz
    have hd := ((holAt_chart c hw).mp (hf _)).eventually_analyticAt
    have he := Complex.eventually_eq_of_isLocalMax_norm
      (hd.mono fun _ h => h.differentiableAt)
      (Eventually.of_forall fun v => by
        change ‖f (c v)‖ ≤ ‖f (c w)‖
        rw [hz]
        exact ha trivial)
    rw [← c.map_nhds_eq hw, mem_map]
    exact he.mono fun _ h => h.trans hz
  have hc' : IsClosed {x | f x = f a} := isClosed_eq hc continuous_const
  have he := IsClopen.eq_univ ⟨hc',ho⟩ ⟨a,rfl⟩
  have h z : f z = f a := show z ∈ {x | f x = f a} by rw [he]; trivial
  exact (h x).trans (h y).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
