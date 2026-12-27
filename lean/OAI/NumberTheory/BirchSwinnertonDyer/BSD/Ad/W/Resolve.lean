module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Insert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Pincer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Graph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Reflect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirLSC

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Hilbert

/-!
# Sampling theorem and reflection identity

First prove scalar sampling by uniform convergence of the paints
(killing again). Then all hypotheses of the reflection theorem
are discharged via the graph formula, swap, and insertion.
In particular every nice map on a closed surface has finite energy,
the sampling limit holds, and gauge locality follows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace W

variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]

/-- Upper uniform approximation. -/
lemma paint_upper {g : S → ℝ} (h : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in feed S, ∀ z, s.H.paint (g ∘ s.center) z < g z + ε := by
  have he := half_pos hε
  obtain ⟨δ,hδ,hg⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h) _ he
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp (isCompact_range h).isBounded
  apply feed_shape
  filter_upwards [kill S (half_pos hδ) D,
    (tiny_pow 3).eventually (gt_mem_nhds (half_pos hδ)),
    (tiny_pow 10).eventually (gt_mem_nhds he)] with a hk ha ha' s hs z
  have hb : s.H.paint (g ∘ s.center) ≤ fun _ => g z + ε/2 + D := by
    rw [← s.H.paint_const]
    apply s.H.paint_mono
    intro i
    have hi := hD (mem_range_self (s.center i)) (mem_range_self z)
    rw [Real.dist_eq,abs_le] at hi
    dsimp
    linarith
  refine (hk s hs z _ _ (s.H.paint_continuous _).continuousOn ?_ (fun p _ => hb p)).trans_lt
    (by linarith)
  intro p hp hhi
  have hf : p ∈ s.H.free := by
    apply s.H.mem_free.mpr
    intro i hi
    rw [s.H.paint_disk _ i hi,Function.comp_apply] at hhi
    have hm := hs.ball i hi
    rw [mem_closedBall,dist_comm] at hm
    have hh := hg ((dist_triangle (s.center i) p z).trans_lt
      (by linarith [mem_closedBall.mp hp]))
    rw [Real.dist_eq,abs_lt] at hh
    linarith
  exact ⟨hf,(s.H.paint_harm _ p hf).1⟩

lemma paint_sample {g : S → ℝ} (h : Continuous g) :
    TendstoUniformly (fun s => s.H.paint (g ∘ s.center)) g (feed S) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [paint_upper h hε, paint_upper h.neg hε] with s hu hl z
  have hl' : s.H.paint (-(g ∘ s.center)) z < -g z + ε := hl z
  rw [s.H.paint_neg,Pi.neg_apply] at hl'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hu z]

lemma scalar_limit [MeasurableSpace S] [BorelSpace S]
    {g : S → ℝ} (h : ∀ z, NiceAt g z) :
    Tendsto (fun s => s.H.P (g ∘ s.center)) (feed S)
      (𝓝 (((dir ℝ).mass g).real univ)) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    rcases lt_or_ge c 0 with hc0|hc0
    · exact .of_forall fun s => hc0.trans_le (s.H.P_nonneg _)
    rw [measureReal_def,← ENNReal.ofReal_lt_iff_lt_toReal hc0 (dir_finite h).ne] at hc
    have hl := dir_lsc isOpen_univ (fun _ _ => h _)
      (hc:=tendstoLocallyUniformlyOn_univ.mpr
        (paint_sample (continuous_of_nice h)).tendstoLocallyUniformly)
      (Eventually.of_forall fun s _ _ => s.H.paint_nice _ _)
    filter_upwards [eventually_lt_of_lt_liminf (hc.trans_le hl)] with s hs
    rw [s.H.P_eq_dir]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hc0 (dir_finite (s.H.paint_nice _)).ne).mp hs
  · intro c hc
    filter_upwards [feed_error h 100 (by norm_num) (sub_pos.mpr hc)]
    rintro s ⟨hr,b,he,hb⟩
    have hle : 2 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    refine (s.H.P_estimate (hr.mono hle) _ b h
      (fun i z hz => hb i z (hz.trans hle))).trans_lt ?_
    rw [finsum_eq_sum_of_fintype]
    exact lt_sub_iff_add_lt'.mp he

namespace Reflect

def graphBase : Base where
  pair s := (graph s.H).comp
    ({ toFun := fun g i k => g (s.center i) (s.center k)
       map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : (Torus → Torus → ℝ) →ₗ[ℝ] _)

lemma graphBase_p (s : Sample Torus) (g : Torus → ℝ) :
    graphBase.p s g = s.H.P (g ∘ s.center) :=
  graph_sq s.H (g ∘ s.center)

lemma graphBase_pair (s) (g) :
    graphBase.pair s g = graph s.H (fun i k => g (s.center i) (s.center k)) := rfl

def graphBench : Bench where
  toBase := graphBase
  flat s z b D hb := by
    rw [Sample.cost,graphBase_pair]
    refine (hb.flat.j_eq _ (fun _ => mem_range_self _)).trans ?_
    simp only [hb.dist_eq]
  swap s x y x' y' g L _ hd he := by
    rw [graphBase_p,graphBase_p]
    exact j_swap_wave s.H _ _ _ _ (g ∘ s.center) L (fun _ => hd _) (fun _ => he _)
  cover a k g := by
    rw [graphBase_p,graphBase_p,tray_center,tray_center]
    exact P_cover (grid a _) (grid a k) dbl (down k) 4 hol_dbl (dbl_free ..)
      ⟨_,zero_lt_one,fun i z _ => dbl_hole ..⟩ (down_mult k) (fun i => g i)
  tendsto h := by
    simp_rw [graphBase_p]
    exact scalar_limit h

end Reflect

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

theorem resolved [MeasurableSpace S] [BorelSpace S]
    {f : S → X} (hf : ∀ z, NiceAt f z) : Resolved f :=
  resolve Reflect.graphBench (fun h => lower h) hf

lemma finite {f : S → X} (hf : ∀ z, NiceAt f z) : FiniteEnergy f := by
  borelize S
  exact (resolved hf).finite

lemma cost_limit {f : S → X} (hf : ∀ z, NiceAt f z) :
    Tendsto (fun s => s.cost f) (feed S) (𝓝 (energy f)) :=
  (lower hf).tendsto hf (finite hf)

variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {f g : S → X}

lemma Alter.energy {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
    {p : Patch S T} {K} {F G : T → Y}
    (h : Alter p K f g F G)
    (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    (hF : ∀ z, NiceAt F z) (hG : ∀ z, NiceAt G z) :
    energy g - energy f = energy G - energy F :=
  (h.resolve hg (lower hg) (cost_limit hf) (cost_limit hF) (cost_limit hG)).2

lemma energy_stationary (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    {K : Set S} (hK : IsCompact K) (hw : On f K) (he : EqOn f g Kᶜ) :
    energy f ≤ energy g := by
  by_contra! h
  obtain ⟨ε,hε,h₁⟩ := exists_between (sub_pos.mpr h)
  obtain ⟨_,⟨s,hs⟩,ha,hb⟩ := ((Mesh.exists_thin S).and
    ((stationary hf (continuous_of_nice hg) hK hw he hε).and
      (feed_thin (((cost_limit hf).sub (cost_limit hg)).eventually (lt_mem_nhds h₁))))).exists
  linarith [ha s hs, hb s hs]

namespace Impl

noncomputable def sample (S : Type) [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S] :
    ℕ → Sample S :=
  feed_seq.choose

lemma sample_tendsto (hf : ∀ z, NiceAt f z) :
    Tendsto (fun n => j (sample S n).H (f ∘ (sample S n).center))
      atTop (𝓝 (energy f)) :=
  (cost_limit hf).comp feed_seq.choose_spec

lemma Certifies.le {d} (h : Certifies f d) (hf : ∀ z, NiceAt f z) :
    d ≤ energy f :=
  (finite hf).bound h

lemma energy_lsc {A : Type*} {l : Filter A} {F : A → S → X}
    (hF : ∀ᶠ a in l, ∀ z, NiceAt (F a) z)
    (_hf : ∀ z, NiceAt f z) (h : TendstoUniformly F f l)
    {d : ℝ} (hd : d < energy f) :
    ∀ᶠ a in l, d < energy (F a) :=
  FiniteEnergy.lsc (hF.mono fun _ h => finite h) h hd

lemma energy_gauge {f₀ f₁ : S → X} {F₀ F₁ : S → Y}
    (hf₀ : ∀ z, NiceAt f₀ z) (hf₁ : ∀ z, NiceAt f₁ z)
    (hF₀ : ∀ z, NiceAt F₀ z) (hF₁ : ∀ z, NiceAt F₁ z)
    {K : Set S} (hK : IsClosed K) (hf : EqOn f₀ f₁ Kᶜ) (hF : EqOn F₀ F₁ Kᶜ)
    (hg : ∀ z ∈ K, ∃ u ∈ 𝓝 z, ∃ g, GaugeOn g u ∧
      (∀ w ∈ u, g w (f₀ w) = F₀ w) ∧ (∀ w ∈ u, g w (f₁ w) = F₁ w)) :
    energy f₁ - energy f₀ = energy F₁ - energy F₀ :=
  Alter.energy (p:=Patch.refl S)
    ⟨hK.isCompact,subset_univ _,continuous_of_nice hf₀,continuous_of_nice hf₁,
      continuous_of_nice hF₀,continuous_of_nice hF₁,hf,
      (fun _ hz => hF (fun hw => hz ⟨_,hw,rfl⟩)),hg⟩
    hf₀ hf₁ hF₀ hF₁

end Impl
end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
