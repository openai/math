module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Air.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Air.Studio

/-!
# Germs and means

Record every bounded observable at once. Apply the joint-support
argument and marginal calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Air
open Filter Topology Set MeasureTheory

/-- All bounded tests on triples. -/
structure Test where
  f : ℝ × Chair → ℝ
  k : ℝ
  bound : ∀ i, |f i| ≤ k

/-- Compact space of records. Use its Borel σ-algebra (not a product
of σ-algebras) for Radon measures. -/
structure Album (c : TimeCell) where
  label : closure c.set
  data (o : Test) : Icc (-o.k) o.k

namespace Album

def equiv (c : TimeCell) :
    Album c ≃ (closure c.set) × ((o : Test) → Icc (-o.k) o.k) :=
  ⟨fun a => (a.label,a.data),fun b => ⟨b.1,b.2⟩,fun _ => rfl,fun _ => rfl⟩

instance (c : TimeCell) : TopologicalSpace (Album c) := (equiv c).topologicalSpace
instance (c : TimeCell) : T2Space (Album c) := (equiv c).homeomorph.symm.t2Space
instance (c : TimeCell) : MeasurableSpace (Album c) := borel _
instance (c : TimeCell) : BorelSpace (Album c) := ⟨rfl⟩
instance (c : TimeCell) : CompactSpace (Album c) :=
  haveI := isCompact_iff_compactSpace.mp c.isCompact_closure_set
  (equiv c).homeomorph.symm.compactSpace

variable (c : TimeCell)

def labelMap : C(Album c, TimeAxis) :=
  ⟨fun a => a.label, (equiv c).homeomorph.continuous.fst.subtype_val⟩

def track (o : Test) : C(Album c, ℝ) :=
  ⟨fun a => a.data o,
    ((continuous_apply o).comp (equiv c).homeomorph.continuous.snd).subtype_val⟩

/-- Continuous functions of the label and finitely many test values. -/
def cylinders : Subalgebra ℝ C(Album c, ℝ) := by
  classical
  exact
    { carrier := {f | ∃ s : Finset Test, ∀ a b, labelMap c a = labelMap c b →
        (∀ o ∈ s, track c o a = track c o b) → f a = f b}
      add_mem' := fun ⟨s,h⟩ ⟨t,g⟩ =>
        ⟨s ∪ t,fun a b e w => congrArg₂ (· + ·)
          (h a b e (fun o ho => w o (Finset.mem_union_left t ho)))
          (g a b e (fun o ho => w o (Finset.mem_union_right s ho)))⟩
      mul_mem' := fun ⟨s,h⟩ ⟨t,g⟩ =>
        ⟨s ∪ t,fun a b e w => congrArg₂ (· * ·)
          (h a b e (fun o ho => w o (Finset.mem_union_left t ho)))
          (g a b e (fun o ho => w o (Finset.mem_union_right s ho)))⟩
      algebraMap_mem' := fun _ => ⟨∅,fun _ _ _ _ => rfl⟩ }

lemma clip (f) (hf : f ∈ cylinders c) : f ⊔ 0 ∈ cylinders c :=
  let ⟨s,h⟩ := hf
  ⟨s,fun a b e w => congrArg (· ⊔ 0) (h a b e w)⟩

lemma label_mem (f : C(TimeAxis, ℝ)) : f.comp (labelMap c) ∈ cylinders c :=
  ⟨∅,fun _ _ h _ => congrArg f h⟩

lemma track_mem (o : Test) : track c o ∈ cylinders c :=
  ⟨{o},fun _ _ _ h => h _ (Finset.mem_singleton_self _)⟩

lemma sep : (cylinders c).SeparatesPoints := by
  intro a b h
  by_cases e : labelMap c a = labelMap c b
  · have : ∃ o, track c o a ≠ track c o b := by
      by_contra! g
      exact h ((equiv c).injective (Prod.ext (Subtype.ext e) (funext fun o => Subtype.ext (g o))))
    obtain ⟨o,h₀⟩ := this
    exact ⟨_,⟨_,track_mem c o,rfl⟩,h₀⟩
  · obtain ⟨f,h₀,h₁,-⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr e)
    refine ⟨_,⟨_,label_mem c f,rfl⟩,?_⟩
    change f (labelMap c a) ≠ f (labelMap c b)
    rw [h₀ rfl,h₁ rfl]
    exact zero_ne_one

open Classical in
def record (i : ℝ × Chair) : Album c where
  data o := ⟨o.f i,abs_le.mp (o.bound i)⟩
  label := if h : i.2.θ i.1 ∈ c.set then ⟨_,subset_closure h⟩
    else ⟨_,subset_closure c.center_mem⟩

lemma record_label (i : ℝ × Chair) (h : i.2 ∈ c.sectors i.1) :
    labelMap c (record c i) = i.2.θ i.1 := by
  change (record c i).label.1 = _
  simp [record,(c.mem_sectors _ _).mp h]

end Album
open Album

def Law (c : TimeCell) (ω : Ultrafilter ℝ) (μ : Measure (Album c)) : Prop :=
  Joint (cylinders c) (record c) ω c.sectors Chair.σ μ

lemma exists_law (c : TimeCell) (ω : Ultrafilter ℝ) (hω : ω.toFilter ≤ atTop) :
    ∃ μ, Law c ω μ :=
  exists_joint _ (sep c) (clip c) _ _ _ _ (fun i => i.σ_pos.le)
    _ ((sectors_chebotarev c).mono_left hω)

variable {c : TimeCell} {ω : Ultrafilter ℝ} {μ : Measure (Album c)}

private lemma viaLabel (h : Law c ω μ) (f : C(TimeAxis, ℝ)) :
    Tendsto (fun n => ∑ s ∈ c.sectors n, s.σ * f (s.θ n)) ω.toFilter
      (𝓝 (∫ a, f (labelMap c a) ∂μ)) := by
  refine (h.tendsto _ (label_mem c f)).congr fun n =>
    Finset.sum_congr rfl fun s hs => ?_
  rw [ContinuousMap.comp_apply,record_label c (n,s) hs]

private lemma lawMap (h : Law c ω μ) (hω : ω.toFilter ≤ atTop)
    (f : TimeAxis → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂μ.map (labelMap c)) = ∫ x in c.set, f x := by
  rw [integral_map (labelMap c).continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  exact tendsto_nhds_unique ((distribute c f hf).mono_left hω)
    (viaLabel h ⟨f,hf⟩) |>.symm

/-- Marginal with no loss, including the cell cutoff in the sample. -/
lemma Law.marginal (h : Law c ω μ) (hω : ω.toFilter ≤ atTop) :
    μ.map (labelMap c) = volume.restrict c.set := by
  have := h.regular
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f => lawMap h hω f f.continuous

lemma Law.germ (h : Law c ω μ) (hω : ω.toFilter ≤ atTop)
    {a : Album c} (ha : a ∈ μ.support) :
    ∃ G : Germ, G.θ = labelMap c a ∧ G.ω = ω ∧
      ∀ o : Test, Tendsto o.f G.ultra.toFilter (𝓝 (track c o a)) := by
  obtain ⟨u,e,mem,t,avoid⟩ := h.lift ha
  refine ⟨⟨u,?_,_,?_,?_⟩,rfl,e,fun o => ((track c o).continuous.tendsto a).comp t⟩
  · exact show (u.map Prod.fst).toFilter ≤ atTop by rwa [e]
  · refine (((labelMap c).continuous.tendsto a).comp t).congr' ?_
    exact mem.mono (record_label c)
  · rwa [e]

lemma exists_germ (θ : TimeAxis) (ω : Ultrafilter ℝ) (hω : ω.toFilter ≤ atTop) :
    ∃ G : Germ, G.θ = θ ∧ G.ω = ω := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  let c : TimeCell := ⟨F,F.res θ.g,θ.t-1,θ.t+1,by linarith⟩
  obtain ⟨μ,h⟩ := exists_law c ω hω
  have θs : θ ∈ (μ.map (labelMap c)).support := by
    rw [h.marginal hω]
    refine Measure.interior_inter_support ⟨(c.mem_interior_set θ).mpr
      ⟨⟨sub_lt_self _ zero_lt_one,lt_add_one _⟩,rfl⟩,?_⟩
    rw [Measure.support_eq_univ]
    trivial
  obtain ⟨a,ha,e⟩ := h.marginal_support (labelMap c).continuous θs
  obtain ⟨G,t,u,-⟩ := h.germ hω ha
  exact ⟨G,t.trans e,u⟩

lemma Law.mean_ge (h : Law c ω μ) (hω : ω.toFilter ≤ atTop) (o : Test)
    (z : TimeAxis → ℝ) (hz : IntegrableOn z c.set)
    (bound : ∀ G : Germ, G.ω = ω → G.θ ∈ c.set →
      ∃ x, Tendsto o.f G.ultra.toFilter (𝓝 x) ∧ z G.θ ≤ x) :
    (∫ x in c.set, z x) ≤ ∫ a, track c o a ∂μ := by
  have := h.regular
  have m := (labelMap c).continuous.measurable
  have i : Integrable z (μ.map (labelMap c)) := by rwa [h.marginal hω]
  rw [← h.marginal hω,integral_map m.aemeasurable i.aestronglyMeasurable]
  refine integral_mono_ae (i.comp_measurable m)
    ((track c o).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  have ae : ∀ᵐ x ∂μ.map (labelMap c), x ∈ c.set := by
    rw [h.marginal hω]
    exact ae_restrict_mem c.measurableSet_set
  filter_upwards [h.support,ae_of_ae_map m.aemeasurable ae] with a ha ha'
  obtain ⟨G,e,u,t⟩ := h.germ hω ha
  obtain ⟨x,lim,b⟩ := bound G u (e.symm ▸ ha')
  rwa [tendsto_nhds_unique lim (t o),e] at b

lemma mean_ge (c : TimeCell) (ω : Ultrafilter ℝ) (hω : ω.toFilter ≤ atTop)
    (f : ℝ × Chair → ℝ) (hf : ∃ K, ∀ i, |f i| ≤ K)
    (z : TimeAxis → ℝ) (hz : IntegrableOn z c.set)
    (h : ∀ G : Germ, G.ω = ω → G.θ ∈ c.set →
      ∃ x, Tendsto f G.ultra.toFilter (𝓝 x) ∧ z G.θ ≤ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in ω.toFilter,
      (∫ x in c.set, z x) ≤ (∑ s ∈ c.sectors n, s.σ * f (n,s)) + ε := by
  obtain ⟨μ,hμ⟩ := exists_law c ω hω
  obtain ⟨K,hK⟩ := hf
  let o : Test := ⟨f,K,hK⟩
  have t : Tendsto (fun n => ∑ s ∈ c.sectors n, s.σ * f (n,s)) ω.toFilter
      (𝓝 (∫ a, track c o a ∂μ)) := hμ.tendsto _ (track_mem c o)
  filter_upwards [t.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn
  exact (hμ.mean_ge hω o z hz h).trans (sub_le_iff_le_add.mp hn.le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Air
