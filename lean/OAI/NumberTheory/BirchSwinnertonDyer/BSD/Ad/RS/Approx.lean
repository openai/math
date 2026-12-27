module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.Filling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Compare

/-! # Cutoff approximation by closed fields
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

lemma LipBdd.lipAt {M N : Type*} [MetricSpace M] [MetricSpace N] {p : M → N}
    (hp : LipBdd p) (x : M) : LipAt p x := by
  obtain ⟨_,h⟩ := hp (ball x 1) isBounded_ball
  exact h.lipAt (ball_mem_nhds _ one_pos)

namespace Arena

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  {a : Arena R Γ} {K : Subgroup Γ}

variable {M N : Type*} [MetricSpace M] [MetricSpace N] {L : ℝ≥0}

structure Trace (a : Arena R Γ) (K : Subgroup Γ) (F : ℕ → R → M) : Prop where
  nice : ∀ n x, NiceAt (F n) x
  bound : Bornology.IsBounded (range (Function.uncurry F))
  tight : Tendsto (fun n ↦ (dir M).mass (F n) (a.fundK K ∩ a.T n)) atTop (𝓝 0)


variable [K.FiniteIndex] [T2Space R] [Countable Γ]

namespace Trace

variable {F : ℕ → R → M} {G : ℕ → R → N}

protected lemma prodMk (hF : a.Trace K F) (hG : a.Trace K G) :
    a.Trace K (fun n x ↦ (F n x,G n x)) where
  nice n x := (hF.nice n x).prodMk (hG.nice n x)
  bound := (hF.bound.prod hG.bound).subset
    (range_subset_iff.mpr fun x ↦ ⟨mem_range_self x,mem_range_self x⟩)
  tight := by
    have h := hF.tight.add hG.tight
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ zero_le) (fun n ↦ dir_mass_prod_le (hF.nice n) (hG.nice n)
        ((a.measurable_fundK K).inter (a.open_T n).measurableSet))

lemma post_bdd (hF : a.Trace K F) {p : M → N} (hp : LipBdd p) :
    a.Trace K (fun n ↦ p ∘ F n) := by
  obtain ⟨L,hL⟩ := hp _ hF.bound
  refine ⟨fun n x ↦ (hp.lipAt _).comp_nice (hF.nice n x),
    bounded_of_dist_le hF.bound (fun x y ↦ hL.dist_le_mul _ (mem_range_self x) _ (mem_range_self y)),
    ?_⟩
  have h := ENNReal.Tendsto.const_mul hF.tight (a:=(L:ℝ≥0∞)^2) (Or.inr (by simp))
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) (fun n ↦ dir_le
      ((a.measurable_fundK K).inter (a.open_T n).measurableSet) (fun x _ ↦ hF.nice n x)
      (fun x _ y _ ↦ hL.dist_le_mul _ (mem_range_self (n,x)) _ (mem_range_self (n,y))))

end Trace


omit [SecondCountableTopology R] in
lemma tendsto_measure_T {μ : Measure R} (hf : μ (a.fundK K) < ∞) :
    Tendsto (fun n ↦ μ (a.fundK K ∩ a.T n)) atTop (𝓝 0) := by
  have he : (⋂ n, a.fundK K ∩ a.T n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n,hn⟩ := (a.tendsto_H.eventually (eventually_ge_atTop (a.height x))).exists
    exact ((a.mem_T n x).mp (mem_iInter.mp hx n).2).not_ge hn
  rw [← measure_empty (μ:=μ), ← he]
  refine tendsto_measure_iInter_atTop (fun n ↦ ((a.measurable_fundK K).inter
    (a.open_T n).measurableSet).nullMeasurableSet) ?_
    ⟨0, ((measure_mono inter_subset_left).trans_lt hf).ne⟩
  exact fun i j hij ↦ inter_subset_inter_right _ (a.antitone_tail (by unfold H; gcongr))

lemma trace_cutoff : a.Trace K a.cutoff :=
  ⟨a.nice_cutoff, isCompact_Icc.isBounded.subset (range_subset_iff.mpr fun _ ↦ clip_mem _), a.cutoff_tendsto _⟩

variable [K.Normal]
  {f : R → M} {g : R → N}

lemma Reg.trace (hf : a.Reg f) (hK : IsPeriod K f) : a.Trace K (fun _ ↦ f) :=
  ⟨fun _ ↦ hf.nice, hf.bound.subset (range_subset_iff.mpr fun x ↦ mem_range_self x.2),
    tendsto_measure_T (hf.finite_fundK hK)⟩

namespace Filling

/-- Cutoff approximation. The field on the filling agrees with the given
regular field below the n-th tail; on that tail its Dirichlet mass tends to zero.
Stable under finite tupling and Lipschitz-on-bounded-sets operations. -/
structure Approx (c : a.Filling K) (f : R → M) (F : ℕ → c.X → M) : Prop where
  reg : a.Reg f
  per : IsPeriod K f
  nice : ∀ n y, NiceAt (F n) y
  agree : ∀ n x, x ∉ a.T n → F n ∘ c.proj =ᶠ[𝓝 x] f
  trace : a.Trace K (fun n ↦ F n ∘ c.proj)

namespace Approx
variable {c : a.Filling K}
  {F : ℕ → c.X → M} {G : ℕ → c.X → N}

lemma const (o : M) : c.Approx (fun _ ↦ o) (fun _ _ ↦ o) :=
  ⟨.const o, fun _ _ _ ↦ rfl, fun _ _ ↦ niceAt_const, fun _ _ _ ↦ .rfl,
    (Reg.const o).trace (fun _ _ _ ↦ rfl)⟩

protected lemma prodMk (hf : c.Approx f F) (hg : c.Approx g G) :
    c.Approx (fun x ↦ (f x, g x)) (fun n y ↦ (F n y, G n y)) where
  reg := hf.reg.prodMk hg.reg
  per := hf.per.prodMk hg.per
  nice n y := (hf.nice n y).prodMk (hg.nice n y)
  agree n x hx := (hf.agree n x hx).prodMk (hg.agree n x hx)
  trace := hf.trace.prodMk hg.trace

lemma post_bdd (hf : c.Approx f F) {p : M → N} (hp : LipBdd p) :
    c.Approx (p ∘ f) (fun n ↦ p ∘ F n) where
  reg := hf.reg.post_bdd hp
  per := hf.per.comp p
  nice n y := (hp.lipAt _).comp_nice (hf.nice n y)
  agree n x hx := (hf.agree n x hx).fun_comp p
  trace := hf.trace.post_bdd hp

lemma post (hf : c.Approx f F) {p : M → N} (hp : LipschitzWith L p) :
    c.Approx (p ∘ f) (fun n ↦ p ∘ F n) :=
  hf.post_bdd (lipBdd hp)

variable {g : R → M} {G : ℕ → c.X → M}

protected lemma dist (hf : c.Approx f F) (hg : c.Approx g G) :
    c.Approx (fun x ↦ dist (f x) (g x)) (fun n y ↦ dist (F n y) (G n y)) :=
  (hf.prodMk hg).post LipschitzWith.dist

protected lemma mix [Busemann M] (hf : c.Approx f F) (hg : c.Approx g G)
    {t : R → ℝ} {B : ℕ → c.X → ℝ} (ht : c.Approx t B) :
    c.Approx (fun x ↦ mix (t x) (f x) (g x)) (fun n y ↦ mix (B n y) (F n y) (G n y)) :=
  (ht.prodMk (hf.prodMk hg)).post_bdd mix_lipBdd

lemma pi [Nonempty R] {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {f : ∀ i, R → X i} {F : ∀ i, ℕ → c.X → X i}
    (hf : ∀ i, c.Approx (f i) (F i)) :
    c.Approx (fun x i ↦ f i x) (fun n y i ↦ F i n y) := by
  classical
  let p := fun (s : Finset ι) (t : ∀ i, X i) i ↦
    if i ∈ s then t i else f i (Classical.arbitrary R)
  suffices h : ∀ s, c.Approx (fun x ↦ p s (fun i ↦ f i x)) (fun n y ↦ p s (fun i ↦ F i n y)) by
    simpa [p] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [p,Finset.notMem_empty,↓reduceIte]; exact const _
  | @insert i s hi ih =>
    have e (t) : p (insert i s) t = Function.update (p s t) i (t i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [p]
      · simp [p,hj]
    simp_rw [e]
    exact (ih.prodMk (hf i)).post (lip_update i)

end Approx

variable (c : a.Filling K) [Busemann M]

lemma exists_approx_cut (hf : a.Reg f) (hK : IsPeriod K f) (o : M) :
    ∃ F, c.Approx f F ∧ ∀ n x, F n (c.proj x) = mix (a.cutoff n x) (f x) o := by
  let u n x := mix (a.cutoff n x) (f x) o
  have ht : a.Trace K u :=
    (trace_cutoff.prodMk ((hf.trace hK).prodMk ((Reg.const o).trace (fun _ _ _ ↦ rfl)))).post_bdd mix_lipBdd
  have hp n : IsPeriod K (u n) := by
    intro g hg x
    unfold u
    rw [hK g hg,a.period_cutoff n K g hg]
  have he n : ∃ F : c.X → M, (∀ y, NiceAt F y) ∧ F ∘ c.proj = u n := by
    obtain ⟨h,hh⟩ := a.cutoff_one n
    exact c.extend (ht.nice n) (hp n) (h:=h) (o:=o) fun x hx ↦ by simp [u,hh x hx]
  choose F hF he using he
  refine ⟨F,⟨hf,hK,hF,?_,by simpa only [he]⟩,fun n ↦ congrFun (he n)⟩
  intro n x hx
  rw [he]
  filter_upwards [a.cutoff_zero hx] with y hy
  simp [u,hy]

lemma exists_approx [Nonempty R] (hf : a.Reg f) (hK : IsPeriod K f) :
    ∃ F, c.Approx f F :=
  (c.exists_approx_cut hf hK (f (Classical.arbitrary R))).imp fun _ ↦ And.left

end Filling

namespace Filling.Approx

variable {c : a.Filling K} {F : ℕ → c.X → M}

lemma tendsto_mass (hf : c.Approx f F) {ν : ℕ → Measure R} {μ : Measure R}
    (hm : μ (a.fundK K) < ∞)
    (he : ∀ n, ν n (a.fundK K \ a.T n) = μ (a.fundK K \ a.T n))
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hb : ∀ n, ν n (a.fundK K ∩ a.T n) ≤
      C * (dir M).mass (F n ∘ c.proj) (a.fundK K ∩ a.T n)) :
    Tendsto (fun n ↦ ν n (a.fundK K)) atTop (𝓝 (μ (a.fundK K))) := by
  have ht : Tendsto (fun n ↦ ν n (a.fundK K ∩ a.T n)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hf.trace.tight (Or.inr hC)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) hb
  have h := ht.add (ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_measure_T hm) (Or.inl hm.ne))
  rw [tsub_zero,zero_add] at h
  apply h.congr
  intro n
  conv_rhs => rw [← measure_inter_add_sdiff _ (a.open_T n).measurableSet, he]
  rw [← measure_sdiff inter_subset_left
    ((a.measurable_fundK K).inter (a.open_T n).measurableSet).nullMeasurableSet
    (((measure_mono inter_subset_left).trans_lt hm).ne)]
  simp

lemma tendsto_energy (hf : c.Approx f F) (d : Charge M) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hb : ∀ (X : Type) [TopologicalSpace X] [Surface X] [MeasurableSpace X]
      [BorelSpace X] [SecondCountableTopology X] (g : X → M) (s : Set X),
      d.mass g s ≤ C * (dir M).mass g s) :
    Tendsto (fun n ↦ (d.mass (F n)).real univ) atTop (𝓝 (a.energy d f * K.index)) := by
  have hm := (hb R f (a.fundK K)).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) (hf.reg.finite_fundK hf.per))
  have ht := hf.tendsto_mass (ν:=fun n ↦ d.mass (F n ∘ c.proj)) hm
    (fun n ↦ d.congr ((a.measurable_fundK K).diff (a.open_T n).measurableSet)
      (fun x hx ↦ hf.agree n x hx.2)) hC (fun n ↦ hb ..)
  have hn n : NullSingletonClass (d.mass (F n)) :=
    ⟨fun y ↦ nonpos_iff_eq_zero.mp ((hb ..).trans (by simp))⟩
  simp_rw [c.mass_fundK d] at ht
  rw [← a.total_mul_index (hf.per.mass a d)] at ht hm
  simpa [energy, measureReal_def, Function.comp_def, ENNReal.toReal_mul] using
    (ENNReal.tendsto_toReal hm.ne).comp ht

lemma tendsto_dir (hf : c.Approx f F) :
    Tendsto (fun n ↦ ((dir M).mass (F n)).real univ) atTop
      (𝓝 (a.energy (dir M) f * K.index)) :=
  hf.tendsto_energy _ (C:=1) (by simp) (by simp)

end Filling.Approx

structure Level (a : Arena R Γ) where
  K : Subgroup Γ
  [normal : K.Normal]
  [finite : K.FiniteIndex]
  c : a.Filling K

attribute [instance] Level.normal Level.finite

omit [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] [Countable Γ] in
lemma exists_level [ConnectedSpace R] {V : Type*} {u : R → V} (a : Arena R Γ)
    (h : FinPeriod Γ u) : ∃ d : a.Level, IsPeriod d.K u := by
  obtain ⟨K,_,_,h⟩ := h
  obtain ⟨c⟩ := a.exists_filling K
  exact ⟨⟨K,c⟩,h⟩

namespace Reg

variable [ConnectedSpace R] [Busemann M] [Busemann N]

lemma approx (hf : a.Reg f) : ∃ d : a.Level, ∃ F, d.c.Approx f F := by
  obtain ⟨d,h⟩ := a.exists_level hf.per
  exact ⟨d,d.c.exists_approx hf h⟩

lemma approx₂ (hf : a.Reg f) (hg : a.Reg g) :
    ∃ d : a.Level, ∃ F G, d.c.Approx f F ∧ d.c.Approx g G := by
  obtain ⟨d,h⟩ := a.exists_level (hf.per.prodMk hg.per)
  obtain ⟨_,hF⟩ := d.c.exists_approx hf (h.comp Prod.fst)
  obtain ⟨_,hG⟩ := d.c.exists_approx hg (h.comp Prod.snd)
  exact ⟨_,_,_,hF,hG⟩

lemma approx₃ (hf : a.Reg f) (hg : a.Reg g) {P : Type*} [MetricSpace P] [Busemann P]
    {u : R → P} (hu : a.Reg u) :
    ∃ d : a.Level, ∃ F G U, d.c.Approx f F ∧ d.c.Approx g G ∧ d.c.Approx u U := by
  obtain ⟨d,h⟩ := a.exists_level (hf.per.prodMk (hg.per.prodMk hu.per))
  obtain ⟨_,hF⟩ := d.c.exists_approx hf (h.comp Prod.fst)
  obtain ⟨_,hG⟩ := d.c.exists_approx hg (h.comp fun x ↦ x.2.1)
  obtain ⟨_,hU⟩ := d.c.exists_approx hu (h.comp fun x ↦ x.2.2)
  exact ⟨_,_,_,_,hF,hG,hU⟩

lemma approx_pi {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, Busemann (X i)] {f : ∀ i, R → X i} (hf : ∀ i, a.Reg (f i)) :
    ∃ d : a.Level, ∃ F : ∀ i, ℕ → d.c.X → X i, ∀ i, d.c.Approx (f i) (F i) := by
  obtain ⟨d,h⟩ := a.exists_level (FinPeriod.pi (fun i ↦ (hf i).per))
  choose F hF using fun i ↦ d.c.exists_approx (hf i) (h.comp (fun x ↦ x i))
  exact ⟨d,F,hF⟩

end Reg
end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
