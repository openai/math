module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Calculus

/-! # Dirichlet pairing of scalar fields; integration by parts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real


open Complex (I)
open scoped Laplacian ContDiff

section

variable {K : Set ℂ} {f g : ℂ → ℝ}

lemma integral_Dv (v) (hk : IsCompact K) (hf : ∀ z ∈ K, LipAt f z)
    (he : ∀ z ∈ frontier K, f =ᶠ[𝓝 z] 0) :
    IntegrableOn (Dv v f) K ∧ ∫ z in K, Dv v f z = 0 := by
  let g := K.indicator f
  have hin (z) (hz : z ∈ K) : g =ᶠ[𝓝 z] f := by
    by_cases hz' : z ∈ interior K
    · filter_upwards [mem_interior_iff_mem_nhds.mp hz'] with w hw using indicator_of_mem hw _
    · filter_upwards [he z ⟨subset_closure hz,hz'⟩] with w hw
      by_cases h : w ∈ K
      · exact indicator_of_mem h _
      · exact (indicator_of_notMem h _).trans hw.symm
  have hout (z) (hz : z ∉ K) : g z = 0 := indicator_of_notMem hz _
  obtain ⟨C,hC⟩ := lipschitz_compact hk (f:=g) (fun z hz ↦ (hf z hz).congr (hin z hz).symm)
  have hg : LipschitzWith C g := by
    have hl (x y : ℂ) (hy : y ∉ K) : dist (g x) (g y) ≤ C * dist x y := by
      by_cases hx : x ∈ K
      · obtain ⟨z,hz,h1,h2⟩ := isPreconnected_closed_iff.mp
          (convex_closedBall x (dist x y)).isPreconnected K (closure Kᶜ)
          hk.isClosed isClosed_closure
          (fun z _ ↦ (em (z ∈ K)).imp_right (fun h ↦ subset_closure h))
          ⟨x,mem_closedBall_self dist_nonneg,hx⟩ ⟨y,by simp [dist_comm],subset_closure hy⟩
        have ee : g z = 0 := (hin z h1).eq_of_nhds.trans
          (he z (by rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure h1,h2⟩)).eq_of_nhds
        rw [hout _ hy, ← ee]
        exact (hC.dist_le_mul x hx z h1).trans (mul_le_mul_of_nonneg_left
          (by rw [dist_comm x z]; exact hz) (by positivity))
      · rw [hout _ hx,hout _ hy,dist_self]
        positivity
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    by_cases hy : y ∈ K
    · by_cases hx : x ∈ K
      · exact hC.dist_le_mul x hx y hy
      · rw [dist_comm,dist_comm x]; exact hl _ _ hx
    exact hl _ _ hy
  have hae : (fun x ↦ lineDeriv ℝ g x v) =ᵐ[volume] Dv v g := by
    filter_upwards [hg.ae_differentiableAt] with x hx using hx.lineDeriv_eq_fderiv
  have he : EqOn (Dv v g) (Dv v f) K := fun z hz ↦ Dv_congr (hin z hz) _
  constructor
  · exact ((hg.locallyIntegrable_lineDeriv v).congr hae |>.integrableOn_isCompact hk).congr_fun
      he hk.measurableSet
  · have hs : HasCompactSupport g := .of_support_subset_isCompact hk
      fun x hx ↦ by_contra fun h ↦ hx (hout x h)
    have h := (LipschitzWith.const 1).integral_lineDeriv_mul_eq (μ:=volume) hg hs (-v)
    rw [← setIntegral_congr_fun hk.measurableSet he,
      setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_congr_ae hae]
    · simpa [lineDeriv] using h.symm
    · intro z hz
      have he : g =ᶠ[𝓝 z] (fun _ ↦ 0) :=
        mem_of_superset (hk.isClosed.isOpen_compl.mem_nhds hz) (fun _ ↦ hout _)
      rw [Dv_congr he]; simp [Dv]

def gradDot (f g : ℂ → ℝ) (z) := Dv 1 f z * Dv 1 g z + Dv I f z * Dv I g z

lemma gradDot_comm (f g : ℂ → ℝ) (z) : gradDot f g z = gradDot g f z := by
  simp [gradDot,mul_comm]

lemma ae_gradDot (hf : ∀ z ∈ K, LipAt f z) (hg : ∀ z ∈ K, LipAt g z)
    (hk : MeasurableSet K) :
    (fun z ↦ dirDensity (f+g) z - dirDensity f z - dirDensity g z)
      =ᵐ[volume.restrict K] gradDot f g := by
  rw [Filter.EventuallyEq,ae_restrict_iff' hk]
  filter_upwards [ae_diff f,ae_diff g] with z ef eg hz
  have h := (ef (hf z hz)).hasFDerivAt
  have h' := (eg (hg z hz)).hasFDerivAt
  rw [dirDensity_scalar (h.add h'),dirDensity_scalar h,dirDensity_scalar h']
  simp [gradDot,Dv]
  ring

lemma integrable_gradDot (hk : IsCompact K) (hf : ∀ z ∈ K, LipAt f z)
    (hg : ∀ z ∈ K, LipAt g z) :
    IntegrableOn (gradDot f g) K := by
  have h {u : ℂ → ℝ} (hu : ∀ z ∈ K, LipAt u z) :=
    (integrable_dirDensity hk.measurableSet hu
      (dir_mass_lt_top hk (fun z hz ↦ (hu z hz).niceAt))).integrable
  exact (((h (u:=f+g) (fun z hz ↦ (hf z hz).add (hg z hz))).sub (h hf)).sub
    (h hg)).congr (ae_gradDot hf hg hk.measurableSet)


lemma integral_gradDot (hk : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 2 f z)
    (hg : ∀ z ∈ K, LipAt g z)
    (he : ∀ z ∈ frontier K, (f =ᶠ[𝓝 z] 0) ∨ (g =ᶠ[𝓝 z] 0)) :
    (∫ z in K, gradDot f g z) = -(∫ z in K, g z * Δ f z) := by
  have hd (v) (z) (hz : z ∈ K) := Dv_contDiffAt (hf z hz) v (m:=1) le_rfl
  let d v := Dv v (g * Dv v f)
  have h (v) : IntegrableOn (d v) K ∧ ∫ z in K, d v z = 0 := by
    refine integral_Dv _ hk (fun z hz ↦ (hg z hz).mul (hd v z hz).lipAt) ?_
    intro z hz
    rcases he z hz with h|h
    · filter_upwards [h.eventually_nhds] with w hw
      rw [Pi.mul_apply,Dv_congr hw]; simp [Dv]
    · filter_upwards [h] with w hw; simp [hw]
  have he' : (fun z ↦ g z * Δ f z) =ᵐ[volume.restrict K]
      (fun z ↦ d 1 z + d I z - gradDot f g z) := by
    rw [Filter.EventuallyEq,ae_restrict_iff' hk.measurableSet]
    filter_upwards [ae_diff g] with z h hz
    have eq (v) : d v z = g z * Dv v (Dv v f) z + Dv v f z * Dv v g z := by
      rw [show d v z = fderiv ℝ (g * Dv v f) z v from rfl]
      rw [((h (hg z hz)).hasFDerivAt.mul ((hd v z hz).differentiableAt one_ne_zero).hasFDerivAt).fderiv]
      simp [Dv]
    rw [laplacian_Dv (hf z hz),eq,eq,gradDot]
    ring
  have hi := (integrable_gradDot hk (fun z hz ↦
    ((hf z hz).of_le (by decide : (1:ℕ∞ω) ≤ 2)).lipAt) hg).integrable
  rw [integral_congr_ae he',integral_sub (f:=fun z ↦ d 1 z + d I z) ((h 1).1.integrable.add (h I).1.integrable) hi,
    integral_add (h 1).1 (h I).1,(h 1).2,(h I).2]
  ring

end

variable {X : Type} [TopologicalSpace X] [Surface X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]

def dirPair (f g : X → ℝ) (s : Set X) :=
  ((dir ℝ).mass (f+g)).real s - ((dir ℝ).mass f).real s - ((dir ℝ).mass g).real s

lemma dirPair_comm (f g : X → ℝ) (s) : dirPair f g s = dirPair g f s := by
  rw [dirPair,add_comm,dirPair]
  ring

lemma dirPair_const (f : X → ℝ) (d : ℝ) (s) : dirPair f (fun _ ↦ d) s = 0 := by
  rw [dirPair,dir_const,dir_eq_of_dist_eq (g:=f) (by simp)]
  simp

variable {s t : Set X} {f g g' : X → ℝ}

lemma dirPair_congr (hs : MeasurableSet s) (hf : ∀ x ∈ s, NiceAt f x)
    (hg : ∀ x ∈ s, NiceAt g x) (hg' : ∀ x ∈ s, NiceAt g' x) (he : EqOn g g' s) :
    dirPair f g s = dirPair f g' s := by
  unfold dirPair Measure.real
  rw [dir_congr hs hg hg' he,dir_congr hs (f:=f+g) (f':=f+g')
    (fun x hx ↦ (hf x hx).add (hg x hx)) (fun x hx ↦ (hf x hx).add (hg' x hx))
    (fun _ hx ↦ congrArg _ (he hx))]


lemma dirPair_of_const (hs : MeasurableSet s) (hf : ∀ x ∈ s, NiceAt f x)
    (hg : ∀ x ∈ s, NiceAt g x) {d} (he : ∀ x ∈ s, g x = d) :
    dirPair f g s = 0 :=
  (dirPair_congr hs hf hg (fun _ _ ↦ niceAt_const) (fun x ↦ he x)).trans (dirPair_const ..)

lemma dirPair_union {K : Set X} (hk : IsCompact K)
    (hf : ∀ x ∈ K, NiceAt f x) (hg : ∀ x ∈ K, NiceAt g x)
    (hs : s ⊆ K) (ht : t ⊆ K) (hd : Disjoint s t) (hm : MeasurableSet t) :
    dirPair f g (s ∪ t) = dirPair f g s + dirPair f g t := by
  have h {f : X → ℝ} (hf : ∀ x ∈ K, NiceAt f x) :=
    measureReal_union hd hm ((measure_mono hs).trans_lt (dir_mass_lt_top hk hf)).ne
      ((measure_mono ht).trans_lt (dir_mass_lt_top hk hf)).ne
  unfold dirPair
  rw [h hf,h hg,h (f:=f+g) (fun x hx ↦ (hf x hx).add (hg x hx))]
  ring

lemma dirPair_split (hs : IsCompact s) (hf : ∀ x ∈ s, NiceAt f x)
    (hg : ∀ x ∈ s, NiceAt g x) (ht : MeasurableSet t) (h : t ⊆ s) :
    dirPair f g s = dirPair f g (s \ t) + dirPair f g t := by
  rw [← dirPair_union hs hf hg sdiff_subset h disjoint_sdiff_left ht,
    sdiff_union_of_subset h]

lemma dirPair_add (hs : IsCompact s) (hm : MeasurableSet s)
    (hf : ∀ x ∈ s, NiceAt f x) (hg : ∀ x ∈ s, NiceAt g x) (hg' : ∀ x ∈ s, NiceAt g' x) :
    dirPair f (g+g') s = dirPair f g s + dirPair f g' s := by
  let a := cost (f+(g+g')) + cost f + (cost g + cost g')
  let b := cost (g+g') + (cost (f+g) + cost (f+g'))
  have ha' : ∀ x ∈ s, NiceAt (f+(g+g')) x := fun x hx ↦
    (hf x hx).add ((hg x hx).add (hg' x hx))
  have ha : Cost.Exact a s := ((Cost.exact_cost ha').add (Cost.exact_cost hf)).add
    ((Cost.exact_cost hg).add (Cost.exact_cost hg'))
  have hb : Cost.Exact b s :=
    (Cost.exact_cost (fun x hx ↦ (hg x hx).add (hg' x hx))).add
      ((Cost.exact_cost (fun x hx ↦ (hf x hx).add (hg x hx))).add
        (Cost.exact_cost (fun x hx ↦ (hf x hx).add (hg' x hx))))
  have he (x y) : a.dsq x y = b.dsq x y := by
    simp [a,b,Real.dist_eq]
    ring
  have he : a.mass s = b.mass s :=
    (ha.attained.le hb.ready hm (fun x _ y _ ↦ (he x y).le)).antisymm
      (hb.attained.le ha.ready hm (fun x _ y _ ↦ (he x y).ge))
  have ht : a.mass s < ⊤ := by
    simp [a, dir_mass_lt_top hs hf,dir_mass_lt_top hs hg,dir_mass_lt_top hs hg',
      dir_mass_lt_top hs ha']
  have ht' := he ▸ ht
  change b.mass s < ⊤ at ht'
  simp only [a,b,Cost.add_mass,cost_mass,Measure.add_apply,ENNReal.add_lt_top] at ht ht' he
  have he := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (ENNReal.add_lt_top.mpr ht.1).ne (ENNReal.add_lt_top.mpr ht.2).ne,
    ENNReal.toReal_add ht.1.1.ne ht.1.2.ne, ENNReal.toReal_add ht.2.1.ne ht.2.2.ne,
    ENNReal.toReal_add ht'.1.ne (ENNReal.add_lt_top.mpr ht'.2).ne,
    ENNReal.toReal_add ht'.2.1.ne ht'.2.2.ne] at he
  unfold dirPair Measure.real
  linarith

lemma dirPair_ét {Y : Type} [TopologicalSpace Y] [Surface Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {p : Y → X} {u : Set Y} (hp : ÉtOn p u) (hi : InjOn p u)
    (f g : X → ℝ) (hu : MeasurableSet u) :
    dirPair f g (p '' u) = dirPair (f ∘ p) (g ∘ p) u := by
  unfold dirPair Measure.real
  simp only [(dir ℝ).ét hp hi _ hu]
  rfl

lemma dirPair_plane {u K : Set ℂ} {f g : ℂ → ℝ}
    (hk : IsCompact K) (hf : ∀ z ∈ K, LipAt f z) (hg : ∀ z ∈ K, LipAt g z)
    (hu : MeasurableSet u) (h : u ⊆ K) :
    dirPair f g u = ∫ z in u, gradDot f g z := by
  have hfg (z) (hz : z ∈ K) : LipAt (f+g) z := (hf z hz).add (hg z hz)
  have hi {f : ℂ → ℝ} (hf : ∀ z ∈ K, LipAt f z) :=
    (integrable_dirDensity hu (fun z hz ↦ hf z (h hz)) ((measure_mono h).trans_lt
      (dir_mass_lt_top hk (fun z hz ↦ (hf z hz).niceAt)))).integrable
  rw [dirPair,dir_mass_real hu (fun _ hz ↦ hfg _ (h hz)),dir_mass_real hu
    (fun _ hz ↦ hf _ (h hz)),dir_mass_real hu (fun _ hz ↦ hg _ (h hz)),
    ← integral_sub (hi hfg) (hi hf), ← integral_sub]
  · exact integral_congr_ae (ae_gradDot (fun _ hz ↦ hf _ (h hz))
      (fun _ hz ↦ hg _ (h hz)) hu)
  · exact (hi hfg).sub (hi hf)
  · exact hi hg

variable [T2Space X]

lemma dirPair_contact {f' : X → ℝ} (hs : IsCompact s) (hm : MeasurableSet s)
    (hf : ∀ x ∈ s, NiceAt f x) (hf' : ∀ x ∈ s, NiceAt f' x)
    (hg : ∀ x ∈ s, NiceAt g x)
    (he : ∀ x ∈ s, g x ≠ 0 → f x = f' x) :
    dirPair f g s = dirPair f' g s := by
  let t := s ∩ {x | g x = 0}
  have hc : ContinuousOn g s := fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
  have ht : MeasurableSet t := (hc.preimage_isClosed_of_isClosed hs.isClosed
    (isClosed_singleton (x:=0))).measurableSet
  have hv {f : X → ℝ} (hf : ∀ x ∈ s, NiceAt f x) : dirPair f g t = 0 :=
    dirPair_of_const ht (fun _ hx ↦ hf _ hx.1) (fun _ hx ↦ hg _ hx.1) (fun _ hx ↦ hx.2)
  rw [dirPair_split hs hf hg ht inter_subset_left, dirPair_split hs hf' hg ht inter_subset_left,
    hv hf,hv hf',add_zero,add_zero,dirPair_comm,dirPair_comm f']
  exact dirPair_congr (hm.diff ht) (fun _ hx ↦ hg _ hx.1)
    (fun _ hx ↦ hf _ hx.1) (fun _ hx ↦ hf' _ hx.1)
    (fun x hx ↦ he x hx.1 (fun e ↦ hx.2 ⟨hx.1,e⟩))

lemma dirPair_local_zero [CompactSpace X] (hf : ∀ x, NiceAt f x) (hg : ∀ x, NiceAt g x)
    (p : Chart X) {K : Set ℂ} (hk : IsCompact K) (hp : K ⊆ p.source)
    {u : X → ℝ} (hu : HarmOn u (p '' K))
    (he : ∀ x ∈ p '' K, g x ≠ 0 → f x = u x)
    (hs : tsupport g ⊆ p '' interior K) :
    dirPair f g univ = 0 := by
  have hc := hk.image_of_continuousOn (p.continuousOn.mono hp)
  have ht := hc.measurableSet
  rw [dirPair_split isCompact_univ (fun x _ ↦ hf x) (fun x _ ↦ hg x) ht (subset_univ _),
    dirPair_of_const (MeasurableSet.univ.diff ht) (fun x _ ↦ hf x) (fun x _ ↦ hg x)
      (d:=0),zero_add, dirPair_contact hc ht (fun x _ ↦ hf x)
      (fun x hx ↦ (hu x hx).niceAt) (fun x _ ↦ hg x) he]
  · have hu' (z) (hz : z ∈ K) : HarmAt (u ∘ p) z :=
      (hu _ (mem_image_of_mem _ hz)).comp (p.holAt (hp hz))
    have hg' (z) (hz : z ∈ K) : LipAt (g ∘ p) z :=
      (niceAt_chart p (hp hz)).mp (hg _)
    rw [dirPair_ét (fun _ hz ↦ p.étAt (hp hz)) (p.injOn.mono hp) u g hk.measurableSet,
      dirPair_plane hk (fun z hz ↦ (hu' z hz).niceAt.lipAt) hg' hk.measurableSet Subset.rfl,
      integral_gradDot hk (fun z hz ↦ (hu' z hz).contDiffAt) hg']
    · rw [setIntegral_congr_fun hk.measurableSet (g:=fun _ ↦ (0:ℝ))]
      · simp
      · exact fun z hz ↦ by simp only [(hu' z hz).laplacian,mul_zero]
    · intro z hz
      have hz' := hp (hk.isClosed.frontier_subset hz)
      have he : p z ∉ tsupport g := fun h ↦ hz.2
        ((p.injOn.mem_image_iff (interior_subset.trans hp) hz').mp (hs h))
      exact Or.inr ((p.continuousAt hz').eventually (notMem_tsupport_iff_eventuallyEq.mp he))
  · intro x hx
    by_contra hn
    exact hx.2 (image_mono interior_subset (hs (subset_tsupport _ hn)))

section
variable {Y : Type} [MetricSpace Y] [Surface Y] [GoodMetric Y]

lemma nice_cutoff (x : Y) {u : Set Y} (hu : u ∈ 𝓝 x) :
    ∃ φ : Y → ℝ, (∀ y, NiceAt φ y) ∧ tsupport φ ⊆ u ∧ (∀ᶠ y in 𝓝 x, φ y = 1) := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let φ y := max 0 (min 1 (2 - dist y x * (2/r)))
  have hl : ∃ C, LipschitzWith C φ := by
    have hd := LipschitzWith.dist.comp (LipschitzWith.id.prodMk (LipschitzWith.const x))
    exact ⟨_,(LipschitzWith.const 0).max ((LipschitzWith.const 1).min
      ((LipschitzWith.const 2).sub
        ((ContinuousLinearMap.toSpanSingleton ℝ (2/r)).lipschitzWith.comp hd)))⟩
  refine ⟨φ,fun _ ↦ hl.choose_spec.lipAt.niceAt, ?_,?_⟩
  · refine (closure_minimal ?_ isClosed_closedBall).trans h
    intro y hy
    by_contra h
    have h : 2 < dist y x * (2/r) := by
      rw [← mul_div_assoc,lt_div_iff₀ hr]
      linarith [show r < dist y x from lt_of_not_ge h]
    exact hy (max_eq_left (min_le_of_right_le (sub_nonpos.mpr h.le)))
  · filter_upwards [ball_mem_nhds x (half_pos hr)] with y (hy : dist y x < r/2)
    have h : dist y x * (2/r) < 1 := by rw [← mul_div_assoc,div_lt_iff₀ hr]; linarith
    simp [φ, show 1 ≤ 2 - dist y x * (2/r) by linarith]

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- On a closed surface, orthogonality of a locally harmonic field f
to the test g. Need only agreement with a harmonic function locally
along nonzero set of g. -/
lemma dirPair_zero {f g : Y → ℝ} (hf : ∀ x, NiceAt f x) (hg : ∀ x, NiceAt g x)
    (h : ∀ x, ∃ u, HarmAt u x ∧ ∀ᶠ y in 𝓝 x, g y ≠ 0 → f y = u y) :
    dirPair f g univ = 0 := by
  have hex (x) : ∃ φ : Y → ℝ, (∀ y, NiceAt φ y) ∧ x ∈ interior {y | φ y = 1} ∧
      ∀ v : Y → ℝ, (∀ y, NiceAt v y) → (∀ y, v y ≠ 0 → g y ≠ 0) →
        dirPair f (φ*v) univ = 0 := by
    obtain ⟨u,hu,he⟩ := h x
    obtain ⟨p,hp,rfl⟩ := exists_chart_zero x
    obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem (p.source_mem_nhds hp)
        ((p.continuousAt hp).eventually (hu.eventually.and he)))
    obtain ⟨φ,hφ,hs,h1⟩ := nice_cutoff _ (p.image_mem_nhds hp
      (interior_mem_nhds.mpr (closedBall_mem_nhds _ hr)))
    refine ⟨φ,hφ,mem_interior_iff_mem_nhds.mpr h1,fun v hv hv' ↦ ?_⟩
    refine dirPair_local_zero hf (fun y ↦ (hφ y).mul (hv y)) p
      (isCompact_closedBall ..) (h.trans inter_subset_left)
      (u:=u) ?_ ?_ (tsupport_mul_subset_left.trans hs)
    · rintro _ ⟨z,hz,rfl⟩; exact (h hz).2.1
    · rintro _ ⟨z,hz,rfl⟩ hne
      exact (h hz).2.2 (hv' _ (right_ne_zero_of_mul hne))
  choose φ hn ho hz using hex
  let U x := interior {y | φ x y = 1}
  suffices h : ∀ t : Finset Y, ∀ v : Y → ℝ, (∀ y, NiceAt v y) →
      (∀ y, v y ≠ 0 → g y ≠ 0) →
      (∀ y, v y ≠ 0 → ∃ x ∈ t, y ∈ U x) → dirPair f v univ = 0 by
    obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U
      (fun _ ↦ isOpen_interior) (fun x _ ↦ mem_iUnion.mpr ⟨x,ho x⟩)
    exact h t g hg (fun _ ↦ id) (fun y _ ↦ by simpa using ht (mem_univ y))
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro v _ _ hv
    have he : v = fun _ ↦ 0 := by
      funext y
      by_contra h
      simpa using hv y h
    rw [he,dirPair_const]
  | @insert x t _ ih =>
    intro v hv hg' hc
    let w := v - φ x * v
    have hw (y) : NiceAt w y := (hv y).sub ((hn x y).mul (hv y))
    have hne (y) (hy : w y ≠ 0) : v y ≠ 0 := fun e ↦ hy (by simp [w,e])
    have hz' : dirPair f w univ = 0 := by
      refine ih w hw (fun y hy ↦ hg' y (hne y hy)) ?_
      intro y hy
      obtain ⟨z,hz,hz'⟩ := hc y (hne y hy)
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact (hy (by simp [w, show φ z y = 1 from (interior_subset (s:={y | φ z y = 1})) hz'])).elim
      · exact ⟨z,hz,hz'⟩
    have he : w + φ x * v = v := sub_add_cancel ..
    rw [← he,dirPair_add isCompact_univ MeasurableSet.univ (fun _ _ ↦ hf _)
      (fun _ _ ↦ hw _) (fun _ _ ↦ (hn x _).mul (hv _)), hz', hz _ _ hv hg', add_zero]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
