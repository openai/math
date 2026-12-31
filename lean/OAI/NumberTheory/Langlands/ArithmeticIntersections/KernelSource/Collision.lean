module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
import OAI.NumberTheory.Langlands.Profile.LayerInduction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore
import OAI.NumberTheory.Langlands.Profile.TranslateCont
public import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Germ collision on arbitrary profiles

The common specialization (generic intersection **before** specializing)
of high and low tests is contained in both high and low specializations
of any test satisfying the thickness bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open Profile (Cell)
open scoped RankMetric

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}

/-- High test. -/
def high (k : KernelSource R G) (w : ℝ) (f : Profile G) : ℝ → (k.T w).Cut :=
  fun _ => k.ker w f

/-- Low test (at germ angle θ). -/
def low (k : KernelSource R G) (w : ℝ) (θ : TimeGroup G) (f : Profile G) :
    ℝ → (k.T w).Cut :=
  fun n => k.ker w (f.right (θ⁻¹ * tauBack n))

namespace Good

variable {k : KernelSource R G} (hk : k.Good s m) {w : ℝ} (hw : 0 ≤ w)

include hk hw

lemma cheap_low (θ) (f) : (k.T w).Cheap (k.low w θ f) := by
  unfold low
  simp only [Profile.right_mul]
  exact hk.cheap hw _

lemma high_zero : k.high w 0 = ⊤ := funext fun _ => hk.ker_zero hw
lemma low_zero (θ) : k.low w θ 0 = ⊤ := funext fun _ => hk.ker_zero hw

lemma high_anti : Antitone (k.high w) := fun _ _ h _ => hk.ker_antitone hw h

lemma low_anti (θ) : Antitone (k.low w θ) :=
  fun _ _ h _ => hk.ker_antitone hw fun _ => h _

variable [GermExactAPI] {γ : ReturnGerm P} (hg : γ.Good)

include hg

lemma dist_high (b f g) :
    dist (γ.bar (k.T w) b (k.high w f)) (γ.bar (k.T w) b (k.high w g)) ≤
      max b 0 * k.mult * dist f g := by
  unfold high
  rw [hg.dist_bar b (hk.visible hw _) (hk.visible hw _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk.dist_ker_le hw ..) (le_max_right ..)

lemma dist_low (b θ f g) :
    dist (γ.bar (k.T w) b (k.low w θ f)) (γ.bar (k.T w) b (k.low w θ g)) ≤
      max b 0 * k.mult * dist f g := by
  refine (hg.dist_bar_le ..).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (le_max_right ..)
  apply le_of_tendsto (γ.tendsto_rdist (fun i => k.low w θ f i.1) (fun i => k.low w θ g i.1))
  refine Eventually.of_forall fun i => le_trans (hk.dist_ker_le hw _ _) ?_
  rw [Profile.dist_right]

lemma high_sup (b f g) : γ.bar (k.T w) b (k.high w (f ⊔ g)) =
    γ.bar (k.T w) b (k.high w f) ⊓ γ.bar (k.T w) b (k.high w g) := by
  unfold high
  rw [hk.ker_sup hw, hg.bar_inf b (hk.visible hw _) (hk.visible hw _)]

lemma low_sup (b θ f g) : γ.bar (k.T w) b (k.low w θ (f ⊔ g)) =
    γ.bar (k.T w) b (k.low w θ f) ⊓ γ.bar (k.T w) b (k.low w θ g) := by
  rw [← hg.cheap_inf b (hk.source.neutral hw) (hk.cheap_low hw θ f) (hk.cheap_low hw θ g)]
  unfold low
  simp only [Profile.right_sup, hk.ker_sup hw]

omit hg
variable (hγ : γ.Selected s)

include hγ

lemma layer_contact {l H : ℝ} (hl : 0 < l) (hH : l ≤ H) (U : Cell G)
    (hu : ∀ x ∈ U, scale x ∈ Set.Icc l H)
    {a t r : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hr : 0 < r) (hat : r < a + t) :
    let b := m * (H * (a + t))
    let c := m * (l * r)
    let hi := fun u => k.high w (U.layer u)
    let lo := fun u => k.low w (γ.theta s) (U.layer u)
    γ.project (k.T w) b c (γ.bar (k.T w) b (hi a) ⊓ γ.bar (k.T w) b (lo t)) ≤
      γ.bar (k.T w) c (hi (a+t-r)) ⊓ γ.bar (k.T w) c (lo (a+t-r)) := by
  obtain ⟨p,q⟩ := hk.contact _ hγ hw hl hH U hu ha ht hr hat
  exact le_inf ((γ.projects_iff ..).mp p) ((γ.projects_iff ..).mp q)

omit hk hw hγ [CompactSpace G] [IsTopologicalGroup G] [Group G] [GermExactAPI] in
private lemma thickness_subdivide (f g : Profile G) {d t u : ℝ} (hd : 0 < d) (ht : t < u)
    (U : Cell G) (hu : ∀ x ∈ U, u + d / scale x ≤ f x + g x)
    (P : Cell G → Prop) (empty : P ⊥)
    (glue : ∀ V W, P V → P W → P (V ⊔ W))
    (step : ∀ (V : Cell G) (l H a b r : ℝ), 0 < l → l ≤ H →
      (∀ x ∈ V, scale x ∈ Set.Icc l H) → 0 ≤ a → 0 ≤ b → 0 < r → l*r = d →
      t + r ≤ a + b → V.layer a ≤ f → V.layer b ≤ g → P V) :
    P U := by
  let tag := fun x => (f x, g x, d / scale x)
  have cr : Continuous (fun x : TimeGroup G => d / scale x) :=
    continuous_const.div continuous_scale (fun x => (scale_pos x).ne')
  have mt : Measurable tag := f.measurable.prodMk (g.measurable.prodMk cr.measurable)
  obtain ⟨F,hf⟩ := f.bdd
  obtain ⟨G',hg⟩ := g.bdd
  have hK := (isCompact_Icc (a := 0) (b := F)).prod
    ((isCompact_Icc (a := 0) (b := G')).prod (U.compact.image cr))
  refine Cell.subdivide mt hK (fun x hx => ⟨⟨f.nonneg _, ?_⟩,⟨g.nonneg _, ?_⟩,
    ⟨x,subset_closure hx,rfl⟩⟩) P empty (fun V W _ _ _ => glue V W) ?_
  · exact (f.norm_apply x).ge.trans (hf x)
  · exact (g.norm_apply x).ge.trans (hg x)
  rintro ⟨a,b,c⟩ ⟨_,_,y,_,e⟩
  let τ := (u-t)/6
  have hτ : 0 < τ := div_pos (sub_pos.mpr ht) (by norm_num)
  have interval (v : ℝ) := Ioo_mem_nhds (sub_lt_self v hτ) (lt_add_of_pos_right v hτ)
  refine ⟨_,prod_mem_nhds (interval a) (prod_mem_nhds (interval b) (interval c)),
    fun V hv h => ?_⟩
  let r := c + τ
  have hr : 0 < r := add_pos ((div_pos hd (scale_pos y)).trans_eq e) hτ
  let l := d/r
  obtain ⟨H,hH⟩ := (V.compact.image continuous_scale).bddAbove
  by_cases hne : (V : Set (TimeGroup G)).Nonempty
  swap
  · have e : V = ⊥ := SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hne)
    rwa [e]
  refine step V l (max l H) (max (a-τ) 0) (max (b-τ) 0) r (div_pos hd hr) (le_max_left ..)
    (fun x hx => ⟨?_,le_max_of_le_right (hH ⟨x,subset_closure hx,rfl⟩)⟩)
    (le_max_right ..) (le_max_right ..) hr (div_mul_cancel₀ _ hr.ne') ?_
    (Cell.layer_le.mpr fun x hx => max_le (h hx).1.1.le (f.nonneg _))
    (Cell.layer_le.mpr fun x hx => max_le (h hx).2.1.1.le (g.nonneg _))
  · rw [show l = d/r from rfl, div_le_iff₀' hr, ← div_le_iff₀ (scale_pos x)]
    exact (h hx).2.2.2.le
  · obtain ⟨x,hx⟩ := hne
    have p : u + (c - τ) ≤ (a + τ) + (b + τ) :=
      (add_le_add_right (show c - τ ≤ d / scale x from (h hx).2.2.1.le) _).trans
        ((hu x (hv hx)).trans (add_le_add (h hx).1.2.le (h hx).2.1.2.le))
    refine le_trans ?_ (add_le_add (le_max_left ..) (le_max_left ..))
    dsimp [r, τ] at p ⊢
    linarith only [p]

lemma collision {b : ℝ} (hb : 0 < b) {f g p : Profile G}
    (hp : ∀ x, 0 < p x → p x + b / m / scale x ≤ f x + g x) :
    γ.bar (k.T w) b (k.high w f ⊓ k.low w (γ.theta s) g) ≤
      γ.bar (k.T w) b (k.high w p) ⊓ γ.bar (k.T w) b (k.low w (γ.theta s) p) := by
  have hm := hk.sample.pos
  have hg := hγ.good hk.sample.places
  let θ := γ.theta s
  let X := k.high w f ⊓ k.low w θ g
  let P q := γ.bar (k.T w) b X ≤
    γ.bar (k.T w) b (k.high w q) ⊓ γ.bar (k.T w) b (k.low w θ q)
  have cl : IsClosed {q | P q} := by
    let L : NNReal := ⟨max b 0 * k.mult,mul_nonneg (le_max_right ..) hk.mult_pos.le⟩
    exact isClosed_le continuous_const
      ((LipschitzWith.of_dist_le_mul (K := L) (hk.dist_high hw hg b)).continuous.inf
        (LipschitzWith.of_dist_le_mul (K := L) (hk.dist_low hw hg b θ)).continuous)
  have zero : P 0 := by
    unfold P
    rw [hk.high_zero hw, hk.low_zero hw]
    exact le_inf (hg.bar_mono _ _ le_top) (hg.bar_mono _ _ le_top)
  have sup q q' (h : P q) (k' : P q') : P (q ⊔ q') := by
    unfold P
    rw [hk.high_sup hw hg, hk.low_sup hw hg, inf_inf_inf_comm]
    exact le_inf h k'
  refine p.layer_induction P zero (fun q q' _ _ _ => sup q q') ?_ cl
  intro U t u ht hu h
  refine thickness_subdivide f g (div_pos hb hm) hu U ?_ (fun U => P (U.layer t)) ?_
    (fun V W h k => by rw [Cell.layer_sup]; exact sup _ _ h k) ?_
  · intro x hx
    exact (add_le_add_left (h x hx) _).trans (hp x ((ht.trans hu).trans_le (h x hx)))
  · have e : (⊥ : Cell G).layer t ≤ 0 := Cell.layer_le.mpr fun _ hz => hz.elim
    rwa [le_bot_iff.mp e]
  intro V l H a j r hl hH hv ha hj hr hd ht' hf hg'
  have em : m * (l*r) = b := hd ▸ mul_div_cancel₀ _ hm.ne'
  have hlt := (lt_add_of_pos_left _ ht).trans_le ht'
  have hb' : b ≤ m * (H * (a+j)) :=
    em.ge.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hH hlt.le hr.le (hl.le.trans hH)) hm.le)
  have step := hk.layer_contact hw hγ hl hH V hv ha hj hr hlt
  dsimp only at step
  rw [em] at step
  unfold P
  refine le_trans ?_ (step.trans ?_)
  · rw [← hg.project_bar _ hb' X]
    exact (γ.project_gc _ _ _).galois.monotone_l
      (le_inf (hg.bar_mono _ _ (le_trans inf_le_left (hk.high_anti hw hf)))
        (hg.bar_mono _ _ (le_trans inf_le_right (hk.low_anti hw θ hg'))))
  · have le : V.layer t ≤ V.layer (a+j-r) := Cell.layer_mono le_rfl (le_sub_iff_add_le.mpr ht')
    exact inf_le_inf (hg.bar_mono _ _ (hk.high_anti hw le)) (hg.bar_mono _ _ (hk.low_anti hw θ le))

lemma high_le_low {b : ℝ} (hb : 0 < b) {f g : Profile G}
    (hp : ∀ x, 0 < g x → g x + b / m / scale x ≤ f x) :
    γ.bar (k.T w) b (k.high w f) ≤ γ.bar (k.T w) b (k.low w (γ.theta s) g) := by
  have h := hk.collision hw hγ hb (f := f) (g := 0) (p := g)
    (by simpa only [Profile.zero_apply, add_zero])
  rw [hk.low_zero hw, inf_top_eq] at h
  exact h.trans inf_le_right

lemma low_le_high {b : ℝ} (hb : 0 < b) {f g : Profile G}
    (hp : ∀ x, 0 < f x → f x + b / m / scale x ≤ g x) :
    γ.bar (k.T w) b (k.low w (γ.theta s) g) ≤ γ.bar (k.T w) b (k.high w f) := by
  have h := hk.collision hw hγ hb (f := 0) (g := g) (p := f)
    (by simpa only [Profile.zero_apply, zero_add])
  rw [hk.high_zero hw, top_inf_eq] at h
  exact h.trans inf_le_left

omit hγ

omit hk hw [GermExactAPI] in
private lemma strict_approx (p : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ≤ p, dist q p < ε ∧
      ∃ c > (0 : ℝ), ∀ x, 0 < q x → q x + c / scale x ≤ p x := by
  refine p.approx_layer (fun q =>
    ∃ c > (0 : ℝ), ∀ x, 0 < q x → q x + c / scale x ≤ p x)
      ⟨1,zero_lt_one, fun _ hx => ((lt_irrefl (0 : ℝ)) hx).elim⟩ ?_ ?_ hε
  · rintro q q' _ _ _ ⟨a,ha,h⟩ ⟨b,hb,k⟩
    refine ⟨min a b, lt_min ha hb, fun x => ?_⟩
    rw [Profile.sup_apply]
    rcases max_choice (q x) (q' x) with e|e <;> rw [e] <;> intro hx
    · exact (add_le_add_right (div_le_div_of_nonneg_right (min_le_left ..) (scale_pos x).le) _).trans
        (h x hx)
    · exact (add_le_add_right (div_le_div_of_nonneg_right (min_le_right ..) (scale_pos x).le) _).trans
        (k x hx)
  · intro U t u ht hu h
    obtain ⟨l,hl,k⟩ := U.compact.exists_forall_le' continuous_scale.continuousOn
      (fun x _ => scale_pos x)
    refine ⟨_,mul_pos (sub_pos.mpr hu) hl, fun x hx => ?_⟩
    have hx' := U.support_layer t hx.ne'
    rw [Cell.layer_mem' hx' ht.le]
    refine le_trans ?_ (h x hx')
    rw [← le_sub_iff_add_le', div_le_iff₀ (scale_pos x)]
    exact mul_le_mul_of_nonneg_left (k x (subset_closure hx')) (sub_nonneg.mpr hu.le)

/-- Adding a prior, uniformly even in the decomposition of a translated total profile. -/
lemma add_prior (p : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (z : TimeGroup G) (γ : ReturnGerm P), γ.Selected s →
    ∀ {b : ℝ}, 0 < b → b ≤ c * scale z → ∀ {f g : Profile G}, p.right z ≤ f + g →
      let Y := γ.bar (k.T w) b (k.high w f ⊓ k.low w (γ.theta s) g)
      gap Y (γ.bar (k.T w) b (k.high w (p.right z))) ≤ b * ε ∧
      gap Y (γ.bar (k.T w) b (k.low w (γ.theta s) (p.right z))) ≤ b * ε := by
  have hm := hk.sample.pos
  obtain ⟨q,_,hd,c,hc,h⟩ := strict_approx p (div_pos hε hk.mult_pos)
  refine ⟨_,mul_pos hm hc, fun z γ hγ b hb hle f g hfg => ?_⟩
  have hg := hγ.good hk.sample.places
  have col := hk.collision hw hγ hb (p := q.right z) (f := f) (g := g) (by
    intro x hx
    have e : scale (x*z⁻¹) = scale x / scale z := by rw [scale_mul, scale_inv, div_eq_mul_inv]
    refine le_trans ?_ ((h (x*z⁻¹) hx).trans (hfg x))
    apply add_le_add_right
    rw [e, div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (scale_pos x).le
    rwa [div_le_iff₀' hm, ← mul_assoc])
  have d : max b 0 * k.mult * dist (q.right z) (p.right z) ≤ b * ε := by
    rw [max_eq_left hb.le, Profile.dist_right, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hk.mult_pos).mp hd.le) hb.le
  exact ⟨(gap_mono_left (col.trans inf_le_left) _).trans
      ((gap_le_rdist ..).trans ((hk.dist_high hw hg ..).trans d)),
    (gap_mono_left (col.trans inf_le_right) _).trans
      ((gap_le_rdist ..).trans ((hk.dist_low hw hg ..).trans d))⟩

lemma ker_family (p : Profile G) :
    s.IsCoreFamily (k.T w) (fun z => k.ker w (p.right z)) where
  neutral := hk.source.neutral hw
  visible _ := hk.visible hw _
  continuous := (hk.continuous_ker hw).comp
    (Profile.continuous_right continuous_const continuous_id)
  cheap _ := by
    simp only [Profile.right_mul]
    exact hk.cheap hw _
  matching := by
    intro ε hε
    obtain ⟨c,hc,h⟩ := hk.add_prior hw p (half_pos hε)
    refine ⟨c,hc,fun z γ hγ b hb hle => ?_⟩
    have H := (h z γ hγ hb hle (f := p.right z) (g := 0) (by rw [add_zero])).2
    have L := (h z γ hγ hb hle (f := 0) (g := p.right z) (by rw [zero_add])).1
    rw [hk.low_zero hw, inf_top_eq] at H
    rw [hk.high_zero hw, top_inf_eq] at L
    rw [γ.distance_eq, dist_eq_rdist, rdist]
    simp_rw [mul_assoc, Profile.right_mul p z]
    exact (add_le_add H L).trans (by rw [← mul_add, add_halves])

lemma ker_core (p : Profile G) : s.Core (k.T w) (k.ker w p) := by
  simpa only [Profile.right_one] using (hk.ker_family hw p).core_one

end Good
end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections
