module

public import OAI.NumberTheory.BSD.C07.Haar.Spec
public import OAI.NumberTheory.BSD.C07.Haar.Eval
import OAI.NumberTheory.RankCircuits.Cash

/-!
# The excess set and the support

Properties of D, the support of the ultralimit, the excess set,
and the connection to equidistribution and to CosetPNT.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Set MeasureTheory

namespace OAI.NumberTheory.BSD.RotLaw

variable {G : PhaseGroup} {S : Set Nat.Primes} (R : RotLaw G S)
  {f g : Z G → ℝ} {P Q : Profile G}

def Test.profile (hf : Test f) (hn : ∀ y, 0 ≤ f y) : Profile G where
  toFun := f
  nonneg := hn
  bounded := by
    obtain ⟨b,hb⟩ := hf.bounded
    exact ⟨b, fun y => (le_abs_self _).trans (hb y)⟩
  measurable := hf.cont.measurable
  compact := hf.compact

theorem test (hc : Continuous P) : Test P := ⟨hc, P.compact⟩

theorem Test.rev (hf : Test f) (z : Z G) :
    Test (fun y => f (z*y⁻¹)) :=
  (hf.comp (Homeomorph.mulLeft z)).comp (Homeomorph.inv _)

theorem D_eq (f : Z G → ℝ) (t : ℝ) (z : Z G) :
    R.D f (Z.e t * z) = R.eval t (fun y => f (z*y⁻¹)) := by
  unfold D eval term
  have e (x : ℝ) (h : G) :
      Z.e t * z * (Z.mk x h)⁻¹ = z * (Z.mk (x-t) h)⁻¹ := by
    ext1 <;> simp
    ring
  simp_rw [e]

private theorem D_zero_time (f : Z G → ℝ) (z : Z G) :
    R.D f z = R.eval 0 (fun y => f (z*y⁻¹)) := by
  simpa only [Z.e_zero, one_mul] using R.D_eq f 0 z

theorem D_finite (P : Profile G) (z : Z G) :
    (Function.support fun p : S => primeMass p *
      ∫ h, P (z * (Z.mk (logp p) h)⁻¹) ∂(R.μ p)).Finite := by
  have hf : HasCompactSupport (fun y => P (z*y⁻¹)) :=
    (P.compact.comp_homeomorph (Homeomorph.mulLeft z)).comp_homeomorph (Homeomorph.inv _)
  have := R.finite_term 0 hf
  unfold term at this
  simpa only [sub_zero] using this

theorem D_nonneg (P : Profile G) (z : Z G) :
    0 ≤ R.D P z := by
  rw [D_zero_time]
  exact R.eval_nonneg _ (fun _ => P.nonneg _)

theorem D_mono (hp : Continuous P) (hq : Continuous Q) (h : P ≤ Q) (z : Z G) :
    R.D P z ≤ R.D Q z := by
  rw [D_zero_time, D_zero_time]
  exact R.eval_mono _ ((test hp).rev _) ((test hq).rev _) (fun _ => h _)

theorem D_add (hp : Continuous P) (hq : Continuous Q) (z : Z G) :
    R.D (P+Q : Profile G) z = R.D P z + R.D Q z := by
  rw [D_zero_time, D_zero_time, D_zero_time]
  exact R.eval_add _ ((test hp).rev _) ((test hq).rev _)

theorem D_smul (P : Profile G) {c : ℝ} (hc : 0 ≤ c) (z : Z G) :
    R.D (c • P : Profile G) z = c * R.D P z := by
  rw [D_zero_time, D_zero_time]
  simp only [Profile.smul_apply, max_eq_left hc]
  exact R.eval_const_mul _ c _

theorem D_tl (P : Profile G) (x z : Z G) :
    R.D (P.tl x) z = R.D P (x⁻¹ * z) := by simp [D, mul_assoc]

theorem excess_tl (l : Ultrafilter ℝ) (w : ℝ) (P : Profile G) (x z : Z G)
    (hz : z ∈ R.excess l w P) :
    x * z ∈ R.excess l w (P.tl x) := by
  obtain ⟨ε,hε,h⟩ := hz
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with t ht
  rwa [D_tl, ← mul_assoc _ x, Z.e_comm x, mul_assoc x, inv_mul_cancel_left]

theorem excess_mono (l : Ultrafilter ℝ) (w : ℝ)
    (hp : Continuous P) (hq : Continuous Q) (h : P ≤ Q) :
    R.excess l w P ⊆ R.excess l w Q := by
  rintro z ⟨ε,hε,hz⟩
  exact ⟨ε,hε,hz.mono fun t ht => ht.trans_le (R.D_mono hp hq h _)⟩

/-- Shave a profile at a point of excess. -/
theorem shave [WindowPNT] (l : Ultrafilter ℝ) (w : ℝ)
    (P : Profile G) (hc : Continuous P) (z : Z G) (hz : z ∈ R.excess l w P) :
    ∃ Q : Profile G, Continuous Q ∧ z ∈ R.excess l w Q ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z', 0 < Q z' → Q z' + δ ≤ P z' := by
  obtain ⟨a,b,_,h⟩ := support_interval ((test hc).rev z).compact Z.continuous_t
  obtain ⟨C,hC,hC'⟩ := R.uniform_bound a b
  obtain ⟨ε,hε,he⟩ := hz
  let δ := (ε/2) / C
  have hδ : 0 < δ := by cash
  let q (y : Z G) := max (P y - δ) 0
  have hq : Continuous q := (hc.sub continuous_const).max continuous_const
  let Q := P.ofLE q hq.measurable (fun _ => le_max_right ..)
    (fun y => max_le (sub_le_self _ hδ.le) (P.nonneg y))
  refine ⟨Q,hq,⟨ε/2, by cash, ?_⟩, δ,hδ, ?_⟩
  · filter_upwards [he] with t ht
    rw [D_eq] at ht ⊢
    have hQ : Continuous Q := hq
    have hbd : R.eval t (fun y => P (z*y⁻¹)) - R.eval t (fun y => Q (z*y⁻¹)) ≤ C * δ := by
      rw [← R.eval_sub t ((test hc).rev z) ((test hQ).rev z)]
      refine hC' _ _ (((test hc).rev z).sub ((test hQ).rev z)) ?_ _ hδ.le ?_
      · intro y hy
        apply h
        change P _ - max (P (z*y⁻¹) - δ) 0 ≠ 0 at hy
        cash
      · intro y
        change P _ - max (P (z*y⁻¹) - δ) 0 ≤ δ
        cash
    cash
  · intro z'
    change 0 < max (P z' - δ) 0 → max (P z' - δ) 0 + δ ≤ P z'
    intro
    cash

/-- Excess uniformly on a neighborhood. -/
theorem local_excess [WindowPNT] {l : Ultrafilter ℝ} {w : ℝ}
    (hc : Continuous P) {z : Z G} (hz : z ∈ R.excess l w P) :
    ∃ U ∈ 𝓝 z, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℝ in (l : Filter ℝ), ∀ x ∈ U,
      w + ε < R.D P (Z.e t * x) := by
  obtain ⟨Q,hq,⟨ε,hε,h⟩,δ,hδ,hs⟩ := R.shave l w P hc z hz
  obtain ⟨r,hr,h'⟩ := Metric.uniformContinuous_iff.mp (test hc).uc δ hδ
  refine ⟨Metric.ball z r, Metric.ball_mem_nhds _ hr, ε,hε,?_⟩
  filter_upwards [h] with t ht x hx
  rw [D_eq] at ht ⊢
  refine ht.trans_le (R.eval_mono _ ((test hq).rev z) ((test hc).rev x) (fun y => ?_))
  have := h' (show dist (x*y⁻¹) (z*y⁻¹) < r by rw [dist_mul_right]; exact hx)
  by_cases hy : 0 < Q (z*y⁻¹)
  · cash [hs _ hy]
  · cash [P.nonneg (x*y⁻¹)]

theorem isOpen_excess [WindowPNT] (l : Ultrafilter ℝ) (w : ℝ) (hc : Continuous P) :
    IsOpen (R.excess l w P) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  obtain ⟨U,hU,ε,hε,h⟩ := R.local_excess hc hz
  exact mem_of_superset hU (fun x hx => ⟨ε,hε,h.mono fun _ ht => ht x hx⟩)

theorem integral_rev (f : Z G → ℝ) (z : Z G) :
    (∫ y, f (z*y⁻¹) ∂κ G) = ∫ y, f y ∂κ G := by
  rw [integral_inv_eq_self (fun y => f (z*y)), integral_mul_left_eq_self]

theorem excess_univ (hed : R.EqDist) (l : Ultrafilter ℝ) (hl : (l : Filter ℝ) ≤ atTop)
    (w : ℝ) (P : Profile G) (hc : Continuous P) (hm : w < P.mass) :
    R.excess l w P = Set.univ := by
  refine eq_univ_of_forall (fun z => ⟨(P.mass-w)/2, by cash, ?_⟩)
  simp_rw [D_eq]
  have h := (hed _ ((test hc).rev z).cont ((test hc).rev z).compact).mono_left hl
  rw [integral_rev] at h
  exact h.eventually (lt_mem_nhds (show w + (P.mass-w)/2 < P.mass by cash))

theorem bump {X : Type*} [TopologicalSpace X] [R1Space X] [LocallyCompactSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ b : X → ℝ, Test b ∧ (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≤ 1) ∧
      (∀ x ∈ K, b x = 1) ∧ tsupport b ⊆ U := by
  obtain ⟨b,hb,hc,hs,h'⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU h
  exact ⟨b,⟨b.continuous,hc⟩,fun x => (h' x).1,fun x => (h' x).2,fun _ hx => hb hx, hs⟩

theorem Test.majorant (hf : Test f) :
    ∃ q : ℝ → ℝ, Test q ∧ ∀ y, |f y| ≤ q y.t := by
  obtain ⟨b,hb,hb',_,he,_⟩ :=
    bump (hf.compact.image Z.continuous_t) isOpen_univ (subset_univ _)
  obtain ⟨c,hc⟩ := hf.bounded
  refine ⟨fun x => c*b x, hb.const_mul _, fun y => ?_⟩
  by_cases hy : f y = 0
  · cash [hb' y.t, hc y]
  dsimp
  rw [he _ (mem_image_of_mem _ (subset_tsupport _ hy)), mul_one]
  exact hc y

theorem eqDist_of_no_excess [WindowPNT] (hS : S ∈ cofinite)
    (h : ∀ (l : Ultrafilter ℝ), (l : Filter ℝ) ≤ atTop →
      ∀ (P : Profile G), Continuous P → ∀ w : ℝ, P.mass < w → 1 ∉ R.excess l w P) :
    R.EqDist := by
  intro f hc hk
  have hf : Test f := ⟨hc,hk⟩
  refine (tendsto_iff_ultrafilter (fun t => R.eval t f) _ _).mpr ?_
  intro l hl
  have upper {g : Z G → ℝ} (hg : Test g) (hn : ∀ y, 0 ≤ g y) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in (l : Filter ℝ), R.eval t g < (∫ y, g y ∂κ G) + ε := by
    let P := (hg.rev 1).profile (fun y => hn _)
    rw [← integral_rev g 1]
    change ∀ᶠ t in (l : Filter ℝ), R.eval t g < P.mass + ε
    refine (Ultrafilter.eventually_or.mp (.of_forall fun t => lt_or_ge _ _)).resolve_right ?_
    intro hge
    refine h l hl P (hg.rev 1).cont (P.mass + ε/2) (by cash) ⟨ε/4, by cash, ?_⟩
    filter_upwards [hge] with t ht
    rw [D_eq, show (fun y => P (1 * y⁻¹)) = g by
      funext y; change g (1*(1*y⁻¹)⁻¹) = _; simp]
    cash
  obtain ⟨q,hq,hqf⟩ := hf.majorant
  have ht := (R.tendsto_time hS hq).mono_left hl
  rw [← hq.integral_time (G := G)] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [
    upper (hq.time.add hf) (fun y => by cash [hqf y]) (ε/2) (by cash),
    upper (hq.time.sub hf) (fun y => by cash [hqf y]) (ε/2) (by cash),
    Metric.tendsto_nhds.mp ht (ε/2) (by cash)] with t h₁ h₂ h₃
  rw [R.eval_add t hq.time hf, integral_add hq.time.integrable hf.integrable] at h₁
  rw [R.eval_sub t hq.time hf, integral_sub hq.time.integrable hf.integrable] at h₂
  cash

/-- Would-be support of the ultralimit measure. -/
def support (l : Ultrafilter ℝ) : Set (Z G) :=
  {z | ∀ f : Z G → ℝ, Test f → (∀ y, 0 ≤ f y) →
    Tendsto (fun t => R.eval t f) (l : Filter ℝ) (𝓝 0) → f z ≤ 0}

theorem isClosed_support (l : Ultrafilter ℝ) : IsClosed (R.support l) := by
  simp_rw [support, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun hf => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le hf.cont continuous_const

variable {l : Ultrafilter ℝ}

theorem lower_support {z : Z G} (hz : z ∈ R.support l)
    (hf : Test f) (hn : ∀ y, 0 ≤ f y) (hfz : 0 < f z) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in (l : Filter ℝ), c < R.eval t f := by
  by_contra! h
  refine hfz.not_ge (hz f hf hn (Metric.tendsto_nhds.mpr fun ε hε => ?_))
  have hle := h (ε/2) (by cash)
  exact hle.mono (fun t ht => by cash [R.eval_nonneg t hn])

private theorem dominate (hf : Test f) (hv : ∀ y ∈ R.support l, f y = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : Z G → ℝ, Test g ∧ (∀ y, 0 ≤ g y) ∧
      Tendsto (fun t => R.eval t g) (l : Filter ℝ) (𝓝 0) ∧
      ∀ y ∈ tsupport f, |f y| ≤ g y + δ := by
  refine hf.compact.induction_on (p := fun K => ∃ g : Z G → ℝ, Test g ∧ (∀ y, 0 ≤ g y) ∧
      Tendsto (fun t => R.eval t g) (l : Filter ℝ) (𝓝 0) ∧
      ∀ y ∈ K, |f y| ≤ g y + δ) ?_ ?_ ?_ ?_
  · refine ⟨_,Test.zero,fun _ => le_rfl,?_,by simp⟩
    simp only [eval_zero]
    exact tendsto_const_nhds
  · rintro _ _ h ⟨g,hg,hn,ht,hm⟩
    exact ⟨g,hg,hn,ht,fun _ hy => hm _ (h hy)⟩
  · rintro _ _ ⟨g,hg,hn,ht,hm⟩ ⟨g',hg',hn',ht',hm'⟩
    refine ⟨_,hg.add hg',fun y => add_nonneg (hn y) (hn' y), ?_, ?_⟩
    · simp only [eval_add _ _ hg hg']
      simpa using ht.add ht'
    · rintro y (hy | hy)
      · cash [hm y hy, hn' y]
      · cash [hm' y hy, hn y]
  intro x _
  obtain ⟨g,hg,hn,ht,hx⟩ : ∃ g : Z G → ℝ, Test g ∧ (∀ y, 0 ≤ g y) ∧
      Tendsto (fun t => R.eval t g) (l : Filter ℝ) (𝓝 0) ∧ |f x| < g x + δ := by
    by_cases h : x ∈ R.support l
    · refine ⟨_,Test.zero,fun _ => le_rfl,?_,by cash [hv x h]⟩
      simp only [eval_zero]
      exact tendsto_const_nhds
    · simp only [support, mem_ofPred] at h
      push Not at h
      obtain ⟨g,hg,hn,ht,hx⟩ := h
      let c := |f x| / g x
      have hc : 0 ≤ c := by cash
      refine ⟨_,hg.const_mul c,fun y => mul_nonneg hc (hn y), ?_, by cash⟩
      simp only [eval_const_mul]
      simpa using ht.const_mul c
  refine ⟨{y | |f y| < g y + δ}, mem_nhdsWithin_of_mem_nhds ?_, g,hg,hn,ht,
    fun _ hy => le_of_lt hy⟩
  exact (isOpen_lt hf.cont.abs (hg.cont.add continuous_const)).mem_nhds hx

variable [WindowPNT]

theorem tendsto_zero_of_support (hf : Test f) (hv : ∀ y ∈ R.support l, f y = 0) :
    Tendsto (fun t => R.eval t f) (l : Filter ℝ) (𝓝 0) := by
  obtain ⟨b,hb,hn,h₁,he,_⟩ := bump hf.compact isOpen_univ (subset_univ _)
  obtain ⟨s,u,_,hs⟩ := support_interval hb.compact Z.continuous_t
  obtain ⟨C,hC,h⟩ := R.uniform_bound s u
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := (ε/2)/C
  obtain ⟨g,hg,hg',ht,hm⟩ := R.dominate hf hv δ (by cash)
  have hle (y) : |f y| ≤ g y + δ * b y := by
    by_cases hy : f y = 0
    · cash [hg' y, hn y]
    have hy' := subset_tsupport _ hy
    cash [he y hy', hm y hy']
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε/2 by cash))] with t ht
  have hi := R.eval_mono t hf (hg.add (hb.const_mul δ)) (fun y => by cash [hle y])
  have lo := R.eval_mono t (hf.const_mul (-1)) (hg.add (hb.const_mul δ))
    (fun y => by cash [hle y])
  rw [R.eval_add t hg (hb.const_mul δ), eval_const_mul] at hi
  rw [R.eval_add t hg (hb.const_mul δ), eval_const_mul, eval_const_mul] at lo
  cash [h t b hb hs 1 zero_le_one h₁, show δ*C = ε/2 by cash]

theorem time_support (hS : S ∈ cofinite) (hl : (l : Filter ℝ) ≤ atTop) (x : ℝ) :
    ∃ z ∈ R.support l, z.t = x := by
  change x ∈ Z.t '' (R.support l)
  by_contra hx
  have hc : IsClosedMap (Z.t (G := G)) :=
    isClosedMap_fst_of_compactSpace.comp (Z.prodHomeo G).isClosedMap
  obtain ⟨b,hb,hn,_,he,hs⟩ := bump isCompact_singleton
    (hc _ (R.isClosed_support l)).isOpen_compl (singleton_subset_iff.mpr hx)
  have hp : 0 < ∫ t, b t :=
    integral_pos_of_integrable_nonneg_nonzero hb.cont hb.integrable hn (by
      rw [he x (mem_singleton x)]; exact one_ne_zero)
  refine hp.ne' (tendsto_nhds_unique ((R.tendsto_time hS hb).mono_left hl)
    (R.tendsto_zero_of_support hb.time (fun y hy => ?_)))
  exact by_contra fun h => hs (subset_tsupport _ h) (mem_image_of_mem _ hy)

theorem cosetPNT_of_support (hS : S ∈ cofinite) (hl : (l : Filter ℝ) ≤ atTop)
    (H : ClosedSubgroup G) (h : ∀ y ∈ R.support l, y.g ∈ H) :
    R.CosetPNT l H := by
  intro P hc hp g
  let z := Z.mk 0 g
  let f (y : Z G) := P (z*y⁻¹)
  have hf : Test f := (test hc).rev z
  let q (x : ℝ) := f (Z.e x)
  have hq : Test q := ⟨hf.cont.comp Z.continuous_e, .of_support_subset_isCompact
    (hf.compact.image Z.continuous_t) (fun x hx => ⟨Z.e x, subset_tsupport f hx, rfl⟩)⟩
  have hv (y) (hy : y ∈ R.support l) : f y - q y.t = 0 := by
    apply sub_eq_zero.mpr
    unfold q f
    rw [show z*y⁻¹ = z * (Z.e y.t)⁻¹ * Z.mk 0 (y.g)⁻¹ by ext1 <;> simp]
    exact hp _ _ (H.inv_mem (h y hy))
  have ht := ((R.tendsto_zero_of_support (hf.sub hq.time) hv).add
    ((R.tendsto_time hS hq).mono_left hl))
  simp only [eval_sub _ _ hf hq.time, sub_add_cancel, zero_add] at ht
  have he : q = fun x => P (Z.mk (-x) g) := by
    funext x
    unfold q f
    rw [show z*(Z.e x)⁻¹ = Z.mk (-x) g by ext1 <;> simp [z]]
  rw [he, integral_neg_eq_self (fun x => P (Z.mk x g))] at ht
  refine ht.congr' (.of_forall fun t => ?_)
  dsimp only
  rw [show Z.mk t g = Z.e t * z by ext1 <;> simp [z], D_eq]

theorem cosetPNT_of_mem (hS : S ∈ cofinite)
    (l : Ultrafilter ℝ) (hl : (l : Filter ℝ) ≤ atTop)
    (H : ClosedSubgroup G) (hmem : ∀ p, ∀ᵐ h ∂(R.μ p), h ∈ H) :
    R.CosetPNT l H := by
  refine R.cosetPNT_of_support hS hl H (fun z hz => ?_)
  by_contra h
  obtain ⟨b,hb,hn,_,he,hs⟩ := bump (K := {z}) isCompact_singleton
    (H.isClosed'.preimage Z.continuous_g).isOpen_compl (singleton_subset_iff.mpr h)
  have heval (t : ℝ) : R.eval t b = 0 := by
    rw [← R.eval_zero t]
    unfold eval term
    refine tsum_congr fun p => ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [hmem p] with g hg
    by_contra h'
    exact hs (subset_tsupport b h') hg
  have := hz b hb hn (by simp_rw [heval]; exact tendsto_const_nhds)
  exact not_le_of_gt zero_lt_one (he z (mem_singleton _) ▸ this)

end OAI.NumberTheory.BSD.RotLaw
