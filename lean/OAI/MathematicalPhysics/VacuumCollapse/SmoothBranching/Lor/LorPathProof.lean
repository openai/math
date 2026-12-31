module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar

/-!
# Proof of causal path theory
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false
noncomputable section

open Cone.Extensions SmoothBranching.Extensions
open _root_.Matrix _root_.Filter _root_.Set
open scoped Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {M N : Mfd 4} {g : Lor M} {h : Lor N} {p : ℝ → M}
  {I J : Set ℝ} {t : ℝ} {x y : M} {f : M → ℝ} {v : V 4} {U : Set M}

/-! ## Calculus on curves -/

lemma TimelikeGerm.map {F : M → N} (hp : g.TimelikeGerm p I t) (ht : t ∈ I)
    (cd : CdAt M N 1 F (p t))
    (k : ∀ v, g.time (p t) v → h.time (F (p t)) (jac M N F (p t) *ᵥ v)) :
    h.TimelikeGerm (F ∘ p) I t := by
  obtain ⟨q, eq, hc, c, cp, hv⟩ := hp
  rw [eq.eq_of_nhdsWithin ht] at cd k
  refine ⟨F ∘ q, eq.fun_comp F, cd.comp (M := line) t hc, c, cp, ?_⟩
  rw [vel_comp t cd hc, ← mulVec_smul]
  exact k _ hv

lemma TimelikeGerm.reparam {φ : ℝ → ℝ} (hp : g.TimelikeGerm p I (φ t))
    (hc : ContDiffAt ℝ 1 φ t) (hd : 0 < deriv φ t)
    (hm : ∀ᶠ s in 𝓝[J] t, φ s ∈ I) : g.TimelikeGerm (p ∘ φ) J t := by
  obtain ⟨q, eq, hq, c, cp, hv⟩ := hp
  have hi := tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.continuousWithinAt, hm⟩
  refine ⟨q ∘ φ, eq.comp_tendsto hi,
    hq.comp (M := line) t ((cdAt_iff_contDiffAt line line).mpr hc),
    _, div_pos cp hd, ?_⟩
  rw [((hq.hasVelAt le_rfl).scomp t (hc.differentiableAt one_ne_zero).hasDerivAt).vel,
    smul_smul, div_mul_cancel₀ _ hd.ne']
  exact hv

lemma TimelikeGerm.reverse (hp : g.TimelikeGerm p I (-t))
    (hm : MapsTo Neg.neg J I) : g.reverse.TimelikeGerm (p ∘ Neg.neg) J t := by
  obtain ⟨q, eq, hq, c, cp, hv⟩ := hp
  have hi := (continuousWithinAt_id (x := t)).neg.tendsto_nhdsWithin hm
  have cd : CdAt line line 1 Neg.neg t :=
    (cdAt_iff_contDiffAt line line).mpr contDiffAt_id.neg
  refine ⟨q ∘ Neg.neg, eq.comp_tendsto hi, hq.comp (M := line) t cd, c, cp, ?_⟩
  rw [((hq.hasVelAt le_rfl).scomp t (hasDerivAt_neg t)).vel, neg_one_smul, smul_neg]
  exact ((g.cone _).reverse_time _).mpr (by rw [neg_neg]; exact hv)

lemma sided {φ : ℝ → ℝ} (hc : ContDiffAt ℝ 1 φ t) (hd : 0 < deriv φ t) :
    ∀ᶠ s in 𝓝 t, (s ≤ t → φ s ≤ φ t) ∧ (t ≤ s → φ t ≤ φ s) := by
  have ev := (hc.differentiableAt one_ne_zero).hasDerivAt.tendsto_slope.eventually
    (lt_mem_nhds hd)
  filter_upwards [eventually_nhdsWithin_iff.mp ev] with s hs
  constructor
  · intro h
    rcases h.eq_or_lt with rfl|lt
    · exact le_rfl
    have pos := hs lt.ne
    rw [slope_comm, slope_def_field] at pos
    exact sub_nonneg.mp ((div_pos_iff_of_pos_right (sub_pos.mpr lt)).mp pos).le
  · intro h
    rcases h.eq_or_lt with rfl|lt
    · exact le_rfl
    have pos := hs lt.ne'
    rw [slope_def_field] at pos
    exact sub_nonneg.mp ((div_pos_iff_of_pos_right (sub_pos.mpr lt)).mp pos).le

lemma velocity (hp : g.TimelikeGerm p I t) (ht : t ∈ I) (hg : (g.cone (p t)).Good) :
    ∃ v, HasVelWithinAt M p v I t ∧ g.time (p t) v := by
  obtain ⟨q, eq, hc, c, cp, hv⟩ := hp
  refine ⟨_, (hc.hasVelAt le_rfl).hasVelWithinAt.congr_of_eventuallyEq_of_mem eq ht,
    (hg.time_smul_iff cp).mp ?_⟩
  rw [eq.eq_of_nhdsWithin ht]
  exact hv

lemma causalOn_of_right (hc : ContinuousOn p I)
    (h : ∀ t ∈ I, ∃ v, HasVelWithinAt M p v (I ∩ Ici t) t ∧ g.causal (p t) v) :
    g.CausalOn p I := by
  refine ⟨hc, ?_⟩
  intro f a b hab sub hf
  have cf : ContinuousOn (f ∘ p) (Icc a b) :=
    fun t ht => (hf t ht).cdAt.continuousAt.comp_continuousWithinAt (hc.mono sub t ht)
  have vel : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt (f ∘ p) d (Ici t) t ∧ 0 ≤ d := by
    intro t ht
    have ti := Ico_subset_Icc_self ht
    obtain ⟨v, hv, vc⟩ := h t (sub ti)
    have hn : I ∩ Ici t ∈ 𝓝[≥] t :=
      mem_of_superset (Icc_mem_nhdsGE ht.2) fun _ hs =>
        ⟨sub ⟨ht.1.trans hs.1, hs.2⟩, hs.1⟩
    exact ⟨_, hasVelWithinAt_line_iff.mp
      (((hf t ti).cdAt.hasJacAt le_rfl).comp_hasVelWithinAt t
        (hv.mono_of_mem_nhdsWithin hn)), (hf t ti).nonneg v vc⟩
  choose! d hd nonneg using vel
  exact image_le_of_deriv_right_le_deriv_boundary continuousOn_const
    (f' := fun _ => 0) (fun _ _ => hasDerivWithinAt_const ..)
    le_rfl cf hd nonneg (right_mem_Icc.mpr hab)

lemma causalOn_of_velWithin
    (h : ∀ t ∈ I, ∃ v, HasVelWithinAt M p v I t ∧ g.causal (p t) v) :
    g.CausalOn p I := by
  apply causalOn_of_right
  · intro t ht
    obtain ⟨_, hv, _⟩ := h t ht
    exact hv.continuousWithinAt
  · intro t ht
    obtain ⟨_, hv, vc⟩ := h t ht
    exact ⟨_, hv.mono inter_subset_left, vc⟩

lemma d_neg (hf : CdAt M line 1 f x) :
    jac M line (-f) x *ᵥ v = jac M line f x *ᵥ (-v) := by
  have e : jac M line (-f) x = -jac M line f x := (hf.hasJacAt le_rfl).neg.jac
  rw [e, neg_mulVec, mulVec_neg]

lemma neg_test (hf : g.reverse.WTimeAt f x) : g.WTimeAt (-f) x := by
  refine ⟨hf.cdAt.neg, fun v hv => ?_⟩
  rw [d_neg hf.cdAt]
  exact hf.nonneg _ (((g.cone _).reverse_causal _).mpr (by rw [neg_neg]; exact hv))

public theorem pathCalc : PathCalc where
  map_causalOn hp cd k := by
    refine ⟨fun t ht => (cd t ht).continuousAt.comp_continuousWithinAt
      (hp.continuousOn t ht), ?_⟩
    intro f a b hab sub hf
    apply hp.test_le (f ∘ _) hab sub
    intro t ht
    have c := cd t (sub ht)
    have d := (hf t ht).cdAt
    refine ⟨d.comp _ c, fun v hv => ?_⟩
    rw [jac_comp _ d c, ← mulVec_mulVec]
    exact (hf t ht).nonneg _ (k t (sub ht) v hv)
  map_timelikeOn hp cd k :=
    ⟨fun t ht => (hp.left t ht).map ⟨ht, le_refl t⟩ (cd t ht) (k t ht),
     fun t ht => (hp.right t ht).map ⟨ht, le_refl t⟩ (cd t ht) (k t ht)⟩
  pull_temporalAt hf cd k := by
    refine ⟨hf.cdAt.comp _ cd, fun v hv vn => ?_⟩
    rw [jac_comp _ hf.cdAt cd, ← mulVec_mulVec]
    exact hf.pos _ (k v hv vn).1 (k v hv vn).2
  reverse_temporalAt {M g f x} hf := by
    refine ⟨hf.cdAt.neg, fun v hv vn => ?_⟩
    rw [d_neg hf.cdAt]
    exact hf.pos _ (((g.cone x).reverse_causal v).mp hv) (neg_ne_zero.mpr vn)
  timelikeOn_reparam hp hi hc hd := by
    constructor
    · intro t ht
      refine (hp.left _ (hi ht)).reparam (hc t ht) (hd t ht) ?_
      filter_upwards [self_mem_nhdsWithin, (sided (hc t ht) (hd t ht)).filter_mono
        nhdsWithin_le_nhds] with s hs k
      exact ⟨hi hs.1, k.1 hs.2⟩
    · intro t ht
      refine (hp.right _ (hi ht)).reparam (hc t ht) (hd t ht) ?_
      filter_upwards [self_mem_nhdsWithin, (sided (hc t ht) (hd t ht)).filter_mono
        nhdsWithin_le_nhds] with s hs k
      exact ⟨hi hs.1, k.2 hs.2⟩
  timelikeOn_reverse hp :=
    ⟨fun t ht => (hp.right (-t) ht).reverse fun s hs =>
       ⟨hs.1, neg_le_neg (show s ≤ t from hs.2)⟩,
     fun t ht => (hp.left (-t) ht).reverse fun s hs =>
       ⟨hs.1, neg_le_neg (show t ≤ s from hs.2)⟩⟩
  causalOn_reverse {M g p I} hp := by
    refine ⟨hp.continuousOn.comp continuousOn_id.neg (fun _ ht => ht), ?_⟩
    intro f a b hab sub hf
    have i (t) (ht : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b :=
      ⟨le_neg.mpr ht.2, neg_le.mpr ht.1⟩
    apply neg_le_neg_iff.mp
    apply hp.test_le (-f) (neg_le_neg hab)
    · intro t ht
      rw [← neg_neg t]
      exact sub (i t ht)
    · intro t ht
      rw [← neg_neg t]
      exact neg_test (hf _ (i t ht))
  causalOn_of_hasVelWithinAt := causalOn_of_velWithin
  causalOn_of_vel hc hv := causalOn_of_velWithin fun t ht =>
    ⟨_, ((hc t ht).hasVelAt le_rfl).hasVelWithinAt, hv t ht⟩
  timelikeGerm_velocity := velocity
  timelikeOn_causalOn hp hg := causalOn_of_right hp.continuousOn fun t ht => by
    obtain ⟨_, hv, vt⟩ := velocity (hp.right t ht) ⟨ht, le_refl t⟩ (hg t ht)
    exact ⟨_, hv, (hg t ht).causal_of_time vt⟩
  causalOn_of_deriv hc hv := causalOn_of_velWithin fun t ht =>
    ⟨_, (hasVelAt_flat_iff.mpr (hc t ht).hasDerivAt).hasVelWithinAt, hv t ht⟩
  timelikeOn_of_deriv hc hv := .of_vel
    (fun t ht => (cdAt_iff_contDiffAt line (flat 4)).mpr (hc t ht))
    fun t ht => by
      rw [vel_eq_deriv_chart]
      exact hv t ht

attribute [local instance] pathCalc

/-! ## Temporal functions: local existence and persistence -/

variable {τ : M → ℝ} {e : OpenPartialHomeomorph M (V 4)}
  {ι : Type} {l : Filter ι} {G : ι → Lor M} {X : ι → M}

lemma temporal_chart_iff (he : IsChart M 1 e) (hx : x ∈ e.source)
    (hf : CdAt M line 1 f x) :
    g.TemporalAt f x ↔
    ((g.inChart e).cone (e x)).temporal (jac (flat 4) line (f ∘ e.symm) (e x) 0) := by
  have ht := e.map_source hx
  let A := jac (flat 4) M e.symm (e x)
  have eq : jac (flat 4) line (f ∘ e.symm) (e x) 0 = Aᵀ *ᵥ jac M line f x 0 := by
    rw [jac_comp _ (by rwa [e.left_inv hx]) (he.symm_cdAt ht),
      e.left_inv hx, mulVec_transpose]
    rfl
  rw [eq]
  change _ ↔ ((g.cone (e.symm (e x))).pull A).temporal _
  rw [e.left_inv hx, Cone.pull_temporal _ (he.det_jac_symm_ne ht)]
  exact ⟨fun h => h.pos, fun h => ⟨hf, h⟩⟩

lemma perturb_jac (hτ : CdAt M line 1 τ x) (hf : CdAt M line 1 f x) (c : ℝ) :
    jac M line (fun y => τ y + c * f y) x 0 =
      jac M line τ x 0 + c • jac M line f x 0 :=
  congrArg (fun A : Mat 1 4 => A 0)
    ((hτ.hasJacAt le_rfl).add ((hf.hasJacAt le_rfl).const_smul c)).jac

lemma perturb_cd (hτ : CdAt M line 1 τ x) (hf : CdAt M line 1 f x) (c : ℝ) :
    CdAt M line 1 (fun y => τ y + c * f y) x :=
  hτ.add (cdAt_const.mul hf)

lemma row_continuous {F : V 4 → ℝ} {z : V 4} (hf : CdAt (flat 4) line 1 F z) :
    ContinuousAt (fun y => jac (flat 4) line F y 0) z := by
  simp only [jac_eq_fderiv (flat 4) line]
  have row : Continuous (fun A : Mat 1 4 => A 0) :=
    continuous_pi (continuous_id.matrix_elem 0)
  exact (row.comp (linCL (flat 4) line).symm.continuous).continuousAt.comp
    (((cdAt_iff_contDiffAt (flat 4) line).mp hf).continuousAt_fderiv one_ne_zero)

lemma perturb_limit (hτ : g.TemporalAt τ x) (hf : CdAt M line 1 f x)
    (base : Tendsto X l (𝓝 x))
    (lim : Tendsto (fun i => ((G i).inChart (M.chart x)).cone (M.chart x (X i))) l
      (𝓝 ((g.inChart (M.chart x)).cone (M.chart x x))))
    {c : ι → ℝ} (hc : Tendsto c l (𝓝 0)) :
    ∀ᶠ i in l, (G i).TemporalAt (fun y => τ y + c i * f y) (X i) := by
  let e := M.chart x
  have hx := M.mem x
  let D (F : M → ℝ) z := jac (flat 4) line (F ∘ e.symm) (e z) 0
  have dlim {F : M → ℝ} (h : CdAt M line 1 F x) :
      Tendsto (fun i => D F (X i)) l (𝓝 (D F x)) :=
    (row_continuous (cdAt_iff_forall_chart_symm.mp h x hx)).tendsto.comp
      ((e.continuousAt hx).tendsto.comp base)
  have dpert : Tendsto (fun i => D τ (X i) + c i • D f (X i)) l (𝓝 (D τ x)) := by
    simpa only [zero_smul, add_zero] using (dlim hτ.cdAt).add (hc.smul (dlim hf))
  have ev := lim.eventually_temporal dpert
    ((temporal_chart_iff (M.isChart x) hx hτ.cdAt).mp hτ)
  filter_upwards [ev, base (e.open_source.mem_nhds hx),
    base.eventually (hτ.cdAt.eventually M.reg_one reg_line (by decide)),
    base.eventually (hf.eventually M.reg_one reg_line (by decide))]
    with i hi hs ht hf'
  refine (temporal_chart_iff (M.isChart x) hs (perturb_cd ht hf' (c i))).mpr ?_
  have eq : D (fun y => τ y + c i * f y) (X i) = D τ (X i) + c i • D f (X i) :=
    perturb_jac (cdAt_iff_forall_chart_symm.mp ht x hs)
      (cdAt_iff_forall_chart_symm.mp hf' x hs) _
  rw [← eq] at hi
  exact hi

lemma temporal_limit (hτ : g.TemporalAt τ x) (lim : g.ConeLimit l G X x) :
    ∀ᶠ i in l, (G i).TemporalAt τ (X i) := by
  simpa only [zero_mul, add_zero] using
    perturb_limit hτ hτ.cdAt lim.base (lim.chart x (M.mem x)) tendsto_const_nhds

lemma temporal_ev (hτ : g.TemporalAt τ x) (hg : g.GoodOn U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[U] x, g.TemporalAt τ y :=
  temporal_limit hτ ⟨hg.good _ hx, eventually_nhdsWithin_of_forall (hg.good ·),
    continuousWithinAt_id, hg.cont x hx⟩

lemma tube {Y : Type} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {P : ι → Y → Prop} (h : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝[K] y, P z.1 z.2) :
    ∀ᶠ i in l, ∀ y ∈ K, P i y := by
  have ev : ∀ᶠ z in l ×ˢ 𝓝ˢ K, z.2 ∈ K → P z.1 z.2 := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro y hy
    obtain ⟨A, ha, B, hb, sub⟩ := mem_prod_iff.mp (h y hy)
    obtain ⟨C, hc, cb⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hb
    exact mem_prod_iff.mpr ⟨A, ha, C, hc, fun z hz hk => sub ⟨hz.1, cb ⟨hz.2, hk⟩⟩⟩
  exact ev.curry.mono fun _ hi y hy => hi.self_of_nhdsSet y hy hy

lemma perturb_compact (hτ : g.TemporalOn τ U) (hg : g.GoodOn U) (hc : IsCompact U)
    (hf : ∀ x ∈ U, CdAt M line 1 f x) :
    ∀ᶠ ε : ℝ in 𝓝 0, g.TemporalOn (fun y => τ y + ε * f y) U := by
  apply tube hc
  intro x hx
  exact perturb_limit (hτ x hx) (hf x hx) (tendsto_snd.mono_right nhdsWithin_le_nhds)
    ((hg.cont x hx x (M.mem x)).tendsto.comp tendsto_snd) tendsto_fst

lemma temporal_dot {w : V 4} (hw : (g.cone x).temporal w) :
    g.TemporalAt (fun y => w ⬝ᵥ M.chart x y) x := by
  let A : Mat 1 4 := replicateRow _ w
  let L := linCL (flat 4) line A
  have hj : HasJacAt (flat 4) line L A (M.chart x x) :=
    (hasJacAt_iff_hasFDerivAt (flat 4) line).mpr L.hasFDerivAt
  have hd := (cdAt_iff_contDiffAt (flat 4) line (k := 1)).mpr
    (L.contDiff.contDiffAt (x := M.chart x x))
  change g.TemporalAt (L ∘ M.chart x) x
  refine ⟨hd.comp x ((M.isChart x).cdAt (M.mem x)), ?_⟩
  rw [(hj.comp x hasJacAt_chart).jac, Matrix.mul_one]
  exact hw

lemma temporal_ex (hg : (g.cone x).Good) : ∃ τ, g.TemporalAt τ x := by
  obtain ⟨_, hw⟩ := hg.exists_temporal
  exact ⟨_, temporal_dot hw⟩

/-! ## Limit of causal paths

Strict tests persist around the compact interval. General tests can be perturbed
to strict tests locally. -/

lemma temporal_of_weak (hf : g.WTimeAt f x) (hτ : g.TemporalAt τ x)
    {c : ℝ} (hc : 0 < c) : g.TemporalAt (fun y => f y + c * τ y) x := by
  refine ⟨perturb_cd hf.cdAt hτ.cdAt c, fun v hv vn => ?_⟩
  change 0 < jac M line (fun y => f y + c * τ y) x 0 ⬝ᵥ v
  rw [perturb_jac hf.cdAt hτ.cdAt, add_dotProduct, smul_dotProduct, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (hf.nonneg _ hv) (mul_pos hc (hτ.pos _ hv vn))

lemma causal_of_strict (hg : g.GoodOn U) (m : MapsTo p I U) (hp : ContinuousOn p I)
    (test : ∀ f {a b}, a ≤ b → Icc a b ⊆ I →
      (∀ t ∈ Icc a b, g.TemporalAt f (p t)) → f (p a) ≤ f (p b)) :
    g.CausalOn p I := by
  refine ⟨hp, ?_⟩
  intro f a b hab sub hf
  rcases hab.eq_or_lt with rfl|lt
  · exact le_rfl
  refine chain_Icc_of_local (fun u v => f (p u) ≤ f (p v)) lt (fun h => le_trans h) ?_
  intro t ht
  obtain ⟨τ, hτ⟩ := temporal_ex (hg.good _ (m (sub ht)))
  have ev := ((hp.mono sub t ht).tendsto_nhdsWithin (m.mono_left sub)).eventually
    (temporal_ev hτ hg (m (sub ht)))
  refine ⟨Icc a b ∩ _, inter_mem self_mem_nhdsWithin ev, ?_⟩
  intro u v huv sub'
  have lim (x : M) : Tendsto (fun c => f x + c * τ x) (𝓝[>] 0) (𝓝 (f x)) := by
    have k : ContinuousWithinAt (fun c => f x + c * τ x) (Ioi 0) 0 :=
      continuousWithinAt_const.add (continuousWithinAt_id.mul continuousWithinAt_const)
    simpa using k.tendsto
  refine le_of_tendsto_of_tendsto (lim _) (lim _) ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact test (fun x => f x + c * τ x) huv.le (fun _ hs => sub (sub' hs).1)
    fun s hs => temporal_of_weak (hf s (sub' hs).1) (sub' hs).2 hc

lemma limit_causal [l.NeBot] {P : ι → ℝ → M} {J : ι → Set ℝ}
    (hg : g.GoodOn U) (m : MapsTo p I U) (hp : ContinuousOn p I)
    (hP : ∀ᶠ i in l, (G i).CausalOn (P i) (J i))
    (hJ : ∀ t ∈ I, ∀ᶠ z in l ×ˢ 𝓝[I] t, z.2 ∈ J z.1)
    (lim : ∀ t ∈ I, g.ConeLimit (l ×ˢ 𝓝[I] t)
      (fun z => G z.1) (fun z => P z.1 z.2) (p t)) :
    g.CausalOn p I := by
  refine causal_of_strict hg m hp ?_
  intro f a b hab sub hf
  have ev : ∀ᶠ i in l, ∀ t ∈ Icc a b, t ∈ J i ∧ (G i).TemporalAt f (P i t) :=
    tube isCompact_Icc fun t ht =>
      ((hJ t (sub ht)).and (temporal_limit (hf t ht) (lim t (sub ht)))).filter_mono
        (Filter.prod_mono le_rfl (nhdsWithin_mono _ sub))
  have k (t) (ht : t ∈ Icc a b) : Tendsto (fun i => f (P i t)) l (𝓝 (f (p t))) :=
    (hf t ht).cdAt.continuousAt.tendsto.comp
      ((lim t (sub ht)).base.comp (tendsto_id.prodMk (tendsto_const_nhdsWithin (sub ht))))
  refine le_of_tendsto_of_tendsto (k a (left_mem_Icc.mpr hab)) (k b (right_mem_Icc.mpr hab)) ?_
  filter_upwards [hP, ev] with i hi he
  exact hi.test_le f hab (fun _ ht => (he _ ht).1) fun t ht => (he t ht).2.wTimeAt

/-! ## Chord induction

Timelike case: replace short one-sided pieces by their chords. Causal
case: pauses force a reflexivity exception, and we normalize chords
rather than using elapsed parameter time to scale them. For every possible
direction, either local chord control applies or a linear temporal test
excludes it; use compactness of the sphere to get uniform shortness. -/

variable {R : M → M → Prop}

lemma TimelikeGerm.chords (hp : g.TimelikeGerm p I t) (ht : t ∈ I)
    (m : MapsTo p I U) (loc : ∀ v, g.time (p t) v → HoldsAlong R U (p t) v) :
    ∀ᶠ s in 𝓝[I] t, (s < t → R (p s) (p t)) ∧ (t < s → R (p t) (p s)) := by
  obtain ⟨q, e, hc, c, cp, hv⟩ := hp
  have der := (hc.hasVelAt le_rfl).hasVelWithinAt.congr_of_eventuallyEq_of_mem e ht
  rw [← e.eq_of_nhdsWithin ht] at hv
  obtain ⟨D, dn, ev⟩ := loc _ hv
  have lim := (hasDerivWithinAt_iff_tendsto_slope.mp
    (hasVelWithinAt_iff_chart.mp der).2).const_smul c
  filter_upwards [(der.continuousWithinAt.tendsto_nhdsWithin m).eventually ev,
    self_mem_nhdsWithin,
    (eventually_nhdsWithin_iff.mp (lim.eventually dn)).filter_mono nhdsWithin_le_nhds]
    with s he hs hd
  by_cases ne : s = t
  · simp [ne]
  have mem := hd ⟨hs, ne⟩
  rw [slope_def_module, smul_smul] at mem
  exact ⟨fun lt => (he _ mem).2 (mul_neg_of_pos_of_neg cp (inv_neg''.mpr (sub_neg.mpr lt))),
    fun lt => (he _ mem).1 (mul_pos cp (inv_pos.mpr (sub_pos.mpr lt)))⟩

lemma chords_chron (hxy : g.Chron U x y) (R : M → M → Prop)
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (loc : ∀ x ∈ U, ∀ v, g.time x v → HoldsAlong R U x v) :
    R x y := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := hxy
  refine chain_Icc (fun s t => R (p s) (p t)) zero_lt_one (fun i => trans i) ?_
  intro t ht
  have l := (hp.left t ht).chords ⟨ht, le_refl t⟩ (m.mono_left inter_subset_left)
    (loc _ (m ht))
  have r := (hp.right t ht).chords ⟨ht, le_refl t⟩ (m.mono_left inter_subset_left)
    (loc _ (m ht))
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [eventually_nhdsWithin_iff.mp l, eventually_nhdsWithin_iff.mp r]
    with s hl hr
  exact fun hs => (le_total s t).elim (fun i => hl ⟨hs, i⟩) (fun i => hr ⟨hs, i⟩)

def disp (p : ℝ → M) (t s : ℝ) : V 4 :=
  M.chart (p t) (p s) - M.chart (p t) (p t)

lemma dot_nonneg (hp : g.CausalOn p I) (hg : g.GoodOn U)
    (m : MapsTo p I U) (hi : I.OrdConnected) (ht : t ∈ I)
    {w : V 4} (hw : (g.cone (p t)).temporal w) :
    ∀ᶠ s in 𝓝[I] t, ∀ c : ℝ, (t < s ∧ 0 < c) ∨ (s < t ∧ c < 0) →
      0 ≤ w ⬝ᵥ c • disp p t s := by
  let f (x : M) := w ⬝ᵥ M.chart (p t) x
  have ev := ((hp.continuousOn t ht).tendsto_nhdsWithin m).eventually
    (temporal_ev (temporal_dot hw) hg (m ht))
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, sub⟩ :=
    ((nhds_basis_Ioo t).inf_principal I).mem_iff.mp ev
  have mono : MonotoneOn (f ∘ p) (Ioo a b ∩ I) := by
    intro s hs r hr le
    have i := (ordConnected_Ioo.inter hi).out hs hr
    exact hp.test_le f le (i.trans inter_subset_right)
      fun _ h => (sub (i h)).wTimeAt
  have ht' : t ∈ Ioo a b ∩ I := ⟨⟨ha, hb⟩, ht⟩
  filter_upwards [inter_mem_nhdsWithin _ (Ioo_mem_nhds ha hb)] with s hs
  intro c hc
  rw [dotProduct_smul, disp, dotProduct_sub, smul_eq_mul]
  rcases hc with ⟨h, cpos⟩|⟨h, cneg⟩
  · exact mul_nonneg cpos.le (sub_nonneg.mpr (mono ht' ⟨hs.2, hs.1⟩ h.le))
  · exact mul_nonneg_of_nonpos_of_nonpos cneg.le
      (sub_nonpos.mpr (mono ⟨hs.2, hs.1⟩ ht' h.le))

lemma velocity_causal (hp : g.CausalOn p I) (hg : g.GoodOn U) (m : MapsTo p I U)
    (ht : I ∈ 𝓝 t) (hv : HasVelAt M p v t) :
    g.causal (p t) v := by
  apply (hg.good _ (m (mem_of_mem_nhds ht))).causal_iff_forall_temporal.mpr
  intro w hw
  have lim := (hasVelAt_iff_chart.mp hv).2.tendsto_slope
  refine ge_of_tendsto (tendsto_const_nhds.dotProduct lim) ?_
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, sub⟩ := (nhds_basis_Ioo t).mem_iff.mp ht
  have ev := dot_nonneg (hp.mono sub) hg (m.mono_left sub) ordConnected_Ioo ⟨ha, hb⟩ hw
  rw [isOpen_Ioo.nhdsWithin_eq ⟨ha, hb⟩] at ev
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs ne
  rw [slope_def_module]
  apply hs
  rcases (show s ≠ t from ne).lt_or_gt with lt|lt
  · exact .inr ⟨lt, inv_neg''.mpr (sub_neg.mpr lt)⟩
  · exact .inl ⟨lt, inv_pos.mpr (sub_pos.mpr lt)⟩

lemma chords_causal (hxy : g.Causal U x y) (hg : g.GoodOn U) (hne : x ≠ y)
    (R : M → M → Prop) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (loc : ∀ x ∈ U, ∀ v, g.causal x v → v ≠ 0 → HoldsAlong R U x v) :
    R x y := by
  let P x y := x ≠ y → R x y
  have tr {x y z} (h : P x y) (k : P y z) : P x z := by
    by_cases a : x = y
    · exact a.symm ▸ k
    by_cases b : y = z
    · exact b ▸ h
    exact fun _ => trans (h a) (k b)
  obtain ⟨p, hp, m, rfl, rfl⟩ := hxy
  let I := Icc (0 : ℝ) 1
  refine chain_Icc (fun s t => P (p s) (p t)) zero_lt_one (fun i => tr i) ?_ hne
  intro t ht
  have hc := hp.continuousOn t ht
  let S := Metric.sphere (0 : V 4) 1
  have ev : ∀ᶠ s in 𝓝[I] t, ∀ v ∈ S, ∀ c : ℝ, c • disp p t s = v →
      (t < s → 0 < c → R (p t) (p s)) ∧ (s < t → c < 0 → R (p s) (p t)) := by
    refine tube (isCompact_sphere _ _) ?_
    intro v vs
    have fst : Tendsto Prod.fst (𝓝[I] t ×ˢ 𝓝[S] v) (𝓝[I] t) := tendsto_fst
    have snd := (@tendsto_snd _ _ (𝓝[I] t) (𝓝[S] v)).mono_right nhdsWithin_le_nhds
    by_cases hv : g.causal (p t) v
    · have vn : v ≠ 0 := by
        rintro rfl
        simpa using Metric.mem_sphere.mp vs
      obtain ⟨D, dn, ev⟩ := loc _ (m ht) v hv vn
      filter_upwards [((hc.tendsto_nhdsWithin m).comp fst).eventually ev, snd dn]
        with z hz hd
      intro c eq
      have mem : c • disp p t z.1 ∈ D := by rw [eq]; exact hd
      exact ⟨fun _ => (hz c mem).1, fun _ => (hz c mem).2⟩
    · obtain ⟨w, hw, neg⟩ : ∃ w, (g.cone (p t)).temporal w ∧ w ⬝ᵥ v < 0 := by
        have n := mt (hg.good _ (m ht)).causal_iff_forall_temporal.mpr hv
        push Not at n
        exact n
      filter_upwards [fst.eventually (dot_nonneg hp hg m ordConnected_Icc ht hw),
        (tendsto_const_nhds.dotProduct snd).eventually (gt_mem_nhds neg)] with z hz hn
      intro c eq
      rw [← eq] at hn
      exact ⟨fun lt cp => (hn.not_ge (hz _ (.inl ⟨lt, cp⟩))).elim,
        fun lt cn => (hn.not_ge (hz _ (.inr ⟨lt, cn⟩))).elim⟩
  have xs := M.mem (p t)
  filter_upwards [ev, hc ((M.chart (p t)).open_source.mem_nhds xs)] with s hs ys
  by_cases he : p s = p t
  · exact ⟨fun _ n => (n he).elim, fun _ n => (n he.symm).elim⟩
  have vd : disp p t s ≠ 0 := sub_ne_zero.mpr fun e =>
    he ((M.chart _).injOn ys xs e)
  let c := ‖disp p t s‖⁻¹
  have pos : 0 < c := inv_pos.mpr (norm_pos_iff.mpr vd)
  have one : ‖c • disp p t s‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg pos.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr vd)
  have mem : c • disp p t s ∈ S := Metric.mem_sphere.mpr (by rwa [dist_zero_right])
  have mem' : -c • disp p t s ∈ S :=
    Metric.mem_sphere.mpr (by rwa [dist_zero_right, neg_smul, norm_neg])
  exact ⟨fun lt _ => (hs _ mem' _ rfl).2 lt (neg_neg_of_pos pos),
    fun lt _ => (hs _ mem _ rfl).1 lt pos⟩

/-! A differentiable map pulls a chord condition back by its derivative. -/

lemma pull_chords {n : ℕ} {L : Mfd n} {F : M → L} {R : L → L → Prop}
    (hF : CdAt M L 1 F x) {D : Set (V n)} (dn : D ∈ 𝓝 (jac M L F x *ᵥ v))
    (hr : ∀ᶠ z in 𝓝 (F x), ∀ c : ℝ,
      c • (L.chart (F x) z - L.chart (F x) (F x)) ∈ D →
        (0 < c → R (F x) z) ∧ (c < 0 → R z (F x))) :
    HoldsAlong (fun y z => R (F y) (F z)) U x v := by
  let d (z : M × ℝ) := M.chart x z.1 - M.chart x x
  let b (z : M × ℝ) := (z.1, z.2 • d z)
  let l := comap b (𝓝 x ×ˢ 𝓝 v)
  have lim : Tendsto b l (𝓝 x ×ˢ 𝓝 v) := tendsto_comap
  have lx : Tendsto Prod.fst l (𝓝 x) := lim.fst
  have ls : Tendsto (fun z => z.2 • d z) l (𝓝 v) := lim.snd
  have xs := M.mem x
  have dlim : Tendsto d l (𝓝 0) := by
    rw [← sub_self (M.chart x x)]
    exact (((M.chart x).continuousAt xs).tendsto.comp lx).sub tendsto_const_nhds
  have slope : Tendsto (fun z => z.2 • (L.chart (F x) (F z.1) - L.chart (F x) (F x))) l
      (𝓝 (jac M L F x *ᵥ v)) := by
    have hj := hF.hasJacAt le_rfl
    unfold HasJacAt HasJacWithinAt at hj
    refine (hj.2.lim dlim (Eventually.of_forall (fun _ => trivial)) ls).congr' ?_
    filter_upwards [lx ((M.chart x).open_source.mem_nhds xs)] with z hz
    simp only [d, inCharts, Function.comp_apply, add_sub_cancel,
      (M.chart x).left_inv xs, (M.chart x).left_inv hz]
  have ev : ∀ᶠ z in l, (0 < z.2 → R (F x) (F z.1)) ∧ (z.2 < 0 → R (F z.1) (F x)) := by
    filter_upwards [(hF.continuousAt.tendsto.comp lx).eventually hr, slope dn]
      with z h hd
    exact h z.2 hd
  obtain ⟨T, tn, sub⟩ := mem_comap.mp ev
  obtain ⟨A, an, B, bn, s⟩ := mem_prod_iff.mp tn
  refine ⟨B, bn, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds an] with y hy
  exact fun c hc => sub (show b (y,c) ∈ T from s ⟨hy, hc⟩)

lemma temporal_chords (hf : g.TemporalAt f x) (hv : g.causal x v) (vn : v ≠ 0) :
    HoldsAlong (fun y z => f y < f z) U x v := by
  have ev : {w : V 1 | 0 < w 0} ∈ 𝓝 (jac M line f x *ᵥ v) :=
    (continuous_apply 0).continuousAt (Ioi_mem_nhds (hf.pos v hv vn))
  refine pull_chords (L := line) (R := (· < ·)) hf.cdAt ev (Eventually.of_forall ?_)
  intro z c hc
  change 0 < c * (z - f x) at hc
  rcases mul_pos_iff.mp hc with ⟨cp, h⟩|⟨cn, h⟩
  · exact ⟨fun _ => sub_pos.mp h, fun n => (cp.not_gt n).elim⟩
  · exact ⟨fun p => (cn.not_gt p).elim, fun _ => sub_neg.mp h⟩

/-! ## Local timelike displacements -/

lemma displacement (hg : g.GoodOn U) (hx : U ∈ 𝓝 x)
    (he : IsChart M 1 e) (hs : x ∈ e.source)
    (hv : (g.inChart e).time (e x) v) :
    ∃ B ∈ 𝓝 x, ∃ D ∈ 𝓝 v, ∀ y ∈ B, ∀ z ∈ B, ∀ c : ℝ, 0 < c →
      c • (e z - e y) ∈ D → g.Chron U y z := by
  let S := e.target ∩ e.symm ⁻¹' U
  have ht := e.map_source hs
  have sn : S ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds ht)
      (e.symm.continuousAt ht (show U ∈ 𝓝 _ from by rwa [e.left_inv hs]))
  have good : (g.inChart e).GoodOn S :=
    hg.inChart he inter_subset_left inter_subset_right
  have cont := (good.continuousOn _ (mem_of_mem_nhds sn)).continuousAt sn
  have ev : ∀ᶠ z in 𝓝 (e x) ×ˢ 𝓝 v, (g.inChart e).time z.1 z.2 :=
    (cont.tendsto.comp tendsto_fst).eventually_time tendsto_snd
      (good.good _ (mem_of_mem_nhds sn)) hv
  obtain ⟨A, an, D, dn, sub⟩ := mem_prod_iff.mp ev
  obtain ⟨r, rp, ball⟩ := Metric.mem_nhds_iff.mp (inter_mem an sn)
  refine ⟨e.source ∩ e ⁻¹' (Metric.ball (e x) r), inter_mem (e.open_source.mem_nhds hs)
    (e.continuousAt hs (Metric.ball_mem_nhds _ rp)), D, dn, ?_⟩
  intro y hy z hz c cp hd
  have seg : segment ℝ (e y) (e z) ⊆ A ∩ S :=
    ((convex_ball (e x) r).segment_subset hy.2 hz.2).trans ball
  have chron : (g.inChart e).Chron S (e y) (e z) := by
    apply Chron.of_segment (seg.trans inter_subset_right)
    intro w hw
    apply ((good.good _ (seg hw).2).time_smul_iff cp).mp
    exact sub (a := (w, _)) ⟨(seg hw).1, hd⟩
  rw [← e.left_inv hy.1, ← e.left_inv hz.1]
  exact chron.of_inChart he inter_subset_left inter_subset_right

lemma displacement' (hg : g.GoodOn U) (hx : U ∈ 𝓝 x) (hv : g.time x v) :
    ∃ B ∈ 𝓝 x, ∃ D ∈ 𝓝 v, ∀ y ∈ B, ∀ z ∈ B, ∀ c : ℝ, 0 < c →
      c • (M.chart x z - M.chart x y) ∈ D → g.Chron U y z := by
  apply displacement hg hx (M.isChart x) (M.mem x)
  rwa [Lor.time, inChart_chart_cone]

lemma chron_future {q : ℝ → M} {w : V 4}
    (hg : g.GoodOn U) (hp : HasVelAt M p v t) (hq : HasVelAt M q w t)
    (he : p t = q t) (hu : U ∈ 𝓝 (p t)) (hv : g.time (p t) (w - v)) :
    ∀ᶠ s in 𝓝[>] t, g.Chron U (p s) (q s) := by
  obtain ⟨B, bn, D, dn, k⟩ := displacement' hg hu hv
  obtain ⟨cp, dp⟩ := hasVelAt_iff_chart.mp hp
  obtain ⟨cq, dq⟩ := hasVelAt_iff_chart.mp hq
  rw [← he] at dq
  have lim := (dq.fun_sub dp).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)
  filter_upwards [self_mem_nhdsWithin, cp.continuousWithinAt bn,
    cq.continuousWithinAt (he ▸ bn), lim.eventually (eventually_mem_set.mpr dn)] with s hs hp hq hd
  apply k _ hp _ hq _ (inv_pos.mpr (sub_pos.mpr hs))
  simpa only [slope_def_module, Function.comp_apply, ← he, sub_self, sub_zero] using hd

lemma frequent_future (hg : g.GoodOn U) (hx : U ∈ 𝓝 x) :
    ∃ᶠ y in 𝓝 x, g.Chron U x y := by
  obtain ⟨v, hv⟩ := (hg.good _ (mem_of_mem_nhds hx)).exists_time
  obtain ⟨q, rfl, hq⟩ := exists_hasVelAt 0 x v
  exact (hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).frequently
    (chron_future hg hasVelAt_const hq rfl hx (by simpa only [sub_zero])).frequently

public theorem pathTheory : PathTheory where
  toPathCalc := pathCalc
  good_reverse hg := hg.reverse
  exists_temporalAt := temporal_ex
  eventually_temporalAt := temporal_ev
  perturb_temporalAt hτ _ hf :=
    perturb_limit hτ hf tendsto_const_nhds tendsto_const_nhds tendsto_id
  perturb_temporalOn := perturb_compact
  limit_temporalAt := temporal_limit
  temporal_lt_causal {M g τ _ _ _} h hg hτ hn :=
    chords_causal h hg hn (fun x y => τ x < τ y) (fun i => lt_trans i)
      fun x hx _ hv => temporal_chords (hτ x hx) hv
  temporal_lt_chron {M g τ _ _ _} h hg hτ :=
    chords_chron h (fun x y => τ x < τ y) (fun i => lt_trans i)
      fun x hx _ hv => temporal_chords (hτ x hx) ((hg.good x hx).causal_of_time hv)
        ((hg.good x hx).ne_zero hv)
  causalOn_limit := limit_causal
  causal_of_hasVel := velocity_causal
  of_chords_causal := chords_causal
  of_chords_chron := chords_chron
  chron_displacement := displacement
  chron_displacement' := displacement'
  eventually_chron_of_hasVel := chron_future
  frequent_chron hg hx := ⟨frequent_future hg hx,
    (frequent_future hg.reverse hx).mono fun _ h => h.of_reverse⟩
  causal_map_strict {_ _ _ h _ W _ _ F} hxy hn hg hh ho m cd k := by
    refine chords_causal hxy hg hn (fun x y => h.Chron W (F x) (F y))
      (fun i => Chron.trans i) ?_
    intro x hx v hv vn
    obtain ⟨B, bn, D, dn, loc⟩ :=
      displacement' hh (ho.mem_nhds (m hx)) (k x hx v hv vn)
    refine pull_chords (R := h.Chron W) (cd x hx) dn ?_
    filter_upwards [bn] with z hz
    intro c hc
    refine ⟨fun cp => loc _ (mem_of_mem_nhds bn) _ hz c cp hc,
      fun cn => loc _ hz _ (mem_of_mem_nhds bn) _ (neg_pos.mpr cn) ?_⟩
    rwa [neg_smul, ← smul_neg, neg_sub]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Lor.pathCalc
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Lor.pathTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
