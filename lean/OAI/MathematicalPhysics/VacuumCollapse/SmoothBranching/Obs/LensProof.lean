module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.LensCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Completing LensAPI: measurable choices and arrival inequalities

## Measurable choice of direction and frequency

Split the ray relation into countably many compact sets:
* confine the phase points to a compact set away from zero, over the
  completed region B;
* ask for the defining function to be at least c(1-t) along the
  segment; such a c>0 exists for each ray by transversality, and this
  bound keeps the ray in M at t<1 also in the limit.

With these bounds the relation is closed (pointwise topology on
segments). In passing to limits, interior evolution persists by
continuous dependence, suggesting no trouble up to t<1. Near t=1
a short enough tail stays in a small box by bounded speed; endpoint
velocities then pass to the limit thanks to the local bending control.

This gives compactness, in particular for the relation projected to
launch and arrival velocities (and resulting gain). Choose measurably
on each compact set by presenting it as an image of the Cantor set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt

variable {N : Mfd 4} {h g : Lor N} {M B P D : Set N} {Ω : N → ℝ} {x y : N}

namespace Selection

open TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MetrizableSpace X] [MetrizableSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

private lemma compact_pick (defaultVal : Y) {K : Set (X × Y)} (h : IsCompact K) :
    ∃ f : X → Y, Measurable f ∧ ∀ x ∈ Prod.fst '' K, (x, f x) ∈ K := by
  rcases K.eq_empty_or_nonempty with e|hK
  · exact ⟨fun _ => defaultVal, measurable_const, by simp [e]⟩
  have := hK.coe_sort
  have := isCompact_iff_compactSpace.mp h
  let := metrizableSpaceMetric K
  obtain ⟨q, cq, sq⟩ := exists_nat_bool_continuous_surjective_of_compact K
  let F := q ∘ cantorSetHomeomorphNatToBool
  have cF : Continuous F := cq.comp cantorSetHomeomorphNatToBool.continuous
  have sF : Function.Surjective F := sq.comp cantorSetHomeomorphNatToBool.surjective
  let p := fun t => (F t).val.1
  have cp : Continuous p := cF.subtype_val.fst
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  obtain ⟨t₀, _⟩ := sF (Classical.ofNonempty : K)
  have each (x : X) : ∃ t : cantorSet,
      (x ∈ range p → p t = x ∧ IsMinOn Subtype.val {u | p u = x} t) ∧
      (x ∉ range p → t = t₀) := by
    by_cases hx : x ∈ range p
    swap
    · exact ⟨t₀, fun h => (hx h).elim, fun _ => rfl⟩
    have cl : IsClosed {u | p u = x} := isClosed_eq cp continuous_const
    obtain ⟨t, ht, hm⟩ := cl.isCompact.exists_isMinOn hx continuous_subtype_val.continuousOn
    exact ⟨_, fun _ => ⟨ht, hm⟩, fun h => (h hx).elim⟩
  choose t good bad using each
  have m : Measurable (fun x => (t x).val) := by
    refine measurable_of_Iic fun a => ?_
    have e : (fun x => (t x).val) ⁻¹' Iic a =
        p '' (Subtype.val ⁻¹' Iic a) ∪ ((range p)ᶜ ∩ { _x | t₀.val ≤ a }) := by
      ext x
      change (t x).val ≤ a ↔ _
      constructor
      · intro hx
        by_cases g : x ∈ range p
        · exact .inl ⟨_, hx, (good x g).1⟩
        · rw [bad x g] at hx
          exact .inr ⟨g, hx⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨g, hx⟩)
        · exact ((good _ ⟨u, rfl⟩).2 (show p u = _ from rfl)).trans hu
        · rw [bad x g]; exact hx
    rw [e]
    have c := (isClosed_Iic (a := a)).preimage (continuous_subtype_val (p := (· ∈ cantorSet)))
    refine (c.isCompact.image cp).isClosed.measurableSet.union ?_
    exact (isCompact_range cp).isClosed.measurableSet.compl.inter (by simp)
  have mt : Measurable t := m.subtype_mk
  refine ⟨_, cF.subtype_val.snd.measurable.comp mt, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨u, hu⟩ := sF ⟨z, hz⟩
  have e : p (t z.1) = z.1 := (good _ ⟨u, by simp [p, hu]⟩).1
  exact (Prod.ext e (rfl : (F (t z.1)).val.2 = _) :
      (F (t z.1)).val = (z.1, (F (t z.1)).val.2)) ▸ (F _).property

private lemma sigma_pick (defaultVal : Y) {R : Set (X × Y)} (h : IsSigmaCompact R) :
    ∃ f : X → Y, Measurable f ∧ ∀ x ∈ Prod.fst '' R, (x, f x) ∈ R := by
  classical
  obtain ⟨K, c, rfl⟩ := h
  rw [image_iUnion]
  let B n := Prod.fst '' K n
  have hx (x) : ∃ n, x ∈ B n ∪ (⋃ i, B i)ᶜ := by
    by_cases hz : x ∈ ⋃ i, B i
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      exact ⟨n, .inl hn⟩
    · exact ⟨0, .inr hz⟩
  choose f m good using fun n => compact_pick defaultVal (c n)
  have b n : MeasurableSet (B n) := ((c n).image continuous_fst).isClosed.measurableSet
  refine ⟨_, Measurable.find (p := fun n x => x ∈ B n ∪ (⋃ i, B i)ᶜ)
    m (fun n => (b n).union (.compl (.iUnion b))) hx, fun x hz => ?_⟩
  exact mem_iUnion.mpr ⟨_, good _ _ ((Nat.find_spec (hx x)).resolve_right (not_not.mpr hz))⟩

end Selection

namespace Phase

private def region (B : Set N) : Set (Tangent N) :=
  {p | p.base ∈ B ∧ p.vec ≠ 0}

variable (w : LensWith h g M B P D Ω)
include w

private lemma lc_tangent : LocallyCompactSpace (Tangent N) :=
  instLocallyCompactSpaceCarrier (M := N.TM w.reg.reg₂)

private lemma lc : IsLocallyClosed (region B) := by
  have nz (p : Tangent N) : p ≠ (0 : ℝ) • p ↔ p.vec ≠ 0 := by
    rw [Ne, Ne, Tangent.ext_iff, Tangent.smul_base, Tangent.smul_vec, zero_smul]
    simp only [true_and]
  refine ⟨interior {p | p ∈ closure (region B) → p ∈ region B}, closure (region B),
    isOpen_interior, isClosed_closure, Subset.antisymm ?_
      (fun _ h => interior_subset h.1 h.2)⟩
  intro p hp
  have d := w.sub hp.1
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_, subset_closure hp⟩
  have base := Tangent.continuous_base.continuousAt (x := p)
  have sm : Continuous (fun p : Tangent N => (0 : ℝ) • p) :=
    continuous_const_smul _
  filter_upwards [(isOpen_ne_fun continuous_id' sm).mem_nhds
      ((nz p).mpr hp.2), base.eventually (w.nhds _ hp.1), base.eventually (w.local_mem _ d),
      base.eventually ((w.cd_Ω _ d).eventually w.reg.reg₂ reg_line (by decide))]
    with q ne hb hm cd
  intro cl
  refine ⟨hb (hm.1.mpr ?_), (nz q).mp ne⟩
  apply ge_of_tendsto_of_frequently (cd.continuousAt.tendsto.comp
    (Tangent.continuous_base.continuousAt (x := q)))
  exact (mem_closure_iff_frequently.mp cl).mono fun _ r =>
    (w.local_mem _ (w.sub r.1)).self_of_nhds.1.mp (w.sub r.1)

private lemma exhaustion :
    ∃ K : ℕ → Set (Tangent N), (∀ n, IsCompact (K n) ∧ K n ⊆ region B) ∧
      ∀ Z, IsCompact Z → Z ⊆ region B → ∃ n, Z ⊆ K n := by
  have := lc_tangent w
  have := (lc w).locallyCompactSpace
  let E := CompactExhaustion.choice (region B)
  refine ⟨fun n => Subtype.val '' E n, fun n => ⟨(E.isCompact n).image continuous_subtype_val,
    image_subset_iff.mpr (fun p _ => p.property)⟩, fun Z c s => ?_⟩
  have e := image_preimage_eq_of_subset (f := @Subtype.val _ (· ∈ region B))
    (s := Z) (fun p hp => ⟨⟨_, s hp⟩, rfl⟩)
  obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact
    (Topology.IsInducing.subtypeVal.isCompact_iff.mpr (e.symm ▸ c))
  exact ⟨n, e ▸ image_mono hn⟩

omit w in
private lemma ratio_bound {f : ℝ → ℝ} {d : ℝ} (c : ContinuousOn f (Icc 0 1))
    (p : ∀ t ∈ Ico 0 1, 0 < f t) (z : f 1 = 0)
    (h : HasDerivWithinAt f d (Icc 0 1) 1) (n : d < 0) :
    ∃ k : ℕ, ∀ t ∈ Ico 0 1, (1 / (k + 1) : ℝ) * (1 - t) ≤ f t := by
  let r := Function.update (fun t => f t / (1 - t)) 1 (-d)
  have cr : ContinuousOn r (Icc 0 1) := by
    intro t ht
    rcases eq_or_ne t 1 with rfl|ne
    · refine continuousWithinAt_update_same.mpr
        ((hasDerivWithinAt_iff_tendsto_slope.mp h).neg.congr ?_)
      intro t
      rw [slope_def_field, z, sub_zero, ← div_neg, neg_sub]
    · rw [continuousWithinAt_update_of_ne ne]
      exact (c t ht).div (continuousWithinAt_const.sub continuousWithinAt_id)
        (sub_ne_zero.mpr ne.symm)
  obtain ⟨t, ht, m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) cr
  have pos : 0 < r t := by
    rcases ht.2.lt_or_eq with lt | rfl
    · rw [show r t = _ from Function.update_of_ne lt.ne ..]
      exact div_pos (p t ⟨ht.1, lt⟩) (sub_pos.mpr lt)
    · simpa [r]
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt pos
  refine ⟨k, fun s hs => (le_div_iff₀ (sub_pos.mpr hs.2)).mp ?_⟩
  simpa [r, hs.2.ne] using hk.le.trans (m ⟨hs.1, hs.2.le⟩)

variable {r : ℝ → Tangent N}

private def Margin (Ω : N → ℝ) (n : ℕ) (r : ℝ → Tangent N) : Prop :=
  ∀ t ∈ Ico 0 1, 1 / (n + 1) * (1 - t) ≤ Ω (r t).base

private lemma in_region (hr : Ray h M x y r) (hy : y ∈ B) :
    MapsTo r (Icc 0 1) (region B) := by
  intro t ht
  refine ⟨?_, hr.nz t ht⟩
  rcases ht.2.lt_or_eq with lt | rfl
  · exact w.subB (hr.mem t ⟨ht.1, lt⟩)
  · rwa [hr.finish]

private lemma margin [ConnectAPI] [CurvatureAPI] [Cau.EdgeAPI]
    (hr : Ray h M x y r) (hy : y ∈ B \ M) :
    ∃ n, Margin Ω n r := by
  have d := Bend.negative w hy hr
  rw [← hr.finish] at d
  refine ratio_bound (f := fun t => Ω (r t).base) ?_ (fun t ht => w.pos (hr.mem t ht))
    (hr.finish ▸ w.zero hy) ?_ d
  · intro t ht
    exact (w.cd_Ω _ (w.sub (in_region w hr hy.1 ht).1)).continuousAt.comp_continuousWithinAt
      (f := fun t => (r t).base)
      (hr.velocity ht).continuousWithinAt
  · have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    exact hasVelWithinAt_line_iff.mp (((w.cd_Ω _ (w.sub (in_region w hr hy.1 ht).1)).hasJacAt
      (by decide)).comp_hasVelWithinAt 1 (hr.velocity ht))

/- Backwards confinement, by last exit. -/

omit w in
private lemma confine {X : Type*} [TopologicalSpace X] {a b : ℝ}
    {U : Set X} (closed : IsClosed U)
    {f : ℝ → X} (c : ContinuousOn f (Icc a b)) (endPt : f b ∈ U)
    (stay : ∀ t ∈ Icc a b, MapsTo f (Icc t b) U → f t ∈ interior U) :
    MapsTo f (Icc a b) U := by
  intro t ht
  by_contra out
  have comp := isCompact_Icc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_Icc (isOpen_interior (s := U)).isClosed_compl)
    inter_subset_left
  obtain ⟨z, mz⟩ := comp.exists_isGreatest ⟨t, ht, fun h => out (interior_subset h)⟩
  apply mz.1.2
  refine stay z mz.1.1 ?_
  have sub : Icc z b ⊆ Icc a b := Icc_subset_Icc mz.1.1.1 le_rfl
  rcases mz.1.1.2.lt_or_eq with lt | rfl
  swap
  · simpa only [Icc_self, mapsTo_singleton] using endPt
  have m : MapsTo f (Ioc z b) U := by
    intro y hy
    by_contra no
    exact hy.1.not_ge (mz.2 ⟨sub ⟨hy.1.le, hy.2⟩, fun h => no (interior_subset h)⟩)
  rw [← closure_Ioc lt.ne, ← closed.closure_eq]
  exact m.closure_of_continuousOn (by rw [closure_Ioc lt.ne]; exact c.mono sub)

omit w in
private lemma short_tail {K : Set (Tangent N)} (cK : IsCompact K) {S : Set N} (s : S ∈ 𝓝 y) :
    ∃ a ∈ Ico (0 : ℝ) 1, ∃ V ∈ 𝓝 y, ∀ (p q : N) (r : ℝ → Tangent N),
      Ray h M p q r → (∀ t, r t ∈ K) → (r 1).base ∈ V →
      MapsTo (fun t => (r t).base) (Icc a 1) S := by
  let e := N.chart y
  have sy : y ∈ e.source := N.mem y
  obtain ⟨U, nu, cu, us⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem s (e.open_source.mem_nhds sy))
  obtain ⟨C, b⟩ := (cK.inter_right (cu.preimage Tangent.continuous_base)).exists_bound_of_continuousOn
    (f := Tangent.coord N e) (fun p hp =>
      (((Tangent.tendsto_iff y (us hp.2).2).mp tendsto_id).2.mono_left nhdsWithin_le_nhds))
  obtain ⟨ε, ep, ball⟩ := Metric.mem_nhds_iff.mp
    ((e.tendsto_symm sy) (interior_mem_nhds.mpr nu))
  have ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), |C| * (1 - t) < ε / 2 :=
    (((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)) (a := 1))).const_sub 1).const_mul
      |C|).eventually
      (gt_mem_nhds (by simp only [sub_self, mul_zero]; positivity))
  obtain ⟨a, small, ha⟩ := (ev.and (Ico_mem_nhdsLT zero_lt_one)).exists
  refine ⟨a, ha, _, inter_mem nu
    ((e.continuousAt sy) (Metric.ball_mem_nhds _ (half_pos ep))), ?_⟩
  intro p q r hr mem near
  let f := fun t => (r t).base
  have c : ContinuousOn f (Icc a 1) := Tangent.continuous_base.comp_continuousOn
    (hr.cont.mono (Icc_subset_Icc ha.1 le_rfl))
  refine (confine cu c near.1 ?_).mono_right (us.trans inter_subset_left)
  intro t ht maps
  have sub := Icc_subset_Icc (ha.1.trans ht.1) (le_refl (1 : ℝ))
  have lt := left_mem_Icc.mpr ht.2
  have bound : ‖e (f t) - e (f 1)‖ ≤ C * ‖t - 1‖ :=
    (convex_Icc t _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := e ∘ f) (f' := Tangent.coord N e ∘ r)
      (fun _ h => ((hr.velocity (sub h)).chart (N.isChart y) (us (maps h)).2).mono sub)
      (fun _ h => b _ ⟨mem _, maps h⟩) (right_mem_Icc.mpr ht.2) lt
  rw [← dist_eq_norm, norm_sub_rev, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at bound
  rw [← e.left_inv (us (maps lt)).2]
  apply ball
  rw [Metric.mem_ball, ← add_halves ε]
  refine (dist_triangle _ _ _).trans_lt (add_lt_add ?_ near.2)
  refine bound.trans_lt (lt_of_le_of_lt ?_ small)
  exact mul_le_mul (le_abs_self C) (sub_le_sub_left ht.1 _) (sub_nonneg.mpr ht.2) (abs_nonneg _)

variable [ConnectAPI] [Lor.GeoCore] {α : Type} {l : Filter α} [l.NeBot]
  {p q : α → N} {f : α → ℝ → Tangent N}

private lemma geo_limit (ev : ∀ᶠ i in l, Ray h M (p i) (q i) (f i))
    (lim : ∀ t, Tendsto (fun i => f i t) l (𝓝 (r t)))
    (mem : ∀ t ∈ Ico 0 1, (r t).base ∈ M) :
    h.GeoOn r (Ico 0 1) := by
  intro t ht
  let J := Ico (0 : ℝ) 1 ∩ (fun u => -t + u) ⁻¹' h.life M (r t)
  have zero : -t + t ∈ h.life M (r t) := by
    rw [neg_add_cancel]
    exact w.regH.lives_zero (mem _ ht)
  have nj : J ∈ 𝓝[Ico 0 1] t := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((continuousAt_const.add continuousAt_id)
      ((w.regH.isOpen_life _).mem_nhds zero)))
  suffices h.GeoOn r J from (this t ⟨ht, zero⟩).mono_of_mem_nhdsWithin nj
  refine ((w.regH.geoOn_flow (r t)).shift (-t) (fun _ hu => hu.2)).congr ?_
  intro s hs
  have hl : h.Lives M (r t) (-t + s) := hs.2
  refine tendsto_nhds_unique (lim s)
    (((hl.continuousAt_flow w.regH).tendsto.comp ((lim t).prodMk_nhds tendsto_const_nhds)).congr' ?_)
  filter_upwards [ev] with i hr
  change h.flow M (f i t) (-t + s) = f i s
  rw [add_comm, ← sub_eq_add_neg]
  exact hr.geo.flow_sub w.regH (fun _ => hr.mem _) (ordConnected_Ico.uIcc_subset ht hs.1)

variable [CurvatureAPI] [Cau.EdgeAPI] {K : Set (Tangent N)}

omit [Lor.GeoCore] in
private lemma final_limit (cK : IsCompact K)
    (ev : ∀ᶠ i in l, Ray h M (p i) (q i) (f i) ∧ ∀ t, f i t ∈ K)
    (lim : ∀ t, Tendsto (fun i => f i t) l (𝓝 (r t)))
    (mem : (r 1).base ∈ D) :
    ContinuousWithinAt r (Icc 0 1) 1 := by
  have := lc_tangent w
  intro S nS
  obtain ⟨Z, nz, cz, zs⟩ := exists_mem_nhds_isClosed_subset nS
  obtain ⟨J, nj, U, nu, keep⟩ := Bend.persists w _ mem Z nz
  obtain ⟨a, ha, V, nv, stay⟩ := short_tail (h := h) (M := M) cK nu
  change r ⁻¹' S ∈ 𝓝[Icc 0 1] 1
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ha.2)] with t ht at'
  refine zs (cz.mem_of_tendsto (lim t) ?_)
  filter_upwards [ev, lim 1 nj, lim 1 (Tangent.continuous_base.continuousAt nv)]
    with i hr hj hv
  have m := stay _ _ _ hr.1 hr.2 hv
  have k := keep _ _ _ hr.1 1 ⟨zero_le_one, le_rfl⟩ t ht (fun _ h =>
    m (ordConnected_Icc.uIcc_subset ⟨ha.2.le, le_rfl⟩ ⟨at', ht.2⟩ h)) 1
  rw [one_smul, one_smul] at k
  exact k hj

private lemma ray_limit (cK : IsCompact K) (sK : K ⊆ region B) (n : ℕ)
    (ev : ∀ᶠ i in l, Ray h M (p i) (q i) (f i) ∧ (∀ t, f i t ∈ K) ∧ Margin Ω n (f i))
    (lp : Tendsto p l (𝓝 x)) (lq : Tendsto q l (𝓝 y))
    (lim : ∀ t, Tendsto (fun i => f i t) l (𝓝 (r t))) :
    Ray h M x y r ∧ (∀ t, r t ∈ K) ∧ Margin Ω n r := by
  have kb t := Tangent.continuous_base.continuousAt.tendsto.comp (lim t)
  have k t := cK.isClosed.mem_of_tendsto (lim t) (ev.mono fun _ h => h.2.1 t)
  have d t := w.sub (sK (k t)).1
  have b : Margin Ω n r := fun t ht =>
    ge_of_tendsto ((w.cd_Ω _ (d t)).continuousAt.tendsto.comp (kb t))
      (ev.mono fun _ h => h.2.2 t ht)
  have mem t (ht : t ∈ Ico 0 1) : (r t).base ∈ M := by
    rw [w.eq]
    have p := sub_pos.mpr ht.2
    exact ⟨(sK (k t)).1, (w.local_mem _ (d t)).self_of_nhds.2.mpr
      (lt_of_lt_of_le (by positivity) (b t ht))⟩
  have geo := geo_limit w (ev.mono fun _ h => h.1) lim mem
  have null t (ht : t ∈ Icc 0 1) := null_limit w.good (d t) (lim t)
    (ev.mono fun _ h => ⟨w.sub (sK (h.2.1 t)).1, h.1.causal t ht, h.1.null t ht⟩)
  refine ⟨⟨tendsto_nhds_unique (kb 0) (lp.congr' (ev.mono fun _ h => h.1.start.symm)),
    tendsto_nhds_unique (kb 1) (lq.congr' (ev.mono fun _ h => h.1.finish.symm)),
    mem, geo, ?_, fun t ht => (null t ht).1, fun t ht => (null t ht).2,
    fun t _ => (sK (k t)).2⟩, k, b⟩
  intro t ht
  rcases ht.2.lt_or_eq with lt | rfl
  · apply (geo.continuousOn _ ⟨ht.1, lt⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds lt)]
      with x hx lt using ⟨hx.1, lt⟩
  · exact final_limit w cK (ev.mono fun _ h => ⟨h.1, h.2.1⟩) lim (d 1)

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {u : Tangent N} {v : X → Tangent N}

private lemma compact_bin (cv : Continuous v)
    (cK : IsCompact K) (sK : K ⊆ region B) (n : ℕ) :
    IsCompact {z : X × (ℝ → Tangent N) |
      Ray h M u.base (v z.1).base z.2 ∧ (∀ t, z.2 t ∈ K) ∧ Margin Ω n z.2} := by
  have c := (@isCompact_univ X _ _).prod (isCompact_pi_infinite (ι := ℝ) (fun _ => cK))
  refine c.of_isClosed_subset (isClosed_iff_forall_filter.mpr ?_) (fun _ h => ⟨trivial, h.2.1⟩)
  intro z l ne ev lim
  have h : Tendsto id l (𝓝 z) := tendsto_id'.mpr lim
  rw [nhds_prod_eq] at h
  exact ray_limit w cK sK n (le_principal_iff.mp ev) tendsto_const_nhds
    (Tangent.continuous_base.continuousAt.tendsto.comp (cv.continuousAt.tendsto.comp h.fst))
    (tendsto_pi_nhds.mp h.snd)

omit w [ConnectAPI] [CurvatureAPI] [Cau.EdgeAPI] in
private lemma clamp (hr : Ray h M x y r) :
    ∃ f, heading f = heading r ∧ Ray h M x y f ∧ ∀ t, f t ∈ r '' Icc 0 1 := by
  classical
  let f t := if t ∈ Icc (0 : ℝ) 1 then r t else r 0
  have z : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have e : EqOn f r (Icc 0 1) := fun _ h => ite_eq_left h
  have e' := e.mono Ico_subset_Icc_self
  have head : heading f = heading r := by rw [heading, heading, e z]
  refine ⟨f, head, ⟨?_, ?_, fun t h => ?_, hr.geo.congr e', hr.cont.congr e, fun t h => ?_,
    fun t h => ?_, fun t h => ?_⟩, fun t => ?_⟩
  · rw [e z, hr.start]
  · rw [e ⟨zero_le_one, le_rfl⟩, hr.finish]
  · rw [e' h]; exact hr.mem t h
  · rw [e h]; exact hr.causal t h
  · rw [e h]; exact hr.null t h
  · rw [e h]; exact hr.nz t h
  · dsimp [f]
    split
    · exact mem_image_of_mem _ ‹_›
    · exact mem_image_of_mem _ z

private lemma family (cv : Continuous v)
    (hv : ∀ t, (v t).base ∈ B \ M) :
    ∃ R : Set (X × (ℝ → Tangent N)), IsSigmaCompact R ∧
      (∀ z ∈ R, Ray h M u.base (v z.1).base z.2) ∧
      ∀ t r, Ray h M u.base (v t).base r → ∃ f, heading f = heading r ∧ (t, f) ∈ R := by
  obtain ⟨K, c, cover⟩ := exhaustion w
  refine ⟨_, isSigmaCompact_iUnion _ (fun n => isSigmaCompact_iUnion _ (fun m =>
    (compact_bin (u := u) w cv (c n).1 (c n).2 m).isSigmaCompact)), ?_, ?_⟩
  · intro z hz
    obtain ⟨_, _, hz⟩ := mem_iUnion₂.mp hz
    exact hz.1
  · intro t r hr
    obtain ⟨n, hn⟩ := cover _ (isCompact_Icc.image_of_continuousOn hr.cont)
      (in_region w hr (hv t).1).image_subset
    obtain ⟨f, e, hf, m⟩ := clamp hr
    obtain ⟨i, hi⟩ := margin w hf (hv t)
    exact ⟨f, e, mem_iUnion₂.mpr ⟨n, i, hf, fun _ => hn (m _), hi⟩⟩

end Phase

private lemma cont_obsFreq {X : Type} [TopologicalSpace X] {R : Set X}
    {p q : X → Tangent N} (cp : Continuous p) (cq : Continuous q)
    (good : h.GoodOn D) (atq : ∀ t ∈ R, (p t).base ∈ D ∧ (p t).base = (q t).base) :
    ContinuousOn (fun t => obsFreq h (q t).vec (p t)) R := by
  intro t ht
  have lp := (cp.continuousWithinAt (x := t) (s := R)).tendsto
  have lq := (cq.continuousWithinAt (x := t) (s := R)).tendsto
  have base := Tangent.continuous_base.continuousAt.tendsto.comp lp
  have cone := good.coneLimit (atq t ht).1 base (eventually_of_mem self_mem_nhdsWithin
    (fun _ hu => (atq _ hu).1))
  refine (cone.tendsto_bil lp ?_).neg
  rw [(atq t ht).2]
  refine lq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact Tangent.ext (atq u hu).2.symm rfl

/-- The heading specifies the ray, if it ends outside. -/
public lemma Ray.unique [Lor.GeoCore] (good : h.Regular 2 M) {r s}
    (a : Ray h M x y r) (b : Ray h M x y s) (out : y ∉ M)
    (e : heading r = heading s) : EqOn r s (Icc 0 1) := by
  wlog hlo : ‖(r 0).vec‖ ≤ ‖(s 0).vec‖ generalizing r s
  · exact (this b a e.symm (le_of_not_ge hlo)).symm
  have z : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have p := norm_pos_iff.mpr (a.nz _ (Ico_subset_Icc_self z))
  let c := ‖(r 0).vec‖ / ‖(s 0).vec‖
  have hc : 0 ≤ c := by unfold c; positivity
  have hle : c ≤ 1 := div_le_one_of_le₀ hlo (norm_nonneg _)
  have sub t (ht : (0 : ℝ) ≤ t) : c * t ≤ t := mul_le_of_le_one_left ht hle
  have map : MapsTo (c * ·) (Ico 0 1) (Ico 0 1) :=
    fun _ ht => ⟨mul_nonneg hc ht.1, (sub _ ht.1).trans_lt ht.2⟩
  have eq : r 0 = c • s (c * 0) := by
    rw [mul_zero]
    refine Tangent.ext (a.start.trans b.start.symm) ?_
    rw [Tangent.smul_vec, show c = _ * _ from div_eq_mul_inv .., mul_smul]
    unfold heading at e
    rw [← e, smul_inv_smul₀ p.ne']
  have eq' := a.geo.unique (b.geo.scale c map) good (fun _ => a.mem _)
    (fun _ h => b.mem _ (map h)) ordConnected_Ico z eq
  have cont := b.cont.comp (continuousOn_const.mul continuousOn_id)
    (s := Icc 0 1) (fun _ h => ⟨mul_nonneg hc h.1, (sub _ h.1).trans h.2⟩)
  have eq'' := eq'.of_subset_closure a.cont (cont.const_smul c)
    Ico_subset_Icc_self (by rw [closure_Ico zero_ne_one])
  rcases hle.lt_or_eq with lt | eqc
  · have last := congrArg Tangent.base (eq'' (right_mem_Icc.mpr zero_le_one))
    rw [a.finish, Tangent.smul_base, mul_one] at last
    exact (out (last ▸ b.mem c ⟨hc, lt⟩)).elim
  · simpa [eqc] using eq''

variable [ConnectAPI] [CurvatureAPI] [Cau.EdgeAPI] [Lor.GeoCore]

private theorem Lens.choose_ray (hl : Lens h g M B P D)
    (u : Tangent N) (v : sph.Points 2 → Tangent N) (cv : Continuous v)
    (hv : ∀ t, (v t).base ∈ B \ M)
    (rd : ∀ t, Reads h M u (v t)) :
    Surveyable h M u v := by
  obtain ⟨Ω, w⟩ := hl
  obtain ⟨R, c, ray, full⟩ := Phase.family (u := u) w cv hv
  let F := fun z : sph.Points 2 × (ℝ → Tangent N) => (z.1, heading z.2)
  have eval (t : ℝ) := (continuous_apply t).comp
    (continuous_snd (X := sph.Points 2) (Y := ℝ → Tangent N))
  have Z : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have cf : ContinuousOn F R := by
    have cv0 : ContinuousOn (fun z => (z.2 0).vec) R :=
      (Tangent.isEmbedding_fiber u.base).isInducing.continuousOn_iff.mpr
        ((eval 0).continuousOn.congr fun z hz => Tangent.ext (ray z hz).start.symm rfl)
    refine continuous_fst.continuousOn.prodMk ((cv0.norm.inv₀ ?_).smul cv0)
    exact fun z hz => norm_ne_zero_iff.mpr ((ray z hz).nz _ Z)
  constructor
  · obtain ⟨a, m, good⟩ := Selection.sigma_pick 0 (c.image_of_continuousOn cf)
    have pick t : ∃ r, Ray h M u.base (v t).base r ∧ heading r = a t := by
      obtain ⟨r, hr⟩ := (rd t).exists_ray
      obtain ⟨_, _, h0⟩ := full _ _ hr
      obtain ⟨⟨s, f⟩, hf, e⟩ := good t ⟨_, ⟨_, h0, rfl⟩, rfl⟩
      obtain rfl : s = t := congrArg Prod.fst e
      exact ⟨f, ray _ hf, congrArg Prod.snd e⟩
    choose f hf e using pick
    rw [← funext e] at m
    exact ⟨f, hf, m⟩
  · have cg : ContinuousOn (fun z => gain h u (v z.1) z.2) R := by
      exact (cont_obsFreq (eval 1) (cv.comp continuous_fst) w.good (fun z hz =>
        ⟨(ray z hz).finish ▸ w.sub (hv _).1, (ray z hz).finish⟩)).div
        (cont_obsFreq (eval 0) continuous_const w.good (fun z hz =>
          ⟨w.subD ((ray z hz).half.mem _ (ray z hz).half.start.1), (ray z hz).start⟩))
        (fun z hz => ((rd z.1).pos _ (ray z hz)).1.ne')
    obtain ⟨G, m, good⟩ := Selection.sigma_pick 0 (c.image_of_continuousOn (cf.prodMk cg))
    refine ⟨G, m, fun t r hr => ?_⟩
    obtain ⟨_, e0, h0⟩ := full _ _ hr
    obtain ⟨⟨s, f⟩, hf, e⟩ := good (t, heading r) ⟨_, ⟨_, h0, rfl⟩, Prod.ext rfl e0⟩
    obtain rfl : s = t := congrArg Prod.fst (congrArg Prod.fst e)
    have eq : EqOn f r (Icc 0 1) :=
      Ray.unique w.regH (ray _ hf) hr (hv s).2 (congrArg Prod.snd (congrArg Prod.fst e))
    calc
      _ = gain h u (v s) f := by rw [gain, gain, eq Z, eq ⟨zero_le_one, le_rfl⟩]
      _ = _ := congrArg Prod.snd e

end

/-!
## Arrival inequality

Complete LensAPI. See also Core for the ray convention (including at
the rough edge). Il3.1 (and Iq2.2). Strict inequality in variation
pairing between the endpoints gives access for a small perturbation.
On regular interior segments we just differentiate geodesic
separation in normal neighborhoods. On a short final segment we
construct a timelike deformation by small tangential shifts with
constant velocity offset. Comparing with first arrivals gives the
Dini inequalities, regardless of the number of competing rays.
-/

noncomputable section
set_option autoImplicit false

section
open Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt

variable {N : Mfd 4} {h g : Lor N} {M B P D : Set N} {Ω : N → ℝ} {x y : N}

namespace Arrival
open Cone.Extensions SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

sb_fix_matrix

/-! ### Moving the endpoints in the interior -/

section
variable [ConnectAPI] [Lor.NormalAPI] {U : Set N}
  {f g' : ℝ → N} {v u : V 4}

/-- Add the contributions of both endpoints to the world derivative. -/
private lemma both (hn : h.Normal U)
    (df : HasVelAt N f v 0) (dg : HasVelAt N g' u 0)
    (mf : f 0 ∈ U) (mg : g' 0 ∈ U) :
    HasDerivAt (fun t => h.world U (f t) (g' t))
      (obsFreq h v (h.log U (f 0) (g' 0)) + obsFreq h u (h.log U (g' 0) (f 0))) 0 := by
  let A := Function.uncurry (h.world U)
  have cd : CdAt (N ×ᵐ N) line 1 A (f 0, g' 0) :=
    CdAt.comp _ (ConnectAPI.cdAt_half_normSq
      ((hn.toRegular.isMetricAt mf).of_le (by decide)) hn.reg₂) (hn.cdAt_log mf mg)
  let J := jac (N ×ᵐ N) line A (f 0, g' 0)
  have both (a b : ℝ → N) {v w}
      (va : HasVelAt N a v 0) (vb : HasVelAt N b w 0) (ea : a 0 = f 0) (eb : b 0 = g' 0) :
      HasDerivAt (fun t => h.world U (a t) (b t)) ((J *ᵥ vprod 4 4 (v, w)) 0) 0 := by
    have j : HasJacAt (N ×ᵐ N) line A J (a 0, b 0) := by
      rw [ea, eb]; exact cd.hasJacAt le_rfl
    exact hasVelAt_line_iff.mp (j.comp_hasVelAt 0 (va.prodMk vb))
  have one (a : ℝ → N) {v} (va : HasVelAt N a v 0) (ma : a 0 ∈ U) {z} (mz : z ∈ U) :
      HasDerivAt (fun t => h.world U (a t) z) (obsFreq h v (h.log U (a 0) z)) 0 := by
    have hv := hasVelAt_line_iff.mp (((hn.world_cdAt ma mz).hasJacAt le_rfl).comp_hasVelAt 0 va)
    rw [hn.world_jac ma mz] at hv
    exact hv
  have L := (both f (fun _ => g' 0) df hasVelAt_const rfl rfl).unique (one _ df mf mg)
  have eq : (fun t => h.world U (f 0) (g' t)) =ᶠ[𝓝 0] (fun t => h.world U (g' t) (f 0)) := by
    filter_upwards [dg.continuousAt (hn.isOpen.mem_nhds mg)] with t ht
    exact hn.world_comm mf ht
  have R := (both (fun _ => f 0) g' hasVelAt_const dg rfl rfl).unique
    ((one _ dg mg mf).congr_of_eventuallyEq eq)
  rw [← L, ← R, ← Pi.add_apply, ← Matrix.mulVec_add, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]
  exact both _ _ df dg rfl rfl

section
omit [ConnectAPI] [Lor.NormalAPI]

private lemma future (good : h.GoodOn U)
    {k : Tangent N} (mem : k.base ∈ U) (ca : h.IsCausal k) (nz : k.vec ≠ 0) :
    ∀ᶠ p : Tangent N in 𝓝 k, p.base ∈ U → h.normSq p ≤ 0 → h.IsCausal p := by
  change ∀ᶠ p in 𝓝 k, p ∈ Tangent.base ⁻¹' U → _
  rw [← eventually_nhdsWithin_iff]
  have lim : Tendsto id (𝓝[Tangent.base ⁻¹' U] k) (𝓝 k) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim' := lim.neg
  have cone := good.coneLimit mem (Tangent.continuous_base.continuousAt.tendsto.comp lim)
    self_mem_nhdsWithin
  have no := cone.eventually_not_causal (F := fun p : Tangent N => -p.vec) (v := -k.vec) lim'
    (fun hyp => nz ((good.good _ mem).eq_zero ca hyp))
  filter_upwards [no, self_mem_nhdsWithin] with p n m
  exact fun b => ((good.good _ m).causal_or_neg b).resolve_right n

private lemma drop {F : ℝ → ℝ} {d : ℝ} (dF : HasDerivAt F d 0) (neg : d < 0) :
    ∀ᶠ t in 𝓝[>] 0, F t < F 0 := by
  filter_upwards [dF.tendsto_slope_zero_right.eventually (gt_mem_nhds neg),
    self_mem_nhdsWithin] with t ht tp
  change t⁻¹ * (F (0 + t) - F 0) < 0 at ht
  rw [zero_add] at ht
  exact lt_of_not_ge fun le => ht.not_ge (mul_nonneg (inv_pos.mpr tp).le (sub_nonneg.mpr le))

private lemma freq_scale (s : ℝ) (v : V 4) (k : Tangent N) :
    obsFreq h v (s • k) = s * obsFreq h v k := by
  simp [obsFreq, bil_smul_left]

private lemma freq_smul (s : ℝ) (v : V 4) (k : Tangent N) :
    obsFreq h (s • v) k = s * obsFreq h v k := by
  simp [obsFreq, bil_smul_right]

/-- A local-to-global link for variation along a regular segment. -/
private def Link (h : Lor N) (M : Set N) (r : ℝ → Tangent N) (a b : ℝ) : Prop :=
  a ∈ Ico 0 1 ∧
  ∀ (f g : ℝ → N) (v u : V 4), f 0 = (r a).base → g 0 = (r b).base →
    HasVelAt N f v 0 → HasVelAt N g u 0 →
    obsFreq h v (r a) < obsFreq h u (r b) →
    ∀ᶠ t in 𝓝[>] 0, h.Causal M (f t) (g t)

end
variable {r : ℝ → Tangent N} {a b : ℝ}

omit [ConnectAPI] [Lor.NormalAPI] in
private lemma trans (good : h.GoodOn M) (hr : Ray h M x y r) {c}
    (A : Link h M r a b) (B' : Link h M r b c) : Link h M r a c := by
  refine ⟨A.1, ?_⟩
  intro f g v u ea ec df dg lt
  obtain ⟨m, l, r'⟩ := exists_between lt
  have tb := Ico_subset_Icc_self B'.1
  have G := good.good _ (hr.mem _ B'.1)
  obtain ⟨w, t, _⟩ := G.exists_time_unit
  have p : 0 < obsFreq h w (r b) :=
    neg_pos.mpr (G.bil_causal_time (hr.causal b tb) t (hr.nz b tb))
  let W := (m / obsFreq h w (r b)) • w
  have e : obsFreq h W (r b) = m :=
    (freq_smul ..).trans (div_mul_cancel₀ _ p.ne')
  obtain ⟨z, ez, dz⟩ := exists_hasVelAt 0 (r b).base W
  filter_upwards [A.2 f z v W ea ez df dz (by rwa [e]),
    B'.2 z g W u ez ec dz dg (by rwa [e])] with t h h' using h.trans h'

variable [Lor.GeoAPI]

private lemma normal (hn : h.Normal U) (su : U ⊆ M) (hr : Ray h M x y r)
    (ab : a < b) (sub : Icc a b ⊆ Ico 0 1)
    (mem : MapsTo (fun t => (r t).base) (Icc a b) U) :
    Link h M r a b := by
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  have ta := Ico_subset_Icc_self (sub ha)
  refine ⟨sub ha, ?_⟩
  intro f g v u ea eb df dg lt
  have xU : f 0 ∈ U := ea ▸ mem ha
  have yU : g 0 ∈ U := eb ▸ mem hb
  have geo := hr.geo.mono sub
  have L : h.log U (f 0) (g 0) = (b - a) • r a := by
    rw [ea, eb]; exact geo.log hn mem (ordConnected_Icc.uIcc_subset ha hb)
  have R : h.log U (g 0) (f 0) = (a - b) • r b := by
    rw [ea, eb]; exact geo.log hn mem (ordConnected_Icc.uIcc_subset hb ha)
  have p := sub_pos.mpr ab
  have ch := drop (both hn df dg xU yU)
    (by rw [L, R, freq_scale, freq_scale]; rarith [lt * p])
  have zero : h.world U (f 0) (g 0) = 0 := by
    rw [Lor.world, L, Lor.normSq, Tangent.smul_vec, Tangent.smul_base,
      bil_smul_left, bil_smul_right, ← Lor.normSq, hr.null a ta]
    simp only [mul_zero, zero_div]
  have near := future hn.toGoodOn (k := (b - a) • r a) (mem ha)
    (Cone.causal.smul (hr.causal a ta) p.le)
    (smul_ne_zero p.ne' (hr.nz a ta))
  have lim := (hn.continuousAt_log xU yU).tendsto.comp
    (df.continuousAt.tendsto.prodMk_nhds dg.continuousAt.tendsto)
  rw [← L] at near
  filter_upwards [ch, mem_nhdsWithin_of_mem_nhds (lim.eventually near),
    mem_nhdsWithin_of_mem_nhds (df.continuousAt (hn.isOpen.mem_nhds xU)),
    mem_nhdsWithin_of_mem_nhds (dg.continuousAt (hn.isOpen.mem_nhds yU))]
    with t neg near fU gU
  refine ((hn.causal_iff fU gU).mpr (near fU ?_)).mono su
  rw [zero, Lor.world] at neg
  exact (by rarith [neg] : h.normSq (h.log U (f t) (g t)) ≤ 0)

private lemma interior (reg : h.Regular 2 M) (hr : Ray h M x y r)
    (b0 : 0 < b) (b1 : b < 1) :
    Link h M r 0 b := by
  refine Lor.chain_Icc_of_local (Link h M r) b0 (trans reg.toGoodOn hr) ?_
  intro t ht
  have sub : Icc 0 b ⊆ Ico 0 1 := fun _ h => ⟨h.1, h.2.trans_lt b1⟩
  obtain ⟨U, hn, hu, um⟩ := reg.exists_normal (hr.mem _ (sub ht)) univ_mem
  have c : ContinuousOn (fun t => (r t).base) (Icc 0 b) :=
    Tangent.continuous_base.comp_continuousOn (hr.cont.mono (Icc_subset_Icc le_rfl b1.le))
  refine ⟨_, inter_mem self_mem_nhdsWithin ((c t ht) (hn.isOpen.mem_nhds hu)), ?_⟩
  intro a z lt stays
  exact normal hn (um.trans inter_subset_left) hr lt
    ((stays.trans inter_subset_left).trans sub) (fun _ h => (stays h).2)

end

/-! ### A short terminal segment -/

variable {r : ℝ → Tangent N}

private def speed (Ω : N → ℝ) (k : Tangent N) :=
  (jac N line Ω k.base *ᵥ k.vec) 0

private lemma cont_speed (p : Tangent N) (reg : Reg N 2) (cd : CdAt N line 2 Ω p.base) :
    ContinuousAt (speed Ω) p := by
  let e := N.chart p.base
  let F (k : Tangent N) :=
    fderiv ℝ (Ω ∘ e.symm) (e k.base) (Tangent.coord N e k)
  have en := N.mem p.base
  have base := Tangent.continuous_base.continuousAt (x := p)
  have c : ContinuousAt F p := by
    have c : ContinuousAt (fun k => fderiv ℝ (Ω ∘ e.symm) (e k.base)) p :=
      (((cd.linear_target _ en).continuousAt_fderiv (by decide)).comp
        (e.continuousAt en)).comp base
    exact c.clm_apply (((Tangent.tendsto_iff _ en).mp tendsto_id).2)
  refine c.congr ?_
  filter_upwards [base (e.open_source.mem_nhds en),
    base.eventually (cd.eventually reg reg_line (by decide))] with k hk dk
  rcases k with ⟨z, v⟩
  obtain ⟨q, rfl, vel⟩ := exists_hasVelAt 0 z v
  have d := (dk.linear_target _ hk).differentiableAt (by decide)
  have d' := hasVelAt_line_iff.mp ((dk.hasJacAt (by decide)).comp_hasVelAt 0 vel)
  exact ((d.hasFDerivAt.comp_hasDerivAt 0 (vel.chart (N.isChart _) hk)).congr_of_eventuallyEq
    (by
      filter_upwards [vel.continuousAt (e.open_source.mem_nhds hk)] with t ht
      exact congrArg Ω (e.left_inv ht).symm)).unique d'

/-- Any segment lying near the final phase point (transverse arrival when on
the face) need only check its endpoint location and the causal inequality. -/
private lemma terminal_rule [ConnectAPI] [CurvatureAPI] [Cau.EdgeAPI] [Lor.PathCalc]
    (w : LensWith h g M B P D Ω) (hr : Ray h M x y r) (hy : y ∈ B) :
    ∃ Z ∈ 𝓝 (r 1), ∀ a : ℝ, a < 1 → ∀ p : ℝ → Tangent N, (p 1).base ∈ B →
      (∀ t ∈ Icc a 1, p t ∈ Z ∧
        HasVelWithinAt N (fun s => (p s).base) (p t).vec (Icc a 1) t ∧
        (t < 1 → h.normSq (p t) ≤ 0)) →
      h.Causal B (p a).base (p 1).base := by
  have d := w.sub (show (r 1).base ∈ B from hr.finish ▸ hy)
  have t1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have base : Tendsto Tangent.base (𝓝 (r 1)) (𝓝 y) :=
    hr.finish ▸ Tangent.continuous_base.continuousAt.tendsto
  have cd := w.cd_Ω _ d
  classical
  have first : ∀ᶠ k in 𝓝 (r 1), if y ∈ M then k.base ∈ B else speed Ω k < 0 := by
    by_cases ym : y ∈ M
    · simpa only [ite_eq_left ym] using! base.eventually
        (mem_of_superset (w.isOpenM.mem_nhds ym) w.subB)
    · have neg := Bend.negative w ⟨hy, ym⟩ hr
      rw [← hr.finish] at neg
      simp only [ite_eq_right ym]
      exact cont_speed _ w.reg.reg₂ cd (gt_mem_nhds neg)
  have near : ∀ᶠ k in 𝓝 (r 1), (k.base ∈ B ↔ 0 ≤ Ω k.base) ∧ CdAt N line 2 Ω k.base := by
    filter_upwards [base.eventually (w.local_mem _ (w.sub hy)), base.eventually (w.nhds _ hy),
      base.eventually ((w.cd_Ω _ (w.sub hy)).eventually w.reg.reg₂ reg_line (by decide))]
      with k hm hn cd
    exact ⟨Iff.trans ⟨fun h => w.sub h, hn⟩ hm.1, cd⟩
  refine ⟨_, (first.and near).and (future w.good d (hr.causal _ t1) (hr.nz _ t1)), ?_⟩
  intro a a1 p endPt ok
  have b : MapsTo (fun t => (p t).base) (Icc a 1) B := by
    by_cases ym : y ∈ M
    · intro t ht
      simpa only [ite_eq_left ym] using (ok t ht).1.1.1
    have d (t) (ht : t ∈ Icc a 1) :
        HasDerivWithinAt (fun t => Ω (p t).base) (speed Ω (p t)) (Icc a 1) t :=
      hasVelWithinAt_line_iff.mp (((ok t ht).1.1.2.2.hasJacAt (by decide)).comp_hasVelWithinAt t
        (ok t ht).2.1)
    have m : AntitoneOn (fun t => Ω (p t).base) (Icc a 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => speed Ω (p t)) (convex_Icc ..)
        (fun t ht => (d t ht).continuousWithinAt)
        (fun t ht => (d t (interior_subset ht)).mono interior_subset) (fun t ht => le_of_lt ?_)
      simpa only [ite_eq_right ym] using (ok t (interior_subset ht)).1.1.1
    intro t ht
    have h1 := right_mem_Icc.mpr a1.le
    exact (ok t ht).1.1.2.1.mpr (((ok 1 h1).1.1.2.1.mp endPt).trans (m ht h1 ht.2))
  refine Lor.CausalOn.causal (.of_Ioo ?_ (fun t ht => (ok t ht).2.1.continuousWithinAt)) a1.le b
  refine .of_hasVelWithinAt fun t ht => ?_
  have k := ok t (Ioo_subset_Icc_self ht)
  exact ⟨_, k.2.1.mono Ioo_subset_Icc_self, k.1.2 (w.sub (b (Ioo_subset_Icc_self ht))) (k.2.2 ht.2)⟩

variable {q : ℝ → N} {e : OpenPartialHomeomorph N (V 4)}
  {S : Set (V 4)} {L : ℝ}

private abbrev H (h : Lor N) (e : OpenPartialHomeomorph N (V 4)) :
    V 4 → Mat 4 4 := (h.inChart e).mat

/-- A chart allowing Lipschitz comparison. If `face`, compare only at equal
defining coordinate; variation curves at the receiver preserve that coordinate. -/
private structure Lane (h : Lor N) (M : Set N) (q : ℝ → N)
    (e : OpenPartialHomeomorph N (V 4)) (S : Set (V 4)) (L : ℝ) (face : Prop) : Prop where
  chart : IsChart N 1 e
  source : q 0 ∈ e.source
  patch : S ∈ 𝓝 (e (q 0))
  level : face → ∀ᶠ t in 𝓝 0, e (q t) 1 = e (q 0) 1
  lip : ∀ x ∈ M, x ∈ e.source → e x ∈ S → ∀ z ∈ S, (face → z 1 = e x 1) →
    ‖H h e z - H h e (e x)‖ ≤ L * ‖z - e x‖

private lemma lane_regular {U : Set N} (reg : h.Regular 2 U) (base : q 0 ∈ U) :
    ∃ e S L face, Lane h M q e S L face := by
  have en := N.mem (q 0)
  obtain ⟨K, S, ns, lip⟩ :=
    ((reg.smooth _ base _ en).of_le (by decide)).exists_lipschitzOnWith
  exact ⟨_, _, _, False,
    N.isChart _, en, ns, False.elim,
    fun _ _ _ xs _ zs _ => lip.norm_sub_le zs xs⟩

private lemma lane (w : LensWith h g M B P D Ω) (cq : ContinuousAt q 0)
    (moves : ∀ᶠ t in 𝓝 0, q t ∈ B)
    (face : q 0 ∉ M → ∀ᶠ t in 𝓝 0, q t ∉ M) :
    ∃ e S L face, Lane h M q e S L face := by
  have qb := moves.self_of_nhds
  have d := w.sub qb
  by_cases m : q 0 ∈ M
  · exact lane_regular w.regH m
  rcases w.edge_or_regular with edge | ⟨⟨_, sub, reg⟩, _⟩
  swap
  · exact lane_regular reg (sub d)
  obtain ⟨E, he, eq⟩ := edge _ ⟨d, fun p => m (w.eq ▸ And.intro qb p)⟩
  obtain ⟨ε, ep, ball⟩ := Metric.mem_nhds_iff.mp (E.chart.open_target.mem_nhds
    (E.chart.map_source he))
  obtain ⟨K, _, bounds⟩ := E.bounds
  refine ⟨_, _, K, True, E.isChart.of_le (by decide), he, Metric.ball_mem_nhds _ ep,
    ?_, ?_⟩
  · intro _
    filter_upwards [moves, face m, cq (E.chart.open_source.mem_nhds he)] with t bt mt et
    rw [← eq _ et, ← eq _ he, w.zero ⟨bt, mt⟩, w.zero ⟨qb, m⟩]
  · intro x hx xe xb z zb level
    let l : ℝ → V 4 := AffineMap.lineMap (E.chart x) z
    have b (t) (ht : t ∈ Icc 0 1) :=
      bounds (l t) (ball ((convex_ball ..).mapsTo_lineMap xb zb ht))
        (by
          dsimp only [l]
          rw [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
            level trivial, ← add_smul, sub_add_cancel, one_smul, ← eq _ xe]
          exact (w.pos hx).ne')
    have mvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := H h E.chart ∘ l)
      (f' := fun t => fderiv ℝ (H h E.chart) (l t) (z - E.chart x))
      (fun t ht => ((b t ht).diff.hasFDerivAt.comp_hasDerivAt t
        AffineMap.hasDerivAt_lineMap).hasDerivWithinAt)
      (fun t ht => (b t ht).tang _ (sub_eq_zero.mpr (level trivial)))
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [l] using mvt

private def back (e : OpenPartialHomeomorph N (V 4)) (z v : V 4) : Tangent N :=
  ⟨e.symm z, jac (flat 4) N e.symm z *ᵥ v⟩

private lemma inv_vec (he : IsChart N 1 e) (hx : x ∈ e.source) (v : V 4) :
    jac N (flat 4) e x *ᵥ (back e (e x) v).vec = v := by
  dsimp only [back]
  rw [Matrix.mulVec_mulVec, he.jac_right_inv hx, Matrix.one_mulVec]

private lemma lim_back {α : Type} {l : Filter α} {k : Tangent N}
    (he : IsChart N 1 e) (hk : k.base ∈ e.source) {z v : α → V 4}
    (lz : Tendsto z l (𝓝 (e k.base))) (lv : Tendsto v l (𝓝 (Tangent.coord N e k))) :
    Tendsto (fun t => back e (z t) (v t)) l (𝓝 k) := by
  refine (Tangent.tendsto_iff_chart he hk).mpr ⟨(e.tendsto_symm hk).comp lz, lv.congr' ?_⟩
  filter_upwards [lz.eventually (e.open_target.mem_nhds (e.map_source hk))] with t ht
  have a := inv_vec he (e.map_target ht) (v t)
  rw [e.right_inv ht] at a
  exact a.symm

private lemma norm_back (z v : V 4) :
    h.normSq (back e z v) = bil (H h e z) v v :=
  (bil_pull ..).symm

/-- Upper bound for the squared-speed increment per unit variation.
`v`, `v'` are velocities; `s`, `u` are position and velocity shifts divided by δ. -/
private def cost (L : ℝ) (G : Mat 4 4) (v v' s u : V 4) :=
  bil G v u + bil G u v' + (4 : ℝ) ^ 2 * (L * ‖s‖) * ‖v'‖ * ‖v'‖

private lemma cost_lim {α : Type} {l : Filter α} {G : α → Mat 4 4} {v v' s u : α → V 4}
    {G₀ : Mat 4 4} {v₀ s₀ u₀ : V 4}
    (g : Tendsto G l (𝓝 G₀)) (a : Tendsto v l (𝓝 v₀)) (b : Tendsto v' l (𝓝 v₀))
    (c : Tendsto s l (𝓝 s₀)) (d : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i => cost L (G i) (v i) (v' i) (s i) (u i)) l
      (𝓝 (cost L G₀ v₀ v₀ s₀ u₀)) :=
  ((g.bil a d).add (g.bil d b)).add
    ((((c.norm.const_mul _).const_mul _).mul b.norm).mul b.norm)

private lemma cost_ok {δ : ℝ} (δp : 0 < δ) {G G' : Mat 4 4} {v v' z z' s u : V 4}
    (lip : ‖G' - G‖ ≤ L * ‖z' - z‖) (null : bil G v v = 0)
    (ez : z' = z + δ • s) (ev : v' = v + δ • u)
    (hc : cost L G v v' s u < 0) :
    bil G' v' v' ≤ 0 := by
  have b := (le_abs_self _).trans (abs_bil_le (G' - G) v' v')
  rw [sub_bil] at b
  push_cast at b
  rw [ez, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg δp.le] at lip
  have first : bil G v v' = δ * bil G v u := by
    rw [ev, bil_add_right, null, zero_add, bil_smul_right]
  have second := bil_add_left G v (δ • u) v'
  rw [← ev, bil_smul_left, first] at second
  unfold cost at hc
  rarith [b, lip * norm_nonneg v' * norm_nonneg v', δp * hc, second]

private lemma choose_boost {G : Mat 4 4} (lor : Lorentz G)
    {v w : V 4} (hw : bil G v w < 0) (L : ℝ) (s : V 4) :
    ∃ c : ℝ, cost L G v v s (c • w) < 0 := by
  let e := (4 : ℝ) ^ 2 * (L * ‖s‖) * ‖v‖ * ‖v‖
  refine ⟨((-1 - e)/2) / bil G v w, ?_⟩
  rw [cost, bil_smul_right, bil_smul_left, lor.bil_comm w v, div_mul_cancel₀ _ hw.ne]
  dsimp only [e]
  rarith

section
variable (e r)
private def z (t : ℝ) := e (r t).base
private def v (t : ℝ) := Tangent.coord N e (r t)
private def mat (h : Lor N) (t : ℝ) := H h e (z r e t)

/-- Final deformation: add the displacement d of the receiver,
and tilt by u (boost times the receiver direction). -/
private def pos (d : ℝ → V 4) (u : V 4) (δ t : ℝ) :=
  z r e t + (d δ + (t - 1) • (δ • u))

private def trial (d : ℝ → V 4) (u : V 4) (δ t : ℝ) :=
  back e (pos r e d u δ t) (v r e t + δ • u)
end

private abbrev J : Set ℝ := Icc 0 1
private lemma one : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩

private lemma chart_limits (he : IsChart N 1 e) (src : (r 1).base ∈ e.source)
    (hr : Ray h M x y r) (good : h.GoodOn D) (yd : y ∈ D) (sub : M ⊆ D) :
    (∀ᶠ t in 𝓝[J] 1, (r t).base ∈ e.source) ∧
    Tendsto (z r e) (𝓝[J] 1) (𝓝 (z r e 1)) ∧
    Tendsto (v r e) (𝓝[J] 1) (𝓝 (v r e 1)) ∧
    Tendsto (mat r e h) (𝓝[J] 1) (𝓝 (mat r e h 1)) := by
  have ⟨b, v⟩ := (Tangent.tendsto_iff_chart he src).mp (hr.cont _ one)
  have d : (r 1).base ∈ D := hr.finish ▸ yd
  refine ⟨b.eventually (e.open_source.mem_nhds src), (e.continuousAt src).tendsto.comp b, v, ?_⟩
  refine (((Lor.coneLimit_iff_inChart he src).mp (good.coneLimit d b ?_)).2.2).cone_g
  filter_upwards [self_mem_nhdsWithin] with t ht
  rcases ht.2.lt_or_eq with lt | rfl
  · exact sub (hr.mem t ⟨ht.1, lt⟩)
  · exact d

variable {d : ℝ → V 4} {s u : V 4} {face : Prop}

/-- The one estimate for the final deformation. Joint filter in δ↓0 and
t→1; in particular we can use a fixed short final interval. -/
private lemma tail_ok
    (hr : Ray h M x (q 0) r) (good : h.GoodOn D) (yd : q 0 ∈ D) (sub : M ⊆ D)
    (ln : Lane h M q e S L face)
    (dd : HasDerivAt d s 0) (d0 : d 0 = 0)
    (boost : cost L (mat r e h 1) (v r e 1) (v r e 1) s u < 0)
    (tan : ∀ᶠ δ in 𝓝 0, face → d δ 1 = 0 ∧ u 1 = 0)
    (Z : Set (Tangent N)) (nz : Z ∈ 𝓝 (r 1)) :
    ∀ᶠ i in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[J] 1,
      let δ := i.1
      let t := i.2
      let p := trial r e d u δ
      p t ∈ Z ∧
      HasVelWithinAt N (fun t => (p t).base) (p t).vec J t ∧
      (t < 1 → h.normSq (p t) ≤ 0) := by
  have src : (r 1).base ∈ e.source := hr.finish ▸ ln.source
  have patch : S ∈ 𝓝 (z r e 1) := by rw [z, hr.finish]; exact ln.patch
  obtain ⟨in_src, bz, bv, bm⟩ := chart_limits ln.chart src hr good yd sub
  let F := 𝓝[>] (0 : ℝ) ×ˢ 𝓝[J] 1
  have δ' : Tendsto Prod.fst F (𝓝[>] 0) := tendsto_fst
  have t' : Tendsto Prod.snd F (𝓝[J] 1) := tendsto_snd
  have δ := δ'.mono_right nhdsWithin_le_nhds
  have t := t'.mono_right nhdsWithin_le_nhds
  have shift : Tendsto (fun i => i.1⁻¹ • d i.1 + (i.2 - 1) • u) F (𝓝 s) := by
    simpa only [Function.comp_def, d0, zero_add, sub_zero, sub_self, zero_smul, add_zero] using
      ((dd.tendsto_slope_zero_right.comp δ').add ((t.sub_const 1).smul_const u))
  have off := δ.smul_const u
  have bp : Tendsto (fun i => pos r e d u i.1 i.2) F (𝓝 (z r e 1)) := by
    simpa only [d0, sub_self, zero_smul, add_zero] using!
      ((bz.comp t').add ((dd.continuousAt.tendsto.comp δ).add ((t.sub_const 1).smul off)))
  have vel : Tendsto (fun i => v r e i.2 + i.1 • u) F (𝓝 (v r e 1)) := by
    simpa only [zero_smul, add_zero] using! (bv.comp t').add off
  filter_upwards [(cost_lim (bm.comp t') (bv.comp t') vel shift tendsto_const_nhds).eventually
      (gt_mem_nhds boost),
    lim_back ln.chart src bp vel nz,
    (bz.comp t') patch, bp patch, bp (e.open_target.mem_nhds (e.map_source src)),
    t'.eventually in_src, t' self_mem_nhdsWithin, δ.eventually tan, δ' self_mem_nhdsWithin]
  rintro ⟨δ, t⟩ cheap close inS posS tgt source tj tang plus
  refine ⟨close, ?_, fun lt => ?_⟩
  · have dp : HasDerivWithinAt (pos r e d u δ) (v r e t + δ • u) J t := by
      simpa only [one_smul] using! ((hr.velocity tj).chart ln.chart source).add
        ((((hasDerivWithinAt_id t J).sub_const 1).smul_const (δ • u)).const_add (d δ))
    exact ((ln.chart.symm_cdAt tgt).hasJacAt le_rfl).comp_hasVelWithinAt t
      (hasVelWithinAt_flat_iff.mpr dp)
  · change 0 < δ at plus
    change h.normSq (back e (pos r e d u δ t) _) ≤ 0
    rw [norm_back]
    refine cost_ok plus
      (ln.lip _ (hr.mem t ⟨tj.1, lt⟩) source inS _ posS ?_) ?_ ?_ rfl cheap
    · intro face
      have tu : d δ 1 = 0 ∧ u 1 = 0 := tang face
      simp [pos, z, tu]
    · exact ((h.isoEmb_chart₁ ln.chart).bil source _ _).trans (hr.null _ tj)
    · change pos r e d u δ t = _ + δ • (δ⁻¹ • d δ + (t - 1) • u)
      rw [smul_add, smul_inv_smul₀ plus.ne', smul_comm δ]
      rfl

/-- Enough displacement at the receiver yields access. -/
private lemma access
    [ConnectAPI] [Lor.GeoAPI] [Lor.NormalAPI] [CurvatureAPI] [Cau.EdgeAPI] [Lor.PathCalc]
    (w : LensWith h g M B P D Ω) (hy : q 0 ∈ B) (hr : Ray h M x (q 0) r)
    (ln : Lane h M q e S L face)
    {f : ℝ → N} {V : V 4} (f0 : f 0 = x) (df : HasVelAt N f V 0)
    (dd : HasDerivAt d s 0) (d0 : d 0 = 0)
    (boost : cost L (mat r e h 1) (v r e 1) (v r e 1) s u < 0)
    (tan : ∀ᶠ δ in 𝓝 0, face → d δ 1 = 0 ∧ u 1 = 0)
    (lt : obsFreq h V (r 0) < -bil (mat r e h 1) (v r e 1) s) :
    ∀ᶠ δ in 𝓝[>] 0,
      (trial r e d u δ 1).base ∈ B → h.Causal B (f δ) (trial r e d u δ 1).base := by
  have src : (r 1).base ∈ e.source := hr.finish ▸ ln.source
  obtain ⟨in_src, _, bv, bm⟩ := chart_limits ln.chart src hr w.good (w.sub hy) w.subD
  obtain ⟨Z, nz, terminal⟩ := terminal_rule w hr hy
  obtain ⟨_, pe, test, be, tail⟩ := eventually_prod_iff.mp
    (tail_ok hr w.good (w.sub hy) w.subD ln dd d0 boost tan Z nz)
  have good : ∀ᶠ a in 𝓝[J] 1, obsFreq h V (r 0) <
      -bil (mat r e h a) (v r e a) (s + (a - 1) • u) := by
    have t : Tendsto id (𝓝[J] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    apply (bm.bil bv (((t.sub_const 1).smul_const u).const_add s)).neg.eventually
    apply lt_mem_nhds
    simpa only [sub_self, zero_smul, add_zero]
  obtain ⟨T, nh, sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (be.and (in_src.and good))
  obtain ⟨a, a0, a1, ta⟩ : ∃ a, 0 < a ∧ a < 1 ∧ Icc a 1 ⊆ T ∩ J := by
    obtain ⟨b, c, ⟨b1, c1⟩, s⟩ := mem_nhds_iff_exists_Ioo_subset.mp nh
    obtain ⟨a, ba, a1⟩ := exists_between (max_lt b1 zero_lt_one)
    obtain ⟨ba, a0⟩ := max_lt_iff.mp ba
    exact ⟨a, a0, a1, fun t ht => ⟨s ⟨ba.trans_le ht.1, ht.2.trans_lt c1⟩,
      a0.le.trans ht.1, ht.2⟩⟩
  obtain ⟨_, source, lt⟩ := sub (ta (left_mem_Icc.mpr a1.le))
  have z0 : pos r e d u 0 a = z r e a := by simp [pos, d0]
  let k δ := trial r e d u δ a
  let vec := (back e (z r e a) (s + (a - 1) • u)).vec
  have start : (k 0).base = (r a).base := by
    change e.symm (pos r e d u 0 a) = _
    rw [z0, z, e.left_inv source]
  have dk : HasVelAt N (fun δ => (k δ).base) vec 0 := by
    have dp : HasDerivAt (fun δ => pos r e d u δ a) (s + (a - 1) • u) 0 := by
      simpa only [one_smul] using!
        (dd.add (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_smul (a - 1))).const_add (z r e a)
    have dej := (ln.chart.symm_cdAt (e.map_source source)).hasJacAt le_rfl
    have dj : HasJacAt (flat 4) N e.symm (jac (flat 4) N e.symm (z r e a)) (pos r e d u 0 a) :=
      by rw [z0]; exact dej
    exact dj.comp_hasVelAt 0 (hasVelAt_flat_iff.mpr dp)
  have before := (interior w.regH hr a0 a1).2 _ _ _ _
    (f0.trans hr.start.symm) start df dk (by
      unfold obsFreq
      rw [← (h.isoEmb_chart₁ ln.chart).bil source]
      unfold vec z
      rwa [inv_vec ln.chart source])
  filter_upwards [pe, before] with δ p cb
  intro b
  refine (cb.mono w.subB).trans (terminal a a1 (trial r e d u δ) b ?_)
  intro t ht
  have ⟨close, vel, norm⟩ := tail p (sub (ta ht)).1
  exact ⟨close, vel.mono (Icc_subset_Icc a0.le le_rfl), norm⟩

variable [ConnectAPI] [Lor.GeoAPI] [Lor.NormalAPI] [CurvatureAPI] [Cau.EdgeAPI] [Lor.PathCalc]

/-- Move to a nearby receiver event with enough variation pairing.
To beat the Lipschitz bound in the final chart, boost the final trial
velocity correction in the receiver direction. This forces the limiting
upper bound `cost` to be strictly negative. -/
private lemma perturb (w : LensWith h g M B P D Ω) (hr : Ray h M x (q 0) r)
    {f : ℝ → N} {V W : SmoothBranching.V 4} (f0 : f 0 = x) (df : HasVelAt N f V 0)
    (dq : HasVelAt N q W 0)
    (moves : ∀ᶠ t in 𝓝 0, q t ∈ B)
    (face : q 0 ∉ M → ∀ᶠ t in 𝓝 0, q t ∉ M)
    (posW : 0 < obsFreq h W (r 1))
    (c : ℝ) (lt : obsFreq h V (r 0) < c * obsFreq h W (r 1)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), h.Causal B (f δ) (q (c * δ)) := by
  have hy := moves.self_of_nhds
  obtain ⟨e, S, L, side, ln⟩ := lane w dq.continuousAt moves face
  have src : (r 1).base ∈ e.source := hr.finish ▸ ln.source
  let W' := jac N (flat 4) e (q 0) *ᵥ W
  let d := fun δ => e (q (c * δ)) - e (q 0)
  have scale : HasDerivAt (fun δ : ℝ => c * δ) c 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c
  have ls : Tendsto (fun δ : ℝ => c * δ) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using scale.continuousAt.tendsto
  have der : HasDerivAt (e ∘ q) W' 0 := dq.chart ln.chart ln.source
  have dc : HasDerivAt (e ∘ q) W' (c * 0) := by rwa [mul_zero]
  have dd : HasDerivAt d (c • W') 0 := (dc.scomp 0 scale).sub_const _
  have lor : Lorentz (mat r e h 1) :=
    (Lor.inChart_good ln.chart src (w.good.good _ (hr.finish ▸ w.sub hy))).toLorentz
  have eq : obsFreq h W (r 1) = -bil (mat r e h 1) (v r e 1) W' := by
    rw [obsFreq, ← (h.isoEmb_chart₁ ln.chart).bil src]
    unfold W'
    rw [← hr.finish]
    rfl
  rw [eq, neg_pos] at posW
  obtain ⟨a, boost⟩ := choose_boost lor posW L (c • W')
  have tan : ∀ᶠ δ in 𝓝 0, side → d δ 1 = 0 ∧ (a • W') 1 = 0 := by
    by_cases s : side
    swap
    · exact Eventually.of_forall fun _ h => False.elim (s h)
    have lev := ln.level s
    have dz : W' 1 = 0 :=
      (hasDerivAt_pi.mp der 1).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq lev)
    filter_upwards [ls.eventually lev] with δ h
    simp [d, h, dz]
  have ok := access w hy hr ln f0 df dd (by simp [d]) boost tan (by
    rw [bil_smul_right, ← mul_neg, ← eq]; exact lt)
  filter_upwards [ok, mem_nhdsWithin_of_mem_nhds (ls.eventually moves),
    mem_nhdsWithin_of_mem_nhds (ls (dq.continuousAt (e.open_source.mem_nhds ln.source)))]
    with δ cond mem near
  have endPt : (trial r e d (a • W') δ 1).base = q (c * δ) := by
    change e.symm (pos _ _ _ _ _ _) = _
    simp only [pos, z, hr.finish, d, sub_self, zero_smul, add_zero, add_sub_cancel]
    exact e.left_inv near
  rw [endPt] at cond
  exact cond mem

/-! ### Arrival gap -/

omit [ConnectAPI] [Lor.GeoAPI] [Lor.NormalAPI] [CurvatureAPI] [Cau.EdgeAPI] [Lor.PathCalc] in
private lemma sides (s : ℝ) (P : ℝ → Prop) (hs : P s)
    (p : ∀ a : ℝ, |a| = 1 → ∀ᶠ δ in 𝓝[>] 0, P (s + a * δ)) :
    ∀ᶠ t in 𝓝 s, P t := by
  have d : Tendsto (fun t => |t - s|) (𝓝 s) (𝓝 0) := by
    simpa only [sub_self, abs_zero] using! ((show Tendsto id (𝓝 s) (𝓝 s) from tendsto_id).sub_const s).abs
  filter_upwards [d.eventually (eventually_nhdsWithin_iff.mp (p 1 (by simp))),
    d.eventually (eventually_nhdsWithin_iff.mp (p (-1) (by simp)))] with t l r
  rcases lt_trichotomy s t with h|rfl|h
  · simpa [abs_of_pos (sub_pos.mpr h)] using l (abs_pos.mpr (sub_pos.mpr h).ne')
  · exact hs
  · simpa [abs_of_neg (sub_neg.mpr h)] using r (abs_pos.mpr (sub_neg.mpr h).ne)

private lemma gap (hl : Lens h g M B P D)
    (L : Listener N) (γ : ℝ → Tangent N) (s : ℝ)
    (hv : HasVelAt N (fun t => (γ t).base) (γ (-s)).vec (-s))
    (he : Ear M B L (L.first h B (γ (-s)).base))
    (hr : Reads h M (γ (-s)) (L.event h B (γ (-s)).base))
    (ha : ∀ᶠ t in 𝓝 s, IsLeast (L.heard h B (γ (-t)).base) (L.first h B (γ (-t)).base)) :
    ∀ f ∈ freqs h M (γ (-s)) (L.event h B (γ (-s)).base),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 s,
      L.gap h B (γ (-s)).base + (t - s) / f - ε * |t - s| ≤ L.gap h B (γ (-t)).base := by
  let u := L.first h B (γ (-s)).base
  obtain ⟨Ω, w⟩ := hl
  rintro f hf ε ep
  obtain ⟨r, ray, freq⟩ := hf
  obtain ⟨_, qp⟩ := hr.pos r ray
  change 0 < obsFreq h (L.vel u) (r 1) at qp
  obtain ⟨c, cp, vc, dc⟩ := he.vel
  let k (t : ℝ) := u + c⁻¹ * t
  have dk : HasDerivAt k c⁻¹ 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul c⁻¹).const_add u
  have k0 : k 0 = u := by simp [k]
  have lk : Tendsto k (𝓝 0) (𝓝 u) := k0 ▸ dk.continuousAt.tendsto
  have vel : HasVelAt N (L.pt ∘ k) (L.vel u) 0 := by
    have vu : HasVelAt N L.pt (c • L.vel u) (k 0) := by rw [k0]; exact vc
    simpa only [inv_smul_smul₀ cp.ne'] using vu.scomp 0 dk
  have clk : HasDerivAt (L.clock ∘ k) 1 0 := by
    have cu : HasDerivAt L.clock c (k 0) := by rw [k0]; exact dc
    simpa only [smul_eq_mul, inv_mul_cancel₀ cp.ne'] using cu.scomp 0 dk
  have ry : Ray h M (γ (-s)).base ((L.pt ∘ k) 0) r := by
    rw [Function.comp_apply, k0]
    exact ray
  refine sides s _ (by simp) ?_
  intro a aa
  let t δ := s + a * δ
  let b := - (a / f) + ε / 2
  have dt : HasDerivAt t a 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add s
  have t0 : t 0 = s := by simp [t]
  have access : ∀ᶠ δ in 𝓝[>] 0, h.Causal B (γ (-(t δ))).base (L.pt (k (b * δ))) := by
    refine perturb w ry (V := (-a) • (γ (-s)).vec) (f := fun δ => (γ (-(t δ))).base)
      (by rw [t0]) ?_ vel (lk.eventually he.moves) ?_ qp b ?_
    · exact HasVelAt.scomp (f := fun v => (γ v).base) (r := fun δ => -(t δ))
        0 (by simp only [t0]; exact hv) dt.neg
    · intro h
      rw [Function.comp_apply, k0] at h
      exact lk.eventually (he.face h)
    · rw [freq_smul]
      have e : a / f * obsFreq h (L.vel u) (r 1) =
          a * obsFreq h (γ (-s)).vec (r 0) := by
        have ef : f = obsFreq h (L.vel u) (r 1) / obsFreq h (γ (-s)).vec (r 0) :=
          freq.symm
        rw [ef, div_div_eq_mul_div, div_mul_cancel₀ _ qp.ne']
      unfold b
      rarith [e, ep * qp]
  have ds : HasDerivAt (fun δ : ℝ => b * δ) b 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul b
  have du : HasDerivAt (L.clock ∘ k) 1 (b * 0) := by rwa [mul_zero]
  have slope := drop ((du.scomp 0 ds).sub
    ((hasDerivAt_id' (0 : ℝ)).const_mul (-(a / f) + ε)))
    (by rw [smul_eq_mul]; unfold b; rarith [ep])
  have ls : Tendsto (fun δ => b * δ) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ds.continuousAt.tendsto
  have lt : Tendsto t (𝓝 0) (𝓝 s) := t0 ▸ dt.continuousAt.tendsto
  filter_upwards [access, slope, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((lk.comp ls) he.window),
    mem_nhdsWithin_of_mem_nhds (lt.eventually ha)] with δ p sl pos mem least
  have bound := he.mono least.1.1 mem (least.2 ⟨mem, p⟩)
  simp only [Pi.sub_apply, Function.comp_apply, mul_zero, k0] at sl
  unfold Listener.gap
  rw [add_sub_cancel_left, abs_mul, aa, abs_of_pos pos, mul_div_right_comm]
  dsimp only [Function.comp_apply, t] at bound
  dsimp only [u] at sl
  rarith [bound, sl]

end Arrival

/-! ## The asymptotically flat setup -/

variable {F : Sky N}

variable [Lor.GeoAPI]

private lemma interior_ray [Cau.RoughAPI] [Lor.NormalAPI]
    (p : F.Pre g h M B P D) (ym : y ∈ M)
    (ne : x ≠ y) (ca : h.Causal D x y) (no : ¬ h.Chron D x y) :
    ∃ r, Ray h M x y r := by
  have w := LensWith.of_pre p
  have reg := w.regH
  have cm : h.Causal M x y := by
    obtain ⟨c, hc, m, rfl, rfl⟩ := ca
    refine ⟨c, hc, ?_, rfl, rfl⟩
    intro t ht
    have sub := Icc_subset_Icc ht.1 (le_refl (1 : ℝ))
    have c := (hc.mono sub).causal ht.2 (m.mono_left sub)
    rw [p.eq]
    exact ⟨p.past c (w.subB ym), p.ok.pastSet c (w.subP ym)⟩
  obtain ⟨v, nz, hc, nu, life, finish⟩ := reg.exists_null cm (fun h => no (h.mono w.subD)) ne
  have live : ∀ t ∈ Icc 0 1, h.Lives M ⟨x, v⟩ t :=
    fun _ ht => life.of_mem (mem_uIcc.mpr (.inl ht))
  have geo := (reg.geoOn_flow ⟨x, v⟩).mono (fun _ => live _)
  exact ⟨_, h.pos_zero M ⟨x, v⟩, finish, fun _ ht => (live _ (Ico_subset_Icc_self ht)).pos_mem,
    geo.mono Ico_subset_Icc_self, geo.continuousOn, fun t ht => (live t ht).isCausal reg hc,
    fun t ht => ((live t ht).normSq_flow reg).trans nu,
    fun t ht => (live t ht).flow_vec_ne_zero reg nz⟩

variable [ConnectAPI] [CurvatureAPI] [Lor.ReshapeAPI] [Cau.EdgeAPI]

private lemma first_ray (a : F.Pre g h M B P D) {θ : sph 2}
    (hf : F.FirstLight g h M B x θ) :
    ∃ r, Ray h M x (F.e (F.first h B x θ, θ)) r := by
  obtain ⟨p, px, nz, ca, nu, sub, tend⟩ := hf.light
  have w := LensWith.of_pre a
  have reg := w.regG
  have l : ∀ t ∈ Ici 0, g.Lives M p t := fun _ h => sub h
  have leg : Leg g M (F.e (F.first h B x θ, θ)) (Ici 0) (g.flow M p) :=
    ⟨ordConnected_Ici, isLeast_Ici,
      fun t ht => by obtain ⟨s, lt⟩ := exists_gt t; exact ⟨s, le_trans ht lt.le, lt⟩,
      fun t ht => (l t ht).pos_mem, (reg.geoOn_flow p).mono sub,
      fun t ht => (l t ht).isCausal reg ca,
      fun t ht => ((l t ht).normSq_flow reg).trans nu,
      fun t ht => (l t ht).flow_vec_ne_zero reg nz,
      by rwa [upperEnd_Ici]⟩
  obtain ⟨r, ray, _⟩ := w.covers.of_leg hf.least.1.2.right_mem leg
  rw [g.flow_zero, px] at ray
  exact ⟨_, ray⟩

public theorem lens_provider [Lor.NormalAPI] [Lor.PathTheory] [Cau.RoughAPI] :
    LensAPI where
  reg := fun ⟨_, w⟩ => w.regP
  regM := fun ⟨_, w⟩ => w.regH
  hasVelWithinAt hr := hr.velocity
  causalOn := Ray.travel
  covers := fun ⟨_, w⟩ => w.covers
  persists := fun ⟨_, w⟩ => Bend.persists w
  select := Lens.choose_ray
  dini := Arrival.gap
  lens hp := ⟨_, LensWith.of_pre hp⟩
  null_interior hp _ _ _ ym := interior_ray hp ym
  exists_ray := fun hp => first_ray hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.lens_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
