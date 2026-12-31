module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Recognize.Vertical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Recognition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Hölder bounds and recognition

The stopping arguments (both ways) use a common device. For the
direct estimate, external to canonical, the gain comes from
dyadic chopping on verticals. For the inverse bound, pack balls measured by
change of variables. Then assemble both estimates into recognition
via graph closure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Recognize

set_option autoImplicit false

noncomputable section

section
open Lor Set Filter Metric
open scoped Topology Matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt

section Direct
variable {N : Mfd 4} {v x y z : V 4}
variable {α C r : ℝ}

/-! ## A stopping lemma for Hölder estimates -/

/-- Narrow backward cones. -/
@[expose] public def Below (S U : Set (V 4)) (v : V 4) (r : ℝ) :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → ∀ ⦃s : ℝ⦄, 0 < s →
    dist (y - x) (s • v) ≤ s * r → y ∈ S → x ∈ S

/-- Hölder gain on segments within trial neighborhoods on both sides. -/
@[expose] public def Gain (j f : OpenPartialHomeomorph N (V 4)) (z : V 4) (m : N) (α : ℝ) :=
  ∃ W ∈ 𝓝 z, ∃ B ∈ 𝓝 m, ∃ C > 0, ∀ x y, segment ℝ x y ⊆ W ∩ j.target →
    MapsTo j.symm (segment ℝ x y) B →
    dist (f (j.symm x)) (f (j.symm y)) ≤ C * dist x y ^ α

public structure Bound (j f : OpenPartialHomeomorph N (V 4)) (z : V 4) (m : N) (α : ℝ) : Prop where
  tends : Tendsto j.symm (𝓝[j.target] z) (𝓝 m)
  estimate : ∃ W ∈ 𝓝[j.target] z, ∃ C > 0, ∀ x ∈ W, ∀ y ∈ W,
    dist (f (j.symm x)) (f (j.symm y)) ≤ C * dist x y ^ α

namespace Below
variable {S U W : Set (V 4)}

lemma full (h : Below S U v r) (hm : segment ℝ x y ⊆ U)
    {s : ℝ} (hs : 0 < s) (hd : dist (y - x) (s • v) ≤ s * r) (hy : y ∈ S) :
    segment ℝ x y ⊆ S := by
  intro z hz
  have zu := hm hz
  obtain ⟨a, b, ha, -, he, rfl⟩ := hz
  have hz : y - (a • x + b • y) = a • (y - x) := by
    rw [smul_sub, sub_eq_iff_eq_add,
      ← add_assoc, sub_add_cancel, ← add_smul, he, one_smul]
  rcases ha.eq_or_lt with heq | hp
  · rw [← heq, zero_smul, zero_add, show b = 1 by rwa [← heq, zero_add] at he, one_smul]
    exact hy
  refine h zu (hm (right_mem_segment ..)) (mul_pos hp hs) ?_ hy
  rw [hz, mul_smul, dist_eq_norm, ← smul_sub, norm_smul_of_nonneg ha, ← dist_eq_norm, mul_assoc]
  exact mul_le_mul_of_nonneg_left hd ha

lemma route (h : Below S U v r) (hr : 0 < r) (hu : U ∈ 𝓝 z) (hw : W ∈ 𝓝 z) :
    ∃ C > 0, ∀ᶠ p in 𝓝 (z, z), p.1 ∈ S → p.2 ∈ S →
      ∃ q, segment ℝ p.1 q ⊆ W ∩ S ∧ segment ℝ q p.2 ⊆ W ∩ S ∧
        dist p.1 q ≤ C * dist p.1 p.2 ∧ dist q p.2 ≤ C * dist p.1 p.2 := by
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hw)
  let t := fun p : V 4 × V 4 => dist p.1 p.2 / r
  let q := fun p => p.1 - t p • v
  have tq : Tendsto q (𝓝 (z, z)) (𝓝 z) := by
    have hc : Continuous q :=
      continuous_fst.sub (((continuous_fst.dist continuous_snd).div_const _).smul continuous_const)
    have : q (z, z) = z := by simp [q, t]
    simpa only [this] using hc.tendsto (z, z)
  have hb' := ball_mem_nhds z hd
  have hprod := prod_mem_nhds hb' hb'
  refine ⟨‖v‖ / r + 1, by positivity, ?_⟩
  filter_upwards [hprod, tq hb'] with p hp hq h₁ h₂
  have l := ((convex_ball ..).segment_subset hq hp.1).trans hb
  have u := ((convex_ball ..).segment_subset hq hp.2).trans hb
  by_cases he : p.1 = p.2
  · have hy : p.1 ∈ W ∩ S := ⟨(hb hp.1).2, h₁⟩
    refine ⟨p.1, ?_⟩
    simpa [← he] using hy
  have ht := div_pos (dist_pos.mpr he) hr
  have e : p.1 - q p = t p • v := sub_sub_cancel ..
  have de : dist p.1 (q p) = ‖v‖ / r * dist p.1 p.2 := by
    rw [dist_eq_norm, e, norm_smul_of_nonneg ht.le]
    ring
  rw [add_mul, one_mul, ← de]
  refine ⟨q p, ?_, ?_, le_add_of_nonneg_right dist_nonneg, ?_⟩
  · rw [segment_symm]
    exact subset_inter (l.trans inter_subset_right)
      (h.full (l.trans inter_subset_left) ht
        (by rw [e, dist_self]; exact (mul_pos ht hr).le) h₁)
  · exact subset_inter (u.trans inter_subset_right)
      (h.full (u.trans inter_subset_left) ht (by
        change dist _ (t p • v) ≤ _
        rw [← e, dist_sub_right, dist_comm, div_mul_cancel₀ _ hr.ne']) h₂)
  · rw [dist_comm p.1 (q p)]
    exact dist_triangle ..

end Below

variable {j f : OpenPartialHomeomorph N (V 4)} {m : N} {U : Set (V 4)}

/-- Stop at first exit to propagate nearness across a segment. -/
lemma Gain.step (h : Gain j f z m α) (ha : 0 < α) (hm : m ∈ f.source) {S} (hs : S ∈ 𝓝 m) :
    ∃ V ∈ 𝓝 z, ∃ D ∈ 𝓝 m, ∀ x y, segment ℝ x y ⊆ V ∩ j.target →
      j.symm x ∈ D → j.symm y ∈ S := by
  obtain ⟨W, hw, B, hb, c, -, hg⟩ := h
  obtain ⟨K, hc, hk, hK⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hs (inter_mem hb (f.open_source.mem_nhds hm))))
  have hsub := hK.trans interior_subset
  have hi := isOpen_interior.mem_nhds hk
  have hf : f.symm ⁻¹' interior K ∈ 𝓝 (f m) :=
    (f.continuousAt_symm (f.map_source hm)).preimage_mem_nhds (by rwa [f.left_inv hm])
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hf
  have he : ∀ᶠ p in 𝓝 (z, z), c * dist p.1 p.2 ^ α < d / 2 := by
    apply ContinuousAt.eventually_lt
    · exact continuousAt_const.mul
        ((continuousAt_fst.dist continuousAt_snd).rpow_const (.inr ha.le))
    · exact continuousAt_const
    · simpa only [dist_self, Real.zero_rpow ha.ne', mul_zero] using half_pos hd
  obtain ⟨A, hA, F, hF, hv⟩ := mem_nhds_prod_iff.mp he
  refine ⟨_, inter_mem hw (inter_mem hA hF), _,
    inter_mem hi ((f.continuousAt hm).preimage_mem_nhds (ball_mem_nhds _ (half_pos hd))), ?_⟩
  intro x y hm hx
  suffices j.symm y ∈ interior K from (hsub (interior_subset this)).1
  by_contra hy
  let p := fun t : ℝ => x + t • (y - x)
  have vp : Vertical (y - x) p := vertical _ _
  have px : p 0 = x := by simp [p]
  have py : p 1 = y := by simp [p]
  rw [← px, ← py, vp.seg zero_le_one, image_subset_iff] at hm
  rw [← px] at hx
  rw [← py] at hy
  obtain ⟨t, ⟨ht, ht'⟩, hz, hmap⟩ := firstExit
    (j.symm.continuousOn.comp vp.continuous.continuousOn
      (show MapsTo p (Icc 0 1) j.target from fun _ h => (hm h).2))
      zero_le_one isOpen_interior hx.1 hy
  rw [isOpen_interior.frontier_eq] at hz
  have hzk := closure_minimal interior_subset hc.isClosed hz.1
  have hk' : MapsTo (j.symm ∘ p) (Icc 0 t) K := by
    intro s hs
    rcases hs.2.lt_or_eq with h | rfl
    · exact interior_subset (hmap ⟨hs.1, h⟩)
    · exact hzk
  have hs' : segment ℝ (p 0) (p t) ⊆ W ∩ j.target := by
    rw [vp.seg ht.le, image_subset_iff]
    intro s hs
    have h := hm ⟨hs.1, hs.2.trans ht'⟩
    exact ⟨h.1.1, h.2⟩
  have he := hg _ _ hs' (by
    rw [vp.seg ht.le]
    rintro _ ⟨s, hs, rfl⟩
    exact (hsub (hk' hs)).2.1)
  have hcost : c * dist (p 0) (p t) ^ α < d / 2 := hv (a := (p 0, p t))
    ⟨(hm (left_mem_Icc.mpr zero_le_one)).1.2.1, (hm ⟨ht.le, ht'⟩).1.2.2⟩
  have hball' : f (j.symm (p t)) ∈ ball (f m) d := by
    apply (dist_triangle _ (f (j.symm (p 0))) _).trans_lt
    rw [dist_comm, ← add_halves d]
    exact add_lt_add (he.trans_lt hcost) hx.2
  exact hz.2 (by
    rw [← f.left_inv (hsub hzk).2.2]
    exact hball hball')

/-- Remove both trial-neighborhood and segment restrictions. Uses the
backward cone condition for short connecting routes. -/
public theorem Gain.stop (h : Gain j f z m α) (ha : 0 < α) (hm : m ∈ f.source)
    (hs : Below j.target U v r) (hr : 0 < r) (hu : U ∈ 𝓝 z)
    (touch : ∀ W ∈ 𝓝 z, ∀ B ∈ 𝓝 m, ∃ x ∈ W ∩ j.target, j.symm x ∈ B) :
    Bound j f z m α := by
  have t : Tendsto j.symm (𝓝[j.target] z) (𝓝 m) := by
    intro B hb
    obtain ⟨W, hw, D, hd, hd'⟩ := h.step ha hm hb
    obtain ⟨T, ht, E, he, he'⟩ := h.step ha hm hd
    obtain ⟨c, hc, hp⟩ := hs.route hr hu (inter_mem hw ht)
    obtain ⟨X, hx, Y, hy, hh⟩ := mem_nhds_prod_iff.mp hp
    obtain ⟨x, ⟨hx, hxt⟩, hx'⟩ := touch _ hx _ he
    change j.symm ⁻¹' B ∈ 𝓝[j.target] z
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Y, hy, fun y hy => ?_⟩
    obtain ⟨q, hl, hu, -⟩ := hh (a := (x, y)) ⟨hx, hy.1⟩ hxt hy.2
    exact hd' q y (fun _ h => ⟨(hu h).1.1, (hu h).2⟩)
      (he' x q (fun _ h => ⟨(hl h).1.2, (hl h).2⟩) hx')
  obtain ⟨W, hw, B, hb, d, hd, hg⟩ := h
  obtain ⟨S, hs', hm'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (t hb)
  obtain ⟨c, hc, hp⟩ := hs.route hr hu (inter_mem hw hs')
  obtain ⟨X, hx, Y, hy, hh⟩ := mem_nhds_prod_iff.mp hp
  refine ⟨t, _, inter_mem_nhdsWithin _ (inter_mem hx hy), 2 * d * c ^ α, by positivity, ?_⟩
  intro x hx y hy
  obtain ⟨q, hl, hu, dl, du⟩ := hh (a := (x, y)) ⟨hx.2.1, hy.2.2⟩ hx.1 hy.1
  have bound (u v) (h : segment ℝ u v ⊆ W ∩ S ∩ j.target)
      (hd' : dist u v ≤ c * dist x y) :
      dist (f (j.symm u)) (f (j.symm v)) ≤ d * (c * dist x y) ^ α :=
    (hg u v (fun _ ht => ⟨(h ht).1.1, (h ht).2⟩) (fun _ ht => hm' ⟨(h ht).1.2, (h ht).2⟩)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd' ha.le) hd.le)
  rw [mul_assoc, ← Real.mul_rpow hc.le dist_nonneg, mul_assoc, two_mul]
  exact (dist_triangle _ (f (j.symm q)) _).trans (add_le_add (bound _ _ hl dl) (bound _ _ hu du))

/-! ## Direct estimate -/

lemma chop {D : ℝ → ℝ} {h B : ℝ} (ha : 0 < α) (hb : 0 < B) (hh : 0 < h)
    (bd : ∀ t ∈ Ioc 0 h, D t ≤ B)
    (hs : ∀ t ∈ Ioc 0 h, D (t/2) ≤ (1/2:ℝ) ^ α * D t)
    {t : ℝ} (ht : 0 < t) (htu : t ≤ h) :
    D t ≤ (B / (h/2)^α) * t ^ α := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, h < 2^n * t := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (h / t) one_lt_two
    exact ⟨n, (div_lt_iff₀ ht).mp hn⟩
  induction n generalizing t with
  | zero => rw [pow_zero, one_mul] at hn; exact (hn.not_ge htu).elim
  | succ n ih =>
    rcases le_total (h / 2) t with h' | h'
    · refine (bd _ ⟨ht, htu⟩).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h' ha.le) hb.le
    have hd := (le_div_iff₀ zero_lt_two).mp h'
    rw [pow_succ, mul_assoc, mul_comm _ t] at hn
    have ht' := mul_pos ht zero_lt_two
    have hm := (hs _ ⟨ht', hd⟩).trans (mul_le_mul_of_nonneg_left (ih ht' hd hn) (by positivity))
    rwa [mul_div_cancel_right₀ _ two_ne_zero, mul_left_comm, ← Real.mul_rpow (by norm_num) ht'.le,
      show (1 / 2 : ℝ) * (t * 2) = t by ring] at hm

variable {g : Lor N} {P : Set N} {s t : ℝ} {p : Tangent N}

lemma causal_box (hs : g.StronglyCausal P) (ho : IsOpen P) (hm : m ∈ P) {S} (h : S ∈ 𝓝 m) :
    ∃ B ∈ 𝓝 m, B ⊆ S ∧ ∀ x ∈ B, ∀ y ∈ B, between g P x y ⊆ B := by
  obtain ⟨W, hw, he⟩ := hs hm S h
  let B := {z | ∃ x ∈ W, ∃ y ∈ W, z ∈ between g P x y}
  have hB : B ∈ 𝓝 m :=
    mem_of_superset (inter_mem hw (ho.mem_nhds hm)) fun x hx =>
      ⟨x, hx.1, x, hx.1, .refl hx.2, .refl hx.2⟩
  refine ⟨B, hB, ?_, ?_⟩
  · rintro _ ⟨_, hx, _, hy, h⟩
    exact he hx hy h.1 h.2
  · rintro _ ⟨x, hx, _, _, hl⟩ _ ⟨_, _, y, hy, hr⟩ z hz
    exact ⟨x, hx, y, hy, hl.1.trans hz.1, hz.2.trans hr.2⟩

lemma coord_cont (hf : IsChart N 1 f) (hp : p.base ∈ f.source) :
    ContinuousAt (Tangent.coord N f) p :=
  ((Tangent.tendsto_iff_chart hf hp).mp tendsto_id).2

lemma compact_slab (hf : IsChart N 1 f) {K} (hc : IsCompact K) (hk : K ⊆ f.source) (c : ℝ) :
    IsCompact {p : Tangent N | p.base ∈ K ∧ ‖Tangent.coord N f p‖ ≤ c} := by
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro l h
  change ∀ᶠ p : Tangent N in l, p.base ∈ K ∧ ‖Tangent.coord N f p‖ ≤ c at h
  obtain ⟨x, hx, tx⟩ := compact_lim hc (h.mono fun _ h => h.1)
  obtain ⟨q, hq, tq⟩ := coord_cluster hf (p := id) (f.map_source (hk hx))
    ((f.continuousAt (hk hx)).tendsto.comp tx) (tendsto_const_nhds (x := 0))
    (tendsto_const_nhds (x := c))
    (h.mono fun p hp => ⟨hk hp.1, (dist_zero_right _).trans_le hp.2⟩)
  have lq := tendsto_id'.mp tq
  exact ⟨q, ⟨hc.isClosed.mem_of_tendsto ((Tangent.continuous_base.tendsto q).mono_left lq)
    (h.mono fun _ h => h.1), le_of_tendsto
      ((coord_cont hf hq).tendsto.norm.mono_left lq) (h.mono fun _ h => h.2)⟩, lq⟩

section Canonical
variable (A : Patch (g.inChart f) v)

def τ : N → ℝ := A.L ∘ f
def rate : Tangent N → ℝ := A.L ∘ Tangent.coord N f

def zone := f.source ∩ f ⁻¹' A.Ω

lemma rate_smul (t : ℝ) (p) : rate A (t • p) = t * rate A p := by
  unfold rate
  rw [Function.comp_apply, Tangent.coord_smul, map_smul]
  rfl

lemma quick_rate (hf : IsChart N 1 f) (hz : p.base ∈ zone A) (hp : g.Time p) :
    ‖Tangent.coord N f p‖ < A.C * rate A p := by
  have hc := A.good.good _ hz.2
  have ht := ((g.isoEmb_chart₁ hf).time_iff hz.1).mpr hp
  exact A.quick _ hz.2 _ (hc.causal_of_time ht) (hc.ne_zero ht)

variable [GeoAPI]

lemma deriv_clock (hg : g.Regular 2 P) (hf : IsChart N 1 f) (hl : g.Lives P p t)
    (hz : g.pos P p t ∈ zone A) :
    HasDerivAt (τ A ∘ g.pos P p) (rate A (g.flow P p t)) t :=
  A.L.hasFDerivAt.comp_hasDerivAt _ (hasVelAt_flat_iff.mp
    (((hf.cdAt hz.1).hasJacAt le_rfl).comp_hasVelAt t (hl.hasVelAt_pos hg)))

/-- Uniform small-change estimate on flow starting at bounded rate. -/
lemma short (hg : g.Regular 2 P) (hf : IsChart N 1 f)
    {K} (hc : IsCompact K) (hk : K ⊆ P) (hs : K ⊆ f.source) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → ∀ p : Tangent N, p.base ∈ K →
      ‖Tangent.coord N f p‖ ≤ A.C → rate A p - ε ≤ rate A (g.flow P p t) := by
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ {p : Tangent N | p.base ∈ K ∧ ‖Tangent.coord N f p‖ ≤ A.C},
      rate A p - ε < rate A (g.flow P p t) := by
    refine (compact_slab hf hc hs A.C).eventually_forall_of_forall_eventually ?_
    intro p hp
    have h : ContinuousAt (rate A) p :=
      A.L.continuous.continuousAt.comp (coord_cont hf (hs hp.1))
    have hl : g.Lives P p 0 := hg.lives_zero (hk hp.1)
    have ht : Tendsto (fun z => g.flow P z.2 z.1) (𝓝 (0, p)) (𝓝 p) := by
      have h' := (hl.continuousAt_flow hg).tendsto.comp
        (continuous_swap.tendsto ((0 : ℝ), p))
      rw [Function.uncurry, flow_zero] at h'
      exact h'
    exact ((h.tendsto.comp (continuous_snd.tendsto ((0 : ℝ), p))).sub_const ε).eventually_lt
      (h.tendsto.comp ht) (sub_lt_self _ he)
  obtain ⟨δ, hp, hb⟩ := nhds_basis_closedBall.mem_iff.mp hd
  exact ⟨δ, hp, fun _ ht _ hm hn => (hb (by simpa using ht) _ ⟨hm, hn⟩).le⟩

/-- The clock is nearly affine on short timelike geodesics. Normalize
at a state with average rate (MVT); after this scaling we have a
bounded state and a short time interval, so flow continuity gives the
bound on rate change needed for another MVT. -/
lemma almost_affine (hg : g.Regular 2 P) (hf : IsChart N 1 f)
    {K} (hc : IsCompact K) (hk : K ⊆ P) (hz : K ⊆ zone A) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ p, g.Time p → g.Lives P p 1 → MapsTo (g.pos P p) (Icc 0 1) K →
      τ A (g.pos P p 1) - τ A p.base ≤ δ →
      ∀ s ∈ Ioc (0 : ℝ) 1,
        (1 - ε) * s * (τ A (g.pos P p 1) - τ A p.base) ≤ τ A (g.pos P p s) - τ A p.base := by
  obtain ⟨δ, hd, ht⟩ := short A hg hf hc hk (hz.trans inter_subset_left) he
  refine ⟨δ, hd, ?_⟩
  intro p hp hl hm hsmall s hs
  have lives {t} (ht : t ∈ Icc (0 : ℝ) 1) := hl.of_mem (mem_uIcc.mpr (.inl ht))
  let q := g.flow P p
  let d := τ A (g.pos P p 1) - τ A p.base
  have mv (t) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ∃ u ∈ Icc (0 : ℝ) 1, rate A (q u) * t = τ A (g.pos P p t) - τ A p.base := by
    have sub := Icc_subset_Icc (le_refl 0) ht.2
    have der (u) (hu : u ∈ Icc (0 : ℝ) t) := deriv_clock A hg hf (lives (sub hu)) (hz (hm (sub hu)))
    obtain ⟨u, hu, hr⟩ := exists_hasDerivAt_eq_slope _ (rate A ∘ q) ht.1
      (fun _ hu => (der _ hu).continuousAt.continuousWithinAt)
      (fun _ hu => der _ (Ioo_subset_Icc_self hu))
    simp only [Function.comp_apply, pos_zero, sub_zero, eq_div_iff ht.1.ne'] at hr
    exact ⟨u, sub (Ioo_subset_Icc_self hu), hr⟩
  obtain ⟨u, hu, hr⟩ := mv 1 ⟨zero_lt_one, le_rfl⟩
  rw [mul_one] at hr
  change rate A (q u) = d at hr
  have hq := quick_rate A hf (p := q u) (hz (hm hu)) ((lives hu).time hg hp)
  rw [hr] at hq
  have dp : 0 < d := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hq) A.cpos.le
  obtain ⟨v, hv, hv'⟩ := mv s hs
  rw [← hv', mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hs.1.le
  have ht' : |d * (v - u)| ≤ δ := by
    rw [abs_mul, abs_of_pos dp]
    refine (mul_le_of_le_one_right dp.le (abs_le.mpr ⟨?_, ?_⟩)).trans hsmall
    · linarith only [hv.1, hu.2]
    · exact (sub_le_self _ hu.1).trans hv.2
  have hh := ht _ ht' (d⁻¹ • q u) (hm hu) (by
    rw [Tangent.coord_smul, norm_smul_of_nonneg (inv_pos.mpr dp).le, inv_mul_le_iff₀ dp, mul_comm]
    exact hq.le)
  have e : g.flow P (d⁻¹ • q u) (d * (v - u)) = d⁻¹ • q v := by
    have h : g.Lives P (q u) (d⁻¹ * (d * (v - u))) := by
      rw [inv_mul_cancel_left₀ dp.ne']
      exact (lives hu).sub hg (lives hv)
    rw [h.flow_smul hg, inv_mul_cancel_left₀ dp.ne']
    exact congrArg _ ((lives hu).flow_sub hg (lives hv))
  rw [rate_smul, hr, inv_mul_cancel₀ dp.ne', e, rate_smul, le_inv_mul_iff₀ dp, mul_comm] at hh
  exact hh

end Canonical

/-- A tight enough canonical patch, measured by a coordinate clock. -/
structure Tight (g : Lor N) (M : Set N) (f : OpenPartialHomeomorph N (V 4)) (ε : ℝ) where
  S : Set N
  trap : ∀ {x y}, x ∈ S → y ∈ S → between g M x y ⊆ S
  T : N → ℝ
  D : ℝ
  pos : 0 < D
  speed : ∀ {x y}, x ∈ S → y ∈ S → g.Causal M x y → dist (f x) (f y) ≤ D * (T y - T x)
  bounded : ∀ {x y}, x ∈ S → y ∈ S → T y - T x ≤ 1
  affine : ∀ {p}, g.Time p → g.Lives M p 1 → p.base ∈ S → g.pos M p 1 ∈ S →
    ∀ s ∈ Ioc (0 : ℝ) 1, (1 - ε) * s * (T (g.pos M p 1) - T p.base) ≤ T (g.pos M p s) - T p.base

variable {ε : ℝ} {M : Set N}

lemma tight [PathTheory] [GeoAPI] (hg : g.Regular 2 P) (hs : g.StronglyCausal P)
    (hm : m ∈ P) (hf : IsChart N 1 f) (A : Patch (g.inChart f) v) (hz : m ∈ zone A)
    (hM : M ⊆ P) (he : 0 < ε) :
    ∃ B : Tight g M f ε, B.S ∈ 𝓝 m := by
  obtain ⟨K, hc, hk, hK⟩ := exists_compact_subset
    (hg.isOpen.inter (f.isOpen_inter_preimage A.op)) ⟨hm, hz⟩
  obtain ⟨δ, hd, high⟩ := almost_affine A hg hf hc (hK.trans inter_subset_left)
    (hK.trans inter_subset_right) he
  have t : ContinuousAt (τ A) m := A.L.continuous.continuousAt.comp (f.continuousAt hz.1)
  have h : ∀ᶠ p in 𝓝 (m, m), τ A p.2 - τ A p.1 ≤ min δ 1 :=
    ((t.tendsto.comp (continuous_snd.tendsto (m, m))).sub
      (t.tendsto.comp (continuous_fst.tendsto (m, m)))).eventually
        (ge_mem_nhds (by rw [sub_self]; exact lt_min hd zero_lt_one))
  obtain ⟨X, hx, Y, hy, hh⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨S, hmem, hsub, hb⟩ := causal_box hs hg.isOpen hm
    (inter_mem (mem_interior_iff_mem_nhds.mp hk) (inter_mem hx hy))
  have bd {x y} (hx : x ∈ S) (hy : y ∈ S) : τ A y - τ A x ≤ δ ∧ τ A y - τ A x ≤ 1 :=
    le_min_iff.mp (hh (a := (x, y)) ⟨(hsub hx).2.1, (hsub hy).2.2⟩)
  have trap {x y} (hx : x ∈ S) (hy : y ∈ S) : between g M x y ⊆ S :=
    fun _ h => hb _ hx _ hy ⟨h.1.mono hM, h.2.mono hM⟩
  refine ⟨⟨S, trap, τ A, A.C, A.cpos, ?_, fun hx hy => (bd hx hy).2, ?_⟩, hmem⟩
  · intro x y hx hy hxy
    have hS : S ⊆ zone A := fun _ h => (hK (hsub h).1).2
    have c : g.Causal S x y := by
      obtain ⟨p, hp, pm, rfl, rfl⟩ := hxy
      exact ⟨p, hp, fun _ ht => trap hx hy
        ⟨hp.causal_of_le pm ht.1 (Icc_subset_Icc le_rfl ht.2),
         hp.causal_of_le pm ht.2 (Icc_subset_Icc ht.1 le_rfl)⟩, rfl, rfl⟩
    exact A.dist_bound (c.inChart hf (hS.trans inter_subset_left) (fun _ h => (hS h).2))
  · intro p hp hl hx hy s hs
    have hl' := hl.mono hM
    have c := (hg.good _ hl'.base_mem).causal_of_time hp
    have ls := hl.of_mem (mem_uIcc.mpr (.inl ⟨hs.1.le, hs.2⟩))
    rw [← ls.pos_mono hg hM]
    rw [← hl.pos_mono hg hM] at hy ⊢
    refine high p hp hl' ?_ (bd hx hy).1 s hs
    intro t ht
    have ht' := hl'.of_mem (mem_uIcc.mpr (.inl ht))
    exact (hsub (hb _ hx _ hy ⟨ht'.causal hg c ht.1, hg.causal_pos c ht' hl' ht.2⟩)).1

lemma Tight.mono (B : Tight g M f ε) {x y} (hx : x ∈ B.S) (hy : y ∈ B.S)
    (h : g.Causal M x y) : 0 ≤ B.T y - B.T x :=
  nonneg_of_mul_nonneg_right (dist_nonneg.trans (B.speed hx hy h)) B.pos

/-! ### Midpoint chop -/

lemma select (h : α < 1) : ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
    1 - (1 - ε) * (1/2 - ε) ≤ (1/2:ℝ)^α := by
  have he : ∀ᶠ ε : ℝ in 𝓝 0, 1 - (1 - ε) * (1/2 - ε) < (1/2:ℝ)^α := by
    apply ContinuousAt.eventually_lt
    · fun_prop
    · exact continuousAt_const
    · have hd := Real.rpow_lt_rpow_of_exponent_gt
        (by norm_num : (0:ℝ) < 1/2) (by norm_num) h
      rw [Real.rpow_one] at hd
      linarith only [hd]
  obtain ⟨ε, he, hp, hu⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))).exists
  exact ⟨ε, hp, hu, he.le⟩

def down (v x : V 4) (t : ℝ) := x - t • v

lemma down_gap (v x : V 4) (a b : ℝ) :
    down v x a - down v x b = (b - a) • v := by
  rw [down, down, sub_smul, sub_sub_sub_cancel_left]

lemma down_zero (v x : V 4) : down v x 0 = x := by simp [down]

lemma Patch.mid {H : Lor (flat 4)} (Q : Patch H v) (he : 0 < ε) (ht : 0 < t)
    (hz : z ∈ Q.Ω) (hm : down v x (t/2) ∈ Q.Ω)
    (hd : dist z (down v x t + (1/2-ε) • t • v) ≤ ε * Q.r * t)
    [PathCalc] :
    H.Chron Q.Ω z (down v x (t/2)) := by
  refine Q.chord hz hm (mul_pos he ht) ?_
  have h : ε * t = (t - t/2) - (1/2-ε) * t := by ring
  have e : (ε * t) • v = down v x (t/2) - (down v x t + (1/2-ε) • t • v) := by
    rw [← sub_sub, down_gap, h, sub_smul, mul_smul]
  rw [e, dist_sub_left, mul_right_comm]
  exact hd

variable {X : Mfd 4} {G : Lor X} {i : OpenPartialHomeomorph N X}
variable {e : OpenPartialHomeomorph X (V 4)}
variable {Q : Patch (G.inChart e) v}

local notation "o" => i.trans e

namespace Scene
variable [PathTheory] [GeoAPI] [NormalAPI] [PushAPI]
variable (R : Scene g P G i) (he : IsChart X 1 e) (hq : Q.Ω ⊆ e.target)
include R he hq

public lemma below : Below (o).target Q.Ω v Q.r :=
  fun _ hx _ hy _ hs hd => R.past_in he hq (Q.chord hx hy hs hd)

variable (B : Tight g i.source f ε)

/-- Chop residency: if endpoints of a vertical have canonical points in B,
the same holds all along the vertical. -/
lemma stays (hx : x ∈ (o).target) {h : ℝ} (hm : MapsTo (down v x) (Icc 0 h) Q.Ω)
    (hx' : (o).symm x ∈ B.S) (hb : (o).symm (down v x h) ∈ B.S)
    (ht : t ∈ Ioc 0 h) :
    down v x t ∈ (o).target ∧ (o).symm (down v x t) ∈ B.S := by
  have xl : x ∈ Q.Ω :=
    down_zero v x ▸ hm (left_mem_Icc.mpr (ht.1.le.trans ht.2))
  have pl := hm ⟨ht.1.le, ht.2⟩
  have ch := Q.chord pl xl ht.1 (by
    rw [down, sub_sub_cancel, dist_self]
    exact (mul_pos ht.1 Q.rpos).le)
  have pt := R.past_in he hq ch hx
  refine ⟨pt, ?_⟩
  rcases ht.2.lt_or_eq with hlt | rfl
  · have hl := hm (right_mem_Icc.mpr (ht.1.le.trans ht.2))
    have chl := Q.chord hl pl (sub_pos.mpr hlt)
      (by rw [down_gap, dist_self]; exact (mul_pos (sub_pos.mpr hlt) Q.rpos).le)
    exact B.trap hb hx' ⟨R.internal he hq chl pt, R.internal he hq ch hx⟩
  · exact hb

/-- Experiment accuracy puts the point of affine parameter just below 1/2
strictly before the vertical midpoint. Thus canonical clock subtraction
over the second half contracts as desired. -/
lemma contract (hp : 0 < ε) (hu : ε < 1/2) (hs : 1 - (1 - ε) * (1/2 - ε) ≤ (1/2:ℝ)^α)
    (ht : 0 < t) {D A} (hd : D ⊆ Q.Ω)
    (trip : Trip g i.source (o) D v (ε * Q.r) A (down v x t) x t p)
    (hl : (o).symm (down v x t) ∈ B.S) (hr : (o).symm x ∈ B.S)
    (hm : (o).symm (down v x (t/2)) ∈ B.S)
    (hm' : down v x (t/2) ∈ Q.Ω ∩ (o).target) :
    B.T ((o).symm x) - B.T ((o).symm (down v x (t/2))) ≤
      (1/2:ℝ)^α * (B.T ((o).symm x) - B.T ((o).symm (down v x t))) := by
  have e0 : (o).symm (down v x t) = p.base := by
    rw [← trip.left, (o).left_inv]
    exact (pos_zero ..) ▸ (trip.stays (left_mem_Icc.mpr zero_le_one)).1
  have e1 : (o).symm x = g.pos i.source p 1 := by
    rw [← trip.right, (o).left_inv (trip.stays (right_mem_Icc.mpr zero_le_one)).1]
  rw [e0] at hl ⊢
  rw [e1] at hr ⊢
  have uu : 1/2 - ε ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hu, by linarith only [hp]⟩
  have ui := Ioc_subset_Icc_self uu
  let z := g.pos i.source p (1/2-ε)
  have hz : g.Causal i.source z ((o).symm (down v x (t/2))) := by
    have hd' := trip.tracks.1 _ ui
    simp only [Function.comp_apply, pos_zero, trip.left] at hd'
    have h := R.internal he hq (Q.mid hp ht (hd (trip.stays ui).2) hm'.1 hd') hm'.2
    rwa [(o).left_inv (trip.stays ui).1] at h
  have live := member trip.live ui
  have cp := (R.regM.good _ trip.live.base_mem).causal_of_time trip.time
  have hlz := live.causal R.regM cp uu.1.le
  have hzr := R.regM.causal_pos cp live trip.live uu.2
  have cmp := B.mono (B.trap hl hr ⟨hlz, hzr⟩) hm hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (B.mono hl hr (hlz.trans hzr)))
  rw [sub_mul, one_mul]
  have high := B.affine trip.time trip.live hl hr _ uu
  linarith only [cmp, high]

end Scene

/-- Anchors arbitrarily low lag on the central vertical. -/
def Anchors (j : OpenPartialHomeomorph N (V 4)) (v z : V 4) (m : N) :=
  ∀ S ∈ 𝓝 m, ∃ᶠ h in 𝓝[>] (0 : ℝ), down v z h ∈ j.target ∧ j.symm (down v z h) ∈ S

lemma Anchors.touch (h : Anchors j v z m) (W) (hw : W ∈ 𝓝 z) (S) (hs : S ∈ 𝓝 m) :
    ∃ x ∈ W ∩ j.target, j.symm x ∈ S := by
  have td : Tendsto (down v z) (𝓝[>] 0) (𝓝 z) := by
    have c : Continuous (down v z) := continuous_const.sub (continuous_id.smul continuous_const)
    simpa only [down_zero] using (c.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨_, ⟨ht, hm⟩, hw⟩ := ((h _ hs).and_eventually (td.eventually hw)).exists
  exact ⟨_, ⟨hw, ht⟩, hm⟩

lemma Anchors.fix (h : Anchors j v z m) {W} (hw : W ∈ 𝓝 z) {S} (hs : S ∈ 𝓝 m) :
    ∃ b > 0, ∀ᶠ x in 𝓝 z,
      j.symm (down v x b) ∈ S ∧ MapsTo (down v x) (Icc 0 b) W := by
  have t := ((continuous_fst.sub (continuous_snd.smul (continuous_const (y := v)))).tendsto
    (z, (0:ℝ)))
  change Tendsto _ _ (𝓝 (down v z 0)) at t
  rw [down_zero] at t
  obtain ⟨X, hx, D, hd, hh⟩ := mem_nhds_prod_iff.mp (t hw)
  obtain ⟨c, hc, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hd)
  obtain ⟨b, ⟨hz, hzi⟩, hb⟩ := ((h _ (interior_mem_nhds.mpr hs)).and_eventually
    (Ioo_mem_nhdsGT hc)).exists
  have tv : Tendsto (fun x => down v x b) (𝓝 z) (𝓝 (down v z b)) :=
    tendsto_id.sub_const _
  refine ⟨b, hb.1, ?_⟩
  filter_upwards [hx, ((j.continuousAt_symm hz).tendsto.comp tv).eventually
    (mem_interior_iff_mem_nhds.mp hzi)] with x hx hm
  exact ⟨hm, fun t ht => hh (a := (x, t)) ⟨hx, hsub ⟨ht.1, ht.2.trans hb.2.le⟩⟩⟩

namespace Scene
variable [PathTheory] [GeoAPI] [NormalAPI] [PushAPI]
variable (R : Scene g P G i) (he : IsChart X 1 e) (hq : Q.Ω ⊆ e.target)
include R he hq

/-- The chopped estimate at lag t; conditional only on residency of
the top endpoint. We can go back a fixed amount b on all these
verticals, with an anchor in the desired set. -/
lemma lag (ha : 0 < α) (B : Tight g i.source f ε)
    (hp : 0 < ε) (hu : ε < 1/2) (hs : 1 - (1 - ε) * (1/2 - ε) ≤ (1/2:ℝ)^α)
    (hz : z ∈ Q.Ω) (h : Anchors (o) v z m) (hm : B.S ∈ 𝓝 m) :
    ∃ C > 0, ∃ b > 0, ∀ᶠ x in 𝓝 z, x ∈ (o).target → (o).symm x ∈ B.S →
      ∀ t ∈ Ioc 0 b, down v x t ∈ Q.Ω ∧ (o).symm (down v x t) ∈ B.S ∧
        B.T ((o).symm x) - B.T ((o).symm (down v x t)) ≤ C * t ^ α := by
  obtain ⟨D, -, hd, W, hw, hW, A, -, trip⟩ :=
    (R.lab he hq).box hz (mul_pos hp Q.rpos)
  obtain ⟨b, hb, anchor⟩ := h.fix hw hm
  refine ⟨1 / (b/2) ^ α, by positivity, b, hb, ?_⟩
  filter_upwards [hw, anchor] with x hx h xt xt'
  have map := h.2.mono_right hW
  have stay {t} (ht : t ∈ Ioc 0 b) := R.stays he hq B xt map xt' h.1 ht
  intro t ht
  refine ⟨map ⟨ht.1.le, ht.2⟩, (stay ht).2, ?_⟩
  refine chop (D := fun s => B.T ((o).symm x) - B.T ((o).symm (down v x s)))
    ha zero_lt_one hb (fun _ hs => B.bounded (stay hs).2 xt') ?_ ht.1 ht.2
  intro s hst
  have ws := h.2 ⟨hst.1.le, hst.2⟩
  have gap : x - down v x s = s • v := sub_sub_cancel ..
  have seg := Q.cv.segment_subset (hW ws) (hW hx)
  obtain ⟨_, ht⟩ := trip _ ws x hx _ hst.1 gap
    ((R.below he hq).full seg hst.1 (by
      rw [gap, dist_self]; exact (mul_pos hst.1 Q.rpos).le) xt)
  have hm : s/2 ∈ Ioc 0 b := ⟨half_pos hst.1, (half_le_self hst.1.le).trans hst.2⟩
  exact R.contract he hq B hp hu hs hst.1 hd ht (stay hst).2 xt' (stay hm).2
    ⟨map (Ioc_subset_Icc_self hm), (stay hm).1⟩

/-- Two-point gain. Choose the endpoint with higher canonical clock;
by lagging this one, can reach **both** endpoints. -/
lemma direct (ha : 0 < α) (ha' : α < 1) (hz : z ∈ Q.Ω) (h : Anchors (o) v z m)
    (hm : m ∈ P) (hf : IsChart N 1 f)
    {w} (A : Patch (g.inChart f) w) (hx : m ∈ zone A) :
    Bound (o) f z m α := by
  refine Gain.stop ?_ ha hx.1 (R.below he hq) Q.rpos (Q.op.mem_nhds hz) h.touch
  obtain ⟨ε, hp, hu, hs⟩ := select ha'
  obtain ⟨B, hb⟩ := tight R.reg R.strong hm hf A hx R.sub hp
  obtain ⟨c, hc, b, hb', lag⟩ := R.lag he hq ha B hp hu hs hz h hb
  have hr := Q.rpos
  have cost : ∀ᶠ p in 𝓝 (z, z), dist p.1 p.2 / Q.r ≤ b :=
    (((continuous_fst.dist continuous_snd).div_const Q.r).tendsto (z, z)).eventually
      (ge_mem_nhds (by simp [hb']))
  obtain ⟨L, hl, U, hU, hh⟩ := mem_nhds_prod_iff.mp cost
  obtain ⟨W, hw, hW⟩ := eventually_iff_exists_mem.mp lag
  let V := (W ∩ Q.Ω) ∩ (L ∩ U)
  have Vz : V ∈ 𝓝 z := inter_mem (inter_mem hw (Q.op.mem_nhds hz)) (inter_mem hl hU)
  have d := B.pos
  let F := f ∘ (o).symm
  let T := B.T ∘ (o).symm
  let k := 2 * B.D * c / Q.r ^ α
  have kp : 0 < k := by unfold k; positivity
  suffices bd : ∀ x ∈ V ∩ (o).target, (o).symm x ∈ B.S →
      ∀ y ∈ V ∩ (o).target, (o).symm y ∈ B.S → T x ≤ T y →
        dist (F x) (F y) ≤ k * dist x y ^ α by
    refine ⟨V, Vz, _, hb, k, kp, fun x y hxy hm => ?_⟩
    have hx := left_mem_segment ℝ x y
    have hy := right_mem_segment ℝ x y
    rcases le_total (T x) (T y) with h | h
    · exact bd x (hxy hx) (hm hx) y (hxy hy) (hm hy) h
    · rw [dist_comm, dist_comm x y]
      exact bd y (hxy hy) (hm hy) x (hxy hx) (hm hx) h
  intro x hx xm y hy ym hle
  by_cases heq : x = y
  · subst y; rw [dist_self, dist_self, Real.zero_rpow ha.ne', mul_zero]
  let t := dist x y / Q.r
  have ht : t ∈ Ioc 0 b :=
    ⟨div_pos (dist_pos.mpr heq) hr, hh (a := (x, y)) ⟨hx.1.2.1, hy.1.2.2⟩⟩
  obtain ⟨pz, pm, pd⟩ := hW y hy.1.1.1 hy.2 ym t ht
  let q := down v y t
  have dq : y - q = t • v := sub_sub_cancel ..
  have hd : dist (x - q) (t • v) ≤ t * Q.r := by
    rw [← dq, dist_sub_right]
    exact (div_mul_cancel₀ _ hr.ne').ge
  have dy : dist (y - q) (t • v) ≤ t * Q.r := by
    rw [dq, dist_self]; exact (mul_pos ht.1 hr).le
  have px := R.internal he hq (Q.chord pz hx.1.1.2 ht.1 hd) hx.2
  have py := R.internal he hq (Q.chord pz hy.1.1.2 ht.1 dy) hy.2
  calc
    _ ≤ dist (F x) (F q) + dist (F q) (F y) := dist_triangle ..
    _ ≤ B.D * (c * t ^ α) + B.D * (c * t ^ α) := by
      rw [dist_comm (F x)]
      exact add_le_add
        ((B.speed pm xm px).trans (mul_le_mul_of_nonneg_left
          ((sub_le_sub_right hle _).trans pd) d.le))
        ((B.speed pm ym py).trans (mul_le_mul_of_nonneg_left pd d.le))
    _ = _ := by unfold k t; rw [Real.div_rpow dist_nonneg hr.le]; ring

end Scene

/-- Has interior cones at the point. -/
@[expose] public def Conical (S : Set (V 4)) (z : V 4) :=
  ∃ U ∈ 𝓝 z, ∃ v, ∃ r > 0, Below S U v r

lemma patch_here (hg : g.GoodOn P) (ho : IsOpen P) (hf : IsChart N 1 f)
    (hm : m ∈ P) (hx : m ∈ f.source) :
    ∃ v, ∃ A : Patch (g.inChart f) v, f m ∈ A.Ω ∧ A.Ω ⊆ f.target ∩ f.symm ⁻¹' P := by
  have hu : f m ∈ f.target ∩ f.symm ⁻¹' P :=
    ⟨f.map_source hx, by simpa only [mem_preimage, f.left_inv hx] using hm⟩
  have hg' := hg.inChart hf (show f.target ∩ f.symm ⁻¹' P ⊆ _ from inter_subset_left) (fun _ h => h.2)
  obtain ⟨v, hv⟩ := (hg'.good _ hu).exists_time
  exact ⟨v, patch hg' (f.symm.isOpen_inter_preimage ho) hu hv⟩

/-- One-way estimates after choosing coordinates, plus the conic
conditions for the inverse argument. -/
public structure OneWay (i : OpenPartialHomeomorph N X) (a : X) (m : N) : Prop where
  here : Conical (i.trans (X.chart a)).target (X.chart a a)
  there : Conical (i.symm.trans (N.chart m)).target (N.chart m m)
  bound : ∀ α : ℝ, 0 < α → α < 1 → Bound (i.trans (X.chart a)) (N.chart m) (X.chart a a) m α

public theorem Scene.one_way [PathTheory] [GeoAPI] [NormalAPI] [PushAPI]
    (R : Scene g P G i) {a} (ha : a ∈ closure i.target) : ∃ m ∈ P, OneWay i a m := by
  have he := X.isChart a
  let z := X.chart a a
  obtain ⟨v, Q, hz, hs⟩ := patch_here R.good isOpen_univ he (mem_univ _) (X.mem a)
  have hq := hs.trans inter_subset_left
  obtain ⟨ht, m, hm, tt⟩ := R.central he hq hz (by rwa [(X.chart a).left_inv (X.mem a)])
  have anchor : Anchors (i.trans (X.chart a)) v z m := by
    intro S hS
    have tn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
      simpa only [neg_zero] using tendsto_neg_nhdsGT (a := (0:ℝ))
    apply Eventually.frequently
    filter_upwards [tn.eventually ht, tn.eventually (tt.eventually hS)] with h h1 h2
    rw [down, sub_eq_add_neg, ← neg_smul]
    exact ⟨h1, h2⟩
  have hf := N.isChart m
  obtain ⟨w, A, hx, hs⟩ := patch_here R.reg.toGoodOn R.reg.isOpen hf hm (N.mem m)
  refine ⟨m, hm, ⟨⟨_, Q.op.mem_nhds hz, _, _, Q.rpos, R.below he hq⟩,
    ⟨_, A.op.mem_nhds hx, w, _, A.rpos, ?_⟩,
    fun _ h h' => R.direct he hq h h' hz anchor hm hf A ⟨N.mem m, hx⟩⟩⟩
  intro x hx y hy s hp hd ht
  have ch := (A.chord hx hy hp hd).of_inChart hf (hs.trans inter_subset_left)
    (fun _ h => (hs h).2)
  exact ⟨(hs hx).1, R.past (ch.causal R.reg.toGoodOn) ht.2⟩

end Direct

/-! ## Inverse estimate and assembly -/

section Packing
open SmoothBranching.Extensions

open MeasureTheory
variable {t : OpenPartialHomeomorph (V 4) (V 4)}
variable {A H : Set (V 4)} {x y z v : V 4} {r d c : ℝ}

def Charged (t : OpenPartialHomeomorph (V 4) (V 4)) (A : Set (V 4)) (c : ℝ) :=
  ∀ᵉ (B ⊆ A), MeasurableSet B →
    ENNReal.ofReal c * volume B ≤ volume (t '' B)

lemma vol (x : V 4) (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal ((2 * r)^4) := by
  rw [Real.volume_pi_ball _ hr, Fintype.card_fin]

/-- On a continuum of diameter at least D we can pack ≳ D/r
disjoint balls of radius r (centers may be translated). -/
lemma Charged.pack (h : Charged t A c) (hc : 0 < c)
    (hp : IsPreconnected H) (hx : x ∈ H) (hy : y ∈ H) (hr : 0 < r) (hd : 0 < d)
    (hm : ∀ u ∈ H, ball (u - v) r ⊆ A ∩ t ⁻¹' ball z d) :
    dist x y * (c * r^3) ≤ 2 * d^4 := by
  have h2 := mul_pos (by norm_num : (0:ℝ)<2) hr
  let n := ⌊dist x y / (2*r)⌋₊ + 1
  have ex (k : Fin n) : ∃ u ∈ H, dist x u = (k.val:ℝ) * (2*r) := by
    apply hp.intermediate_value hx hy (continuous_const.dist continuous_id).continuousOn
    refine ⟨?_, (le_div_iff₀ h2).mp ?_⟩
    · rw [id_eq, dist_self]
      positivity
    · exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)).trans
        (Nat.floor_le (by positivity))
  choose p hp he using ex
  let b := fun k => ball (p k - v) r
  have dis {k l} (hk : k < l) : Disjoint (b k) (b l) := by
    have h : (k.val:ℝ) + 1 ≤ l.val := by exact_mod_cast (show k.val + 1 ≤ l.val from hk)
    apply ball_disjoint_ball
    rw [dist_sub_right]
    linarith only [mul_le_mul_of_nonneg_right h h2.le, dist_triangle x (p k) (p l), he k, he l]
  have hb : Pairwise (Function.onFun Disjoint b) := fun _ _ h =>
    (lt_or_gt_of_ne h).elim (fun h => dis h) (fun h => (dis h).symm)
  have sub := iUnion_subset (s := b) fun k => hm _ (hp k)
  have mb (k : Fin n) : MeasurableSet (b k) := measurableSet_ball
  have bd : c * (n * (2*r)^4) ≤ (2*d)^4 := by
    have h := (h _ (sub.trans inter_subset_left) (.iUnion mb)).trans
      (measure_mono (image_subset_iff.mpr (sub.trans inter_subset_right)))
    rw [vol _ hd, measure_iUnion hb mb, tsum_fintype] at h
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simpa only [b, vol _ hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have low : dist x y ≤ n * (2*r) := by
    rw [← div_le_iff₀ h2]
    unfold n
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  refine (mul_le_mul_of_nonneg_right low (by positivity)).trans ?_
  linarith only [bd]

variable {g h : Lor (flat 4)}

def density (g : Lor (flat 4)) (x : V 4) := Real.sqrt |(g.mat x).det|

def Noncollapse (g : Lor (flat 4)) (x : V 4) :=
  0 < density g x ∧ ContinuousAt (density g) x

lemma noncollapse (hg : g.GoodOn A) (hx : A ∈ 𝓝 x) : Noncollapse g x := by
  have hc : ContinuousAt g.mat x :=
    Cone.continuous_g.continuousAt.comp (hg.continuousOn.continuousAt hx)
  exact ⟨Real.sqrt_pos.mpr (abs_pos.mpr (hg.good _ (mem_of_mem_nhds hx)).det_ne),
    hc.matrix_det.abs.sqrt⟩

lemma charge (hg : Noncollapse g x) (hh : Noncollapse h y)
    (ht : g.LocalIso h 0 t.source t.target t) (ha : t.source ∈ 𝓝[A] x)
    (hy : Tendsto t (𝓝[A] x) (𝓝 y)) :
    ∃ B ∈ 𝓝[A] x, ∃ c > 0, Charged t B c := by
  let c := density g x / density h y / 2
  have hc := div_pos hg.1 hh.1
  have d := hh.2.tendsto.comp hy
  have ev : ∀ᶠ u in 𝓝[A] x, c ≤ density g u / density h (t u) :=
    (hg.2.continuousWithinAt.tendsto.div d hh.1.ne').eventually
      (le_mem_nhds (half_lt_self hc))
  refine ⟨_, inter_mem ha (inter_mem ev (d.eventually (lt_mem_nhds hh.1))), c, half_pos hc, ?_⟩
  intro B hb hme
  have sub := hb.trans inter_subset_left
  let J := jac (flat 4) (flat 4) t
  have der (u) (hu : u ∈ B) : HasFDerivWithinAt t (matCL 4 4 (J u)) B u :=
    (hasJacAt_flat_iff.mp ((ht.cdAt_one (sub hu)).hasJacAt le_rfl)).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image _ hme der (t.injOn.mono sub),
    ← setLIntegral_const]
  refine setLIntegral_mono' hme fun u hu => ENNReal.ofReal_le_ofReal ?_
  have ej : (matCL 4 4 (J u)).det = (J u).det := LinearMap.det_toLin' _
  obtain ⟨us, ud, up⟩ := hb hu
  rw [ej]
  refine le_trans (show c ≤ density g u / density h (t u) from ud) (le_of_eq ?_)
  rw [div_eq_iff (show 0 < density h (t u) from up).ne']
  have em : (g.mat u).det = ((J u).det)^2 * (h.mat (t u)).det := by
    have e : g.mat u = (J u)ᵀ * h.mat (t u) * J u :=
      congrArg Cone.g (ht.cone _ us).symm
    rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [density, density, em, abs_mul, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Packing

section Tube
variable {z : V 4} {t : OpenPartialHomeomorph (V 4) (V 4)} {S : Set (V 4)}
variable {β : ℝ}

/-- If t maps a continuum into a d-ball, its diameter (before
applying t) is at most C d^β. Indeed, pack balls of radius ≍ d^p,
3p+β=4, using the direct bound of exponent 1/p to fit the tube. -/
lemma tube (hb : β < 1) (hs : Conical S z)
    (direct : ∀ α : ℝ, 0 < α → α < 1 → ∃ B ∈ 𝓝[S] z, ∃ k > 0,
      ∀ x ∈ B, ∀ y ∈ B, dist (t x) (t y) ≤ k * dist x y ^ α)
    (charged : ∃ A ∈ 𝓝[S] z, ∃ c > 0, Charged t A c) :
    ∃ W ∈ 𝓝 z, ∃ C > 0, ∀ᶠ d : ℝ in 𝓝 0, 0 < d → ∀ H, IsPreconnected H →
      H ⊆ W ∩ S → ∀ x, MapsTo t H (closedBall x d) →
        ∀ a ∈ H, ∀ b ∈ H, dist a b ≤ C * d ^ β := by
  let p := (4-β)/3
  have hp : 1 < p := by unfold p; linarith only [hb]
  have hp' := zero_lt_one.trans hp
  obtain ⟨B, hB, k, hk, he⟩ := direct p⁻¹ (inv_pos.mpr hp') (inv_lt_one_of_one_lt₀ hp)
  obtain ⟨A, hA, c, hc, h⟩ := charged
  obtain ⟨U, hu, v, r, hr, below⟩ := hs
  obtain ⟨V, hv, hV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (inter_mem hA hB)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hv)
  let M := r + ‖v‖
  have hM : 0 < M := by unfold M; positivity
  let D := k * M ^ p⁻¹ + 2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨_, ball_mem_nhds z (half_pos hR), 2 * D^4 / (c * r^3), by positivity, ?_⟩
  have te : Tendsto (fun d : ℝ => d ^ p * M) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp'.ne', zero_mul] using
      ((show Tendsto (fun d : ℝ => d) (𝓝 0) (𝓝 0) from tendsto_id).rpow_const (.inr hp'.le)).mul_const M
  filter_upwards [te.eventually (gt_mem_nhds (half_pos hR))] with d small hd H hpH hw x hm a ha b hb
  have hs := Real.rpow_pos_of_pos hd p
  have fit (u) (hu : u ∈ H) :
      ball (u - d ^ p • v) (d ^ p * r) ⊆ A ∩ t ⁻¹' ball x (D * d) := by
    intro w hw'
    obtain ⟨ub, us⟩ := hw hu
    have ed : dist (u - w) (d ^ p • v) ≤ d ^ p * r := by
      rw [dist_eq_norm, sub_right_comm, ← dist_eq_norm, dist_comm]
      exact (mem_ball.mp hw').le
    have bd : dist w u ≤ d ^ p * M := by
      unfold M
      rw [dist_comm, dist_eq_norm, ← dist_zero_right, mul_add]
      refine (dist_triangle _ (d ^ p • v) _).trans ?_
      rw [dist_zero_right, norm_smul_of_nonneg hs.le]
      exact add_le_add_left ed _
    have wb : dist w z < R := (dist_triangle w u z).trans_lt <|
      (add_lt_add (bd.trans_lt small) (mem_ball.mp ub)).trans_eq (add_halves R)
    have wi := hball wb
    have ui := hball (ball_subset_ball (half_le_self hR.le) ub)
    have ws := hV ⟨wi.2, below wi.1 ui.1 hs ed us⟩
    refine ⟨ws.1, (dist_triangle _ (t u) _).trans_lt ?_⟩
    have est : dist (t w) (t u) ≤ k * (d^p * M) ^ p⁻¹ :=
      (he _ ws.2 _ (hV ⟨ui.2, us⟩).2).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg bd (by positivity)) hk.le)
    rw [Real.mul_rpow hs.le hM.le, ← Real.rpow_mul hd.le, mul_inv_cancel₀ hp'.ne',
      Real.rpow_one] at est
    refine (add_le_add est (mem_closedBall.mp (hm hu))).trans_lt ?_
    unfold D
    linarith only [hd]
  have bd := h.pack hc hpH ha hb (mul_pos hs hr) (mul_pos hD hd) fit
  apply le_of_mul_le_mul_right _ (show 0 < c * (d ^ p * r)^3 by positivity)
  refine bd.trans (le_of_eq ?_)
  have e : d ^ 4 = d ^ β * (d ^ p)^3 := by
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd,
      show β + p * ↑(3:ℕ) = (4:ℕ) by unfold p; push_cast; ring, Real.rpow_natCast]
  rw [mul_pow D, e]
  field_simp

end Tube

variable {N X : Mfd 4} {i : OpenPartialHomeomorph N X}
variable {a : X} {m : N} {α β : ℝ}

section Topology

/-- Pair in graph closure. -/
def Match (i : OpenPartialHomeomorph N X) (a : X) (m : N) :=
  ∃ x : ℕ → X, (∀ n, x n ∈ i.target) ∧ Tendsto x atTop (𝓝 a) ∧
    Tendsto (i.symm ∘ x) atTop (𝓝 m)

lemma Match.symm (h : Match i a m) : Match i.symm m a := by
  obtain ⟨x, hx, tx, t⟩ := h
  exact ⟨_, fun n => i.map_target (hx n), t, tx.congr (fun n => (i.right_inv (hx n)).symm)⟩

lemma Match.mem (h : Match i a m) : a ∈ closure i.target := by
  obtain ⟨x, hx, tx, -⟩ := h
  exact mem_closure_iff_seq_limit.mpr ⟨x, hx, tx⟩

lemma chart_on {e : OpenPartialHomeomorph X (V 4)}
    (ha : a ∈ e.source) (ht : a ∈ i.target) :
    e a ∈ (i.trans e).target ∧ (i.trans e).symm (e a) = i.symm a := by
  change (e a ∈ e.target ∧ e.symm (e a) ∈ i.target) ∧ i.symm (e.symm (e a)) = _
  rw [e.left_inv ha]
  exact ⟨⟨e.map_source ha, ht⟩, rfl⟩

lemma Match.touch (h : Match i a m) :
    ∀ W ∈ 𝓝 (X.chart a a), ∀ B ∈ 𝓝 m, ∃ x ∈ W ∩ (i.trans (X.chart a)).target,
      (i.trans (X.chart a)).symm x ∈ B := by
  obtain ⟨x, hx, tx, t⟩ := h
  intro W hw B hb
  let e := X.chart a
  have ha := X.mem a
  obtain ⟨n, ⟨hu, hv⟩, hm⟩ := ((tx.eventually (inter_mem (e.open_source.mem_nhds ha)
    ((e.continuousAt ha).tendsto hw))).and (t.eventually hb)).exists
  exact ⟨_, ⟨hv, (chart_on hu (hx n)).1⟩, by rw [(chart_on hu (hx n)).2]; exact hm⟩

lemma chart_tends : Tendsto (X.chart a) (𝓝[i.target] a)
      (𝓝[(i.trans (X.chart a)).target] (X.chart a a)) ∧
    (i.trans (X.chart a)).symm ∘ X.chart a =ᶠ[𝓝[i.target] a] i.symm := by
  have ha := X.mem a
  have ev : ∀ᶠ u in 𝓝[i.target] a, u ∈ (X.chart a).source ∧ u ∈ i.target :=
    inter_mem (mem_nhdsWithin_of_mem_nhds ((X.chart a).open_source.mem_nhds ha))
      self_mem_nhdsWithin
  exact ⟨tendsto_nhdsWithin_iff.mpr
    ⟨((X.chart a).continuousAt ha).continuousWithinAt.tendsto, ev.mono (fun _ h => (chart_on h.1 h.2).1)⟩,
    ev.mono (fun _ h => (chart_on h.1 h.2).2)⟩

namespace OneWay
variable (p : OneWay i a m)
include p

lemma tends : Tendsto i.symm (𝓝[i.target] a) (𝓝 m) :=
  ((p.bound (1/2) (by norm_num) (by norm_num)).tends.comp chart_tends.1).congr' chart_tends.2

lemma match_of (ha : a ∈ closure i.target) : Match i a m := by
  obtain ⟨x, hx, tx⟩ := mem_closure_iff_seq_limit.mp ha
  exact ⟨x, hx, tx, p.tends.comp (tendsto_nhdsWithin_iff.mpr ⟨tx, .of_forall hx⟩)⟩

lemma unique {m'} (h : Match i a m') : m' = m := by
  obtain ⟨x, hx, tx, t⟩ := h
  exact tendsto_nhds_unique t (p.tends.comp (tendsto_nhdsWithin_iff.mpr ⟨tx, .of_forall hx⟩))

lemma covers :
    ∀ᶠ b in 𝓝[closure i.target] a, ∃ n, Match i b n := by
  obtain ⟨K, hc, hk⟩ := exists_compact_mem_nhds m
  obtain ⟨U, hu, h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (p.tends hk)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hu), self_mem_nhdsWithin]
    with b bu hb
  obtain ⟨x, hx, tx⟩ := mem_closure_iff_seq_limit.mp hb
  have ev : ∀ᶠ n in atTop, i.symm (x n) ∈ K :=
    (tx.eventually (mem_interior_iff_mem_nhds.mp bu)).mono fun n hn => h ⟨hn, hx n⟩
  obtain ⟨n, -, f, hf, t⟩ := hc.tendsto_subseq' ev.frequently
  exact ⟨n, x ∘ f, fun k => hx _, tx.comp hf.tendsto_atTop, t⟩

end OneWay

variable {S : Set X} {F : X → N}

structure ExtensionData (i : OpenPartialHomeomorph N X) (S : Set X) (F : X → N) : Prop where
  matched : ∀ a ∈ S, Match i a (F a)
  way : ∀ a ∈ S, OneWay i a (F a)

namespace ExtensionData
variable (D : ExtensionData i S F)
include D

lemma continuous : ContinuousOn F S := by
  intro a ha E hE
  change F ⁻¹' E ∈ 𝓝[S] a
  obtain ⟨K, hk, hc, hK⟩ := exists_mem_nhds_isClosed_subset hE
  obtain ⟨U, hu, h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ((D.way a ha).tends hk)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hu), self_mem_nhdsWithin]
    with b bu hb
  obtain ⟨x, hx, tx, t⟩ := D.matched b hb
  exact hK (hc.mem_of_tendsto t ((tx.eventually (mem_interior_iff_mem_nhds.mp bu)).mono
    fun n hn => h ⟨hn, hx n⟩))

lemma almost : AlmostLip X N S F := by
  intro α hp hα a ha
  let e := X.chart a
  let f := N.chart (F a)
  obtain ⟨W, hw, C, -, est⟩ := ((D.way a ha).bound α hp hα).estimate
  obtain ⟨U, hu, hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (inter_mem (chart_tends.1 hw) chart_tends.2)
  have hu' := inter_mem (e.open_source.mem_nhds (X.mem a)) (interior_mem_nhds.mpr hu)
  have hv := (D.continuous a ha).tendsto.eventually (f.open_source.mem_nhds (N.mem (F a)))
  refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds hu') (inter_mem self_mem_nhdsWithin hv),
    e, f, X.isChart a, N.isChart (F a), fun _ h => h.1.1, fun _ h => h.2.2, C, ?_⟩
  rintro y ⟨⟨ye, yu⟩, ys, yf⟩ z ⟨⟨ze, zu⟩, zs, zf⟩
  obtain ⟨u, hu, tu, t⟩ := D.matched y ys
  obtain ⟨v, hv, tv, t'⟩ := D.matched z zs
  have dy := ((e.continuousAt ye).tendsto.comp tu).dist ((e.continuousAt ze).tendsto.comp tv)
  have df := ((f.continuousAt yf).tendsto.comp t).dist ((f.continuousAt zf).tendsto.comp t')
  refine le_of_tendsto_of_tendsto df ((dy.rpow_const (.inr hp.le)).const_mul _) ?_
  filter_upwards [tu.eventually (mem_interior_iff_mem_nhds.mp yu),
    tv.eventually (mem_interior_iff_mem_nhds.mp zu)] with n hy hz
  have h := hU ⟨hy, hu n⟩
  have h' := hU ⟨hz, hv n⟩
  change dist (f (i.symm (u n))) (f (i.symm (v n))) ≤ _
  rw [← h.2, ← h'.2]
  exact est _ h.1 _ h'.1

end ExtensionData
end Topology

variable {g : Lor N} {G : Lor X} {P : Set N}

lemma chart_density (hg : g.GoodOn P) (hm : P ∈ 𝓝 m) :
    Noncollapse (g.inChart (N.chart m)) (N.chart m m) := by
  let f := N.chart m
  have hx := N.mem m
  have ht := f.map_source hx
  have hv : f.target ∩ f.symm ⁻¹' P ∈ 𝓝 (f m) :=
    inter_mem (f.open_target.mem_nhds ht) ((f.continuousAt_symm ht).tendsto
      (by rwa [f.left_inv hx]))
  exact noncollapse (hg.inChart (N.isChart m) inter_subset_left (fun _ h => h.2)) hv

lemma Scene.inverse (R : Scene g P G i) (p : OneWay i a m)
    (ha : a ∈ closure i.target) (hm : m ∈ P) :
    OneWay i.symm m a := by
  let e := X.chart a
  let f := N.chart m
  have ae := X.mem a
  have mf := N.mem m
  let j := i.symm.trans f
  let o := i.trans e
  let t := o.symm.trans f
  have iso := iso_trans R.iso (G.isoEmb_chart₁ (X.isChart a)).toLocalIso
  have isot : (G.inChart e).LocalIso (g.inChart f) 0 t.source t.target t :=
    iso_trans iso.symm.toLocalIso (g.isoEmb_chart₁ (N.isChart m)).toLocalIso
  have tends := (p.bound (1/2) (by norm_num) (by norm_num)).tends
  have src : t.source ∈ 𝓝[o.target] (e a) :=
    inter_mem self_mem_nhdsWithin (tends (f.open_source.mem_nhds mf))
  have ch := charge (chart_density R.good univ_mem)
    (chart_density R.reg.toGoodOn (R.reg.isOpen.mem_nhds hm)) isot src
    ((f.continuousAt mf).tendsto.comp tends)
  refine ⟨p.there, p.here, fun β hp hb => ?_⟩
  obtain ⟨U, hu, v, r, hr, below⟩ := p.there
  refine Gain.stop ?_ hp ae below hr hu (p.match_of ha).symm.touch
  change Gain j e (f m) a β
  obtain ⟨W, hw, C, hc, fit⟩ := tube (t := t) hb p.here (fun α h h' => (p.bound α h h').estimate) ch
  have td : Tendsto (fun q => dist q.1 q.2) (𝓝 (f m, f m)) (𝓝 0) := by
    simpa only [dist_self] using (continuous_fst.dist continuous_snd).tendsto (f m, f m)
  obtain ⟨V, hv, V', hv', fit'⟩ := mem_nhds_prod_iff.mp (td.eventually fit)
  have hw' : e.source ∩ e ⁻¹' W ∈ 𝓝 a :=
    inter_mem (e.open_source.mem_nhds ae) ((e.continuousAt ae).tendsto hw)
  refine ⟨_, inter_mem hv hv', _, hw', C, hc, fun x y hseg hb => ?_⟩
  by_cases heq : x = y
  · rw [heq, dist_self, dist_self, Real.zero_rpow hp.ne', mul_zero]
  have hx := left_mem_segment ℝ x y
  have hy := right_mem_segment ℝ x y
  let l := e ∘ j.symm
  have cp : IsPreconnected (l '' segment ℝ x y) :=
    (convex_segment ..).isPreconnected.image _ (e.continuousOn.comp
      (j.symm.continuousOn.mono (hseg.trans inter_subset_right)) (hb.mono_right inter_subset_left))
  refine fit' (a := (x, y)) ⟨(hseg hx).1.1, (hseg hy).1.2⟩ (dist_pos.mpr heq)
    _ cp ?_ y ?_ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hb hz).2, (chart_on (hb hz).1 (j.map_target (hseg hz).2).1).1⟩
  · rintro _ ⟨z, hz, rfl⟩
    change j (e.symm (e (j.symm z))) ∈ closedBall y (dist x y)
    rw [e.left_inv (hb hz).1, j.right_inv (hseg hz).2]
    exact (convex_closedBall ..).segment_subset (mem_closedBall.mpr le_rfl)
      (mem_closedBall_self dist_nonneg) hz

lemma Scene.recognition [PathTheory] [GeoAPI] [NormalAPI] [PushAPI] [Nonempty N]
    (R : Scene g P G i) :
    ∃ S F J, Recognition i.source P i S F J := by
  have : Nonempty X := Nonempty.map i inferInstance
  have all (a m) (h : Match i a m) : m ∈ P ∧ OneWay i a m ∧ OneWay i.symm m a := by
    obtain ⟨n, hn, p⟩ := R.one_way h.mem
    obtain rfl := p.unique h
    exact ⟨hn, p, R.inverse p h.mem hn⟩
  let S := {m | ∃ a, Match i a m}
  have sub : S ⊆ P ∩ closure i.source := by
    rintro m ⟨a, h⟩
    exact ⟨(all a m h).1, h.symm.mem⟩
  have op (m) (hm : m ∈ S) : S ∈ 𝓝[P ∩ closure i.source] m := by
    obtain ⟨a, h⟩ := hm
    apply nhdsWithin_mono _ inter_subset_right
    filter_upwards [(all _ _ h).2.2.covers]
    rintro n ⟨b, hb⟩
    exact ⟨b, hb.symm⟩
  have ex (a) (ha : a ∈ closure i.target) : ∃ m, Match i a m := by
    obtain ⟨m, -, p⟩ := R.one_way ha
    exact ⟨m, p.match_of ha⟩
  choose! F hF using ex
  choose! J hJ using (show ∀ m ∈ S, ∃ a, Match i a m from fun _ hm => hm)
  have D : ExtensionData i _ F := ⟨hF, fun _ ha => (all _ _ (hF _ ha)).2.1⟩
  have E : ExtensionData i.symm S J :=
    ⟨fun _ hm => (hJ _ hm).symm, fun _ hm => (all _ _ (hJ _ hm)).2.2⟩
  have mf : MapsTo F (closure i.target) S := fun a ha => ⟨a, hF a ha⟩
  have mj : MapsTo J S (closure i.target) := fun _ hm => (hJ _ hm).mem
  have inv : InvOn J F (closure i.target) S :=
    ⟨fun _ ha => ((E.way _ (mf ha)).unique (hF _ ha).symm).symm,
      fun _ hm => ((D.way _ (mj hm)).unique (hJ _ hm)).symm⟩
  have id : LeftInvOn F i i.source := by
    intro m hm
    have h : Match i.symm m (i m) := ⟨fun _ => m, fun _ => hm, tendsto_const_nhds, tendsto_const_nhds⟩
    exact ((D.way _ h.symm.mem).unique h.symm).symm
  rw [← i.image_source_eq_target] at mf mj inv D
  exact ⟨S, F, J, ⟨sub, op, id, mf, mj, inv, D.continuous, E.continuous, D.almost, E.almost⟩⟩

public theorem provider [PathTheory] [GeoAPI] [NormalAPI] [PushAPI] :
    RecognitionAPI where
  recognized {N g M P D} hg hs ne ho sub past gh complete ends := by
    intro X G f ext
    have : Nonempty N := ⟨ne.some⟩
    let i := ext.iso.toOpenPartialHomeomorph
    suffices R : Scene g P G i by
      refine ⟨R.recognition, ?_⟩
      rw [show f '' M = i.target from rfl]
      rintro _ ⟨w, hw, h⟩
      exact R.past_target h hw
    refine ⟨hg, hs, sub, past, gh, complete, ext.continuous, ext.iso.toLocalIso.maps i.mapsTo, ?_⟩
    intro p hp ht K hk hm
    have reg := hg.mono ho sub
    have good := reg.good _ hp
    have hc : g.IsCausal p := good.causal_of_time ht
    have hz := reg.lives_zero hp
    have hn : (g.life M p).Nonempty := ⟨0, hz⟩
    obtain ⟨e, facts⟩ := ends
    rcases facts.paths (g.life_ordConnected M p) hn (reg.causalOn_pos hc) mapsTo_pos with
      ⟨x, hx, t⟩ | t
    · refine ⟨x, ?_, t⟩
      by_contra h
      exact (good.neg ht).ne (facts.edge hp hc ⟨hx, h⟩ t).2
    · have := upperEnd_neBot hn
      have stay : K ∈ map f (map (g.pos M p) (upperEnd (g.life M p))) := by
        rw [mem_map, mem_map]
        exact (eventually_upperEnd hn).mpr ⟨0, hz, fun _ hs hs' => hm ⟨hs, hs'⟩⟩
      obtain ⟨x, -, hx⟩ := hk (le_principal_iff.mpr stay)
      have miss := facts.escapes ext.iso isOpen_univ ext.continuous x (mem_univ x)
      exact ((hx.mono (map_mono t)).neBot.ne miss.symm.eq_bot).elim

/-- In particular the accessibility conclusion in ordinary path form. -/
public theorem accessible [PathTheory] {M} (hr : Recognized g M P)
    {f} (h : Extension g M G f) (ha : a ∈ closure (f '' M)) :
    ∃ p, G.TimelikeOn p (Icc 0 1) ∧ MapsTo p (Ico 0 1) (f '' M) ∧ p 1 = a := by
  obtain ⟨_, p, hp, hm, -, rfl⟩ := (PathTheory.frequent_chron
    (x := a) h.continuous univ_mem).2.exists
  exact ⟨p, hp, fun _ ht => (hr h).2 ⟨_, ha, hp.chron_of_lt hm ht.2
    (Icc_subset_Icc ht.1 le_rfl)⟩, rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.Plus.Recognize.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Recognize
