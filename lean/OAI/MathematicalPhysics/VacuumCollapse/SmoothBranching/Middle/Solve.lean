module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MiddlePatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Patching and the middle solution

* For a fixed speed/side buffer define a canonical solution on points
  covered by compact witnesses. These enforce a straight-step dependency,
  also on intersections, so uniqueness and constraint propagation apply.
* The compact patch solve produces witnesses through core points.
* Do the same on scaled patches (with weights), obtaining joint asymptotics
  for the same solution.
* Conclude the stability assertion through the gate
  (`Loaded.solve`, `Comparison.solve`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

open PDE PDE.Ein

variable {B : Base} {b δ : ℝ} {p v : V 4} {K K' U : Set (V 4)} {g u u' : Met}
  {d : Data} {k : ℕ}

/-! ## Straight step geometry -/

def towards (p v : V 4) : V 4 := if 0 < p 0 then -v else v

def ray (p v : V 4) (h : ℝ) : V 4 := p + h • towards p v

structure Move (B : Base) (b δ : ℝ) (p v : V 4) : Prop where
  off : p 0 ≠ 0
  speed : |δ * fderiv ℝ L (sp p) (sp v)| < v 0
  side : B.last ≤ B.A (sp p) → |δ * fderiv ℝ B.A (sp p) (sp v)| < v 0
  exit : 0 < b → B.last ≤ B.A (sp p) → 0 < fderiv ℝ B.A (sp p) (sp v)

/-- Can step (towards initial slice) in allowed directions from each
point of the patch. -/
def Step (B : Base) (b δ : ℝ) (K : Set (V 4)) : Prop :=
  ∀ p ∈ K, ∀ v, Move B b δ p v → ∀ᶠ h in 𝓝[>] 0, ray p v h ∈ K

lemma Step.inter (h : Step B b δ K) (h' : Step B b δ K') : Step B b δ (K ∩ K') :=
  fun _ hp v mv => (h _ hp.1 v mv).and (h' _ hp.2 v mv)

lemma Guard.move {m : Mat 4 4} (s : Sliced m) (h : Guard B b δ m p)
    (hp : p 0 ≠ 0) (ht : 0 < v 0) (hv : bil m v v < 0) :
    Move B b δ p v :=
  have hn : v ≠ 0 := by rintro rfl; exact lt_irrefl _ ht
  have hc := s.causal_iff.mpr ⟨hv.le, ht.le⟩
  ⟨hp, h.slow _ hc hn, fun ha => h.side ha _ hc hn, fun hb ha => h.exit hb ha _ hc hn⟩

lemma Step.depends (h : Step B b δ K) (hK : IsCompact K)
    (hg : ∀ p ∈ K, Sliced (g p) ∧ Guard B b δ (g p) p) :
    Depends g K {p | p 0 = 0} := by
  refine Depends.compact hK 0 fun p hp => ?_
  obtain ⟨s, guard⟩ := hg p hp
  rcases lt_trichotomy 0 (p 0) with ht|ht|ht
  · refine .inl (.inl ⟨ht, fun v hv hbil => ?_⟩)
    simpa [ray, towards, ht, sub_eq_add_neg] using h p hp v (guard.move s ht.ne' hv hbil)
  · exact .inr ht.symm
  · refine .inl (.inr ⟨ht, fun v hv hbil => ?_⟩)
    simpa [ray, towards, ht.not_gt] using h p hp v (guard.move s ht.ne hv hbil)

lemma ray_zero (p v : V 4) : ray p v 0 = p := by simp [ray]

lemma ray_deriv (p v : V 4) : HasDerivAt (ray p v) (towards p v) 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (towards p v)).const_add p

lemma ray_tends (p v : V 4) : Tendsto (ray p v) (𝓝[>] 0) (𝓝 p) := by
  simpa only [ray_zero] using (ray_deriv p v).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

variable {F : V 3 → ℝ}

lemma ray_slope (hF : DifferentiableAt ℝ F (sp p)) (v : V 4) (δ : ℝ) :
    Tendsto (fun h => h⁻¹ * (δ*F (sp (ray p v h)) - δ*F (sp p))) (𝓝[>] 0)
      (𝓝 (δ * fderiv ℝ F (sp p) (sp (towards p v)))) := by
  have hr := (spCLM 3).hasFDerivAt.comp_hasDerivAt 0 (ray_deriv p v)
  have hd :=
    (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr (congrArg sp (ray_zero p v)).symm).const_mul δ
  simpa only [Function.comp_apply, zero_add, ray_zero] using!
    hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)

lemma ray_slow (hF : DifferentiableAt ℝ F (sp p))
    (hv : |δ * fderiv ℝ F (sp p) (sp v)| < v 0) :
    ∀ᶠ h in 𝓝[>] 0, |δ*F (sp (ray p v h)) - δ*F (sp p)| < h * v 0 := by
  have hs : |δ * fderiv ℝ F (sp p) (sp (towards p v))| < v 0 := by
    unfold towards
    split
    · rwa [sp_neg, map_neg, mul_neg, abs_neg]
    · exact hv
  filter_upwards [(ray_slope hF v δ).abs.eventually (gt_mem_nhds hs), self_mem_nhdsWithin]
    with h hs hh
  rwa [abs_mul, abs_of_pos (inv_pos.mpr hh), inv_mul_lt_iff₀ hh] at hs

lemma ray_exit (hF : DifferentiableAt ℝ F (sp p)) (hδ : 0 < δ) (ht : 0 < p 0)
    (hv : 0 < fderiv ℝ F (sp p) (sp v)) :
    ∀ᶠ h in 𝓝[>] 0, δ * F (sp (ray p v h)) < δ * F (sp p) := by
  have hs : δ * fderiv ℝ F (sp p) (sp (towards p v)) < 0 := by
    rw [towards, ite_eq_left ht, sp_neg, map_neg, mul_neg, neg_neg_iff_pos]
    exact mul_pos hδ hv
  filter_upwards [(ray_slope hF v δ).eventually (gt_mem_nhds hs), self_mem_nhdsWithin]
    with h hs hh
  rwa [inv_mul_lt_iff₀ hh, mul_zero, sub_neg] at hs

variable {ε : ℝ}

/-- Time cost used only in the collar (everywhere for zero-height box). -/
def cost (b t : ℝ) : ℝ := if 0 < b then max (-t) 0 else |t|

lemma cost_cont (b : ℝ) : Continuous (cost b) := by
  unfold cost
  by_cases h : 0 < b
  · simp only [ite_eq_left h]; exact continuous_id'.neg.max continuous_const
  simp only [ite_eq_right h]; exact continuous_id'.abs

lemma cost_range {t : ℝ} (he : 0 ≤ ε) (ht : t ∈ Icc (-ε) (b+ε)) : cost b t ∈ Icc 0 ε := by
  unfold cost
  split
  · exact ⟨le_max_right .., max_le (by rarith [ht.1]) he⟩
  · rename_i hb
    exact ⟨abs_nonneg _, abs_le.mpr ⟨ht.1, by rarith [ht.2, not_lt.mp hb]⟩⟩

lemma Move.time (m : Move B b δ p v)
    (h0 : (0:ℝ) ∈ Icc (-ε) (b+ε)) (hp : p 0 ∈ Icc (-ε) (b+ε)) :
    ∀ᶠ h in 𝓝[>] 0,
      let t := ray p v h 0
      t ∈ Icc (-ε) (b+ε) ∧
        |t| = |p 0| - h * v 0 ∧
        cost b t = cost b (p 0) - if 0 < b ∧ 0 < p 0 then 0 else h * v 0 := by
  have ht := ((continuous_apply 0).tendsto p).comp (ray_tends p v)
  have hv := (abs_nonneg _).trans_lt m.speed
  rcases lt_or_gt_of_ne m.off with hlo|hhi
  · filter_upwards [ht.eventually (gt_mem_nhds hlo), self_mem_nhdsWithin] with h ht' hh
    change ray p v h 0 < 0 at ht'
    have eqn : ray p v h 0 = p 0 + h * v 0 := by rw [ray, towards, ite_eq_right hlo.not_gt]; rfl
    dsimp only
    refine ⟨⟨by rarith [eqn, hp.1, mul_pos hh hv], ht'.le.trans h0.2⟩, ?_⟩
    simp only [cost, max_eq_left (neg_nonneg.mpr hlo.le), max_eq_left (neg_nonneg.mpr ht'.le),
      abs_of_neg hlo, abs_of_neg ht', hlo.not_gt, and_false, ↓reduceIte, ite_self, and_self]
    rarith [eqn]
  · filter_upwards [ht.eventually (lt_mem_nhds hhi), self_mem_nhdsWithin] with h ht' hh
    change 0 < ray p v h 0 at ht'
    have eqn : ray p v h 0 = p 0 - h * v 0 := by simp [ray, towards, hhi, sub_eq_add_neg]
    dsimp only
    refine ⟨⟨h0.1.trans ht'.le, by rarith [eqn, hp.2, mul_pos hh hv]⟩, ?_⟩
    simp only [cost, max_eq_right (neg_nonpos.mpr hhi.le), max_eq_right (neg_nonpos.mpr ht'.le),
      abs_of_pos hhi, abs_of_pos ht', hhi, and_true]
    rw [eqn]; split <;> simp

variable {c r q : ℝ}

def lens (b δ ε c r : ℝ) : Set (V 4) :=
  {p | p 0 ∈ Icc (-ε) (b+ε) ∧ sp p ≠ 0 ∧ |p 0| + |δ * L (sp p) - c| ≤ r}

lemma lens_step (h0 : (0:ℝ) ∈ Icc (-ε) (b+ε)) : Step B b δ (lens b δ ε c r) := by
  rintro p ⟨hp, hz, hl⟩ v m
  have hn := ((continuous_sp.tendsto p).comp (ray_tends p v)).eventually (eventually_ne_nhds hz)
  have hd := (L_cd (k := 1) hz).differentiableAt one_ne_zero
  filter_upwards [hn, ray_slow hd m.speed, m.time h0 hp] with h hn hs ht
  exact ⟨ht.1, hn, by rarith [abs_sub_le (δ * L (sp (ray p v h))) (δ * L (sp p)) c, hl, hs, ht.2.1]⟩

lemma lens_dil_iff {R : ℝ} (hR : 0 < R) :
    Static.dil R p ∈ lens b δ ε (c - δ * Real.log R) r ↔ p ∈ lens b δ ε c r := by
  simp only [lens, mem_ofPred, Static.dil_zero, Static.sp_dil, smul_ne_zero_iff,
    and_iff_right hR.ne']
  refine and_congr_right fun _ => and_congr_right fun hz => ?_
  rw [L_smul hR hz, mul_sub, sub_sub_sub_cancel_right]

lemma lens_image {R : ℝ} (hR : 0 < R) :
    Static.dil R '' lens b δ ε c r = lens b δ ε (c - δ * Real.log R) r := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩; exact (lens_dil_iff hR).mpr hp
  · rw [← dil_inv hR x, lens_dil_iff hR]; exact mem_image_of_mem _

lemma L_cont (hz : sp p ≠ 0) : ContinuousAt (fun p => L (sp p)) p :=
  (L_cd (k := 1) hz).continuousAt.comp continuous_sp.continuousAt

lemma lens_nhds (hp : p ∈ coneSlab b ε) (δ : ℝ) : ∃ c r, lens b δ ε c r ∈ 𝓝 p := by
  let f := fun p : V 4 => |p 0| + |δ * L (sp p) - 0|
  obtain ⟨r, hr⟩ := exists_gt (f p)
  have hc : ContinuousAt f p :=
    (continuous_apply _).continuousAt.abs.add
      ((continuousAt_const.mul (L_cont hp.2)).sub continuousAt_const).abs
  refine ⟨0, r, ?_⟩
  filter_upwards [(coneSlab_open _ _).eventually_mem hp, hc.eventually (gt_mem_nhds hr)]
    with q hq hr
  exact ⟨Ioo_subset_Icc_self hq.1, hq.2, hr.le⟩

lemma lens_compact (hδ : 0 < δ) : IsCompact (lens b δ ε c r) := by
  let a := Real.exp (-((c+r)/δ))
  let d := Real.exp (-((c-r)/δ))
  let S := {p : V 4 | p 0 ∈ Icc (-ε) (b+ε) ∧ a ≤ rad (sp p) ∧ rad (sp p) ≤ d}
  have hc : IsCompact S := compact_tx isCompact_Icc
    ((isCompact_rad_le d).inter_left (isClosed_le continuous_const continuous_rad))
  have hn {p} (hp : p ∈ S) : sp p ≠ 0 :=
    rad_pos_iff.mp ((Real.exp_pos _).trans_le hp.2.1)
  let f := fun p : V 4 => |p 0| + |δ * L (sp p) - c|
  have hf : ContinuousOn f S := fun _ hp =>
    ((continuous_apply _).continuousAt.abs.add
      ((continuousAt_const.mul (L_cont (hn hp))).sub continuousAt_const).abs).continuousWithinAt
  have eqn : lens b δ ε c r = S ∩ f ⁻¹' Iic r := by
    refine Subset.antisymm ?_ (fun p hp => ⟨hp.1.1, hn hp.1, hp.2⟩)
    rintro p ⟨hp, hz, hr⟩
    have pos := rad_pos_iff.mpr hz
    refine ⟨⟨hp, (Real.le_log_iff_exp_le pos).mp ?_, (Real.log_le_iff_le_exp pos).mp ?_⟩, hr⟩
    · rw [neg_le, le_div_iff₀ hδ]
      unfold L at hr
      rarith [abs_nonneg (p 0), le_abs_self (δ * -Real.log (rad (sp p)) - c), hr]
    · rw [le_neg, div_le_iff₀ hδ]
      unfold L at hr
      rarith [abs_nonneg (p 0), neg_le_abs (δ * -Real.log (rad (sp p)) - c), hr]
  rw [eqn]
  exact hc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hc.isClosed isClosed_Iic)
    inter_subset_left

lemma box0 (hb : 0 ≤ b) (he : 0 < ε) : (0:ℝ) ∈ Icc (-ε) (b+ε) :=
  ⟨by rarith [he], by rarith [hb, he]⟩

lemma smaller {t η : ℝ} (h : η < ε) (ht : t ∈ Icc (-η) (b+η)) :
    t ∈ period b ε :=
  ⟨by rarith [ht.1, h], by rarith [ht.2, h]⟩

/-- Lens patches with side cutoff, for coverage through `B.mid`.
The smaller collar `η` leaves room to vary the side label when
before bottom (also after if height `b` is zero). -/
lemma core_lens (h : B.Ok b k) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ η > 0, ∀ p : V 4, p 0 ∈ period b η → B.A (sp p) ≤ B.mid →
      ∃ K ∈ 𝓝 p, IsCompact K ∧ K ⊆ B.slab b B.high ε ∧ Step B b δ K := by
  obtain ⟨q, qm, qh⟩ := exists_between (mul_lt_mul_of_pos_left h.mid_high hδ)
  obtain ⟨η, hη, hmin⟩ := exists_between (lt_min he (sub_pos.mpr qm))
  obtain ⟨hη', hq⟩ := lt_min_iff.mp hmin
  let f := fun p : V 4 => δ * B.A (sp p) + cost b (p 0)
  have hf : Continuous f :=
    (continuous_const.mul (h.radial.cont.comp continuous_sp)).add
      ((cost_cont _).comp (continuous_apply _))
  have hfq {p : V 4} (ht : p 0 ∈ Icc (-η) (b+η)) (ha : B.A (sp p) ≤ B.mid) :
      f p < q := (add_le_add (mul_le_mul_of_nonneg_left ha hδ.le)
        (cost_range hη.le ht).2).trans_lt (by rarith [hq])
  have h0 := box0 h.time hη
  refine ⟨η, hη, fun p ht ha => ?_⟩
  obtain ⟨c, r, hp⟩ := lens_nhds ⟨ht, h.radial.ne_zero (ha.trans h.mid_hi.le)⟩ δ
  let K := lens b δ η c r ∩ f ⁻¹' Iic q
  have sub : K ⊆ B.slab b B.high ε := by
    intro x hx
    refine ⟨smaller hη' hx.1.1, (mul_lt_mul_iff_right₀ hδ).mp ?_⟩
    exact ((le_add_of_nonneg_right (cost_range hη.le hx.1.1).1).trans hx.2).trans_lt qh
  refine ⟨K, inter_mem hp (hf.continuousAt (ge_mem_nhds (hfq (Ioo_subset_Icc_self ht) ha))),
    (lens_compact hδ).inter_right (isClosed_Iic.preimage hf), sub, fun x hx v m => ?_⟩
  refine (lens_step h0 x hx.1 v m).and ?_
  rcases lt_or_ge (B.A (sp x)) B.last with hz|hz
  · exact ((hf.tendsto x).comp (ray_tends x v)) (ge_mem_nhds (hfq hx.1.1 (hz.trans h.last_mid).le))
  have cd := h.radial.cd ((sub hx).2.trans h.high_hi).le
  have d := (cd.of_le h.radial.one).differentiableAt one_ne_zero
  suffices ∀ᶠ t in 𝓝[>] 0, f (ray x v t) ≤ f x from this.mono fun t ht => ht.trans hx.2
  by_cases s : 0 < b ∧ 0 < x 0
  · filter_upwards [ray_exit d hδ s.2 (m.exit s.1 hz), m.time h0 hx.1.1] with t ht ht'
    unfold f; rw [ht'.2.2, ite_eq_left s, sub_zero]
    exact add_le_add_left ht.le _
  filter_upwards [ray_slow d (m.side hz), m.time h0 hx.1.1] with t ht ht'
  unfold f; rw [ht'.2.2, ite_eq_right s]
  rarith [(abs_lt.mp ht).2]

/-- Lens patches on the scaled tail (no side cutoff). -/
lemma tail_lens (B : Base) (hb : 0 ≤ b) (hδ : 0 < δ) (he : 0 < ε)
    (hp : p ∈ coneSlab b (ε/2)) :
    ∃ K ∈ 𝓝 p, IsCompact K ∧ K ⊆ coneSlab b ε ∧
      ∀ R : ℝ, 0 < R → Step B b δ (Static.dil R '' K) := by
  obtain ⟨c, r, hK⟩ := lens_nhds hp δ
  refine ⟨_, hK, lens_compact hδ, fun x hx => ⟨smaller (half_lt_self he) hx.1, hx.2.1⟩,
    fun R hR => ?_⟩
  rw [lens_image hR]; exact lens_step (box0 hb (half_pos he))

/-! ## Witnesses -/

structure Good (B : Base) (b δ : ℝ) (k : ℕ) (g : Met) (d : Data) (u : Met) (p : V 4) : Prop where
  reduced : ∀ᶠ x in 𝓝 p, Reduced g u d x
  cd : ContDiffAt ℝ k u p
  guard : Guard B b δ (u p) p
  constrained : ∀ᶠ z in 𝓝 (sp p), d.VacAt z

/-- Local solution, causal velocities meeting buffer conditions. -/
structure Witness (B : Base) (b δ : ℝ) (k : ℕ) (g : Met) (d : Data)
    (u : Met) (K : Set (V 4)) : Prop where
  compact : IsCompact K
  step : Step B b δ K
  good : ∀ p ∈ K, Good B b δ k g d u p

structure Hit (B : Base) (b δ : ℝ) (k : ℕ) (d : Data) (u : Met) (p : V 4) : Prop where
  vac : VacAt k u p
  guard : Guard B b δ (u p) p
  trace : p 0 = 0 → Coord.sliceData u 0 (sp p) = d (sp p)

lemma Good.red (h : Good B b δ k g d u p) : Reduced g u d p :=
  h.reduced.self_of_nhds

/-- Maximal-by-witness choice; independent of the regularity we test it at. -/
def canonical (B : Base) (b δ : ℝ) (g : Met) (d : Data) : Met :=
  fun p => (Classical.epsilon fun u => ∃ K, Witness B b δ 0 g d u K ∧ p ∈ K) p

namespace Witness

variable (h : Witness B b δ k g d u K)
include h

lemma depends : Depends u K {p | p 0 = 0} :=
  h.step.depends h.compact (fun p hp => ⟨(h.good p hp).red.reg.sliced, (h.good p hp).guard⟩)

lemma toZero : Witness B b δ 0 g d u K where
  compact := h.compact
  step := h.step
  good x hx :=
    let a := h.good x hx
    ⟨a.reduced, a.cd.of_le (by simp), a.guard, a.constrained⟩

variable [Evolution] [CauchyAPI]

lemma unique (h' : Witness B b δ k g d u' K') (hp : p ∈ K) (hp' : p ∈ K') :
    u p = u' p := by
  have w : Witness B b δ k g d u (K ∩ K') :=
    ⟨h.compact.inter h'.compact, h.step.inter h'.step, fun x hx => h.good x hx.1⟩
  have a x (hx : x ∈ K ∩ K') := (h.good x hx.1).red
  have a' x (hx : x ∈ K ∩ K') := (h'.good x hx.2).red
  exact (Evolution.unique 0
    (fun x hx => (a x hx).cmp.settings_cd2)
    (fun x hx => (a x hx).reg.cd.of_le (by decide))
    (fun x hx => (a' x hx).reg.cd.of_le (by decide))
    (fun x hx => (a x hx).reg.sliced)
    (fun x hx => (a' x hx).reg.sliced)
    (fun x hx => (a x hx).solves.trans (a' x hx).solves.symm)
    w.depends
    (fun x hx => equal_jet hx.2 (h.good x hx.1.1).reduced (h'.good x hx.1.2).reduced)
    p ⟨hp, hp'⟩).1

lemma agree (hp : p ∈ K) : u p = canonical B b δ g d p := by
  obtain ⟨K', h', hp'⟩ := Classical.epsilon_spec
    (show ∃ v K, Witness B b δ 0 g d v K ∧ p ∈ K from ⟨u, K, h.toZero, hp⟩)
  unfold canonical; exact h.toZero.unique h' hp hp'

variable [SecondAPI]

lemma ricci (hp : p ∈ K) : Coord.ricci u p = 0 := by
  have a x hx := (h.good x hx).red
  simpa only [zero_smul] using (Evolution.vanish 0
    (fun x hx => (a x hx).cmp.settings_cd2)
    (fun x hx => (a x hx).reg.cd)
    (fun x hx => (a x hx).reg.ev)
    (fun x hx => (h.good x hx).reduced.mono fun _ hi => hi.solves)
    h.depends
    (fun x hx => fault_jet hx.2 (h.good x hx.1).reduced (h.good x hx.1).constrained)
    p hp).2.2

lemma hit (hp : K ∈ 𝓝 p) : Hit B b δ k d (canonical B b δ g d) p := by
  have e : canonical B b δ g d =ᶠ[𝓝 p] u := eventually_of_mem hp fun _ hx => (h.agree hx).symm
  have hp' := mem_of_mem_nhds hp
  have a := h.good p hp'
  refine ⟨VacAt.congr ⟨a.cd, a.red.reg.sliced, h.ricci hp'⟩ e, ?_, fun ht => ?_⟩
  · rw [e.eq_of_nhds]; exact a.guard
  refine (Coord.sliceData_congr (g' := u) ?_).trans (a.red.meets ht).data
  rwa [← ht, tx_sp]

end Witness

/-! ## Getting witnesses from a patch solve

One argument valid also in varying scales, using covariance of the
chosen gauge.
-/

variable {R : ℝ}

lemma dil_nhds (hR : 0 < R) (hp : K ∈ 𝓝 p) :
    Static.dil R '' K ∈ 𝓝 (Static.dil R p) := by
  have ht := (dil_diff R⁻¹ (Static.dil R p)).continuousAt.tendsto
  rw [inv_dil hR] at ht
  exact mem_of_superset (ht hp) fun x hx => ⟨_, hx, dil_inv hR x⟩

section
variable [SecondAPI] [Reduction] [CurvatureAPI]

lemma Reduced.unscale (hR : 0 < R)
    (h : Reduced (Middle.scale R g) u (d.zoom R) p) :
    Reduced g (Middle.scale R⁻¹ u) d (Static.dil R p) := by
  rw [← inv_dil hR p] at h
  have t := h.scale (inv_pos.mpr hR)
  rwa [inv_scale hR, zoom_inv hR] at t

end

variable {ι : Type} {l : Filter ι}

def rescale (R : ι → ℝ) (g : ι → Met) : ι → Met :=
  fun i => scale (R i) (g i)

/-- Conclusions for the canonical solution locally in scaled coordinates. -/
structure Pass (B : Base) (b δ : ℝ) (k : ℕ) (l : Filter ι) (R w : ι → ℝ)
    (g : ι → Met) (d : ι → Data) (g₀ : Met) (p : V 4) : Prop where
  pair : Pair k l w (rescale R g) (rescale R (fun i => canonical B b δ (g i) (d i))) g₀ p
  ev : ∀ᶠ j in l ×ˢ 𝓝 p,
    Hit B b δ k (d j.1) (canonical B b δ (g j.1) (d j.1)) (Static.dil (R j.1) j.2)

/-- Patch solver input and constraints; also ensure the
causal buffer holds after scaling back, for metrics with
cones approaching the limit cone. -/
structure Ready (B : Base) (b δ : ℝ) (k : ℕ) (l : Filter ι) (R w : ι → ℝ)
    (g : ι → Met) (d : ι → Data) (g₀ : Met) (p : V 4) : Prop where
  input : Input ((k : ℕ∞ω)+10+1) l w (rescale R g) g₀ (fun i => (d i).zoom (R i)) p
  constrained : ∀ᶠ j in l ×ˢ 𝓝 p, ∀ᶠ z in 𝓝 (sp (Static.dil (R j.1) j.2)), (d j.1).VacAt z
  guard (u : ι → Met) :
    Tendsto (fun j : ι × V 4 => Cone.ofSlice (u j.1 j.2)) (l ×ˢ 𝓝 p) (𝓝 (Cone.ofSlice (g₀ p))) →
      ∀ᶠ j in l ×ˢ 𝓝 p,
        let x := Static.dil (R j.1) j.2
        Guard B b δ (scale (R j.1)⁻¹ (u j.1) x) x

section
variable {R w : ι → ℝ} {g u : ι → Met} {d : ι → Data} {g₀ : Met}

lemma Ready.tends (h : Ready B b δ k l R w g d g₀ p) :
    TendsCAt k l (rescale R g) g₀ p :=
  h.input.bg.tends.of_le (by exact le_self_add.trans (le_self_add.trans le_self_add))

variable [SecondAPI] [Reduction] [CurvatureAPI]

lemma Ready.good (h : Ready B b δ k l R w g d g₀ p)
    (hw : Weight l w) (hR : ∀ᶠ i in l, 0 < R i)
    (hu : Output k l w (rescale R g) u (fun i => (d i).zoom (R i)) p) :
    ∀ᶠ j in l ×ˢ 𝓝 p, Good B b δ k (g j.1) (d j.1) (scale (R j.1)⁻¹ (u j.1))
      (Static.dil (R j.1) j.2) := by
  have t := hu.track.tends hw h.tends
  have gv := h.guard u (t.tendsto.cone_ofSlice h.input.bg.sliced
    (hu.ev.mono fun _ hi => hi.reg.sliced.isSymm))
  filter_upwards [hu.ev.eventually_snd, t.eventually_contDiffAt le_rfl (by simp),
    tendsto_fst.eventually hR, gv, h.constrained] with j hj cd hr hg hc
  have reg : Reg k (u j.1) j.2 := ⟨cd, hj.self_of_nhds.reg.ev⟩
  rw [← inv_dil hr j.2] at reg
  refine ⟨?_, (reg.scale (inv_pos.mpr hr)).cd, hg, hc⟩
  filter_upwards [dil_nhds hr hj]
  rintro x ⟨y, hy, rfl⟩
  exact Reduced.unscale hr hy

/-- Local canonical stability. Given a compact patch within
an open region with good input, solve on the patch. Scaling
back gives witnesses, so canonical solution agrees inside
and we have vacuum propagation. -/
lemma pass [Evolution] [CauchyAPI]
    (hk : 10 ≤ k) (hw : Weight l w) (hR : ∀ᶠ i in l, 0 < R i)
    (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (hr : ∀ x ∈ U, Ready B b δ k l R w g d g₀ x)
    (hstep : ∀ᶠ i in l, Step B b δ (Static.dil (R i) '' K)) (hp : K ∈ 𝓝 p) :
    Pass B b δ k l R w g d g₀ p := by
  have hk' : (k : ℕ∞ω) + 10 + 1 + 1 < ∞ := by
    exact WithTop.coe_lt_coe.mpr (by simp; decide)
  obtain ⟨u, hu⟩ := Patch.solve (by exact_mod_cast hk) hk' hw hK hU hs
    (fun x hx => (hr x hx).input)
  have ev : ∀ᶠ i in l,
      Witness B b δ k (g i) (d i) (scale (R i)⁻¹ (u i)) (Static.dil (R i) '' K) := by
    filter_upwards [hstep, hK.eventually_all
      (p := fun i x => Good B b δ k (g i) (d i) (scale (R i)⁻¹ (u i)) (Static.dil (R i) x))
      (fun x hx => (hr x (hs hx)).good hw hR (hu x hx))] with i step hi
    exact ⟨hK.image (dil_diff _).continuous, step, by rintro _ ⟨x, hx, rfl⟩; exact hi x hx⟩
  let canonical' := fun i => canonical B b δ (g i) (d i)
  have both : ∀ᶠ j in l ×ˢ 𝓝 p, u j.1 j.2 = rescale R canonical' j.1 j.2 ∧
      Hit B b δ k (d j.1) (canonical' j.1) (Static.dil (R j.1) j.2) := by
    filter_upwards [tendsto_fst.eventually ev, tendsto_fst.eventually hR,
      tendsto_snd.eventually (eventually_eventually_nhds.mpr hp)] with j hj rj kj
    have kd := dil_nhds rj kj
    refine ⟨?_, hj.hit kd⟩
    rw [← scale_inv rj (u j.1)]
    exact scale_eq (hj.agree (mem_of_mem_nhds kd))
  have hp' := mem_of_mem_nhds hp
  have t := (hr p (hs hp')).tends
  have track : Tracks k l w (rescale R g) (rescale R canonical') p :=
    (hu p hp').track.congr (.of_forall fun _ => rfl) (both.mono fun _ hb => hb.1)
  exact ⟨⟨t, track.tends hw t, track⟩, both.mono fun _ hb => hb.2⟩

lemma pass_tail [Evolution] [CauchyAPI] (hb : 0 ≤ b) (hδ : 0 < δ)
    (hk : 10 ≤ k) (hw : Weight l w) (hR : ∀ᶠ i in l, 0 < R i)
    (he : 0 < ε) (hr : ∀ x ∈ coneSlab b ε, Ready B b δ k l R w g d g₀ x)
    (hp : p ∈ coneSlab b (ε/2)) :
    Pass B b δ k l R w g d g₀ p := by
  obtain ⟨_, hp', hK, hs, hstep⟩ := tail_lens B hb hδ he hp
  exact pass hk hw hR hK (coneSlab_open _ _) hs hr (hR.mono fun _ hi => hstep _ hi) hp'

end

/-! ## The comparison and stability framework -/

def massWeight (s : Bool) (R : ℝ) : ℝ := if s then R * √R else √R

abbrev both : Filter (ℕ × ℝ) := atTop ×ˢ atTop

def weight (s : Bool) (i : ℕ × ℝ) := massWeight s i.2

lemma massWeight_tendsto (s : Bool) : Tendsto (massWeight s) atTop atTop := by
  cases s
  · exact Real.tendsto_sqrt_atTop
  · exact tendsto_id.atTop_mul_atTop₀ Real.tendsto_sqrt_atTop

lemma weight_ok (s : Bool) : Weight both (weight s) := by
  have t : Tendsto (weight s) both atTop := (massWeight_tendsto s).comp tendsto_snd
  exact ⟨t.eventually (eventually_ne_atTop 0), 0, t.inv_tendsto_atTop⟩

def distant (g : ℕ → Met) (i : ℕ × ℝ) : Met :=
  scale i.2 (g i.1)

def nearGate (b ε : ℝ) : Set (V 4) :=
  {p | |p 0 - b| < ε ∧ sp p ≠ 0}

lemma nearGate_open (b ε : ℝ) : IsOpen (nearGate b ε) :=
  (isOpen_lt ((continuous_apply _).sub continuous_const).abs continuous_const).inter
    (isClosed_singleton.isOpen_compl.preimage continuous_sp)

lemma nearGate_mono {η : ℝ} (he : ε ≤ η) : nearGate b ε ⊆ nearGate b η :=
  fun _ hp => ⟨hp.1.trans_le he, hp.2⟩

lemma nearGate_coneSlab (hb : 0 ≤ b) : nearGate b ε ⊆ coneSlab b ε := by
  rintro p ⟨hp, hz⟩
  rw [abs_lt] at hp
  exact ⟨⟨by rarith [hp.1, hb], by rarith [hp.2]⟩, hz⟩

def multiple (B : Base) (c : ℕ → ℝ) (n : ℕ) : Met := c n ^ 2 • B.gm

def GateTrack (B : Base) (b : ℝ) (k : ℕ) (s : Bool) (c : ℕ → ℝ) (u : ℕ → Met) : Prop :=
  ∃ ε > 0, ∀ p ∈ nearGate b ε,
    Tracks k both (weight s) (distant (multiple B c)) (distant u) p

def DataTail (k : ℕ) (s : Bool) (g : ℕ → Met) (d : ℕ → Data) : Prop :=
  TendsCOn k both
    (fun i => weight s i • (d i.1 - Coord.sliceData (g i.1) 0).zoom i.2) 0 {z | z ≠ 0}

/-- Input conditions in the case of a vacuum comparison.
Require that towards the gate the comparison actually returns
to a scaled multiple of the reference metric (looking far out). -/
structure Comparison (B : Base) (b : ℝ) (k : ℕ) (s : Bool) (c : ℕ → ℝ)
    (g : ℕ → Met) (g₀ : Met) (d : ℕ → Data) : Prop where
  core : ∃ ε > 0, ∀ p ∈ B.slab b B.high ε, Background k atTop g B.gm p
  tail : ∃ ε > 0, ∀ p ∈ coneSlab b ε, Background k both (distant g) g₀ p
  data : DataTail k s g d
  gate : ∃ ε > 0, ∀ p ∈ nearGate b ε, ∀ᶠ j in both ×ˢ 𝓝 p,
    distant g j.1 j.2 = distant (multiple B c) j.1 j.2

variable {g u : ℕ → Met} {j : ℕ} {g₀ : Met} {s : Bool} {c : ℕ → ℝ} {d : ℕ → Data}

lemma GateTrack.of_le (h : GateTrack B b k s c u) (hj : j ≤ k) :
    GateTrack B b j s c u := by
  obtain ⟨ε, he, ht⟩ := h
  exact ⟨ε, he, fun p hp => (ht p hp).of_le (by exact_mod_cast hj)⟩

lemma Starts.ev (hd : Starts B j d) (h : B.Ok b j) :
    ∀ᶠ n in atTop, ∀ z ∈ B.region B.hi, ∀ᶠ x in 𝓝 z, (d n).VacAt x :=
  hd.vac.mono fun _ hn _ hz => eventually_of_mem ((h.region_open _).mem_nhds hz) (fun x => hn x)

private lemma orders (hj : k + 12 ≤ j) : (k:ℕ∞ω)+10+1+1 ≤ j := by
  exact_mod_cast hj

lemma core_input (hj : k + 12 ≤ j) (h : B.Ok b j) (hd : Starts B j d)
    (ha : B.A (sp p) < B.hi) (hbg : Background j atTop g B.gm p) :
    Input ((k:ℕ∞ω)+10+1) atTop (fun _ => 1) g B.gm d p := by
  have bg := hbg.of_le (orders hj)
  refine ⟨bg.approx, fun hp => ⟨tracks_one ?_ ((hd.tends _ ha).of_le (le_self_add.trans (orders hj))),
    ?_⟩⟩
  · rw [← tx_sp p, hp] at bg
    exact bg.tends.sliceData tendsto_const_nhds bg.sliced
  · filter_upwards [tendsto_fst.eventually hd.vac,
      tendsto_snd.eventually ((h.region_open _).eventually_mem ha)] with i hi hz
    exact (hi _ hz).toValidAt

lemma rescale_one (g : ι → Met) : rescale (fun _ => 1) g = g :=
  funext fun _ => scale_one _

lemma zoom_one (d : Data) : d.zoom 1 = d := by
  ext1 z; simp [Data.zoom]

lemma core_ready (hj : k + 12 ≤ j) (h : B.Ok b j) (hd : Starts B j d)
    (ha : B.A (sp p) < B.hi) (hbg : Background j atTop g B.gm p)
    (hg : Guard B b δ (B.gm p) p) :
    Ready B b δ k atTop (fun _ => 1) (fun _ => 1) g d B.gm p := by
  constructor
  · simpa only [rescale_one, zoom_one] using core_input hj h hd ha hbg
  · simp only [dil_one]
    filter_upwards [tendsto_fst.eventually (hd.ev h),
      tendsto_snd.eventually (continuous_sp.continuousAt.eventually
        ((h.region_open _).eventually_mem ha))] with i hi hz
    exact hi _ hz
  · intro u hc
    simpa only [dil_one, inv_one, scale_one] using hg.ev h ha.le hc tendsto_snd tendsto_const_nhds

lemma zoom_sub (d e : Data) (R : ℝ) : (d - e).zoom R = d.zoom R - e.zoom R := by
  ext1 z
  exact Prod.ext rfl (smul_sub R _ _)

lemma both_pos : ∀ᶠ i in both, 0 < i.2 := tendsto_snd.eventually (eventually_gt_atTop 0)

lemma scale_data' [SecondAPI] (hR : 0 < R) {g : Met} {z : V 3}
    (hg : Reg 3 (scale R g) (tx 0 z)) :
    Coord.sliceData (scale R g) 0 z = (Coord.sliceData g 0).zoom R z := by
  rw [← inv_dil hR (tx 0 z)] at hg
  have bg := hg.scale (inv_pos.mpr hR)
  rw [inv_scale hR] at bg
  exact scale_data hR (bg.of_le (by decide))

lemma tail_input [SecondAPI] (hj : k + 12 ≤ j) (h : B.Ok b j)
    (hd : Starts B j d) (ht : DataTail j s g d)
    (hp : sp p ≠ 0) (hbg : Background j both (distant g) g₀ p) :
    Input ((k:ℕ∞ω)+10+1) both (weight s) (distant g) g₀
      (fun i => (d i.1).zoom i.2) p := by
  refine ⟨(hbg.of_le (orders hj)).approx, fun he => ⟨?_, ?_⟩⟩
  · refine ((ht _ hp).of_le (le_self_add.trans (orders hj))).congr ?_ (EventuallyEq.refl ..)
    have tx' : Tendsto (tx 0) (𝓝 (sp p)) (𝓝 p) := by
      conv_rhs => rw [← tx_sp p, he]
      exact (continuousAt_const.tx continuousAt_id).tendsto
    filter_upwards [(tendsto_fst.prodMk ((tx').comp tendsto_snd)).eventually hbg.ev,
      tendsto_fst.eventually both_pos] with i hi hr
    rw [zoom_sub, distant, scale_data' hr hi.1]
    rfl
  · have ev : ∀ᶠ i in both ×ˢ 𝓝 (sp p), B.A (i.1.2 • i.2) < B.hi :=
      h.tail_lt (rad_scaled (tendsto_snd.comp tendsto_fst) tendsto_snd hp) _
    filter_upwards [ev, (tendsto_fst.comp tendsto_fst).eventually hd.vac] with i hi hv
    exact (hv _ hi).toValidAt.zoom

lemma tail_ready {R w : ι → ℝ} {g : ι → Met} {d : ι → Data}
    (h : B.Ok b j) (hR : Tendsto R l atTop)
    (hd : ∀ᶠ i in l, ∀ z ∈ B.region B.hi, ∀ᶠ x in 𝓝 z, (d i).VacAt x)
    (hp : sp p ≠ 0)
    (hin : Input ((k : ℕ∞ω)+10+1) l w (rescale R g) g₀ (fun i => (d i).zoom (R i)) p)
    (hg : Slow δ L (g₀ p) p) :
    Ready B b δ k l R w g d g₀ p := by
  have ev (q : ℝ) : ∀ᶠ i in l ×ˢ 𝓝 p, B.A (sp (Static.dil (R i.1) i.2)) < q :=
    h.tail_lt (rad_dil hR hp) q
  refine ⟨hin, ((ev _).and (tendsto_fst.eventually hd)).mono fun _ i => i.2 _ i.1, fun u hc => ?_⟩
  have s := hg.ev (L_cd hp) hc tendsto_snd tendsto_const_nhds
  filter_upwards [s, ev B.last, tendsto_fst.eventually (hR.eventually (eventually_gt_atTop 0)),
    tendsto_snd.eventually (continuous_sp.continuousAt.eventually (eventually_ne_nhds hp))]
    with i hs hi hr hz
  refine ⟨(slow_scale hr hz).mp ?_, fun ha => (hi.not_ge ha).elim,
    fun _ ha => (hi.not_ge ha).elim⟩
  rwa [scale_inv hr]

/-- Suitability of a (possibly inexact) comparison for solving with
the given data and getting weighted tracking. -/
structure Loaded (B : Base) (b δ : ℝ) (k : ℕ) (s : Bool) (g : ℕ → Met)
    (g₀ : Met) (d : ℕ → Data) : Prop where
  pos : 0 < δ
  core : ∃ ε > 0, ∀ p ∈ B.slab b B.high ε,
    Ready B b δ k atTop (fun _ => 1) (fun _ => 1) g d B.gm p
  tail : ∃ ε > 0, ∀ p ∈ coneSlab b ε,
    Ready B b δ k both Prod.snd (weight s) (g ∘ Prod.fst) (d ∘ Prod.fst) g₀ p

lemma Comparison.ready [SecondAPI] (hc : Comparison B b j s c g g₀ d)
    (hj : k + 12 ≤ j) (h : B.Ok b j) (he : B.End b j g₀) (hd : Starts B j d) :
    ∃ δ, Loaded B b δ k s g g₀ d ∧
      ∃ ε > 0, ∀ p ∈ coneSlab b ε, Slow δ L (g₀ p) p := by
  obtain ⟨δ, hp, ε, hε, hg, hs⟩ := guard h he
  obtain ⟨r, hr, cr⟩ := hc.core
  obtain ⟨t, ht, ct⟩ := hc.tail
  refine ⟨δ, ⟨hp, ⟨min ε r, lt_min hε hr, fun p hx => ?_⟩,
    min ε t, lt_min hε ht, fun p hx => ?_⟩, ε, hε, fun p hx => (hs p hx).2⟩
  · exact core_ready hj h hd (hx.2.trans h.high_hi)
      (cr p (Base.slab_mono le_rfl (min_le_right ..) hx))
      (hg p (Base.slab_mono le_rfl (min_le_left ..) hx)).2
  · exact tail_ready h tendsto_snd (tendsto_fst.eventually (hd.ev h)) hx.2
      (tail_input hj h hd hc.data hx.2 (ct p (coneSlab_mono (min_le_right ..) hx)))
      (hs p (coneSlab_mono (min_le_left ..) hx)).2

/-- Stability through the gate with input allowing inexact comparisons.
Argue on core patches at fixed scale (no weighting);
on scaled tail patches with weight; by compactness get
uniform coverage through `B.mid` with a temporal collar. -/
theorem Loaded.solve [Evolution] [CauchyAPI] [Reduction] [CurvatureAPI] [SecondAPI]
    (hl : Loaded B b δ k s g g₀ d) (hk : 10 ≤ k) (h : B.Ok b j) :
    let u := fun n => canonical B b δ (g n) (d n)
    Runs B b k u ∧ Traces B u d ∧
      ∃ ε > 0, ∀ p ∈ nearGate b ε, Tracks k both (weight s) (distant g) (distant u) p := by
  intro u
  obtain ⟨hδ, ⟨_, hr, cr⟩, t, ht, ct⟩ := hl
  obtain ⟨η, hη, lens⟩ := core_lens h hδ hr
  have core (p : V 4) (hx : p 0 ∈ period b η) (ha : B.A (sp p) ≤ B.mid) :
      TendsCAt k atTop u B.gm p ∧
        ∀ᶠ i in atTop ×ˢ 𝓝 p, Hit B b δ k (d i.1) (u i.1) i.2 := by
    obtain ⟨K, hp, hK, hs, hstep⟩ := lens p hx ha
    have step : Step B b δ (Static.dil 1 '' K) := by
      rwa [show Static.dil 1 = id from funext dil_one, image_id]
    have cp := pass hk weight_one (.of_forall fun _ => zero_lt_one) hK (h.slab_open _ _) hs cr
      (.of_forall fun _ => step) hp
    simpa only [rescale_one, dil_one] using And.intro cp.pair.right cp.ev
  have tail p (hp : p ∈ coneSlab b (t/2)) :
      Pass B b δ k both Prod.snd (weight s) (g ∘ Prod.fst) (d ∘ Prod.fst) g₀ p := by
    exact pass_tail h.time hδ hk (weight_ok s) both_pos ht ct hp
  obtain ⟨ε, hε, ev⟩ := h.uniform B.mid (fun n => Hit B b δ k (d n) (u n))
    (fun p hx ha => (core p (period_subset hη hx) ha).2)
    (fun p hx hz => (tail p ⟨period_subset (half_pos ht) hx, hz⟩).ev)
  refine ⟨⟨min η ε, δ⁻¹, lt_min hη hε, inv_pos.mpr hδ, fun p hp =>
    (core p (period_mono (min_le_left ..) hp.1) hp.2.le).1, ?_⟩, ?_, ?_⟩
  · refine ev.mono fun n hn p hp => ?_
    have hit := hn p (period_mono (min_le_right ..) hp.1) hp.2.le
    exact ⟨hit.vac, hit.guard.slow.bound hδ, hit.guard.exit⟩
  · exact ev.mono fun _ hn z hz =>
      (hn (tx 0 z) (period_subset hε ⟨le_rfl, h.time⟩) hz.le).trace rfl
  · exact ⟨_, half_pos ht, fun p hp => (tail p (nearGate_coneSlab h.time hp)).pair.track⟩

theorem Comparison.solve [Evolution] [CauchyAPI] [Reduction] [CurvatureAPI] [SecondAPI]
    (hc : Comparison B b j s c g g₀ d) (hk : 10 ≤ k) (hj : k + 12 ≤ j)
    (h : B.Ok b j) (he : B.End b j g₀) (hd : Starts B j d) :
    ∃ u : ℕ → Met, Runs B b k u ∧ Traces B u d ∧ GateTrack B b k s c u := by
  obtain ⟨_, hl, _⟩ := hc.ready hj h he hd
  obtain ⟨hu, hd', t, ht, tail⟩ := hl.solve hk h
  obtain ⟨a, ha, eg⟩ := hc.gate
  exact ⟨_, hu, hd', min a t, lt_min ha ht, fun p hp =>
    (tail p (nearGate_mono (min_le_right ..) hp)).congr
      (eg p (nearGate_mono (min_le_left ..) hp)) (.of_forall fun _ => rfl)⟩

lemma Reg.ricci_scale [CurvatureAPI] (hR : 0 < R) {g : Met}
    (h : Reg 3 g (Static.dil R p)) (hv : Coord.ricci g (Static.dil R p) = 0) :
    Coord.ricci (Middle.scale R g) p = 0 := by
  rw [Middle.ricci_scale hR (h.of_le (by decide)), hv, zero_pull]

lemma vac_reg {g : Met} (hk : 3 ≤ k) (h : ∀ᶠ x in 𝓝 p, VacAt k g x) :
    Reg 3 g p ∧ Coord.ricci g p = 0 :=
  ⟨⟨h.self_of_nhds.cd.of_le (by exact_mod_cast hk), h.mono fun _ hx => hx.sliced⟩,
    h.self_of_nhds.ricci⟩

lemma wide_comparison [CurvatureAPI] (hk : 3 ≤ k)
    (h : B.Ok b k) (he : B.End b k g₀) (ht : WideTail B k d) :
    Comparison B b k false (fun _ => 1) (fun _ => B.gm) g₀ d := by
  obtain ⟨ε, hε, vac⟩ := he.vac
  have v p (hp : p ∈ B.slab b B.high ε) :=
    vac_reg hk (((h.slab_open _ _).eventually_mem hp).mono fun _ => vac _)
  obtain ⟨η, hη, t, s⟩ := he.limit
  refine ⟨⟨ε, hε, fun p hp => ?_⟩, ⟨min η ε, lt_min hη hε, fun p hp => ?_⟩, ht, 1, zero_lt_one,
    fun _ _ => .of_forall fun i => ?_⟩
  · exact ⟨(vac p hp).cd.tendsCAt, (vac p hp).sliced,
      tendsto_snd.eventually (((h.slab_open _ _).eventually_mem hp).mono fun _ => v _)⟩
  · have hn := coneSlab_mono (min_le_left ..) hp
    refine ⟨(t p hn).reindex tendsto_snd, s p hn, ?_⟩
    filter_upwards [tendsto_fst.eventually both_pos,
      h.ev_slab tendsto_snd (coneSlab_mono (min_le_right ..) hp) B.high] with i hr hi
    exact ⟨(v _ hi).1.scale hr, (v _ hi).1.ricci_scale hr (v _ hi).2⟩
  · simp [distant, multiple]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle
