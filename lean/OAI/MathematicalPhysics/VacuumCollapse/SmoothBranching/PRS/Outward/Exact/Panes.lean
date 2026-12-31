module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactPane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShapeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCollared
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactSleeveFacts
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks

/-!
# Sobolev costs for crossing between chamber and cylinder

Towards Sobolev cost of viewing chamber tensor fields through the
spacetime charts (PRS exact correction). We first do the estimates
on smooth fields. There the Sobolev norm can be characterized locally
by integrating ordinary jet norm squared.

Here (on standard or internal ℝ⁴) we keep track of jet estimates on
compact sets, localize, and show covariance under chart changes. We
then apply this to the uniformly local cylinder norm with its dyadic
spots.
Next, use this to cross the chart at smooth level; pass to pointwise
closure on both sides.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Panes

set_option autoImplicit false

noncomputable section
open scoped FilterAll

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Ultra
open scoped _root_.ContDiff Topology FastInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Budget} {s : ℕ} {a : Hy ℝ}

open MeasureTheory

def heat (s : ℕ) (K : Set (V 4)) (f : V 4 → E) : ℝ :=
  ∫ x in K, jnorm s f x ^ 2

structure SmoothBox (s : ℕ) (K : Set (V 4)) (f : V 4 → E) : Prop where
  compact : IsCompact K
  smooth : ∀ x ∈ K, ContDiffAt ℝ s f x

structure Heated (b : Budget) (s : ℕ) (K : Hy (Set (V 4))) (f : Hy (V 4 → E)) (a : Hy ℝ) :
    Prop where
  box : Ev (SmoothBox s K f)
  bound : heat s K f ≲[b] a ^ 2

/-- Local estimate near a standard point. -/
def Hearth (b : Budget) (s : ℕ) (x : V 4) (f : Hy (V 4 → E)) (a : Hy ℝ) : Prop :=
  ∃ K : Set (V 4), K ∈ 𝓝 x ∧ Heated b s K f a

section

variable {K L : Set (V 4)} {f : V 4 → E}

theorem SmoothBox.subset (h : SmoothBox s K f) (hl : IsCompact L) (hs : L ⊆ K) :
    SmoothBox s L f := ⟨hl, fun x hx => h.smooth x (hs hx)⟩

theorem SmoothBox.integrable (h : SmoothBox s K f) :
    IntegrableOn (fun x => jnorm s f x ^ 2) K :=
  ContinuousOn.integrableOn_compact h.compact fun x hx =>
    ((h.smooth x hx).continuousAt_jnorm.pow _).continuousWithinAt

theorem heat_nonneg : 0 ≤ heat s K f := integral_nonneg fun _ => sq_nonneg _

theorem heat_mono (h : SmoothBox s K f) (hs : L ⊆ K) :
    heat s L f ≤ heat s K f :=
  setIntegral_mono_set h.integrable (.of_forall fun _ => sq_nonneg _) (.of_forall hs)

theorem SmoothBox.union (h : SmoothBox s K f) (h' : SmoothBox s L f) :
    SmoothBox s (K ∪ L) f :=
  ⟨h.compact.union h'.compact, fun x hx => hx.elim (h.smooth x) (h'.smooth x)⟩

theorem heat_union (h : SmoothBox s K f) (h' : SmoothBox s L f) :
    heat s (K ∪ L) f ≤ heat s K f + heat s L f := by
  calc
    _ = heat s (K \ L) f + heat s L f := by
      rw [← sdiff_union_self]
      exact setIntegral_union disjoint_sdiff_left h'.compact.measurableSet
        (h.integrable.mono_set sdiff_subset) h'.integrable
    _ ≤ _ := add_le_add (heat_mono h sdiff_subset) le_rfl

end

variable {K L : Hy (Set (V 4))} {f g : Hy (V 4 → E)} {x : V 4}

theorem Heated.of_le {d : Hy ℝ} (hd : d ≲[b] a ^ 2)
    (h : Ev (SmoothBox s K f ∧ heat s K f ≤ d)) : Heated b s K f a :=
  ⟨h.mono And.left, .trans (.of_le (.of_forall heat_nonneg) (h.mono And.right)) hd⟩

theorem Heated.subset (h : Heated b s K f a) (hl : Ev (IsCompact L)) (hs : Ev (L ⊆ K)) :
    Heated b s L f a :=
  .of_le h.bound (filter_all _ => ⟨(¡h.box).subset ¡hl ¡hs, heat_mono ¡h.box ¡hs⟩)

theorem Heated.hearth {K : Set (V 4)} (h : Heated b s K f a) (hk : K ∈ 𝓝 x) :
    Hearth b s x f a := ⟨K, hk, h⟩

theorem Heated.empty : Heated b s ∅ f a :=
  .of_le (.zero) (.of_forall ⟨⟨isCompact_empty, fun _ h => h.elim⟩, by simp [heat]⟩)

theorem Heated.union (h : Heated b s K f a) (h' : Heated b s L f a) :
    Heated b s (K ∪ L) f a :=
  .of_le (h.bound.add h'.bound)
    (filter_all _ => ⟨(¡h.box).union ¡h'.box, heat_union ¡h.box ¡h'.box⟩)

theorem heated_of_hearth {K : Set (V 4)} (hk : IsCompact K) (h : ∀ x ∈ K, Hearth b s x f a) :
    Heated b s K f a := by
  obtain ⟨L, hL, hg⟩ := hk.induction_on
    (p := fun t => ∃ L : Set (V 4), t ⊆ L ∧ Heated b s L f a)
    ⟨_, Subset.rfl, .empty⟩ (by
      rintro _ _ h ⟨_, hs, hf⟩
      exact ⟨_, h.trans hs, hf⟩) (by
      rintro _ _ ⟨_, hs, hf⟩ ⟨_, ht, hg⟩
      exact ⟨_, union_subset_union hs ht, hf.union hg⟩) (by
      intro x hx
      obtain ⟨L, hL, hf⟩ := h x hx
      exact ⟨L, mem_nhdsWithin_of_mem_nhds hL, L, Subset.rfl, hf⟩)
  exact hg.subset (ev_const.mpr hk) (ev_const.mpr hL)

theorem Hearth.shrink (h : Hearth b s x f a) {U : Set (V 4)} (hu : U ∈ 𝓝 x) :
    ∃ K : Set (V 4), K ∈ 𝓝 x ∧ K ⊆ U ∧ Heated b s K f a := by
  obtain ⟨L, hL, hf⟩ := h
  obtain ⟨K, ⟨hx, hk⟩, hs⟩ := (compact_basis_nhds x).mem_iff.mp (inter_mem hL hu)
  exact ⟨K, hx, hs.trans inter_subset_right, hf.subset (ev_const.mpr hk)
    (ev_const.mpr (hs.trans inter_subset_left))⟩

theorem Heated.congr (h : Heated b s K f a) (he : Ev (∀ x ∈ K, g =ᶠ[𝓝 x] f)) :
    Heated b s K g a := by
  refine .of_le h.bound ?_
  filter_upwards [h.box, he] with _ hf he
  refine ⟨⟨hf.compact, fun x hx => (hf.smooth x hx).congr_of_eventuallyEq (he x hx)⟩,
    (setIntegral_congr_fun hf.compact.measurableSet ?_).le⟩
  intro x hx
  simp only [jnorm_congr (he x hx)]

theorem Hearth.congr (h : Hearth b s x f a) {U : Set (V 4)} (hu : U ∈ 𝓝 x)
    (he : Ev (EqOn g f U)) : Hearth b s x g a := by
  obtain ⟨K, hx, hs, hf⟩ := h.shrink (interior_mem_nhds.mpr hu)
  exact (hf.congr (he.mono fun he _ hy =>
    he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (hs hy)))).hearth hx

theorem Hearth.zero : Hearth (E := E) b s x 0 a := by
  obtain ⟨K, hk, hx⟩ := exists_compact_mem_nhds x
  exact ⟨K, hx, .of_le .zero (ev_const.mpr ⟨⟨hk, fun _ _ => contDiffAt_const⟩, by
    change heat s K (fun _ => (0 : E)) ≤ 0
    simp [heat, jnorm_const]⟩)⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Heated.dom (h : Heated b s K f a) (C : ℝ) {u : Hy (V 4 → F)}
    (hu : Ev (∀ x ∈ K, ContDiffAt ℝ s u x ∧ jnorm s u x ≤ C * jnorm s f x)) :
    Heated b s K u a := by
  refine .of_le ((Budget.Bound.const (C ^ 2)).mul_left h.bound) ?_
  filter_upwards [h.box, hu] with _ hf hu
  have hg : SmoothBox s K u := ⟨hf.compact, fun x hx => (hu x hx).1⟩
  refine ⟨hg, ?_⟩
  rw [heat, heat, ← integral_const_mul]
  exact setIntegral_mono_on hg.integrable (hf.integrable.const_mul _) hf.compact.measurableSet
    fun x hx => (pow_le_pow_left₀ (jnorm_nonneg ..) (hu x hx).2 2).trans_eq (mul_pow ..)

theorem Hearth.mask (h : Hearth b s x f a) {η : V 4 → ℝ} (he : ContDiffAt ℝ s η x) :
    Hearth b s x (η • f) a := by
  obtain ⟨C, hc⟩ := he.continuousAt_jnorm.isBoundedUnder_le
  obtain ⟨K, hx, hs, hf⟩ := h.shrink ((he.eventually (by simp)).and hc)
  refine (hf.dom (2 ^ s * C) ?_).hearth hx
  refine hf.box.mono fun hg y hy =>
    ⟨(hs hy).1.smul (hg.smooth y hy), (jnorm_smul (hs hy).1 (hg.smooth y hy)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs hy).2 (by positivity))
    (jnorm_nonneg ..)

private theorem heat_pull {K : Set (V 4)} {φ ψ : V 4 → V 4} {A B : ℝ}
    (h : ∀ x ∈ K, ψ (φ x) = x ∧ ContDiffAt ℝ s φ x ∧ jnorm s φ x ≤ A ∧
      DifferentiableAt ℝ ψ (φ x) ∧ |(fderiv ℝ ψ (φ x)).det| ≤ B)
    {f : V 4 → E} (hf : SmoothBox s (φ '' K) f) :
    heat s K (f ∘ φ) ≤ (B * (s.factorial * max 1 A ^ s) ^ 2) * heat s (φ '' K) f := by
  have hk' : ψ '' (φ '' K) = K := by
    rw [image_image, image_congr (g := id) (fun x hx => (h x hx).1), image_id]
  have hi : LeftInvOn φ ψ (φ '' K) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [(h x hx).1]
  unfold heat
  nth_rw 1 [← hk']
  rw [integral_image_eq_integral_abs_det_fderiv_smul _ hf.compact.measurableSet
    (f' := fderiv ℝ ψ) _ hi.injOn, ← integral_const_mul]
  · refine integral_mono_of_nonneg
      (.of_forall fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (hf.integrable.const_mul _) ((ae_restrict_mem hf.compact.measurableSet).mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    rcases h x hx with ⟨he, hd, ha, -, hb⟩
    dsimp only
    rw [smul_eq_mul, he, mul_assoc B, ← mul_pow]
    refine mul_le_mul hb (pow_le_pow_left₀ (jnorm_nonneg ..) ?_ _) (sq_nonneg _)
      ((abs_nonneg _).trans hb)
    rw [mul_right_comm]
    refine (jnorm_comp (hf.smooth _ (mem_image_of_mem _ hx)) hd).trans ?_
    gcongr
    exact mul_nonneg (Nat.cast_nonneg _) (jnorm_nonneg ..)
  · rintro _ ⟨x, hx, rfl⟩
    exact (h x hx).2.2.2.1.hasFDerivAt.hasFDerivWithinAt

theorem Hearth.pull {φ ψ : V 4 → V 4} (h : Hearth b s (φ x) f a)
    (hd : ContDiffAt ℝ s φ x) (hd' : ContDiffAt ℝ 1 ψ (φ x))
    (he : ∀ᶠ y in 𝓝 x, ψ (φ y) = y) : Hearth b s x (f ∘ φ) a := by
  obtain ⟨L, hl, hL⟩ := h
  obtain ⟨A, ha⟩ := hd.continuousAt_jnorm.isBoundedUnder_le
  have hc : ContinuousAt (fun y => |(fderiv ℝ ψ y).det|) (φ x) :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hd'.continuousAt_fderiv one_ne_zero)).abs
  obtain ⟨B, hb⟩ := hc.isBoundedUnder_le
  change ∀ᶠ y in 𝓝 x, jnorm s φ y ≤ A at ha
  have ht := he.and ((hd.eventually (by simp)).and (ha.and (hd.continuousAt.eventually
    (((hd'.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero).and hb))))
  obtain ⟨K, ⟨hx, hk⟩, hs⟩ := (compact_basis_nhds x).mem_iff.mp
    (inter_mem ht (hd.continuousAt.preimage_mem_nhds hl))
  have hw : Heated b s (φ '' K) f a := hL.subset
    (ev_const.mpr (hk.image_of_continuousOn
      (fun _ hy => (hs hy).1.2.1.continuousAt.continuousWithinAt)))
    (ev_const.mpr (image_subset_iff.mpr (fun _ hy => (hs hy).2)))
  exact ⟨K, hx, .of_le ((Budget.Bound.const _).mul_left hw.bound)
    (hw.box.mono fun hg =>
      ⟨⟨hk, fun _ hy => (hg.smooth _ (mem_image_of_mem _ hy)).comp _ (hs hy).1.2.1⟩,
        heat_pull (fun _ hy => (hs hy).1) hg⟩)⟩

/-! Larger internal sets can be paid for by cardinality in budget. -/

private theorem heat_cover {ι : Type*} {K : ι → Set (V 4)} {f : V 4 → E} {d : ℝ}
    (t : Finset ι) (h : ∀ i ∈ t, SmoothBox s (K i) f ∧ heat s (K i) f ≤ d) :
    SmoothBox s (⋃ i ∈ t, K i) f ∧ heat s (⋃ i ∈ t, K i) f ≤ t.card * d := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), K i) = ∅ by simp]
    exact ⟨⟨isCompact_empty, fun _ h => h.elim⟩, by simp [heat]⟩
  | @insert i t hi ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_add_one,
      add_mul, one_mul, add_comm (_ * d)]
    obtain ⟨hg, hg'⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨hk, hk'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨hg.union hk, (heat_union hg hk).trans (add_le_add hg' hk')⟩

theorem Heated.biUnion {ι : Type*} {t : Hy (Finset ι)} (ht : Ev t.Nonempty)
    (hc : Nat.cast t.card ≲[b] 1) {K : Hy (ι → Set (V 4))}
    (h : ∀ i : Hy ι, Ev (i ∈ t) → Heated b s (K i) f a) :
    Heated b s (⋃ i ∈ t, K i) f a := by
  obtain ⟨i, hi⟩ := ev_exists.mp
    (ht.mono fun ht => t.exists_max_image (fun i => heat s (K i) f) ht)
  refine .of_le (hc.mul_left (h i (hi.mono And.left)).bound) ?_
  have hb : Ev (∀ i ∈ t, SmoothBox s (K i) f) :=
    ev_forall.mpr (fun i => ev_imp.mpr (fun hi => (h i hi).box))
  exact filter_all _ => heat_cover t (fun i hi' => ⟨(¡hb) i hi', (¡hi).2 i hi'⟩)

private theorem heat_translate {K : Set (V 4)} {v : V 4} {f : V 4 → E} :
    heat s ((· + v) '' K) f = heat s K (fun x => f (x + v)) := by
  simp only [heat, jnorm_comp_add_right]
  exact (measurePreserving_add_right volume v).setIntegral_image_emb
    (Homeomorph.addRight v).measurableEmbedding _ K

theorem heated_translate {v : Hy (V 4)} :
    Heated b s ((· + v) '' K) f a ↔ Heated b s K (fun x => f (x + v)) a := by
  constructor
  · intro h
    refine .of_le h.bound ?_
    filter_upwards [h.box] with _ h
    refine ⟨⟨?_, fun x hx => (h.smooth _ (mem_image_of_mem _ hx)).comp x
      (contDiffAt_id.add contDiffAt_const)⟩, heat_translate.ge⟩
    exact (Homeomorph.addRight v).isCompact_image.mp h.compact
  · intro h
    refine .of_le h.bound ?_
    filter_upwards [h.box] with _ h
    refine ⟨⟨h.compact.image (continuous_id.add continuous_const), ?_⟩, heat_translate.le⟩
    rintro _ ⟨x, hx, rfl⟩
    have hg := h.smooth _ (show x + v - v ∈ K by simpa)
    simpa only [id_eq, Function.comp_def, sub_add_cancel] using
      hg.comp (x + v) (contDiffAt_id.sub contDiffAt_const)

open Cyl Micro Metric

theorem Heated.sqrt_heat (h : Heated b s K f a) :
    Real.sqrt (heat s K f) ≲[b] a := by
  obtain ⟨C, hC, -, hc⟩ := h.bound
  refine b.of_at (b.max_ok (b.const 1) hC) ?_
  filter_upwards [hc] with _ hc
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) (abs_nonneg _), ?_⟩
  rw [mul_pow, ← abs_pow]
  exact ((le_abs_self _).trans hc).trans (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_self_pow₀ (le_max_left ..) (by decide))) (abs_nonneg _))

/-! ## Uniformly local Sobolev bound -/

private theorem tor_heat {f : V 4 → E} (hp : TPer f) :
    heat s (closedBall 0 (1 / 2)) f = ∫ x, jnorm s f x ^ 2 ∂tvol :=
  ((tper_jnorm hp s).map (· ^ 2)).integral_closedBall _

variable [FiniteDimensional ℝ E]

private theorem heated_torus (hp : Ev (TPer f)) (hd : Ev (ContDiff ℝ s f)) :
    Heated b s (closedBall 0 (1 / 2)) f a ↔ f ≲g[b, torGauge (sob s)] a := by
  refine ⟨fun h => ?_, fun ⟨r, hr, ha⟩ => ?_⟩
  · refine ⟨_, ?_, .mul_left (.const ((↑(4 : ℕ) + 1) ^ s)) h.sqrt_heat⟩
    exact filter_all _ => torBall_of_jnorm_l2 ¡hp ¡hd (Real.sqrt_nonneg _)
      ((tor_heat ¡hp).symm.trans (Real.sq_sqrt heat_nonneg).symm).le
  · obtain ⟨C, -, hc⟩ := torBall_jnorm_l2 4 s E
    exact .of_le (((Budget.Bound.const C).mul_left ha).pow 2)
      (filter_all _ => ⟨⟨isCompact_closedBall .., fun _ _ => (¡hd).contDiffAt⟩,
        (tor_heat ¡hp).le.trans (hc ¡hr ¡hd)⟩)

private theorem loc_iff_heated (hd : Ev (IsCd s f)) :
    f ≲g[b, loc (sob s)] a ↔
      ∀ j : Hy ℤ, Heated b s (closedBall 0 (1 / 2)) (spotIn (n := 4) • recenter j f) a := by
  have ht (j : Hy ℤ) :
      Heated b s (closedBall 0 (1 / 2)) (spot j f) a ↔ spot j f ≲g[b, torGauge (sob s)] a :=
    heated_torus (.of_forall (tPer_spot j f))
      (hd.mono fun h => h.contDiff_spot (WithTop.coe_le_coe.mpr le_top) j)
  have he (j : Hy ℤ) : Ev (∀ y ∈ closedBall 0 (1 / 2),
      spot j f =ᶠ[𝓝 y] spotIn (n := 4) • recenter j f) := by
    apply Ev.of_forall
    intro _ y hy
    rw [mem_closedBall, dist_zero_right] at hy
    have hh : ‖y‖ < 3 / 4 := hy.trans_lt (by norm_num)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hh)] with z hz
    rw [spot, look_def]
    exact (mask_spotIn.short.smul_left (fun y => f (dy j y))).wrap_eq hz
  constructor
  · exact fun h j => ((ht j).mpr (h.loc_spot j)).congr
      ((he j).mono fun h y hy => (h y hy).symm)
  · exact fun h => .loc_of_spot (hd.mono fun h => h.1)
      (fun j => (ht j).mp ((h j).congr (he j)))

theorem loc_iff_hearth (hd : Ev (IsCd s f)) :
    f ≲g[b, loc (sob s)] a ↔
      ∀ (j : Hy ℤ) (x : V 4), x ≠ 0 → Hearth b s x (recenter j f) a := by
  have hc := (mask_spotIn (n := 4)).smooth.of_le
    (WithTop.coe_le_coe.mpr (le_top (a := (s : ℕ∞))))
  rw [loc_iff_heated hd]
  constructor
  · intro h j x hx
    obtain ⟨k, hk⟩ : ∃ k : ℤ, spotIn (dy (-k) x) ≠ 0 := by
      by_contra! h0
      have hh : ∀ k : ℤ, spotMask (dy (-k) x) = 0 :=
        fun k => not_ne_iff.mp (mt spotIn_ne.mpr (not_not.mpr (h0 k)))
      simpa [hh] using spot_partition hx
    have hh := (h (j + k)).hearth (x := dy (-k) x) (closedBall_mem_nhds_of_mem (by
      rw [mem_ball, dist_zero_right]
      exact (mask_spotIn.short hk).trans_lt (by norm_num)))
    have hg : Hearth b s (dy (-k) x) (recenter (j + k) f) a := by
      refine (hh.mask (hc.contDiffAt.inv hk)).congr
        (hc.continuous.continuousAt.eventually_ne hk) ?_
      exact Ev.of_forall (fun hy => (inv_smul_smul₀ hy _).symm)
    refine (hg.pull (contDiff_dy _).contDiffAt (contDiff_dy k).contDiffAt
      (.of_forall (dy_dy_neg k))).congr univ_mem ?_
    exact Ev.of_forall (fun _ => by simp only [Function.comp_apply,
      recenter_apply, dy_add, dy_dy_neg])
  · intro h j
    refine heated_of_hearth (isCompact_closedBall ..) (fun x _ => ?_)
    rcases eq_or_ne x 0 with rfl | hx
    · refine Hearth.zero.congr (notMem_tsupport_iff_eventuallyEq.mp
        (mask_spotIn (n := 4)).annular.off_zero) ?_
      apply Ev.of_forall
      intro _ x hx
      change spotIn x = 0 at hx
      simp [hx]
    · exact (h j x hx).mask hc.contDiffAt

/-! ## Passing to the closure -/

theorem loc_closure [DilationAPI] (hs : 8 ≤ s) :
    ∃ C : ℝ, ∀ (p : ℤ) (L : E →L[ℝ] E) (f : V 4 → E) (r : ℝ),
      LocBall (sob s) f r → recenter p f = L ∘ f →
        f ∈ closure {g | LocBall (sob s) g (C * r) ∧ recenter p g = L ∘ g ∧ IsCd ∞ g} := by
  obtain ⟨C, -, hc⟩ := trimLoc_bound (n := 4) (E := E) s
  refine ⟨C, fun p L f r hf he => ?_⟩
  obtain ⟨D, -, hd⟩ := trimLoc_bound (n := 4) (E := E) 4
  obtain ⟨M, -, hm⟩ := loc_cd_bound (n := 4) (E := E) (s := 4) (k := 0) (by norm_num)
  have hs' : (4 : ℝ) < s := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide) hs)
  have ht : Tendsto (fun B => trimLoc B f) atTop (𝓝 f) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
    have h := tendsto_rpow_neg_atTop (sub_pos.mpr hs')
    have h' : Tendsto (fun B : ℝ => M * (D * (B ^ (4 - (s : ℝ)) * r))) atTop (𝓝 0) := by
      simpa using ((h.mul_const r).const_mul D).const_mul M
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h'
    filter_upwards [eventually_gt_atTop 0] with B hB
    rw [dist_comm, dist_eq_norm]
    exact (hm ((hd hB hf).2 hs'.le)).eval x
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 0] with B hB
  refine ⟨?_, ?_, isCd_trimLoc B f⟩
  · simpa using (hc hB hf).1 le_rfl
  · rw [recenter_trimLoc, he]
    exact trimLoc_clm B f L

theorem closure_cost {X Y : Type} [TopologicalSpace X] [Nonempty X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {q : Hy (Gauge Y)}
    (hv : EvValid q) (hc : Ev (∀ r, IsClosed {y | q y r}))
    {T : Hy (X → Y)} (ht : Ev (Continuous T))
    {x : Hy X} {U : Hy (Set X)} (hx : Ev (x ∈ closure U))
    (h : ∀ y : Hy X, Ev (y ∈ U) → T y ≲g[b, q] a) :
    T x ≲g[b, q] a := by
  obtain ⟨d, hd, -, h⟩ := hv.uniform_const (fun y => y ∈ U) T a h
  refine ⟨d, ?_, hd⟩
  filter_upwards [hc, ht, hx, h] with _ hc ht hx h
  exact closure_minimal (fun y => h y) ((hc d).preimage ht) hx

end

section

open Set Filter Ultra
open scoped ContDiff Topology FastInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Budget} {s : ℕ} {a : Hy ℝ}

open Ground Storm Cyl Micro

/-! ## Time cell estimates from smaller cells -/

def block (P t : ℝ) : Set (V 4) := (· + tx t 0) '' cell P

theorem mem_block {x : V 4} {P t : ℝ} (h : x 0 ∈ Icc t (P + t)) (hx : sp x ∈ Ha.cube) :
    x ∈ block P t := by
  refine ⟨x - tx t 0, ⟨?_, by rwa [sp_sub, sp_tx, sub_zero]⟩, sub_add_cancel ..⟩
  rw [Pi.sub_apply, tx_zero]
  exact ⟨sub_nonneg.mpr h.1, sub_le_iff_le_add.mpr h.2⟩

theorem cell_cover (p : ℕ) (hp : 0 < p) :
    cell (shift p) ⊆ ⋃ j ∈ Finset.range p, block (shift 1) (shift j) := by
  induction p, hp using Nat.le_induction with
  | base =>
    rintro x ⟨h, hx⟩
    refine mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by decide), mem_block ?_ hx⟩
    simpa using h
  | succ p _ ih =>
    rintro x ⟨⟨h0, h⟩, hx⟩
    rcases le_total (x 0) (shift p) with hlo | hhi
    · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (ih (a := x) ⟨⟨h0, hlo⟩, hx⟩)
      exact mem_iUnion₂.mpr ⟨j, Finset.range_mono (Nat.le_succ _) hj, hj'⟩
    · refine mem_iUnion₂.mpr ⟨p, Finset.mem_range.mpr (Nat.lt_succ_self _),
        mem_block ⟨hhi, ?_⟩ hx⟩
      rwa [add_comm, ← shift_add, ← Nat.cast_succ]

variable {w : Hy (V 4 → E)} {p : Hy ℕ}

theorem heated_of_small (hp : Ev (0 < p)) (hc : Nat.cast p ≲[b] 1)
    (h : ∀ (j : Hy ℤ) (x : V 4), ‖sp x‖ < 3 / 4 →
      Hearth b s x (fun y => w (y + tx (shift j) 0)) a) :
    Heated b s (cell (shift p)) w a := by
  refine (Heated.biUnion (t := .range p) ?_ ?_ ?_).subset (.of_forall (fun {_} => compact_cell _))
    (hp.mono (cell_cover p))
  · exact hp.mono fun hp => ⟨0, Finset.mem_range.mpr hp⟩
  · simpa
  · intro j _
    refine heated_translate.mpr (heated_of_hearth (compact_cell _) (fun x hx => h j x ?_))
    exact (mem_closedBall_zero_iff.mp hx.2).trans_lt (by norm_num)

theorem jnorm_periodic {w : V 4 → E} {v : V 4} (L : E →ₗᵢ[ℝ] E)
    (hd : ContDiff ℝ s w) (h : ∀ x, w (x + v) = L (w x)) :
    Function.Periodic (jnorm s w) v := by
  intro x
  have he : (fun x => w (x + v)) = L ∘ w := funext h
  rw [← jnorm_comp_add_right, he]
  apply eq_of_forall_ge_iff
  intro r
  rw [jnorm_le_iff, jnorm_le_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [L.norm_iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast hi)]

variable {P : Hy ℝ}

theorem Heated.block (h : Heated b s (cell P) w a)
    (hd : Ev (ContDiff ℝ s w)) (he : Ev (Function.Periodic (jnorm s w) (tx P 0))) (n : Hy ℤ) :
    Heated b s (block P (n * P)) w a := by
  refine heated_translate.mpr (h.dom 1 ?_)
  filter_upwards [hd, he] with _ hd he x _
  refine ⟨hd.contDiffAt.comp x (contDiffAt_id.add contDiffAt_const), ?_⟩
  rw [jnorm_comp_add_right, one_mul,
    show tx (n * P) (0 : V 3) = n • tx P 0 by
      simpa only [smul_zero, Int.cast_smul_eq_zsmul] using tx_smul P (0 : V 3) (n : ℝ),
    he.zsmul n x]

theorem strip_cover {P : ℝ} (hp : shift 1 ≤ P) (l t : ℝ) :
    ∃ n : ℤ, (· + tx t 0) '' strip (Icc l (shift 1 + l)) ⊆
      block P (n * P) ∪ block P ((n + 1 : ℤ) * P) := by
  obtain ⟨n, hn⟩ := (existsUnique_sub_zsmul_mem_Ico
    ((shift_pos one_pos).trans_le hp) (l + t) 0).exists
  rw [zero_add, zsmul_eq_mul] at hn
  refine ⟨n, ?_⟩
  rw [Int.cast_add, Int.cast_one, add_comm (n : ℝ), add_mul, one_mul]
  rintro _ ⟨x, ⟨⟨hl, hr⟩, hx⟩, rfl⟩
  have h : sp (x + tx t 0) ∈ Ha.cube := by rwa [sp_add, sp_tx, add_zero]
  rcases le_total (x 0 + t) (P + n * P) with hlo | hhi
  · exact .inl (mem_block ⟨(sub_nonneg.mp hn.1).trans (add_le_add_left hl t), hlo⟩ h)
  · refine .inr (mem_block ⟨hhi, ?_⟩ h)
    show x 0 + t ≤ _
    calc
      _ ≤ shift 1 + (l + t) := by rw [← add_assoc]; exact add_le_add_left hr t
      _ ≤ _ := add_le_add hp (sub_le_iff_le_add.mp hn.2.le)

theorem Heated.hearth_anywhere (h : Heated b s (cell P) w a)
    (hd : Ev (ContDiff ℝ s w)) (he : Ev (Function.Periodic (jnorm s w) (tx P 0)))
    (hp : Ev (shift 1 ≤ P)) (t : Hy ℝ) {x : V 4} (hx : ‖sp x‖ < 1 / 2) :
    Hearth b s x (fun y => w (y + tx t 0)) a := by
  obtain ⟨l, hl, hr⟩ := exists_between (sub_lt_self (x 0) (shift_pos one_pos))
  obtain ⟨n, hn⟩ := ev_exists.mp (hp.mono fun hp => strip_cover hp l t)
  refine ⟨_, ?_, heated_translate.mp (((h.block hd he n).union
    (h.block hd he (n + 1))).subset ?_ hn)⟩
  · exact inter_mem ((continuous_apply 0).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds hr (sub_lt_iff_lt_add'.mp hl)))
      (continuous_sp.continuousAt.preimage_mem_nhds
        (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hx)))
  · exact Ev.of_forall fun {_} => (compact_strip isCompact_Icc).image
      (continuous_id.add continuous_const)

/-! ## Crossing through the chart -/

theorem le_inf (s : ℕ) : (s : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

variable {f : Hy (V 4 → E)} {u : Hy (Ground E)}

theorem sector_local (d : Bool) (j : Hy ℤ) (x : V 4) (hx : ‖sp x‖ < 3 / 4)
    (hf : Hearth b s (putAt d x) (recenter j f) a) :
    Hearth b s x (fun y => (sector d f).uncurry (y + tx (shift j) 0)) a := by
  have hh := hf.pull ((contDiff_putAt d).of_le (le_inf s)).contDiffAt
    ((contDiffAt_getAt (putAt_mem d x)).of_le (by simp)) (.of_forall (getAt_putAt d))
  have hc : ContDiff ℝ s (sleeveCut ∘ sp) :=
    (contDiff_sleeveCut.of_le (le_inf s)).comp contDiff_sp
  refine (hh.mask hc.contDiffAt).congr
    (continuous_sp.norm.continuousAt.eventually (gt_mem_nhds hx)) ?_
  apply Ev.of_forall
  intro _ y hy
  simp only [uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
  exact (congrFun (congrFun (sector_recenter d j f).symm (y 0)) (sp y)).trans
    (by rw [sector_wrap_free _ _ _ hy, tx_sp]; rfl)

theorem sleeve_local (d : Bool) (j : Hy ℤ) (x : V 4) (hx : x ≠ 0)
    (hu : ∀ y : V 4, ‖sp y‖ < 1 / 2 → Hearth b s y
      (fun z => u.uncurry (z + tx (shift j) 0)) a) :
    Hearth b s x (recenter j (sleeve d u)) a := by
  simp only [← sleeve_recenter]
  by_cases h : x ∈ zone d 0.15
  · obtain ⟨hp, hr⟩ := mem_zone.mp h
    have hy := hu (getAt d x) (((norm_le_rad _).trans hr).trans_lt (by norm_num))
    have hc := (contDiffAt_getAt hp).of_le (le_inf s)
    have hx' := (isOpen_port d).mem_nhds hp
    have hh := hy.pull hc ((contDiff_putAt d).of_le (by simp)).contDiffAt
      (eventually_mem_set.mpr hx' |>.mono fun _ => putAt_getAt)
    refine (hh.mask (((contDiff_sleeveCut.comp contDiff_sp).of_le
      (le_inf s)).contDiffAt.comp x hc)).congr hx' ?_
    apply Ev.of_forall
    intro _ y hy
    rw [sleeve_def, indicator_of_mem hy]
    change _ = sleeveCut (sp (getAt d y)) • u.uncurry (getAt d y + _)
    rw [uncurry_apply, uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
  · refine Hearth.zero.congr ((isOpen_diff_zone d _).mem_nhds ⟨hx, h⟩) ?_
    exact Ev.of_forall (fun hy => not_ne_iff.mp
      (fun hn => hy.2 (sleeve_support_mask d _ hn)))

/-! ## Transfer estimates

Use a common formulation for echoed and twisted fields: `L` describes
the period isometry, `χ` the appropriate chamber shape gauge. -/

def winds (L : E →ₗᵢ[ℝ] E) (p : ℕ) (u : Ground E) : Prop :=
  ∀ t x, u (t + shift p) x = L (u t x)

theorem winds_sector {p : ℕ} {L : E →ₗᵢ[ℝ] E} {f : V 4 → E}
    (hf : recenter p f = L ∘ f) (d : Bool) : winds L p (sector d f) := by
  intro t x
  rw [← congrFun (congrFun (sector_recenter d p f) t) x]
  rw [hf, sector_def, sector_def, Function.comp_apply, map_smul]

theorem winds.sleeve {p : ℕ} {L : E →ₗᵢ[ℝ] E} {u : Ground E} (hu : winds L p u)
    (d : Bool) : recenter p (sleeve d u) = L ∘ sleeve d u := by
  rw [← sleeve_recenter, sleeve_def, sleeve_def]
  funext x
  rw [Function.comp_apply]
  by_cases hx : x ∈ port d
  · rw [indicator_of_mem hx, indicator_of_mem hx, uncurry_apply, uncurry_apply, hu, map_smul]
  · simp [hx]

structure Glass (b : Budget) (p : Hy ℕ) (L : Hy (E →ₗᵢ[ℝ] E))
    (χ : Hy (ℕ → Gauge (Ground E))) : Prop where
  pos : Ev (0 < p)
  short : Nat.cast p ≲[b] 1
  valid (j : ℕ) : EvValid (χ j)
  rules : Ev (ShapeRules (winds L p) χ)
  cost : ShapeCost b.Bound (shift p) (winds L p) χ

variable {L : Hy (E →ₗᵢ[ℝ] E)} {χ : Hy (ℕ → Gauge (Ground E))}
variable {R : Hy ℝ → Hy ℝ → Prop}

theorem Glass.winds (h : Glass b p L χ) (hu : GBound R (χ s) u a) :
    Ev (winds L p u) :=
  filter_all _ => (¡h.rules).turn ¡hu.mem

theorem lower_shift {p : ℕ} (hp : 0 < p) : shift 1 ≤ shift p :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (Real.log_pos (by norm_num)).le

open Render

section

variable [FiniteDimensional ℝ E]

theorem Glass.sector_smooth (h : Glass b p L χ) (d : Bool)
    (hf : f ≲g[b, hLoc s] a) (he : Ev (recenter p f = L ∘ f)) (hd : Ev (IsCd s f)) :
    sector d f ≲g[b, χ s] a := by
  have ht := heated_of_small h.pos h.short (fun j x hx => sector_local d j x hx
    ((loc_iff_hearth hd).mp hf j _ (putAt_ne d x)))
  exact h.cost.of_jet ht.sqrt_heat (he.mono fun he => winds_sector he d)
    (.of_forall fun {_} => sector_per d f)
    (hd.mono fun hd _ _ _ => (IsCd.sector hd (le_inf _) d).contDiffAt)

theorem Glass.sleeve_smooth (h : Glass b p L χ) (d : Bool)
    (hu : u ≲g[b, χ s] a) (hd : Ev (ContDiff ℝ s u.uncurry)) :
    sleeve d u ≲g[b, hLoc s] a := by
  have he : Ev (Function.Periodic (jnorm s u.uncurry) (tx (shift p) 0)) := by
    filter_upwards [hd, h.winds hu] with _ hd he
    refine jnorm_periodic L hd (fun x => ?_)
    simp only [uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
    exact he ..
  have ht : Heated b s (cell (shift p)) u.uncurry a := by
    have hj := h.cost.jet hu (hd.mono fun hd _ _ _ => hd.contDiffAt)
    exact .of_le (hj.pow 2) (hd.mono fun hd =>
      ⟨⟨compact_cell _, fun _ _ => hd.contDiffAt⟩, (Real.sq_sqrt heat_nonneg).ge⟩)
  refine (loc_iff_hearth (hd.mono fun hd => IsCd.sleeve (le_inf _) d hd)).mpr
    (fun j x hx => sleeve_local d j x hx (fun y hy => ?_))
  exact ht.hearth_anywhere hd he (h.pos.mono lower_shift) _ hy

end
/-! ### Passage to nonsmooth inputs -/

theorem shape_closure {W : Ground E → Prop} {χ : ℕ → Gauge (Ground E)}
    (h : ShapeRules W χ) (hs : 3 ≤ s) (hv : (χ s).Valid)
    {u : Ground E} {r : ℝ} (hu : χ s u r) :
    u ∈ closure {v | χ s v (2 * r) ∧ ContDiff ℝ ∞ v.uncurry} := by
  rcases (hv.nonneg hu).eq_or_lt with rfl | hr
  · rw [mul_zero]
    refine subset_closure ⟨hu, ?_⟩
    rw [h.separated hu]
    exact contDiff_const
  obtain ⟨v, ht, hd⟩ := h.approx hs ⟨r, hu⟩
  have hb : ∀ᶠ n in atTop, χ s (v n) (2 * r) :=
    (ht r hr).mono fun n hn => by simpa only [sub_add_cancel, two_mul] using hv.add hn hu
  obtain ⟨y, -, hy⟩ := (h.compact hs).exists_mapClusterPt_of_frequently hb.frequently
  have e : y = u := by
    refine sub_eq_zero.mp (h.separated (hv.closed fun ε hε => ?_))
    exact ((h.compact hs).isClosed.preimage (continuous_id.sub continuous_const)
      ).mem_of_mapClusterPt hy (ht ε hε)
  exact isClosed_closure.mem_of_mapClusterPt (e ▸ hy)
    (hb.mono fun n hn => subset_closure ⟨hn, (hd n).2⟩)

theorem continuous_sector (d : Bool) : Continuous (sector (E := E) d) := by
  refine continuous_pi fun t => continuous_pi fun x => ?_
  simp only [sector_def]
  exact continuous_const.smul (continuous_apply _)

theorem continuous_sleeve (d : Bool) : Continuous (sleeve (E := E) d) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ port d
  · simp only [sleeve_def, indicator_of_mem hx, uncurry_apply]
    exact continuous_const.smul ((continuous_apply _).comp (continuous_apply _))
  · simp [sleeve_def, hx]
    exact continuous_const

section

variable [FiniteDimensional ℝ E] [GRel R b]

theorem Glass.sector [DilationAPI] (h : Glass b p L χ) (d : Bool) (hs : 8 ≤ s)
    (hf : GBound R (hLoc s) f a) (he : Ev (recenter p f = L ∘ f)) :
    GBound R (χ s) (sector d f) a := by
  obtain ⟨r, hf, hr⟩ := hf
  obtain ⟨C, hc⟩ := loc_closure (E := E) hs
  refine (closure_cost (h.valid s) (h.rules.mono fun hh _ => (hh.compact (by omega)).isClosed)
    (ev_const.mpr (continuous_sector d))
    (filter_all _ => hc p L.toContinuousLinearMap f r ¡hf ¡he) ?_).trans_rel hr
  intro g hg
  exact h.sector_smooth d ⟨_, hg.mono And.left, .mul_left (.const C) .rfl⟩
    (hg.mono fun hg => hg.2.1) (hg.mono fun hg => hg.2.2.of_le (le_inf _))

theorem Glass.sleeve (h : Glass b p L χ) (d : Bool) (hs : 8 ≤ s)
    (hu : GBound R (χ s) u a) :
    GBound R (hLoc s) (sleeve d u) a := by
  obtain ⟨r, hu, hr⟩ := hu
  have hc := hLoc_snug (E := E) ((by decide : 4 ≤ 8).trans hs)
  refine (closure_cost (ev_const.mpr hc.valid) (ev_const.mpr fun t => (hc.compact t).isClosed)
    (ev_const.mpr (continuous_sleeve d))
    (filter_all _ => shape_closure ¡h.rules (by omega) ¡(h.valid s) ¡hu) ?_).trans_rel hr
  intro v hv
  exact h.sleeve_smooth d ⟨_, hv.mono And.left, .mul_left (.const 2) .rfl⟩
    (hv.mono fun hv => hv.2.of_le (le_inf _))

end

/-! ## The two shapes -/

theorem purse (hp : Ev (0 < p)) (hc : Nat.cast p ≲[b] 1) : Purse b (shift p) := by
  have hs : 0 < shift 1 := shift_pos one_pos
  refine ⟨hp.mono fun hp => hs.trans_le (lower_shift hp), ?_, ?_⟩
  · simp only [shift, Int.cast_natCast]
    exact hc.mul_right (.const _)
  · have hlo : shift 1 ≲[b] shift p := .of_le (ev_const.mpr hs.le) (hp.mono lower_shift)
    simpa only [inv_mul_cancel₀ hs.ne'] using
      (Budget.Bound.const (shift 1)⁻¹).mul_left hlo

theorem glassR [FiniteDimensional ℝ E] [ShapeAPI]
    (hp : Ev (0 < p)) (hc : Nat.cast p ≲[b] 1) :
    Glass b p .id (shapeR (E := E) (shift p)) := by
  have he (p : ℕ) : winds (E := E) .id p = (fun u => Function.Periodic u (shift p)) :=
    funext fun _ => propext
      ⟨fun h t => funext (h t), fun h t => congrFun (h t)⟩
  refine ⟨hp, hc, fun _ => shapeR_evValid, ?_, ?_⟩
  · simp only [he]
    exact (purse hp hc).pos.mono shapeR_rules
  · simp only [he]
    exact (purse hp hc).cost

section

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

def turn (z : Circle) : E →ₗᵢ[ℝ] E where
  toFun x := (z : ℂ) • x
  map_add' _ _ := smul_add ..
  map_smul' _ _ := smul_comm ..
  norm_map' := Circle.norm_smul z

theorem glassC [FiniteDimensional ℝ E] [ShapeAPI]
    (hp : Ev (0 < p)) (hc : Nat.cast p ≲[b] 1) (z : Hy Circle) :
    Glass b p (turn z) (shape (E := E) (shift p) z) := by
  have he (p : ℕ) (z : Circle) : winds (E := E) (turn z) p = Twist (shift p) z :=
    funext fun _ => propext
      ⟨fun h t => funext (h t), fun h t => congrFun (h t)⟩
  have hf : Fund b (shift p) z := by
    refine ⟨purse hp hc, .of_forall (Circle.coe_ne_zero z), ?_, ?_⟩ <;>
      simp only [Circle.norm_coe] <;> exact .rfl
  refine ⟨hp, hc, fun _ => shape_evValid, ?_, ?_⟩
  · simp only [he]
    exact hf.rules
  · simp only [he]
    exact hf.cost

end

/-! ## Expressing twisted pairs as a single complex field -/

section

variable {ι : Type}

def zip : (Fin 2 → ι → ℝ) ≃ₗ[ℝ] (ι → ℂ) where
  toFun v i := ⟨v 0 i, v 1 i⟩
  invFun w j i := ![(w i).re, (w i).im] j
  left_inv v := by funext j i; fin_cases j <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by funext i; apply Complex.ext <;> simp

def stitch (f : Fin 2 → V 4 → ι → ℝ) (x : V 4) : ι → ℂ :=
  zip (fun j => f j x)

theorem stitch_injective : Function.Injective (stitch (ι := ι)) := by
  intro f g e
  funext j x
  exact congrFun (zip.injective (congrFun e x)) j

theorem stitch_twist [Fintype ι] {p : ℕ} {z : Circle} {f : Fin 2 → V 4 → ι → ℝ} :
    LoopTwist p z f ↔ recenter p (stitch f) = turn z ∘ stitch f := by
  have he : turn z ∘ stitch f = stitch (cscale z f) := by
    funext x i
    change (z : ℂ) * ⟨f 0 x i, f 1 x i⟩ =
      (⟨cscale z f 0 x i, cscale z f 1 x i⟩ : ℂ)
    apply Complex.ext <;> simp [cscale_apply, Fin.sum_univ_two, cscaleMat, sub_eq_add_neg, add_comm]
  rw [he]
  change _ ↔ stitch (fun j => scroll p (f j)) = _
  rw [stitch_injective.eq_iff]
  exact ⟨fun h => funext h, congrFun⟩

theorem stitch_sector (d : Bool) (f : Fin 2 → V 4 → ι → ℝ) :
    spin (fun j => sector d (f j)) = sector d (stitch f) := by
  funext t x
  change zip (fun j => sector d (f j) t x) = _
  simp only [sector_def, stitch, ← map_smul]
  rfl

theorem stitch_sleeve (d : Bool) (u : Ground (ι → ℂ)) :
    stitch (fun j => sleeve d (spin.symm u j)) = sleeve d u := by
  funext x
  by_cases hx : x ∈ port d
  · simp only [stitch, sleeve_def, indicator_of_mem hx]
    exact map_smul zip _ (zip.symm (u.uncurry _))
  · simp only [stitch, sleeve_def, indicator_of_notMem hx]
    exact map_zero zip

theorem stitch_gbound [Fintype ι] {f : Hy (Fin 2 → V 4 → ι → ℝ)} [GRel R b] :
    GBound R (hLoc s) (stitch f) a ↔ ∀ j : Fin 2, GBound R (hLoc s) (f j) a := by
  constructor
  · intro h j
    let M : (ι → ℂ) →L[ℝ] Fin 2 → ι → ℝ := zip.symm.toLinearMap.toContinuousLinearMap
    have he (v : Fin 2 → ι → ℝ) : M (zip v) = v := zip.symm_apply_apply v
    simpa only [stitch, he] using! ((h.loc_clm M).loc_clm (ContinuousLinearMap.proj j))
  · intro h
    exact (GBound.loc_pi (u := fun x j => f j x) h).loc_clm
      zip.toLinearMap.toContinuousLinearMap

end

public theorem makePane [DilationAPI] [ShapeAPI] : Pane where
  room_sector h hp hc hs d := by
    obtain ⟨he, -, hf⟩ := room_gbound.mp h
    exact (glassR hp hc).sector d hs hf (he.mono fun he => funext he)
  room_sleeve h hp hc hs d :=
    room_gbound.mpr ⟨((glassR hp hc).winds h).mono (fun hu => congrFun (hu.sleeve d)),
      .of_forall (fun {_} => subset_univ _), (glassR hp hc).sleeve d hs h⟩
  rooms_sector h hp hc hs d := by
    obtain ⟨he, -, hf⟩ := rooms_gbound.mp h
    simp only [stitch_sector]
    exact (glassC hp hc _).sector d hs (stitch_gbound.mpr hf) (he.mono stitch_twist.mp)
  rooms_sleeve h hp hc hs d := by
    refine rooms_gbound.mpr ⟨?_, .of_forall (fun _ => subset_univ _), stitch_gbound.mp ?_⟩
    · simp only [stitch_twist, stitch_sleeve]
      exact ((glassC hp hc _).winds h).mono fun hu => hu.sleeve d
    · simp only [stitch_sleeve]
      exact (glassC hp hc _).sleeve d hs h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Outward.Exact.Panes.makePane

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Panes
