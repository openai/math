module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlabMajor
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeProbes
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.Level
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TestMass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous detectors for first exit

On a fixed solution domain, the estimates improve bootstrap bounds on any time
prefix to little-oh bounds there. Though the predicates used for these bounds
are external (often involving generic probes), we can do the entire
first-exit argument inside this configuration. We represent predicates by
scalar *detectors*, internal continuous functions of the terminal time of
a prefix, certifying that the big/little-oh predicate is equivalent to an
ordinary big/little-oh bound on this value.

`Detect P`: `P ε θ t`, with scale ε, Bool θ selecting little-oh rather than
big-oh, and terminal time t, admits such a certificate; and is preserved
on shorter prefixes. Supports finite conjunctions. `Detect.close`: tiny
initial cost and improvement at every positive terminal ⇒ tiny total cost.

Further lemmas:

* `Readable.bulk`: bulk L² test.
* `Readable.slices`: uniform-in-time slice L² test.
* `Readable.peak`: uniform norm on a prefix.

All three yield continuous detectors in the sense of `Detect`.
The L² tests are presented as probe estimates; use `Test.mass_iff`
to interpret them. For continuity of slice integrals, write them as
spatial integrals against an indicator; its spatial jump set due to
the moving wall is null. To monitor peak costs continuously, exploit
that the tube narrows.

`Readable.slabs_absorb` is a variant at fixed time in a slab-sup
slice norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped SmoothBranching.FilterAll

open SmoothBranching.Ultra Filter Set

variable {b : Drum}

/-! ## Scalar detectors -/

@[expose] public section

/-- Admits an internal continuous scalar detector of a family of bounds. -/
def Detector.Priced (P : Hy ℝ → Bool → b.Time → Prop) : Prop :=
  ∃ d : Hy (ℝ → ℝ), (∀ [UIdx], ContinuousOn d (Icc 0 b.top)) ∧
    ∀ (ε : Hy ℝ) (θ : Bool) (t : b.Time), P ε θ t ↔ d t.val ≲{θ} ε

/-- Detectable bootstrap test placed on time prefixes. -/
structure Detect (P : Hy ℝ → Bool → b.Time → Prop) : Prop where
  priced : Detector.Priced P
  restrict {ε : Hy ℝ} {θ : Bool} {s t : b.Time} :
    P ε θ t → s ≤ t → P ε θ s

variable {P Q : Hy ℝ → Bool → b.Time → Prop}

namespace Detector

lemma Priced.congr (h : Priced P) (e : ∀ ε θ t, P ε θ t ↔ Q ε θ t) : Priced Q :=
  (show P = Q from funext fun _ => funext fun _ => funext fun _ => propext (e _ _ _)) ▸ h

private theorem rel_both {x y a : Hy ℝ} {θ : Bool} :
    (x ≲{θ} a ∧ y ≲{θ} a) ↔ |x| + |y| ≲{θ} a := by
  refine ⟨fun ⟨hx, hy⟩ => Rel.add (GRel.abs hx) (GRel.abs hy), fun h => ⟨?_, ?_⟩⟩
  · refine Rel.pre (.of_abs_le (.of_forall ?_)) h
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _)
  · refine Rel.pre (.of_abs_le (.of_forall ?_)) h
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)

theorem Priced.and (hp : Priced P) (hq : Priced Q) :
    Priced (fun ε θ t => P ε θ t ∧ Q ε θ t) :=
  let ⟨d, hd, h⟩ := hp
  let ⟨d', hd', h'⟩ := hq
  ⟨fun t => |d t| + |d' t|, hd.abs.add hd'.abs,
    fun _ _ _ => (and_congr (h _ _ _) (h' _ _ _)).trans rel_both⟩

end Detector

namespace Detect

/-- Close a bootstrap via the intermediate value theorem applied to the detector. -/
theorem close (h : Detect P) {ε : Hy ℝ} (hε : Ev (0 < ε))
    (h0 : P ε true 0)
    (step : ∀ t : b.Time, (∀ [UIdx], 0 < t.val) → P ε false t → P ε true t) :
    P ε true b.last := by
  obtain ⟨d, hd, h⟩ := h.priced
  have hn : Ev (ε ≠ 0) := hε.mono fun h => h.ne'
  have h0 : d 0 ≺₀ ε := (h _ _ _).mp h0
  apply step _ b.pos
  apply (h _ _ _).mpr
  by_contra hu
  have hu : ε ≺ d b.top := hu
  let c : Hy Prop := |ε| ∈ Ioc |d 0| |d b.top|
  have hc : Ev c := filter_all i => ⟨¡((h0.strict hn).lt), (¡(hu.lt)).le⟩
  have hex [UIdx] : ∃ x ∈ Ioc 0 b.top, c → |d x| = |ε| := by
    by_cases h : c
    · obtain ⟨x, hx, e⟩ := intermediate_value_Ioc b.pos.le hd.abs h
      exact ⟨x, hx, fun _ => e⟩
    · exact ⟨b.top, ⟨b.pos, le_rfl⟩, fun h' => (h h').elim⟩
  let t : b.Time := ⟨hex.choose, ⟨hex.choose_spec.1.1.le, hex.choose_spec.1.2⟩⟩
  have ht : Ev (|d t.val| = |ε|) := filter_all i => hex.choose_spec.2 ¡hc

  have hs : d t.val ≺₀ ε := (h ε true t).mp <| step t hex.choose_spec.1.1
    ((h ε false t).mpr (Bound.of_abs_le (ht.mono fun e => e.le)))
  exact hs.strict hn (Bound.of_abs_le (ht.mono fun e => e.ge))

theorem congr (h : Detect P) (e : ∀ ε θ t, P ε θ t ↔ Q ε θ t) : Detect Q :=
  (show P = Q from funext fun _ => funext fun _ => funext fun _ => propext (e _ _ _)) ▸ h

section
variable {ε δ : Hy ℝ} {θ : Bool} {t : b.Time}

theorem weaken (h : Detect P) (hp : P ε θ t) (he : ε ≲ δ) : P δ θ t :=
  let ⟨_, _, h⟩ := h.priced
  (h _ _ _).mpr (((h _ _ _).mp hp).trans he)

theorem weaken_rel (h : Detect P) (hp : P ε false t) (he : ε ≲{θ} δ) : P δ θ t :=
  let ⟨_, _, h⟩ := h.priced
  (h _ _ _).mpr (Rel.pre ((h _ _ _).mp hp) he)

theorem bound (h : Detect P) (hp : P ε θ t) : P ε false t :=
  let ⟨_, _, h⟩ := h.priced
  (h _ _ _).mpr ((h _ _ _).mp hp).bound

theorem of_true (h : Detect P) (hp : P ε true t) : P ε θ t := by
  cases θ
  · exact h.bound hp
  · exact hp

end

theorem trivial : Detect (fun _ _ (_ : b.Time) => True) where
  priced := ⟨fun _ => 0, continuousOn_const, fun _ _ _ => iff_of_true True.intro .zero⟩
  restrict h _ := h

theorem and (hp : Detect P) (hq : Detect Q) : Detect (fun ε θ t => P ε θ t ∧ Q ε θ t) where
  priced := hp.priced.and hq.priced
  restrict h g := ⟨hp.restrict h.1 g, hq.restrict h.2 g⟩

variable {ι : Type*} {R : ι → Hy ℝ → Bool → b.Time → Prop}

theorem ball {s : Set ι} (hs : s.Finite) (h : ∀ i ∈ s, Detect (R i)) :
    Detect (fun ε θ t => ∀ i ∈ s, R i @ε θ t) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact trivial.congr fun _ _ _ => iff_of_true True.intro (fun _ he => he.elim)
  | @insert i s _ _ ih =>
    apply ((h i (.inl rfl)).and (ih fun j hj => h j (.inr hj))).congr
    exact fun ε θ t => (Set.forall_mem_insert (P := fun i => R i @ε θ t)).symm

theorem all [Finite ι] (h : ∀ i, Detect (R i)) :
    Detect (fun ε θ t => ∀ i, R i @ε θ t) :=
  (ball (s := univ) (Set.toFinite _) (fun i _ => h i)).congr
    fun _ _ _ => ⟨fun h i => h i True.intro, fun h i _ => h i⟩

theorem imp {q : Prop} (h : q → Detect P) :
    Detect (fun ε θ t => q → P @ε θ t) := by
  by_cases hq : q
  · exact (h hq).congr fun _ _ _ => ⟨fun hp _ => hp, fun hp => hp hq⟩
  · exact trivial.congr fun _ _ _ => iff_of_true True.intro (fun h => (hq h).elim)

end Detect

/-- Measure a family of tests with the scale expanded (or contracted)
by some fixed nonzero factor. -/
theorem Detect.mul {P : Hy ℝ → Bool → b.Time → Prop}
    (h : Detect P) {a : Hy ℝ} (ha : Ev (a ≠ 0)) :
    Detect (fun ε θ t => P (ε * a) θ t) where
  priced := by
    obtain ⟨d, hd, e⟩ := h.priced
    refine ⟨fun t => d t * a⁻¹, hd.mul continuousOn_const, fun ε θ t => (e _ _ _).trans ?_⟩
    constructor
    · intro g
      exact (g.mul_left (.refl _)).trans (.of_ev_eq
        (filter_all i => mul_inv_cancel_right₀ ¡ha ε))
    · intro g
      exact Rel.pre (.of_ev_eq (filter_all i => (inv_mul_cancel_right₀ ¡ha (d t.val)).symm))
        (g.mul_left (.refl _))
  restrict := h.restrict

end

open MeasureTheory

namespace Detector
open SmoothBranching.Extensions

/-! ## Supremum over a fixed compact parameter -/

variable {X : Type*} [TopologicalSpace X]

def costSup (K : Set X) (f : X → ℝ) : ℝ := sSup ((fun x => |f x|) '' K)

lemma continuousOn_costSup {I : Set ℝ} {K : Set X} (hk : IsCompact K)
    {f : ℝ → X → ℝ} (hf : ContinuousOn ↿f (I ×ˢ K)) :
    ContinuousOn (fun t => costSup K (f t)) I := by
  have := isCompact_iff_compactSpace.mp hk
  let g (t : I) (x : K) := |f t x|
  have hg : Continuous ↿g :=
    (hf.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun p : I × K => ⟨p.1.property, p.2.property⟩)).abs
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (isCompact_univ.continuous_sSup hg).congr fun t => ?_
  suffices g t '' univ = (fun x => |f t x|) '' K from congrArg sSup this
  exact Set.Subset.antisymm
    (image_subset_iff.mpr (fun x _ => mem_image_of_mem _ x.property))
    (image_subset_iff.mpr (fun x hx => ⟨⟨x, hx⟩, mem_univ _, rfl⟩))

lemma costSup_rel {K : Hy (Set X)} {f : Hy (X → ℝ)} {θ : Bool} {a : Hy ℝ}
    (hk : ∀ [UIdx], IsCompact K) (hf : ∀ [UIdx], ContinuousOn f K) :
    costSup K f ≲{θ} a ↔ ∀ x : Hy X, Ev (x ∈ K) → f x ≲{θ} a := by
  constructor
  · intro h x hx
    refine Rel.pre (.of_abs_le ?_) h
    exact filter_all i =>
      (le_csSup (hk.bddAbove_image hf.abs) (mem_image_of_mem _ ¡hx)).trans (le_abs_self _)
  · intro h
    by_cases hne : Ev K.Nonempty
    · have hex : Ev (∃ x ∈ K, costSup K f = |f x|) :=
        filter_all i => hk.exists_sSup_image_eq ¡hne hf.abs
      obtain ⟨x, hx⟩ := ev_exists.mp hex
      refine Rel.pre (.of_abs_le ?_) (h x hx.left)
      exact filter_all i => by rw [¡(hx.right), abs_abs]
    · refine Rel.pre (.of_ev_eq ?_) Rel.zero
      exact filter_all i => by simp [costSup, Set.not_nonempty_iff_eq_empty.mp ¡(ev_not.mpr hne)]

/-! ## Maximum over a prefix -/

/-- Maximum cost on the current prefix, computed as maximum on a fixed
compact parameter via `min`. -/
def pastCost (U : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  costSup (Icc 0 U) (fun s => f (min s t))

lemma min_mem {U s t : ℝ} (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) :
    min s t ∈ Icc 0 U :=
  ⟨le_min hs.1 ht.1, le_trans (min_le_left _ _) hs.2⟩

lemma continuousOn_past {U : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 U)) :
    ContinuousOn (pastCost U f) (Icc 0 U) :=
  continuousOn_costSup isCompact_Icc
    (hf.comp (continuous_snd.min continuous_fst).continuousOn fun _ h => min_mem h.2 h.1)

lemma past_rel {f : Hy (ℝ → ℝ)} {t : b.Time}
    (hf : ∀ [UIdx], ContinuousOn f (Icc 0 b.top)) {θ : Bool} {ε : Hy ℝ} :
    pastCost b.top f t.val ≲{θ} ε ↔ ∀ s : b.Time, s ≤ t → f s.val ≲{θ} ε := by
  have hg [UIdx] : ContinuousOn (fun s => f (min s t.val)) (Icc 0 b.top) :=
    hf.comp (continuous_id.min continuous_const).continuousOn fun _ h => min_mem h t.mem
  refine (costSup_rel (fun [_] => isCompact_Icc) hg).trans ?_
  constructor
  · intro h s hs
    change Ev (s.val ≤ t.val) at hs
    refine Rel.pre (.of_ev_eq ?_) (h s.val (.of_forall s.mem))
    exact filter_all i => congrArg f (min_eq_left ¡hs).symm
  · intro h s hs
    let u := b.clip (min s t.val)
    have he : Ev (u.val = min s t.val) :=
      filter_all i => b.clip_eq _ (min_mem ¡hs t.mem)
    have hu : u ≤ t :=
      Drum.Time.le_iff.mpr (filter_all i => (¡he).le.trans (min_le_right _ _))
    exact Rel.pre (.of_ev_eq (filter_all i => congrArg f (¡he).symm)) (h u hu)

lemma Priced.past {P : Hy ℝ → Bool → b.Time → Prop} (h : Priced P) :
    Detect (fun ε θ t => ∀ s ≤ t, P ε θ s) where
  priced :=
    let ⟨d, hd, h⟩ := h
    ⟨pastCost b.top d, continuousOn_past hd,
      fun _ _ _ => (forall_congr' fun _ => forall_congr' fun _ => h _ _ _).trans
        (past_rel hd).symm⟩
  restrict h g := fun _ hr => h _ (hr.trans g)

/-! ## Continuity of tube integrals -/

section

open Topology

variable {u : Tube} {T : ℝ} {f : V 4 → ℝ}

lemma bulk_cts (hf : Integrable f (u.bulk T)) :
    ContinuousOn (fun t => ∫ z, f z ∂u.bulk t) (Icc 0 T) :=
  (intervalIntegral.continuousOn_primitive_Icc (u.integrable_integral_slice hf)).congr
    fun _ ht => u.integral_bulk (hf.mono_measure (u.bulk_mono ht.2))

lemma shell_ev (t : ℝ) :
    ∀ᵐ y ∂(volume : Measure (V 3)), ∀ᶠ s in 𝓝 t, y ∈ u.shell s ↔ y ∈ u.shell t := by
  have hne : ∀ᵐ r ∂radialLaw 3, r ≠ 2 - u.b t := by
    rw [radialLaw]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_iff.mpr (by simp))
  have hr : ∀ᵐ y : V 3, rad y ≠ 2 - u.b t :=
    (Round.split (n := 3)).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hne)
  refine hr.mono fun y hy => ?_
  have hb : ContinuousAt (fun t => 2 - u.b t) t :=
    (continuous_const.sub u.continuous_b).continuousAt
  rcases lt_or_gt_of_ne hy with h | h
  · exact (hb.eventually (lt_mem_nhds h)).mono fun _ h' =>
      and_congr_right fun _ => iff_of_true (le_of_lt h') h.le
  · exact (hb.eventually (gt_mem_nhds h)).mono fun _ h' =>
      and_congr_right fun _ => iff_of_false (not_le_of_gt h') (not_le_of_gt h)

-- Include any fixed radial localization by an indicator; this part
-- does not vary in time in spatial coordinates.

lemma slice_cts (hu : u.Good T) (hf : ContinuousOn f (u.dom T))
    {S : Set ℝ} (hs : MeasurableSet S) :
    ContinuousOn (fun t => ∫ z, (x ⁻¹' S).indicator f z ∂u.slice t) (Icc 0 T) := by
  let g := (x ⁻¹' S).indicator f
  let F t := (u.shell t).indicator (g ∘ tx t)
  have e (t : ℝ) : ∫ z, g z ∂u.slice t = ∫ y, F t y :=
    (u.integral_slice g).trans (integral_indicator u.isCompact_shell.measurableSet).symm
  refine ContinuousOn.congr ?_ (fun t _ => e t)
  intro t ht
  obtain ⟨C, hC⟩ := u.isCompact_dom.exists_bound_of_continuousOn hf
  apply continuousWithinAt_of_dominated (bound := (u.shell 0).indicator (fun _ => |C|))
  · filter_upwards [self_mem_nhdsWithin] with s hs'
    have hi : Integrable g (u.slice s) :=
      (u.integrable_slice (hf.mono (u.face_subset hs'))).indicator
        (continuous_x.measurable hs)
    exact ((integrable_indicator_iff u.isCompact_shell.measurableSet).mpr
      (u.integrable_slice_iff.mp hi)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs'
    apply Eventually.of_forall
    intro y
    dsimp only [F]
    by_cases hy : y ∈ u.shell s
    · rw [indicator_of_mem hy, indicator_of_mem (hu.shell_anti hs'.1 hy)]
      exact (norm_indicator_le_norm_self ..).trans
        ((hC _ (u.tx_dom.mpr ⟨hs', hy⟩)).trans (le_abs_self _))
    · rw [indicator_of_notMem hy, norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  · exact (integrable_indicator_iff u.isCompact_shell.measurableSet).mpr
      (continuousOn_const.integrableOn_compact u.isCompact_shell)
  refine (shell_ev (u := u) t).mono fun y h => ?_
  by_cases hy : y ∈ u.shell t
  swap
  · exact continuousWithinAt_const.congr_of_eventuallyEq_of_mem
      ((h.filter_mono nhdsWithin_le_nhds).mono fun _ h' =>
        indicator_of_notMem (mt h'.mp hy) _) ht
  have hshell := (h.filter_mono (nhdsWithin_le_nhds (s := Icc 0 T))).mono fun _ h' => h'.mpr hy
  suffices hcg : ContinuousWithinAt (fun s => g (tx s y)) (Icc 0 T) t from
    hcg.congr_of_eventuallyEq_of_mem (hshell.mono fun _ h' => indicator_of_mem h' _) ht
  have e (s : ℝ) : tx s y ∈ x ⁻¹' S ↔ 2 - rad y ∈ S := by rw [mem_preimage, x_tx]
  by_cases hy' : 2 - rad y ∈ S
  swap
  · exact continuousWithinAt_const.congr_of_eventuallyEq_of_mem
      (.of_forall fun s => indicator_of_notMem (mt (e s).mp hy') _) ht
  have htend : Tendsto (fun s => tx s y) (𝓝[Icc 0 T] t) (𝓝[u.dom T] (tx t y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.tx continuous_const).continuousWithinAt,
      (Eventually.and self_mem_nhdsWithin hshell).mono fun _ => u.tx_dom.mpr⟩
  have hc : ContinuousWithinAt (fun s => f (tx s y)) (Icc 0 T) t :=
    (hf (tx t y) (u.tx_dom.mpr ⟨ht, hy⟩)).tendsto.comp htend
  exact hc.congr_of_eventuallyEq_of_mem
    (.of_forall fun s => indicator_of_mem ((e s).mpr hy') _) ht

end

/-! ## Peak (uniform norm)

The compact parameter for the prefix maximum is the full terminal domain:
replace the time of a point by `min` with the prefix time. This pulls back
the field continuously since the tube is narrowing. It preserves any
spatial radial localization. -/

variable {f : [UIdx] → b.zone.Loc → ℝ}

def back (t : ℝ) (z : V 4) : V 4 := tx (min (z 0) t) (sp z)

lemma back_x (t) (z) : x (back t z) = x z := x_tx _ _

lemma cts_back : Continuous (Function.uncurry back) :=
  have h0 : Continuous (fun z : V 4 => z 0) := continuous_apply _
  ((h0.comp continuous_snd).min continuous_fst).tx (continuous_sp.comp continuous_snd)

lemma back_mem [UIdx] {t : ℝ} (ht : t ∈ Icc 0 b.top) {z : V 4} (hz : z ∈ b.zone.set) :
    back t z ∈ b.zone.set := by
  rw [show b.zone.set = b.tube.dom b.top from rfl, Tube.mem_dom, back_x]
  exact ⟨min_mem hz.1 ht,
    (b.good.b_mono (min_le_left _ _)).trans hz.2.1, hz.2.2⟩

lemma priced_peak {S : Set ℝ} (hs : IsClosed S) (hf : ∀ [UIdx], Continuous f) :
    Priced fun ε θ (t : b.Time) => ∀ z : [UIdx] → b.zone.Loc,
      Ev (z.val 0 ≤ t.val ∧ x z.val ∈ S) → f z ≲{θ} ε := by
  let K : Hy (Set (V 4)) := b.zone.set ∩ x ⁻¹' S
  let g : Hy (ℝ → V 4 → ℝ) := fun t z => f (b.zone.loc (back t z))
  have hk [UIdx] : IsCompact K :=
    b.zone.compact.inter_right (hs.preimage continuous_x)
  have hg [UIdx] : ContinuousOn ↿g (Icc 0 b.top ×ˢ K) :=
    (hf.comp_continuousOn b.zone.continuousOn_loc).comp cts_back.continuousOn
      fun _ h => back_mem h.1 h.2.1
  refine ⟨fun t => costSup K (g t), continuousOn_costSup hk hg, ?_⟩
  intro ε θ t
  have hgt [UIdx] : ContinuousOn (g t.val) K :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hz => ⟨t.mem, hz⟩
  refine Iff.symm ((costSup_rel (fun [_] => hk) hgt).trans ?_)
  constructor
  · intro h z hz
    refine Rel.pre (.of_ev_eq ?_) (h z.val (filter_all i => ⟨z.property, (¡hz).2⟩))
    exact filter_all i => by
      dsimp only [g, back]
      rw [min_eq_left (¡hz).1, tx_sp, Zone.loc_val]
  · intro h z hz
    refine h (b.zone.loc (back t.val z)) ?_
    filter_upwards [hz] with i hzi
    let y : b.zone.Loc := ⟨_, back_mem t.mem hzi.1⟩
    rw [show b.zone.loc (back t.val z) = y from b.zone.loc_val y]
    exact ⟨min_le_right _ _, show x (back t.val z) ∈ S by rw [back_x]; exact hzi.2⟩

/-! ## L² tube tests, localized in x -/

variable {S : Set ℝ}

lemma probes_iff (μ : Test b.zone) (hs : MeasurableSet S) (hf : ∀ [UIdx], Continuous f)
    (ε : Hy ℝ) (θ : Bool) :
    √(∫ z, (x ⁻¹' S).indicator (fun z => f (b.zone.loc z) ^ 2) z ∂μ.m) ≲{θ} ε ↔
      ∀ᶠ p in μ.probes, Ev (x p.x.val ∈ S) → f p.x ≲{θ} ε * p.A := by
  have hm := continuous_x.measurable hs
  simp only [integral_indicator hm]
  exact ((μ.restrict (x ⁻¹' S)).mass_iff hf).trans (μ.probes_restrict_iff (.of_forall hm))

lemma bulk_atom (hs : MeasurableSet S) (hf : ∀ [UIdx], Continuous f) :
    Detect fun ε θ (t : b.Time) =>
      ∀ᶠ p in t.bulk.probes, Ev (x p.x.val ∈ S) → f p.x ≲{θ} ε * p.A where
  priced :=
    have hi [UIdx] := b.tube.integrable_bulk (T := b.top)
      ((hf.pow 2).comp_continuousOn b.zone.continuousOn_loc)
    ⟨_, (bulk_cts (hi.indicator (continuous_x.measurable hs))).sqrt,
      fun ε θ t => (probes_iff t.bulk hs hf ε θ).symm⟩
  restrict h g := h.filter_mono (Drum.Time.bulk_mono g)

lemma slice_atom (hs : MeasurableSet S) (hf : ∀ [UIdx], Continuous f) :
    Priced fun ε θ (t : b.Time) =>
      ∀ᶠ p in t.slice.probes, Ev (x p.x.val ∈ S) → f p.x ≲{θ} ε * p.A :=
  ⟨_, (slice_cts b.good ((hf.pow 2).comp_continuousOn b.zone.continuousOn_loc) hs).sqrt,
    fun ε θ t => (probes_iff t.slice hs hf ε θ).symm⟩

end Detector

/-!
## Reading a test pointwise

A small closure API. A readable pointwise bound is one built from finitely
many continuous scalar costs using conjunctions and radial localizations.
These will give detectable tests by quantification over bulk probes,
slice probes, or all points.
-/

@[expose] public section

variable {z : Zone}

/-- Pointwise bound built from continuous costs. -/
inductive Readable : (Bool → ([UIdx] → z.Loc) → Hy ℝ → Prop) → Prop
  | atom {f : [UIdx] → z.Loc → ℝ} (hf : ∀ [UIdx], Continuous f) {S : Set ℝ}
      (hs : IsClosed S) :
      Readable (fun θ y a => Ev (x y.val ∈ S) → f y ≲{θ} a)
  | and {P Q} : Readable P → Readable Q → Readable (fun θ y a => P θ @y @a ∧ Q θ @y @a)

namespace Readable

variable {P Q : Bool → ([UIdx] → z.Loc) → Hy ℝ → Prop}

theorem congr (h : Readable P) (e : ∀ θ y a, P θ y a ↔ Q θ y a) : Readable Q :=
  (show P = Q from funext fun _ => funext fun _ => funext fun _ => propext (e _ _ _)) ▸ h

theorem cts {f : [UIdx] → z.Loc → ℝ} (hf : ∀ [UIdx], Continuous f) :
    Readable (fun θ y a => f y ≲{θ} a) :=
  (atom hf isClosed_univ).congr fun _ _ _ =>
    ⟨fun h => h (.of_forall (mem_univ _)), fun h _ => h⟩

theorem jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Jet z E) :
    Readable (fun θ y a => ‖f y‖ ≲{θ} a) := by
  have hf [UIdx] : Continuous f.run :=
    (continuousOn_iff_continuous_domRestrict.mp f.continuousOn).congr fun y => f.out_val y
  exact cts hf.norm

theorem guard (h : Readable P) {S : Set ℝ} (hs : IsClosed S) :
    Readable (fun θ y a => Ev (x y.val ∈ S) → P θ y a) := by
  induction h with
  | atom hf ht =>
    exact (atom hf (hs.inter ht)).congr fun _ _ _ =>
      ⟨fun h s t => h (s.and t), fun h st => h st.left st.right⟩
  | and _ _ i j => exact (i.and j).congr fun _ _ _ => imp_and.symm

theorem div (h : Readable P) (w : [UIdx] → z.Loc → ℝ)
    (hw : ∀ [UIdx], Continuous w) (hp : ∀ [UIdx], ∀ y, w y ≠ 0) :
    Readable (fun θ y a => P θ y (a / w y)) := by
  induction h with
  | @atom f hf S hs =>
    apply (atom (hf.mul hw) hs).congr
    intro θ y a
    apply imp_congr_right
    intro _
    constructor
    · intro h
      simp only [div_eq_mul_inv]
      exact Rel.pre (.of_ev_eq (.of_forall (mul_inv_cancel_right₀ (hp y) (f y)).symm))
        (h.mul_left (.refl _))
    · intro h
      exact (h.mul_left (.refl _)).trans
        (.of_ev_eq (.of_forall (div_mul_cancel₀ a (hp y))))
  | and _ _ i j => exact i.and j

theorem trivial : Readable (z := z) (fun _ _ _ => True) :=
  (cts (f := fun _ => 0) continuous_const).congr fun _ _ _ => iff_of_true .zero True.intro

theorem ball {ι : Type*} {s : Set ι} {R : ι → Bool → ([UIdx] → z.Loc) → Hy ℝ → Prop}
    (hs : s.Finite) (h : ∀ i ∈ s, Readable (R i)) :
    Readable (fun θ y a => ∀ i ∈ s, R i θ @y @a) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact trivial.congr fun _ _ _ => iff_of_true True.intro (fun _ he => he.elim)
  | @insert i s _ _ ih =>
    apply ((h i (.inl rfl)).and (ih fun j hj => h j (.inr hj))).congr
    exact fun θ y a => (Set.forall_mem_insert (P := fun i => R i θ @y @a)).symm

theorem cap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Finite ι] (Z : ι → Jet z (V 4)) (k : ℕ) (f : Jet z E) :
    Readable fun θ y a => Jet.Cap Z y k θ f a :=
  ball (List.finite_length_le ι k) fun l _ => jet (Jet.Ds Z l f)

end Readable

namespace Readable

open Detector

variable {P : Bool → ([UIdx] → b.zone.Loc) → Hy ℝ → Prop}

theorem weighted (h : Readable P) (l : Level) :
    Readable fun θ y a => P θ y (a / l.weight (y.val 0)) := by
  apply h.div (fun y => l.weight (y.val 0))
  · exact continuous_iff_continuousAt.mpr fun y =>
      ((l.cd_weight y.property.1.1).continuousAt).comp (f := fun y : b.zone.Loc => y.val 0)
        (((continuous_apply _).comp continuous_subtype_val).continuousAt)
  · exact fun y => (l.weight_pos y.property.1.1).ne'

/-- Peak test. -/
theorem peak (h : Readable P) :
    Detect fun ε θ (t : b.Time) => ∀ y : [UIdx] → b.zone.Loc,
      Ev (y.val 0 ≤ t.val) → P θ y ε := by
  induction h with
  | atom hf hs =>
    exact {
      priced := (priced_peak hs hf).congr fun _ _ _ =>
        forall_congr' fun _ => ⟨fun h g i => h (g.and i), fun h gi => h gi.left gi.right⟩
      restrict := fun h g y hy =>
        h y (filter_all i => le_trans ¡hy ¡(Drum.Time.le_iff.mp g))
    }
  | and _ _ i j =>
    exact (i.and j).congr fun _ _ _ => by rw [← forall_and]; simp only [imp_and]

/-- Bulk L² test. -/
theorem bulk (h : Readable P) :
    Detect fun ε θ (t : b.Time) => ∀ᶠ p in t.bulk.probes, P θ p.x (ε * p.A) := by
  induction h with
  | atom hf hs => exact bulk_atom hs.measurableSet hf
  | and _ _ i j => exact (i.and j).congr fun _ _ _ => eventually_and.symm

private theorem slice (h : Readable P) :
    Priced fun ε θ (t : b.Time) => ∀ᶠ p in t.slice.probes, P θ p.x (ε * p.A) := by
  induction h with
  | atom hf hs => exact slice_atom hs.measurableSet hf
  | and _ _ i j => exact (i.and j).congr fun _ _ _ => eventually_and.symm

/-- Slice L² test on every slice of the prefix. -/
theorem slices (h : Readable P) :
    Detect fun ε θ (t : b.Time) => ∀ s ≤ t, ∀ᶠ p in s.slice.probes, P θ p.x (ε * p.A) :=
  h.slice.past

end Readable

end

/-! ## Absorption at a fixed prefix in a slab-sup slice norm

One application needs an ℓ²-in-slabs, sup-in-time, L²-in-space type test.
No first exit in this norm; we detect the cost at a single prefix so as to
prove an absorption lemma.
-/

namespace Detector

open SmoothBranching.Gauge Kerr.Gauge

lemma slabs_cost {P : Hy ℝ → Bool → b.Time → Prop} (h : Priced P) (t : b.Time) :
    ∃ c : Hy ℝ, ∀ (ε : Hy ℝ) (θ : Bool),
      (Often fun n A =>
        ∀ s : b.Time, Ev (s.val ∈ slab t.val n) → P (ε * A) θ s) ↔ c ≲{θ} ε := by
  obtain ⟨d, hd, price⟩ := h
  let g : Hy (ℕ → ℝ) := fun n => costSup (slab t.val n) d
  have hg : Ev ((L2 Measure.count).mem g) := by
    apply Ev.of_forall
    intro i
    have hi : Integrable (fun n => ‖g n‖ ^ 2) Measure.count := by
      rw [integrable_count_iff]
      apply summable_of_ne_finset_zero (s := Finset.range (current t.val + 1))
      intro n hn
      have ht : t.val < tick n :=
        (lt_tick_current_succ t.val).trans_le <| (tick_succ _).ge.trans
          (tick_mono (le_of_not_gt (mt Finset.mem_range.mpr hn)))
      have he : slab t.val n = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp (mt slab_nonempty.mp (not_le_of_gt ht))
      simp [g, he, costSup]
    exact ⟨_, ball.lof_integrable_sq hi⟩
  refine ⟨(L2 Measure.count).norm g, fun ε θ => ?_⟩
  refine Iff.trans ?_ (and_iff_right hg)
  rw [← EvValid.iff (.of_forall L_valid), gbound_major_two]
  have h (n : Hy ℕ) (a : Hy ℝ) :
      ‖g n‖ ≲{θ} a ↔ ∀ s : b.Time, Ev (s.val ∈ slab t.val n) → P a θ s := by
    have sub [UIdx] : slab t.val n ⊆ Icc 0 b.top := fun _ hx =>
      slab_subset (slab_mono t.mem.2 hx)
    refine (Iff.intro (Rel.pre (abs_same _).2) (Rel.pre (abs_same _).1)).trans ?_
    refine (costSup_rel (fun [_] => isCompact_Icc) (hd.mono sub)).trans ?_
    refine ⟨fun h s hs => (price _ _ _).mpr (h s.val hs), fun h s hs => ?_⟩
    have he : Ev ((b.clip s).val = s) := filter_all i => b.clip_eq _ (sub ¡hs)
    have hs' : Ev ((b.clip s).val ∈ slab t.val n) :=
      filter_all i => (¡he).symm ▸ ¡hs
    exact Rel.pre (.of_ev_eq (filter_all i => congrArg d (¡he).symm))
      ((price _ _ _).mp (h (b.clip s) hs'))
  exact ⟨fun p => p.mono fun _ _ => (h _ _).mpr, fun p => p.mono fun _ _ => (h _ _).mp⟩

end Detector

/-- Absorb at a fixed prefix. If an estimate improves a big-oh slab bound
to a little-oh one at any scale ≥ ε, then the little-oh ε bound holds. -/
public theorem Readable.slabs_absorb
    {P : Bool → ([UIdx] → b.zone.Loc) → Hy ℝ → Prop} (h : Readable P)
    (ε : Hy ℝ) (t : b.Time) :
    let H (δ : Hy ℝ) (θ : Bool) := Often fun n A =>
      ∀ s : b.Time, Ev (s.val ∈ slab t.val n) →
        ∀ᶠ p in s.slice.probes, P θ p.x (δ * A * p.A)
    (∀ δ : Hy ℝ, Ev (ε ≤ δ) → H δ false → H δ true) → H ε true := by
  intro H step
  obtain ⟨c, hc⟩ := Detector.slabs_cost h.slice t
  apply step ε (.of_forall le_rfl)
  apply (hc _ _).mpr
  by_contra hu
  have hu : ε ≺ c := hu
  have hle : Ev (ε ≤ |c|) := hu.lt.mono fun h => (le_abs_self _).trans h.le
  have hv := step |c| hle ((hc _ _).mpr (abs_same _).2)
  have hs : c ≺₀ c := ((hc _ _).mp hv).trans (abs_same _).1
  exact hs.strict hu.nz (.refl _)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
