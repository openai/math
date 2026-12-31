module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.BC
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryCausalDelayFinite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGFacePhysics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryRim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyGeoAngle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.ScopedNS

/-!
# No bulk shortcut

Delay, passage and averaging arguments for ADo.

* No bulk shortcut in MG: if there were, GH allows minimizing arrival time.
  But any violation under a local-closedness condition has to be interior
  as an arrival (`Wall.DelayAPI`, using physical second variation).
* For arms: we need a **uniform** span after the deadline with no violation.
  The arms needn't be GH. Instead there's local closedness of arrivals
  precisely where we'd have violations. We get this from a uniform
  fence-passage argument: for such a violation with a crossing,
  even the closure of the set of crossings can't touch the horizon.
  For then the signal has gone by an early point on the horizon
  (fence control), hence would get to the deadline corner with slack
  by strictness on the pre. This would already give a violation in the pre!
  Local closedness then enables descent from a violation by pulling
  the arrival point earlier (`DelayFiniteAPI`).
* Span taper opening at all regular angles: use strict spacelikeness;
  we can keep order convexity using an envelope.
* From no bulk shortcut to the null average inequality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section

section

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace Record.Index

open sph

lemma cyl_le {p q : cyl} : cylLE p q ↔ angle p.2 q.2 ≤ (q.1 : ℝ) - p.1 := Iff.rfl

lemma cyl_lt {p q : cyl} : cylLT p q ↔ angle p.2 q.2 < (q.1 : ℝ) - p.1 := Iff.rfl

lemma cyl_trans {p q r : cyl} (hp : cylLE p q) (hq : cylLE q r) : cylLE p r :=
  cyl_le.mpr <| (angle_triangle p.2 q.2 r.2).trans <|
    (add_le_add (cyl_le.mp hp) (cyl_le.mp hq)).trans_eq (by ring)

lemma angle_cont {T : Type*} [TopologicalSpace T] {f g : T → sph 2}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => angle (f z) (g z)) := by
  have h := continuous_angle.comp (hf.prodMk hg)
  exact h

lemma cyl_closed : IsClosed {z : cyl × cyl | cylLE z.1 z.2} := by
  simp only [cyl_le]
  exact isClosed_le (angle_cont continuous_fst.snd continuous_snd.snd)
    (continuous_snd.fst.sub continuous_fst.fst)

lemma cyl_open : IsOpen {z : cyl × cyl | cylLT z.1 z.2} := by
  simp only [cyl_lt]
  exact isOpen_lt (angle_cont continuous_fst.snd continuous_snd.snd)
    (continuous_snd.fst.sub continuous_fst.fst)

lemma cyl_vertical {s t : ℝ} {θ : sph 2} (h : s ≤ t) : cylLE (s, θ) (t, θ) :=
  cyl_le.mpr ((angle_self θ).trans_le (sub_nonneg.mpr h))

lemma cyl_refl (q : cyl) : cylLE q q := cyl_vertical le_rfl

variable {M : Mfd 4} {W : Wall M} {U : Set M}

def shortcutSet (W : Wall M) (U : Set M) (x : M) : Set cyl := {q | Record.hits W U x q}

section
variable {n : ℕ∞ω} (h : W.Good n U) {x y : M}
include h

lemma mem_shortcutSet_iff (hy : y ∈ W.face U) :
    W.mark y ∈ shortcutSet W U x ↔ W.h.Causal U x y := by
  refine ⟨?_, fun hc => ⟨_, hy, rfl, hc⟩⟩
  rintro ⟨z, hz, he, hc⟩
  exact h.injOn hz hy he ▸ hc

lemma around_violation (hy : y ∈ W.face U)
    (ho : ∀ᶠ z in 𝓝[W.face U] y, W.h.Causal U x z) :
    ∀ᶠ q in 𝓝 (W.mark y), q ∈ shortcutSet W U x := by
  let : Nonempty M := ⟨x⟩
  have hm : W.mark y ∈ W.dom U := ⟨_, hy, rfl⟩
  have hd := h.dom_open.eventually_mem hm
  have ht : Tendsto (W.param U) (𝓝 (W.mark y)) (𝓝[W.face U] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hd.mono fun _ hq => h.isParam.maps hq⟩
    simpa only [h.param_mark hy] using (h.isParam.cd.continuousOn.continuousAt hd).tendsto
  filter_upwards [ht.eventually ho, hd] with q hq hqd
  exact ⟨_, h.isParam.maps hqd, h.isParam.mark _ hqd, hq⟩

end

section

variable (h : W.Good 100 U) {x : M}
include h

lemma around_violation' [Wall.DelayFiniteAPI] (hx : x ∈ W.face U)
    {q : cyl} (hq : q ∈ shortcutSet W U x)
    (hn : ¬ cylLE (W.mark x) q)
    (hcl : ∀ᶠ p in 𝓝 q, p ∈ closure (shortcutSet W U x) → p ∈ shortcutSet W U x) :
    ∀ᶠ p in 𝓝 q, p ∈ shortcutSet W U x := by
  obtain ⟨y, hy, rfl, hc⟩ := hq
  have h' : W.Local 30 U := h.toLocal.of_le (by decide) (by decide)
  refine around_violation h hy (h'.open_shortcut₃₀ hx hy hc hn ?_)
  have ht := h.cd_mark.continuousOn
  filter_upwards [(ht _ hy).eventually hcl, self_mem_nhdsWithin] with z hz hzf hzc
  refine (mem_shortcutSet_iff h hzf).mp (hz ?_)
  have hm : MapsTo W.mark (W.face U ∩ W.h.future U {x}) (shortcutSet W U x) :=
    fun _ hw => ⟨_, hw.1, rfl, Lor.mem_future_singleton.mp hw.2⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp hzc
  exact mem_closure_of_tendsto ((ht _ hzf).mono inter_subset_left)
    (eventually_mem_nhdsWithin.mono fun _ hw => hm hw)

end

lemma earlier {q : cyl} {P : cyl → Prop} (h : ∀ᶠ p in 𝓝 q, P p) :
    ∃ t : ℝ, t < q.1 ∧ P (t, q.2) := by
  have ht : Tendsto (fun t : ℝ => (t, q.2)) (𝓝[<] q.1) (𝓝 q) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  exact (eventually_mem_nhdsWithin.and (ht.eventually h)).exists

end Record.Index

open Record Record.Index

/-- In any smooth reflecting development, causality at the wall is
precisely cylinder causality. In particular this holds for MG.
For a violating pair we minimize marked time in a compact diamond,
retaining a violation; the variation argument says this minimum
cannot be genuine. -/
public theorem Wall.Whole.causality [Wall.CausalAPI] [Wall.DelayAPI]
    {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M} (h : W.Whole U σ) :
    W.Causality U := by
  refine fun x hx y hy => ⟨fun hc => ?_, h.causal_of_cylLE hx hy⟩
  change cylLE (W.mark x) (W.mark y)
  by_contra hn
  have sx : {x} ⊆ U := singleton_subset_iff.mpr hx.1
  have sy : {y} ⊆ U := singleton_subset_iff.mpr hy.1
  let K := W.h.future U {x} ∩ W.h.past U {y}
  have hK : IsCompact K := h.gh.diamond isCompact_singleton sx isCompact_singleton sy
  have hs : K ⊆ U := inter_subset_left.trans Lor.future_subset
  let S := W.dom K ∩ {q | cylLE q (W.mark y)}
  have hS : IsCompact S := ((h.around.mono hs).compact_dom hK).inter_right
    (cyl_closed.preimage (continuous_id.prodMk continuous_const))
  have mem (q : cyl) (hq : q ∈ shortcutSet W U x) (hle : cylLE q (W.mark y)) : q ∈ S := by
    obtain ⟨z, hz, rfl, hcz⟩ := hq
    have hz' : z ∈ K :=
      ⟨Lor.mem_future_singleton.mpr hcz, Lor.mem_past_singleton.mpr (h.causal_of_cylLE hz hy hle)⟩
    exact ⟨⟨z, ⟨hz', hz.2⟩, rfl⟩, hle⟩
  have hne : S.Nonempty := ⟨_, mem _ ⟨_, hy, rfl, hc⟩ (cyl_refl _)⟩
  obtain ⟨_, ⟨⟨z, hz, rfl⟩, hle⟩, hmin⟩ :=
    hS.exists_isMinOn (f := fun q => (q.1 : ℝ)) hne continuous_fst.continuousOn
  have hv : ∀ᶠ q in 𝓝 (W.mark z), q ∈ shortcutSet W U x := by
    have hz' := Wall.face_mono hs hz
    refine around_violation h.toGood hz' (h.toGood.open_shortcut hx hz'
      (Lor.mem_future_singleton.mp hz.1.1) (fun he => hn (cyl_trans he hle)) ?_)
    filter_upwards [self_mem_nhdsWithin] with p hp hcl
    exact Lor.mem_future_singleton.mp (h.gh.relClosed_future isCompact_singleton sx
      ⟨hp.1, closure_mono inter_subset_right hcl⟩)
  obtain ⟨t, ht, hhit⟩ := earlier hv
  exact ht.not_ge (hmin (mem _ hhit (cyl_trans (cyl_vertical ht.le) hle)))

namespace Record.Index

open sph

variable {X : Universe} {r : Runaway X} {k : ℕ}

/-- Setup for ordinary (pre-deadline) causality and passage comparisons. -/
structure Context (r : Runaway X) (k : ℕ) : Prop where
  mg : X.MG
  order : 30 ≤ k
  features : r.Features k
  pi_mem (θ : sph 2) : (Real.pi,θ) ∈ X.dom

namespace Context

variable (h : Context r k)
include h

lemma cont : Continuous r.d := h.features.deadline_cd.continuous

lemma short (x y) (hne : x ≠ y) : r.d y < r.d x + angle x y := by
  have hk : 1 ≤ k := (le_trans (by decide) h.order)
  exact sub_lt_iff_lt_add'.mp (abs_lt.mp (Wall.spacelike_graph_lt
    (h.features.deadline_cd.of_le (by exact_mod_cast hk)) h.features.deadline_spacelike hne)).2

lemma cont_gap : Continuous (gap r.d) :=
  continuous_fst.sub (h.cont.comp continuous_snd)

lemma to_dom {q : cyl} (ht : 0 ≤ q.1) (hg : gap r.d q < 0) :
    q ∈ X.dom := by
  refine Wall.dom_mono (show X.future ⊆ X.U from Lor.future_subset) ?_
  rw [h.features.future_eq]
  exact ⟨ht, sub_neg.mp hg⟩

variable [Wall.CausalAPI]

lemma dom_pre {q : cyl} (hq : q ∈ X.dom) : gap r.d q < 0 := by
  obtain ⟨x, hx, rfl⟩ := hq
  let θ := (X.mark x).2
  rcases le_total 0 (X.mark x).1 with ht | ht
  · have hx' : x ∈ X.future :=
      ⟨_, mem_image_of_mem X.σ (sphere_mem_disk θ), h.mg.whole.causal_of_cylLE
        (h.mg.slice.boundary θ) hx (by rw [h.mg.slice.mark]; exact cyl_vertical ht)⟩
    have hm : X.mark x ∈ X.W.dom X.future := ⟨x, ⟨hx', hx.2⟩, rfl⟩
    rw [h.features.future_eq] at hm
    exact sub_neg.mpr hm.2
  · exact sub_neg.mpr (ht.trans_lt (h.features.deadline_positive θ))

lemma late (θ : sph 2) : Real.pi < r.d θ :=
  sub_neg.mp (h.dom_pre (h.pi_mem θ))

variable [Wall.DelayAPI] [Lor.PathCalc]

lemma ahead_corner {x : X.M} (hx : x ∈ X.face) {θ : sph 2} {q : cyl}
    (hq : X.mark (r.H.e (1, θ)) = q) (hg : gap r.d q = 0)
    (hc : X.h.Chron r.D x (r.H.e (1, θ))) :
    cylLT (X.mark x) q := by
  let : Nonempty X.M := ⟨x⟩
  have hw := h.features.full.wall
  have hf : r.H.e (1, θ) ∈ X.W.face r.D := by
    have : r.H.e (1, θ) ∈ r.cut := h.features.cylinder_end.end_eq ▸ mem_range_self θ
    exact this.1
  have hm : q ∈ X.W.dom r.D := ⟨_, hf, hq⟩
  have he : X.W.param r.D q = r.H.e (1, θ) := hq ▸ hw.param_mark hf
  have vp := hw.isParam
  have hv := hw.dom_open.eventually_mem hm
  have ht : Tendsto (X.W.param r.D) (𝓝 q) (𝓝[r.D] (r.H.e (1, θ))) := by
    rw [← he]
    exact tendsto_nhdsWithin_iff.mpr
      ⟨(vp.cd.continuousOn.continuousAt hv).tendsto, hv.mono fun _ hy => (vp.maps hy).1⟩
  have h30 : (30 : ℕ∞ω) ≤ k := by exact_mod_cast h.order
  have hch := ht.eventually (hw.eventually_chron_right h30 hc)
  have hqd := sub_eq_zero.mp hg
  have hpos : (0 : ℝ) < q.1 := (h.features.deadline_positive q.2).trans_eq hqd.symm
  obtain ⟨t, htq, hch, ht0⟩ := earlier
    (hch.and (continuous_fst.continuousAt.eventually (le_mem_nhds hpos)))
  obtain ⟨y, hy, hyr⟩ := h.to_dom (q := (t, q.2)) ht0 (sub_neg.mpr (htq.trans_eq hqd))
  have hy' : y ∈ X.W.face r.D := Wall.face_mono h.features.full.subset hy
  rw [← hyr, hw.param_mark hy'] at hch
  have hyc := h.features.full.past.causal (hch.causal hw.goodOn) hy.1
  have hle : cylLE (X.mark x) (t, q.2) := by
    rw [← hyr]
    exact (h.mg.whole.causality x hx y hy).mp hyc
  exact cyl_lt.mpr ((cyl_le.mp hle).trans_lt (sub_lt_sub_right htq _))

end Context

lemma closed_rim {M : Mfd 4} {W : Wall M} {U : Set M} {n : ℕ∞ω}
    (h : W.Basic n U) : IsClosed (closure U \ U) := by
  refine isClosed_of_closure_subset fun x hx =>
    ⟨closure_minimal sdiff_subset isClosed_closure hx, ?_⟩
  intro hu
  obtain ⟨y, ⟨hy, hy'⟩, hc, hh⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    ((h.cdNear.eventually hu).and (eventually_nhdsWithin_iff.mp (h.isOpen.mem _ hu)))).exists
  apply hy'
  apply hh
  exact isClosed_Ici.mem_of_frequently_of_tendsto
    ((mem_closure_iff_frequently.mp hy).mono fun _ => h.nonneg) hc.continuousAt.tendsto

/-! ### Fence passage -/

def sources (r : Runaway X) (δ : ℝ) : Set (cyl × X.M) :=
  {p | (0 : ℝ) ≤ p.1.1 ∧ gap r.d p.1 ≤ -δ ∧ p.2 ∈ X.face ∧ X.mark p.2 = p.1}

namespace Context

variable (h : Context r k)
include h

lemma sources_compact {δ : ℝ} (hδ : 0 < δ) : IsCompact (sources r δ) := by
  let : Nonempty X.M := ⟨X.σ 0⟩
  let P := {q : cyl | (0 : ℝ) ≤ q.1 ∧ gap r.d q ≤ -δ}
  obtain ⟨b, hb⟩ := isCompact_univ.bddAbove_image h.cont.continuousOn
  have hc : IsClosed P := (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le h.cont_gap continuous_const)
  have hp : IsCompact P := by
    refine (show IsCompact ((Icc 0 b) ×ˢ (univ : Set (sph 2))) from
      isCompact_Icc.prod isCompact_univ).of_isClosed_subset hc ?_
    rintro q ⟨hq, hg⟩
    exact ⟨⟨hq, (sub_nonpos.mp (hg.trans (neg_nonpos.mpr hδ.le))).trans (hb ⟨_, trivial, rfl⟩)⟩,
      trivial⟩
  have hd : P ⊆ X.dom := fun _ hq => h.to_dom hq.1 (hq.2.trans_lt (neg_neg_of_pos hδ))
  have hf := h.mg.isParam
  have he : sources r δ = (fun q => (q, X.W.param X.U q)) '' P := by
    ext ⟨q, x⟩
    constructor
    · rintro ⟨ht, hg, hx, hm⟩
      change X.mark x = q at hm
      subst q
      exact ⟨_, ⟨ht, hg⟩, Prod.ext rfl (h.mg.param_mark hx)⟩
    · rintro ⟨y, hy, hxy⟩
      rw [← hxy]
      exact ⟨hy.1, hy.2, hf.maps (hd hy), hf.mark _ (hd hy)⟩
  rw [he]
  exact hp.image_of_continuousOn (continuousOn_id.prodMk (hf.cd.continuousOn.mono hd))

end Context

def relation (X : Universe) : Set (X.M × X.M) :=
  {p | X.h.Causal X.U p.1 p.2}

/-- If we would have a cylinder violation, limiting passage
is confined to the predeadline development even though
the fence itself may touch its frontier. -/
def lock (r : Runaway X) (F : Set (cyl × X.M)) (δ ε : ℝ) : Prop :=
  ∀ {q x y}, (q, y) ∈ F → 0 ≤ gap r.d q → gap r.d q < ε →
    x ∈ X.face → gap r.d (X.mark x) ≤ -δ → ¬ cylLE (X.mark x) q →
    (x, y) ∈ closure (relation X) → y ∈ X.U

lemma Context.passage [Wall.CausalAPI] [Wall.DelayAPI] [Lor.PathCalc]
    (h : Context r k) {F : Set (cyl × X.M)}
    (hf : Fence r F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, lock r F δ ε := by
  let K := (sources r δ ×ˢ F) ∩ {z |
    0 ≤ gap r.d z.2.1 ∧
    ¬ cylLT z.1.1 z.2.1 ∧
    (z.1.2, z.2.2) ∈ closure (relation X) ∧
    z.2.2 ∈ closure X.U \ X.U}
  have hK : IsCompact K := by
    refine ((h.sources_compact hδ).prod hf.compact).inter_right ?_
    refine (isClosed_le continuous_const (h.cont_gap.comp continuous_snd.fst)).inter ?_
    refine (cyl_open.isClosed_compl.preimage
      (continuous_fst.fst.prodMk continuous_snd.fst)).inter ?_
    exact (isClosed_closure.preimage (continuous_fst.snd.prodMk continuous_snd.snd)).inter
      ((closed_rim h.mg.toBasic).preimage continuous_snd.snd)
  have hp : ∀ z ∈ K, 0 < gap r.d z.2.1 := by
    rintro ⟨⟨p, x⟩, q, y⟩ ⟨⟨⟨_, _, hx, he⟩, hy⟩, hg, hn, hxy, _, hu⟩
    change X.mark x = p at he
    subst p
    refine hg.lt_of_ne fun he => hn ?_
    obtain ⟨θ, t, ht, hq, hey⟩ := hf.limit hy he.symm hu
    change _ = y at hey
    subst y
    exact h.ahead_corner hx hq he.symm (h.features.strict x hx.1 t ht θ hxy)
  obtain ⟨ε, he, hem⟩ := hK.exists_forall_le'
    ((h.cont_gap.comp continuous_snd.fst).continuousOn) hp
  refine ⟨ε, he, ?_⟩
  intro q x y hy hg hg' hx hδ hn hxy
  by_contra hu
  have ha : q.1 - (X.mark x).1 < r.d q.2 :=
    (lt_of_not_ge (mt cyl_le.mpr hn)).trans ((angle_le_pi ..).trans_lt (h.late _))
  have hpos : (0 : ℝ) ≤ (X.mark x).1 := by linarith only [ha, sub_nonneg.mp hg]
  refine hg'.not_ge (hem ((X.mark x, x), q, y)
    ⟨⟨⟨hpos, hδ, hx, rfl⟩, hy⟩, hg, fun hq => hn (cyl_le.mpr (cyl_lt.mp hq).le), hxy, ?_, hu⟩)
  have hs : MapsTo Prod.snd (relation X) X.U := fun _ h => h.right_mem
  exact hs.closure continuous_snd hxy

/-! ### Tapering with control of cylinder causality -/

lemma envelope {f : sph 2 → ℝ} (hf : Continuous f) :
    ∃ g : sph 2 → ℝ, Continuous g ∧
      (∀ x y, g y ≤ g x + angle x y) ∧ g ≤ f ∧
      ∀ y, ∃ x, g y = f x + angle x y := by
  choose a _ ha using fun y : sph 2 =>
    isCompact_univ.exists_isMinOn univ_nonempty
      ((hf.add (angle_cont continuous_id (continuous_const (y := y)))).continuousOn)
  let g y := f (a y) + angle (a y) y
  have hg (y x : sph 2) : g y ≤ f x + angle x y := ha y (mem_univ x)
  have hl (x y : sph 2) : g y ≤ g x + angle x y :=
    (hg y (a x)).trans
      ((add_le_add le_rfl (angle_triangle (a x) x y)).trans_eq (add_assoc ..).symm)
  have hd (x y : sph 2) : dist (g x) (g y) ≤ angle x y := by
    rw [Real.dist_eq]
    rw [abs_sub_le_iff]
    constructor
    · rw [angle_comm]
      exact sub_le_iff_le_add'.mpr (hl y x)
    · exact sub_le_iff_le_add'.mpr (hl x y)
  refine ⟨g, continuous_iff_continuousAt.mpr (fun x => ?_), hl,
    fun y => by simpa only [angle_self, add_zero] using hg y y, fun y => ⟨a y, rfl⟩⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => hd y x) ?_
  simpa only [id_eq, angle_self] using
    (angle_cont continuous_id (continuous_const (y := x))).tendsto x

structure Soft (M : Mode) (r : Runaway X) (b : sph 2 → ℝ) : Prop extends Taper M r b where
  short : ∀ x y, r.d y + b y ≤ r.d x + b x + angle x y

variable {M : Mode}

lemma Context.taper (h : Context r k)
    {O : Set cyl} (ho : IsOpen O) (hc : ∀ θ, (M.smooth → θ ≠ r.scar) → r.cutMap θ ∈ O)
    {ε : ℝ} (he : 0 < ε) :
    ∃ b, Soft M r b ∧ (∀ θ, b θ ≤ ε) ∧ postDom r b ⊆ O := by
  -- Keep F nonempty; in smooth mode force zero taper at the scar.
  let p : cyl := if M.smooth then r.cutMap r.scar else (0, r.scar)
  let F := Oᶜ ∪ {p}
  let d θ := Metric.infDist (r.cutMap θ) F
  have hd (θ) (hn : M.smooth → θ ≠ r.scar) : 0 < d θ := by
    have hf : IsClosed F := ho.isClosed_compl.union isClosed_singleton
    refine (hf.notMem_iff_infDist_pos ⟨_, Or.inr rfl⟩).mp ?_
    rintro (hθ | hθ)
    · exact hθ (hc θ hn)
    · have e := mem_singleton_iff.mp hθ
      by_cases m : M.smooth
      · rw [show p = _ from ite_eq_left m] at e
        exact hn m (congrArg Prod.snd e)
      · rw [show p = _ from ite_eq_right m] at e
        exact (h.features.deadline_positive θ).ne' (congrArg Prod.fst e)
  have hd0 (m : M.smooth) : d r.scar = 0 :=
    Metric.infDist_zero_of_mem (Or.inr (mem_singleton_iff.mpr (ite_eq_left m).symm))
  let f θ := r.d θ + min (d θ) ε
  have hf : Continuous f :=
    h.cont.add (((Metric.continuous_infDist_pt F).comp
      (show Continuous r.cutMap from h.cont.prodMk continuous_id)).min continuous_const)
  obtain ⟨g, cg, lip, hg, hh⟩ := envelope hf
  let b θ := g θ - r.d θ
  have cb : Continuous b := cg.sub h.cont
  have eq (θ) : r.d θ + b θ = g θ := add_sub_cancel _ _
  have ub (θ) : b θ ≤ min (d θ) ε := sub_le_iff_le_add'.mpr (hg θ)
  have lb (θ) : 0 < b θ ∨ b θ = min (d θ) ε := by
    obtain ⟨x, hx⟩ := hh θ
    by_cases heq : x = θ
    · subst x
      right
      simp [b, hx, f, angle_self]
    · have hdx : r.d x ≤ f x :=
        le_add_of_nonneg_right (le_min Metric.infDist_nonneg he.le)
      exact Or.inl (sub_pos.mpr ((h.short x θ heq).trans_le
        ((add_le_add hdx le_rfl).trans_eq hx.symm)))
  have hp (θ) (hn : M.smooth → θ ≠ r.scar) : 0 < b θ := (lb θ).elim id fun hθ =>
    hθ.symm ▸ lt_min (hd θ hn) he
  have hz (m : M.smooth) : b r.scar = 0 := by
    have u := ub r.scar
    have l := lb r.scar
    rw [hd0 m, min_eq_left he.le] at u l
    exact l.resolve_left u.not_gt
  have hs (x y) : r.d y + b y ≤ r.d x + b x + angle x y := by
    rw [eq, eq]
    exact lip _ _
  refine ⟨b, ⟨⟨cb, hz, hp, (isOpen_lt continuous_const h.cont_gap).inter
    (isOpen_lt h.cont_gap (cb.comp continuous_snd)), ?_⟩, hs⟩,
    fun θ => (ub θ).trans (min_le_right ..), ?_⟩
  · let θ : sph 2 := pole (!side r.scar)
    have hθ := hp θ (by
      intro _ he
      have hside := (side_pole _).symm.trans (congrArg side he)
      cases hs : side r.scar <;> rw [hs] at hside <;> contradiction)
    refine ⟨(r.d θ + b θ / 2, θ), ?_⟩
    change 0 < r.d θ + b θ / 2 - r.d θ ∧ r.d θ + b θ / 2 - r.d θ < b θ
    rw [add_sub_cancel_left]
    exact ⟨half_pos hθ, half_lt_self hθ⟩
  · rintro q ⟨h0, hq⟩
    by_contra hn
    have hdist : dist (r.cutMap q.2) q = gap r.d q := by
      rw [dist_comm, Prod.dist_eq]
      change max (dist (q.1 : ℝ) _) (dist q.2 q.2) = _
      rw [dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact abs_of_nonneg h0
    exact hq.not_ge <| ((ub _).trans (min_le_left ..)).trans
      ((Metric.infDist_le_dist_of_mem (show q ∈ F from Or.inl hn)).trans_eq hdist)

variable {b : sph 2 → ℝ}

namespace Context

variable (h : Context r k)
include h

lemma after_pos {q : cyl} (hq : q ∈ postDom r b) : (0 : ℝ) < q.1 :=
  (h.features.deadline_positive q.2).trans_le (sub_nonneg.mp hq.1)

lemma in_span {q : cyl} (ht : (0 : ℝ) ≤ q.1) (hb : gap r.d q < b q.2) :
    q ∈ spanDom r b := by
  rcases lt_or_ge (gap r.d q) 0 with hn | hn
  · exact Or.inl (h.to_dom ht hn)
  · exact Or.inr ⟨hn, hb⟩

lemma open_span (hb : Taper M r b) : IsOpen (spanDom r b) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q (hq | hq)
  · exact mem_of_superset (h.mg.dom_open.mem_nhds hq) subset_union_left
  · filter_upwards [continuous_fst.continuousAt.eventually (le_mem_nhds (h.after_pos hq)),
      (isOpen_lt h.cont_gap (hb.continuous.comp continuous_snd)).mem_nhds hq.2]
      with _ ht hb using h.in_span ht hb

variable [Wall.CausalAPI]

lemma span_bound (hb : Taper M r b) {q : cyl} (hq : q ∈ spanDom r b) :
    gap r.d q < b q.2 := by
  rcases hq with hq | hq
  · refine (h.dom_pre hq).trans_le ?_
    by_cases he : M.smooth ∧ q.2 = r.scar
    · rw [he.2, hb.zero he.1]
    · exact (hb.positive _ (fun hm hθ => he ⟨hm, hθ⟩)).le
  · exact hq.2

lemma between (hb : Soft M r b) {p q z : cyl}
    (hp : p ∈ spanDom r b) (hq : q ∈ spanDom r b)
    (hpz : cylLE p z) (hzq : cylLE z q) :
    z ∈ spanDom r b := by
  rcases le_total (0 : ℝ) z.1 with ht | ht
  · have hq' : (q.1 : ℝ) < r.d q.2 + b q.2 :=
      sub_lt_iff_lt_add'.mp (h.span_bound hb.toTaper hq)
    refine h.in_span ht (sub_lt_iff_lt_add'.mpr ?_)
    exact lt_of_add_lt_add_right ((le_sub_iff_add_le'.mp (cyl_le.mp hzq)).trans_lt
      (hq'.trans_le (hb.short _ _)))
  · rcases hp with hp | hp
    · have hm := h.to_dom (q := (0, z.2)) le_rfl (sub_neg.mpr (h.features.deadline_positive _))
      exact Or.inl (h.mg.whole.dom_between hp hm hpz (cyl_vertical ht))
    · have hpz' : p.1 ≤ z.1 := sub_nonneg.mp ((angle_nonneg ..).trans (cyl_le.mp hpz))
      exact ((h.after_pos hp).not_ge (hpz'.trans ht)).elim

end Context

/-! ### Passage and descent in extensions -/

variable {W : Wall X.M} {U : Set X.M} {x : X.M}

lemma on_pre [Wall.CausalAPI] [Wall.DelayAPI] (h : Context r k)
    (hw : W.Good 100 U) (hx : x ∈ W.face U)
    (hs : X.U ⊆ U) (hp : W.h.PastSet U X.U)
    (hg : EqOn W.h.cone X.h.cone X.U)
    (ho : EqOn W.Ω X.Ω X.U) (hm : EqOn W.mark X.mark X.face)
    (q : cyl) (hq : q ∈ X.dom) (hh : q ∈ shortcutSet W U x) :
    cylLE (W.mark x) q := by
  obtain ⟨y, hy, hyq⟩ := hq
  have hy' : y ∈ W.face U := ⟨hs hy.1, (ho hy.1).trans hy.2⟩
  rw [← (hm hy).trans hyq] at hh
  have hc := (mem_shortcutSet_iff hw hy').mp hh
  have hx' := hp hc hy.1
  have hxf : x ∈ X.face := ⟨hx', (ho hx').symm.trans hx.2⟩
  rw [hm hxf, ← hyq]
  exact (h.mg.whole.causality _ hxf _ hy).mp ((hp.causal hc hy.1).change
    (fun z hz v => by rw [Lor.causal, Lor.causal, hg hz]; exact id))

lemma descend [Wall.DelayFiniteAPI] (h : Context r k) (hb : Taper M r b)
    (hw : W.Good 100 U) (hx : x ∈ W.face U)
    (hp : ∀ q ∈ X.dom, q ∈ shortcutSet W U x → cylLE (W.mark x) q)
    (hc : ∃ C, IsClosed C ∧ ∀ q ∈ postDom r b, ¬ cylLE (W.mark x) q →
      (q ∈ shortcutSet W U x ↔ q ∈ C))
    (q : cyl) (hq : q ∈ spanDom r b) (hh : q ∈ shortcutSet W U x) :
    cylLE (W.mark x) q := by
  rcases hq with hq | hq
  · exact hp q hq hh
  by_contra hn
  obtain ⟨C, cC, he⟩ := hc
  let V := {z | 0 < (z.1 : ℝ) ∧ gap r.d z < b z.2 ∧ ¬ cylLE (W.mark x) z}
  have hv : IsOpen V :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt h.cont_gap (hb.continuous.comp continuous_snd)).inter
        (cyl_closed.preimage (continuous_const.prodMk continuous_id)).isOpen_compl)
  let K := {z | 0 ≤ gap r.d z} ∩ C
  have cK : IsClosed K := (isClosed_le continuous_const h.cont_gap).inter cC
  have eq (z) (hz : z ∈ V) : z ∈ shortcutSet W U x ↔ z ∈ K := by
    constructor
    · intro hh
      have hg : 0 ≤ gap r.d z :=
        le_of_not_gt fun hn => hz.2.2 (hp z (h.to_dom hz.1.le hn) hh)
      exact ⟨hg, (he z ⟨hg, hz.2.1⟩ hz.2.2).mp hh⟩
    · exact fun hK => (he z ⟨hK.1, hz.2.1⟩ hz.2.2).mpr hK.2
  have hqK := (eq q ⟨h.after_pos hq, hq.2, hn⟩).mp hh
  let S := {t : ℝ | (t, q.2) ∈ K}
  have cS : IsClosed S := cK.preimage (continuous_id.prodMk continuous_const)
  have lb : BddBelow S := ⟨r.d q.2, fun _ ht => sub_nonneg.mp ht.1⟩
  obtain ⟨t, ht, hmin⟩ : ∃ t, IsLeast S t := ⟨_, cS.isLeast_csInf ⟨q.1, hqK⟩ lb⟩
  have htq := hmin hqK
  have hv' : (t, q.2) ∈ V :=
    ⟨(h.features.deadline_positive _).trans_le (sub_nonneg.mp ht.1),
      (sub_le_sub_right htq _).trans_lt hq.2,
      fun hz => hn (cyl_trans hz (cyl_vertical htq))⟩
  have hvn := hv.eventually_mem hv'
  have har : ∀ᶠ z in 𝓝 (t, q.2), z ∈ shortcutSet W U x := by
    refine around_violation' hw hx ((eq _ hv').mpr ht) hv'.2.2 (hvn.mono fun p hp hcl =>
      (eq _ hp).mpr ?_)
    exact cK.mem_of_frequently_of_tendsto
      (((mem_closure_iff_frequently.mp hcl).and_eventually (hv.eventually_mem hp)).mono
        fun _ hz => (eq _ hz.2).mp hz.1) tendsto_id
  obtain ⟨s, hs, hz, hh⟩ := earlier (hvn.and har)
  exact hs.not_ge (hmin ((eq _ hz).mp hh))

lemma via_fence [Wall.CausalAPI] (h : Context r k)
    {F G : Set (cyl × X.M)} {δ ε : ℝ} (hl : lock r F δ ε)
    (hb : ∀ θ, b θ ≤ ε)
    (hx : x ∈ X.face) (hm : W.mark x = X.mark x) (hg : gap r.d (X.mark x) ≤ -δ)
    (hc : IsCompact G) (hs : G ⊆ F)
    (he : ∀ q ∈ postDom r b, q ∈ shortcutSet W U x ↔ ∃ y, (q, y) ∈ G ∧ X.h.Causal X.U x y) :
    ∃ C, IsClosed C ∧ ∀ q ∈ postDom r b, ¬ cylLE (W.mark x) q →
      (q ∈ shortcutSet W U x ↔ q ∈ C) := by
  let K := G ∩ {z | (x, z.2) ∈ closure (relation X)}
  have hk : IsCompact K :=
    hc.inter_right (isClosed_closure.preimage (continuous_const.prodMk continuous_snd))
  refine ⟨_, (hk.image continuous_fst).isClosed, fun q hq hn => (he q hq).trans ?_⟩
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨(q, y), ⟨hy, subset_closure hxy⟩, rfl⟩
  · rintro ⟨⟨q, y⟩, ⟨hy, hxy⟩, rfl⟩
    have hu := hl (hs hy) hq.1 (hq.2.trans_le (hb _)) hx hg (hm ▸ hn) hxy
    exact ⟨y, hy, by
      by_contra hn
      exact mem_closure_iff_frequently.mp hxy (h.mg.whole.gh.eventually_not_causal hx.1 hu hn)⟩

/-! ### The barrier -/

lemma context (h : Setup M r) : ∃ k, Context r k := by
  obtain ⟨k, hk, hF⟩ := h.collapse
  exact ⟨k, h.mg, (show 30 ≤ price M.k by unfold price; omega).trans hk, hF,
    fun _ => h.full _ ⟨Real.pi_pos.le, le_rfl⟩⟩

variable [Wall.CausalAPI] [Wall.DelayAPI] [Wall.DelayFiniteAPI]

lemma barrier (h : Context r k)
    {F : Set (cyl × X.M)} {δ ε : ℝ} (hl : lock r F δ ε)
    (hb : Soft M r b) (he : ∀ θ, b θ ≤ ε) :
    Barrier M r b F δ where
  taper := hb.toTaper
  isOpen := h.open_span hb.toTaper
  delay {W U} hw x hx y hy hm hc := by
    refine descend h hb.toTaper hw.good hx
      (on_pre h hw.good hx hw.subset hw.past hw.cones hw.scale (fun _ _ => congrFun hw.mark _))
      ?_ _ hm ⟨_, hy, rfl, hc⟩
    rcases hw.reach x hx with ⟨_, hc, he⟩ | ⟨hx', hg, G, hc, hs, heq⟩
    · exact ⟨_, hc, fun q hq _ => he q hq⟩
    · exact via_fence h hl he hx' (congrFun hw.mark x) hg hc hs heq
  allows {W U} hw hd x hx y hy hc := by
    refine (hw.face_causal hx hy hc ?_).mono fun _ hz => hz.1
    intro z
    rw [hd]
    exact h.between hb (hd ▸ show _ ∈ W.dom U from ⟨_, hx, rfl⟩)
      (hd ▸ show _ ∈ W.dom U from ⟨_, hy, rfl⟩)

/-- BC and the barrier from the strict shortfall on the pre. -/
public theorem index [Lor.PathCalc] : IndexAPI where
  pre h := by
    obtain ⟨_, hc⟩ := context h
    exact ⟨fun _ => hc.dom_pre, fun _ => hc.to_dom⟩
  choose {_ M _ _ _} h hf hδ O ho hh := by
    obtain ⟨_, hc⟩ := context h
    obtain ⟨ε, he, hl⟩ := hc.passage hf hδ
    obtain ⟨b, hb, hbe, hbO⟩ := hc.taper (M := M) ho hh he
    exact ⟨_, barrier hc hl hb hbe, hbO⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.Index.index

end Record.Index
end

/-!
# Null averages via boundary causality

Test causality with a perturbation of a half-circle into a bulk collar,
as in the manuscript. A scalar Taylor remainder depending continuously
on parameters is convenient here. To avoid moving preferred frames,
pull back all the way to a three-dimensional strip (depth, time, arc parameter).
-/

namespace Record.Index
open Set Filter Wall
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-! ## Taylor remainder -/

def low (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  f 0 + z * iteratedDeriv 1 f 0 + z ^ 2 * iteratedDeriv 2 f 0 / 2

def high (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z = 0 then iteratedDeriv 3 f 0 / 6 else (f z - low f z) / z ^ 3

lemma low_high (f : ℝ → ℝ) (z : ℝ) :
    low f z + z ^ 3 * high f z = f z := by
  by_cases h : z = 0
  · simp [h, low]
  rw [high, ite_eq_right h]
  field_simp
  ring

lemma lagrange {f : ℝ → ℝ} {z : ℝ} (hf : ∀ y ∈ uIcc 0 z, ContDiffAt ℝ 3 f y) :
    ∃ y ∈ uIcc 0 z, high f z = iteratedDeriv 3 f y / 6 := by
  by_cases hz : z = 0
  · exact ⟨0, left_mem_uIcc, by simp [high, hz]⟩
  obtain ⟨y, hy, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) (Ne.symm hz)
    (fun x hx => (hf x hx).contDiffWithinAt)
  refine ⟨y, uIoo_subset_uIcc_self hy, ?_⟩
  have hlo : taylorWithinEval f 2 (uIcc 0 z) 0 z = low f z := by
    have eq (k : ℕ) (hk : (k : ℕ∞ω) ≤ 3) :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hz))
        ((hf _ left_mem_uIcc).of_le hk) left_mem_uIcc
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, eq 1 (by decide), eq 2 (by decide)]
    norm_num [low, Nat.factorial]
    ring
  rw [hlo, sub_zero] at h
  rw [high, ite_eq_right hz, h]
  norm_num [Nat.factorial]
  field_simp

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma partial_cd {n : ℕ∞ω} {f : P → ℝ → ℝ} {x : P × ℝ}
    (h : ContDiffAt ℝ (n + 1) (Function.uncurry f) x) :
    ContDiffAt ℝ n (Function.uncurry (fun p => deriv (f p))) x := by
  refine (ContDiffAt.fderiv_succ (f := fun y : P × ℝ => f y.1) ?_
    contDiffAt_snd).clm_apply contDiffAt_const
  exact h.comp (x, x.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma continuousAt_high {f : P → ℝ → ℝ} {p : P}
    (h : ContDiffAt ℝ 3 (Function.uncurry f) (p, 0)) :
    ContinuousAt (fun x : P × ℝ => high (f x.1) x.2) (p, 0) := by
  intro s hs
  change s ∈ 𝓝 (high (f p) 0) at hs
  rw [high, ite_eq_left rfl] at hs
  have ht : ContinuousAt (fun x : P × ℝ => iteratedDeriv 3 (f x.1) x.2 / 6) (p, 0) := by
    simp only [show 3 = 2 + 1 from rfl, show 2 = 1 + 1 from rfl, iteratedDeriv_succ]
    exact (partial_cd (n := 0) (partial_cd (partial_cd h))).continuousAt.div_const _
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp
    ((h.eventually (by decide)).and (ht hs))
  obtain ⟨a, b, h0, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  refine mem_nhds_prod_iff.mpr ⟨u, hu, _, isOpen_Ioo.mem_nhds h0, ?_⟩
  rintro ⟨q, z⟩ ⟨hq, hz⟩
  have all (y) (hy : y ∈ uIcc 0 z) :=
    huv (a := (q, y)) ⟨hq, hab (OrdConnected.uIcc_subset inferInstance h0 hz hy)⟩
  obtain ⟨y, hy, he⟩ := lagrange (z := z) (f := f q) (fun y hy =>
    (all y hy).1.comp y (contDiffAt_const.prodMk contDiffAt_id))
  show high (f q) z ∈ s
  rw [he]
  exact (all y hy).2

lemma iterated_bil {f : ℝ → Mat 3 3} {r : ℕ∞ω} (h : ContDiffAt ℝ r f 0)
    {k : ℕ} (hk : (k : ℕ∞ω) ≤ r) (v : V 3) :
    iteratedDeriv k (fun z => bil (f z) v v) 0 = bil (iteratedDeriv k f 0) v v := by
  let L : Mat 3 3 →ₗ[ℝ] ℝ := ⟨⟨fun A => bil A v v, by intros; exact add_bil ..⟩,
    by intros; exact smul_bil ..⟩
  change iteratedDeriv k (L.toContinuousLinearMap ∘ f) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  erw [L.toContinuousLinearMap.iteratedFDeriv_comp_left h hk]
  rfl

/-! ## Timelike paths

No need to decide which direction is future: either would contradict
boundary causality.
-/

lemma comparable [Lor.PathTheory] {M : Mfd 4} {g : Lor M} {U V : Set M}
    (hg : g.GoodOn U) (ho : IsOpen U) (hVU : V ⊆ U)
    {a b : ℝ} (hab : a ≤ b) {x : ℝ → M} {v : ℝ → SmoothBranching.V 4}
    (hx : MapsTo x (Icc a b) V)
    (hx' : ∀ s ∈ Icc a b, HasVelAt M x (v s) s)
    (hv : ContinuousOn (fun s => (⟨x s, v s⟩ : Tangent M)) (Icc a b))
    (hn : ∀ s ∈ Icc a b, bil (g.mat (x s)) (v s) (v s) < 0) :
    g.Causal V (x a) (x b) ∨ g.Causal V (x b) (x a) := by
  let K := (fun s => (⟨x s, v s⟩ : Tangent M)) '' Icc a b
  let T (g : Lor M) := {p : Tangent M | p.base ∈ U ∧ g.time p.base p.vec}
  have one : K ⊆ T g ∨ K ⊆ T g.reverse := by
    have hK : IsPreconnected K := isPreconnected_Icc.image _ hv
    refine hK.subset_or_subset (hg.isOpen_time ho) (hg.reverse.isOpen_time ho) ?_ ?_
    · rw [Set.disjoint_left]
      intro p hp hp'
      have h := hg.good _ hp.1
      exact h.not_time_neg (h.causal_of_time hp.2) hp'.2
    · rintro _ ⟨s, hs, rfl⟩
      have hu := hVU (hx hs)
      rcases (hg.good _ hu).time_or_neg (hn s hs) with h|h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
  have step {g : Lor M} (hg : g.GoodOn U) (h : K ⊆ T g) : g.Causal V (x a) (x b) := by
    refine Lor.CausalOn.causal (Lor.CausalOn.of_hasVelWithinAt ?_) hab hx
    intro s hs
    exact ⟨_, (hx' s hs).hasVelWithinAt,
      (hg.good _ (hVU (hx hs))).causal_of_time (h ⟨s, hs, rfl⟩).2⟩
  exact one.imp (step hg) (fun h => (step hg.reverse h).of_reverse)

variable {M : Mfd 4} {U : Set M} {W : Wall M} {C : Collar M}

lemma comparableWall [Lor.PathTheory] (hc : C.Valid W 8 U)
    {a b : ℝ} (hab : a ≤ b) {x : ℝ → FGStrip} {v : ℝ → V 4}
    (hx : MapsTo x (Icc a b) {p | p ∈ C.D ∧ (0 : ℝ) ≤ p.1})
    (hx' : ∀ s ∈ Icc a b, HasVelAt FGStrip x (v s) s)
    (hv : ContinuousOn (fun s => (⟨x s, v s⟩ : Tangent FGStrip)) (Icc a b))
    (hn : ∀ s ∈ Icc a b, bil ((C.h W).mat (x s)) (v s) (v s) < 0) :
    W.h.Causal U (C.e (x a)) (C.e (x b)) ∨ W.h.Causal U (C.e (x b)) (C.e (x a)) := by
  have h := comparable hc.regular.toGoodOn hc.regular.isOpen (fun _ h => h.1)
    hab hx hx' hv hn
  have step {p q} (hpq : (C.h W).Causal {p | p ∈ C.D ∧ (0 : ℝ) ≤ p.1} p q) :
      W.h.Causal U (C.e p) (C.e q) := by
    refine hpq.map (fun p hp => hc.maps p hp.1 hp.2) ?_ ?_
    · intro p hp
      exact (hc.cd.cdAt (hc.regular.isOpen.mem_nhds hp.1)).of_le (by decide)
    · intro p hp v hv
      exact (Cone.pull_causal _ (hc.det p hp.1)).mp
        ((Cone.scale_causal _ (pow_pos (hc.pos p hp.1) 2)).mp hv)
  exact h.imp step step

/-! ## Half-circle -/

open Real

local notation "I" => Icc (0 : ℝ) π

structure ArcData where
  t : ℝ
  θ : ℝ → sph 2
  cd : ∀ k, Cd line (sph 2) k θ
  unit : ∀ s, bil (sph.round (θ s)) (vel (sph 2) θ s) (vel (sph 2) θ s) = 1
  antipodal : (θ 0).1 ⬝ᵥ (θ π).1 = -1

namespace ArcData
open SmoothBranching.Extensions
variable (d : ArcData)

def q (u s : ℝ) : cyl := (u, d.θ s)

def c (s : ℝ) : cyl := d.q (d.t + s) s

lemma exists_data {c : ℝ → cyl} (h : Arc c) : ∃ d : ArcData, c = d.c := by
  obtain ⟨t, a, b, hab, hc⟩ := h
  let θ (s : ℝ) := (c s).2
  have eq : sph.incl ∘ θ = fun s => cos s • a.1 + sin s • b.1 :=
    funext fun s => (hc s).2
  have cd (k) : Cd line (sph 2) k θ := by
    rw [sph.cd_iff_incl, eq]
    exact (cd_iff_contDiff line (flat 3)).mpr
      ((contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const))
  refine ⟨⟨t, θ, cd, ?_, ?_⟩, funext fun s => Prod.ext (hc s).1 rfl⟩
  · intro s
    have hvel := hasVelAt_flat_iff.mp ((sph.hasJacAt_incl _).comp_hasVelAt s
      ((cd 1).cdAt.hasVelAt le_rfl))
    rw [eq] at hvel
    have hv := hvel.unique
      (((hasDerivAt_cos _).smul_const a.1).add ((hasDerivAt_sin _).smul_const b.1))
    have hba : b.1 ⬝ᵥ a.1 = 0 := (dotProduct_comm ..).trans hab
    rw [bil, sph.dot_round, hv]
    simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hab, hba, a.2, b.2]
    linear_combination sin_sq_add_cos_sq s
  · unfold θ
    simp [(hc _).2, a.2]

def v (w s : ℝ) : V 3 := tx w (vel (sph 2) d.θ s)

lemma tx2 (w : ℝ) (v : V 2) : tx w v = vprod 1 2 (fun _ => w, v) := by
  apply (vprod 1 2).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  ext i <;> fin_cases i <;> rfl

lemma tx3 (w : ℝ) (v : V 3) : tx w v = vprod 1 3 (fun _ => w, v) := by
  apply (vprod 1 3).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  ext i <;> fin_cases i <;> rfl

lemma vel_q {u : ℝ → ℝ} {w s : ℝ} (hu : HasDerivAt u w s) :
    HasVelAt cyl (fun s => d.q (u s) s) (d.v w s) s := by
  rw [v, tx2]
  exact (hasVelAt_line_iff.mpr hu).prodMk ((d.cd 1).cdAt.hasVelAt le_rfl)

lemma vel_c (s : ℝ) : HasVelAt cyl d.c (d.v 1 s) s :=
  d.vel_q ((hasDerivAt_id' s).const_add d.t)

lemma continuous_c : Continuous d.c :=
  continuous_iff_continuousAt.mpr fun s => (d.vel_c s).continuousAt

/-! Three-dimensional strip. -/

def link (x : V 3) : FGStrip := (x 0, d.q (x 1) (x 2))

lemma cd_link (k) : Cd (flat 3) FGStrip k d.link :=
  let h (i) : Cd (flat 3) line k (fun x => x i) :=
    (cd_iff_contDiff (flat 3) line).mpr (contDiff_apply ℝ ℝ i)
  (h 0).prodMk ((h 1).prodMk ((d.cd k).comp (h 2)))

lemma vel_link {s : ℝ} {z u : ℝ → ℝ} {a w : ℝ}
    (hz : HasDerivAt z a s) (hu : HasDerivAt u w s) :
    HasVelAt FGStrip (fun s => (z s, d.q (u s) s)) (tx a (d.v w s)) s := by
  rw [tx3]
  exact (hasVelAt_line_iff.mpr hz).prodMk (d.vel_q hu)

lemma jac_link (z u s a w : ℝ) :
    jac (flat 3) FGStrip d.link ![z,u,s] *ᵥ ![a,w,1] = tx a (d.v w s) := by
  let Z (t) := z + a * (t - s)
  let T (t) := u + w * (t - s)
  have lin (z a : ℝ) : HasDerivAt (fun t => z + a * (t - s)) a s := by
    simpa using ((((hasDerivAt_id' s).sub_const s).const_mul a).const_add z)
  have h : HasVelAt (flat 3) (fun t => ![Z t,T t,t]) ![a,w,1] s := by
    rw [hasVelAt_flat_iff, hasDerivAt_pi]
    intro i
    fin_cases i
    · exact lin z a
    · exact lin u w
    · exact hasDerivAt_id' s
  rw [show z = Z s by simp [Z], show u = T s by simp [T]]
  exact (((d.cd_link 1).cdAt.hasJacAt le_rfl).comp_hasVelAt s h).unique
    (d.vel_link (lin z a) (lin u w))

lemma tangent_link {I' : Set ℝ} {z u a w : ℝ → ℝ}
    (hz : ContinuousOn z I') (hu : ContinuousOn u I')
    (ha : ContinuousOn a I') (hw : ContinuousOn w I') :
    ContinuousOn (fun s => (⟨(z s, d.q (u s) s), tx (a s) (d.v (w s) s)⟩ : Tangent FGStrip))
      I' := by
  let X (s) : Tangent (flat 3) := ⟨![z s,u s,s], ![a s,w s,1]⟩
  have hX : ContinuousOn X I' := by
    intro s hs
    rw [ContinuousWithinAt, Tangent.tendsto_iff _ ((flat 3).mem (X s).base)]
    constructor
    · exact (continuousWithinAt_pi (s := I') (x := s) (f := fun s => ![z s,u s,s])).mpr (by
        intro i
        fin_cases i
        · exact hz s hs
        · exact hu s hs
        · exact continuousWithinAt_id)
    · have he : Tangent.coord (flat 3) ((flat 3).chart (X s).base) = Tangent.vec :=
        funext fun p => Tangent.coord_self p
      rw [he]
      exact (continuousWithinAt_pi (s := I') (x := s) (f := fun s => ![a s,w s,1])).mpr (by
        intro i
        fin_cases i
        · exact ha s hs
        · exact hw s hs
        · exact continuousWithinAt_const)
  have ht : Continuous (tangentMap (flat 3) FGStrip d.link) :=
    continuous_iff_continuousAt.mpr fun p => continuousAt_tangentMap (d.cd_link 1).cdAt
  refine (ht.comp_continuousOn hX).congr (fun s _ => ?_)
  simp only [Function.comp_apply, tangentMap, X, jac_link]
  rfl

/-! ## Energy scalar

Tangential norm as a function of depth, with parameters u, s, w (time,
arc parameter, time velocity).
-/

abbrev Params := ℝ × ℝ × ℝ

def E (C : Collar M) (W : Wall M) (p : Params) (z : ℝ) : ℝ :=
  bil (C.gamma W (d.q p.1 p.2.1) z) (d.v p.2.2 p.2.1) (d.v p.2.2 p.2.1)

lemma E_pull (p : Params) (z : ℝ) : d.E C W p z =
    bil ((flat 3).pullback FGStrip d.link (C.h W).mat ![z,p.1,p.2.1])
      ![0,p.2.2,1] ![0,p.2.2,1] := by
  rw [Mfd.bil_pullback, jac_link]
  exact bil_sliceMetric ..

def tail (C : Collar M) (W : Wall M) (p : Params) (z : ℝ) : ℝ :=
  high (d.E C W p) z

lemma continuous_tail (hc : C.Valid W 8 U) {p : Params} (hp : d.q p.1 p.2.1 ∈ C.base) :
    ContinuousAt (Function.uncurry (d.tail C W)) (p, 0) := by
  refine continuousAt_high (f := d.E C W) ?_
  let x₀ : Params × ℝ := (p, 0)
  let g := (flat 3).pullback FGStrip d.link (C.h W).mat
  let y (x : Params × ℝ) := ![x.2,x.1.1,x.1.2.1]
  let a (x : Params × ℝ) : V 3 := ![0,x.1.2.2,1]
  have ht : FGStrip.TensorAt 8 (C.h W).mat (d.link (y x₀)) :=
    hc.regular.smooth _ hp
  have hg : ContDiffAt ℝ 3 g (y x₀) :=
    (Mfd.tensorAt_flat_iff.mp (Mfd.TensorAt.pullback (M := flat 3)
      (f := d.link) ht (d.cd_link _).cdAt)).of_le (by decide)
  have hy : ContDiffAt ℝ 3 y x₀ := contDiffAt_pi.mpr (by
    intro i
    fin_cases i
    · exact contDiffAt_snd
    · exact contDiffAt_fst.fst
    · exact contDiffAt_fst.snd.fst)
  have ha : ContDiffAt ℝ 3 a x₀ := contDiffAt_pi.mpr (by
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact contDiffAt_fst.snd.snd
    · exact contDiffAt_const)
  rw [show Function.uncurry (d.E C W) = fun x => bil (g (y x)) (a x) (a x)
    from funext fun x => d.E_pull x.1 x.2]
  exact (hg.comp x₀ hy).bil ha ha

lemma split {g : Mat 4 4} (hs : g.IsSymm) (hg : ∀ i, g 0 i = if i = 0 then 1 else 0)
    (a : ℝ) (v : V 3) :
    bil g (tx a v) (tx a v) = a ^ 2 + bil (sliceMetric g) v v := by
  have hz (w : V 4) : bil g (tx a 0) w = a * w 0 := by
    rw [show tx a (0 : V 3) = a • tx 1 0 by rw [← tx_smul, mul_one, smul_zero],
      tx_single_zero, bil_smul_left, bil_single_left]
    simp [Matrix.mulVec, dotProduct, hg]
  rw [bil_sliceMetric, show tx a v = tx a 0 + tx 0 v by rw [← tx_add, add_zero, zero_add],
    bil_add_left, hz, bil_add_right, bil_comm hs (tx 0 v) (tx a 0), hz,
    Pi.add_apply, tx_zero, tx_zero]
  ring

lemma cyl_val (u s w : ℝ) :
    bil (cylMetric (d.q u s)) (d.v w s) (d.v w s) = 1 - w ^ 2 := by
  rw [v, bil_cylMetric, tx_zero, sp_tx, q, d.unit]
  ring

lemma two_val [HemAPI] (u s w : ℝ) :
    bil (gammaTwo (d.q u s)) (d.v w s) (d.v w s) = -(1 + w ^ 2) / 2 := by
  rw [HemAPI.gammaTwo_eq, sub_bil, smul_bil, cyl_val, bil, Matrix.single_mulVec, one_mul]
  change _ - _ ⬝ᵥ Pi.single 0 _ = _
  rw [dotProduct_single, v, tx_zero]
  ring

lemma norm_eq [FGAPI] [HemAPI] (h : W.Good 100 U) (hc : C.Valid W 8 U)
    {u s z : ℝ} (h0 : d.q u s ∈ C.base) (hz : (z, d.q u s) ∈ C.D) (a w : ℝ) :
    bil ((C.h W).mat (z, d.q u s)) (tx a (d.v w s)) (tx a (d.v w s)) =
      a ^ 2 + (1 - w ^ 2 - z ^ 2 * (1 + w ^ 2) / 2 + z ^ 3 * d.tail C W (u,s,w) z) := by
  have hx := hc.expansion h.toLocal (by decide) h0
  rw [split (hc.regular.good _ hz).isSymm (hc.gauss _ hz)]
  change a ^ 2 + d.E C W (u,s,w) z = _
  rw [← low_high (d.E C W (u,s,w)) z, tail]
  congr 2
  rw [low]
  unfold E
  dsimp only
  rw [hc.gamma_zero _ h0, d.cyl_val, iterated_bil hx.cd (by decide), iteratedDeriv_one]
  erw [hx.first]
  rw [zero_bil, iterated_bil hx.cd (by decide), hx.second, smul_bil, d.two_val]
  ring

def target (τ : Signal) (s : ℝ) : ℝ :=
  sin s ^ 3 * bil (τ (d.c s)) (vel cyl d.c s) (vel cyl d.c s)

def density (C : Collar M) (W : Wall M) (s : ℝ) : ℝ :=
  sin s ^ 3 * d.tail C W (d.t+s,s,1) 0

lemma density_eq [FGAPI] (h : W.Good 100 U) (hc : C.Valid W 8 U)
    {s : ℝ} (hs : d.c s ∈ C.base) : d.density C W s = d.target (W.stress U) s := by
  have hx := hc.expansion h.toLocal (by decide) hs
  rw [density, tail, high, ite_eq_left rfl, target, (d.vel_c s).vel]
  change _ * (iteratedDeriv 3 (fun z => bil (C.gamma W (d.c s) z) (d.v 1 s) (d.v 1 s)) 0 / 6) = _
  rw [iterated_bil hx.cd (by decide), hx.third, smul_bil, h.stressIn_eq hc.param hs]
  ring

lemma continuous_density (hc : C.Valid W 8 U) {s : ℝ} (hs : d.c s ∈ C.base) :
    ContinuousAt (d.density C W) s := by
  have ht : ContinuousAt (fun s => d.tail C W (d.t+s,s,1) 0) s :=
    (d.continuous_tail hc (p := (d.t+s,s,1)) hs).comp
      (f := fun s => ((d.t+s,s,1),0)) (by fun_prop)
  exact (continuous_sin.continuousAt.pow 3).mul ht

/-! ## Perturbation to cubic order -/

structure Fix where
  F : ℝ → ℝ
  f : ℝ → ℝ
  continuous_f : Continuous f
  deriv : ∀ s, HasDerivAt F (f s) s
  left : F 0 = 0
  right : F π < 0

lemma primitive {g : ℝ → ℝ} (hg : ContinuousOn g I) (hn : (∫ s in 0..π, g s) < 0) :
    ∃ r : Fix, ∀ s ∈ I, g s < 2 * r.f s := by
  let h (s : ℝ) := g (max 0 (min π s))
  have he : EqOn h g I := by
    intro s hs
    simp [h, min_eq_right hs.2, max_eq_right hs.1]
  have hc : Continuous h := hg.comp_continuous (by fun_prop) (fun s =>
    ⟨le_max_left .., max_le pi_pos.le (min_le_left ..)⟩)
  rw [← intervalIntegral.integral_congr (by rwa [uIcc_of_le pi_pos.le] : EqOn h g _)] at hn
  let H (s : ℝ) := ∫ t in 0..s, h t
  obtain ⟨a, ha, ha'⟩ := exists_between (div_pos
    (neg_pos.mpr (div_neg_of_neg_of_pos hn (by norm_num) : H π / 2 < 0)) pi_pos)
  refine ⟨⟨fun s => H s / 2 + a * s, fun s => h s / 2 + a, by fun_prop, ?_, ?_, ?_⟩, ?_⟩
  · intro s
    have hd : HasDerivAt H (h s) s :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter ..) hc.continuousAt
    simpa only [mul_one] using! (hd.div_const 2).add ((hasDerivAt_id' s).const_mul a)
  · simp [H]
  · linarith only [(lt_div_iff₀ pi_pos).mp ha']
  · intro s hs
    change g s < 2 * (h s / 2 + a)
    rw [he hs]
    linarith only [ha]

lemma Fix.continuous_F (r : Fix) : Continuous r.F :=
  continuous_iff_continuousAt.mpr fun s => (r.deriv s).continuousAt

variable (r : Fix)

def u (ε s : ℝ) :=
  d.t + s + ε^2 * (sin s * cos s) / 2 + ε^3 * r.F s

def b (ε s : ℝ) :=
  (cos s ^ 2 - sin s ^ 2) / 2 + ε * r.f s

def w (ε s : ℝ) := 1 + ε^2 * b r ε s

def z (ε s : ℝ) := ε * sin s

def curve (ε s : ℝ) : FGStrip := (z ε s, d.q (d.u r ε s) s)

def speed (ε s : ℝ) : V 4 := tx (ε * cos s) (d.v (w r ε s) s)

lemma curve_vel (ε s : ℝ) : HasVelAt FGStrip (d.curve r ε) (d.speed r ε s) s := by
  have hu := (((hasDerivAt_id' s).const_add d.t).add
    ((((hasDerivAt_sin s).mul (hasDerivAt_cos s)).const_mul (ε^2)).div_const 2)).add
      ((r.deriv s).const_mul (ε^3))
  refine d.vel_link ((hasDerivAt_sin s).const_mul ε) (hu.congr_deriv ?_)
  dsimp [w, b]
  ring

lemma continuous_u : Continuous (fun x : ℝ × ℝ => d.u r x.1 x.2) := by
  have := r.continuous_F
  unfold u
  fun_prop

lemma continuous_b : Continuous (fun x : ℝ × ℝ => b r x.1 x.2) := by
  have := r.continuous_f
  unfold b
  fun_prop

lemma continuous_w : Continuous (fun x : ℝ × ℝ => w r x.1 x.2) :=
  continuous_const.add ((continuous_fst.pow 2).mul (continuous_b r))

lemma curve_speed_continuous (ε : ℝ) :
    ContinuousOn (fun s => (⟨d.curve r ε s, d.speed r ε s⟩ : Tangent FGStrip)) I := by
  have h : Continuous (fun s : ℝ => (ε, s)) := continuous_const.prodMk continuous_id'
  exact d.tangent_link (continuous_const.mul continuous_sin).continuousOn
    ((d.continuous_u r).comp h).continuousOn (continuous_const.mul continuous_cos).continuousOn
    ((continuous_w r).comp h).continuousOn

def correction (ε s : ℝ) :=
  ε * (b r ε s ^ 2 + sin s ^ 2 * (b r ε s + ε ^ 2 * b r ε s ^ 2 / 2))

def remainder (C : Collar M) (W : Wall M) (ε s : ℝ) :=
  sin s ^ 3 * d.tail C W (d.u r ε s, s, w r ε s) (z ε s) -
    2 * r.f s - correction r ε s

lemma norm_curve [FGAPI] [HemAPI] (h : W.Good 100 U) (hc : C.Valid W 8 U)
    {ε s : ℝ} (h0 : (d.curve r ε s).2 ∈ C.base) (hz : d.curve r ε s ∈ C.D) :
    bil ((C.h W).mat (d.curve r ε s)) (d.speed r ε s) (d.speed r ε s) =
      ε ^ 3 * d.remainder r C W ε s := by
  unfold curve speed at *
  dsimp only at h0
  rw [d.norm_eq h hc h0 hz]
  unfold remainder correction z w
  have hb : b r ε s = (cos s ^ 2 - sin s ^ 2) / 2 + ε * r.f s := rfl
  linear_combination -2 * ε^2 * hb

lemma works_locally (hc : C.Valid W 8 U) {s : ℝ} (hs : d.c s ∈ C.base)
    (hn : d.density C W s < 2 * r.f s) :
    ∀ᶠ x in 𝓝 ((0 : ℝ), s),
      d.curve r x.1 x.2 ∈ C.D ∧ (d.curve r x.1 x.2).2 ∈ C.base ∧
      d.remainder r C W x.1 x.2 < 0 := by
  have hθ := (d.cd 1).continuous
  let k (x : ℝ × ℝ) : Params × ℝ :=
    ((d.u r x.1 x.2, x.2, w r x.1 x.2), z x.1 x.2)
  have hk0 : k (0,s) = ((d.t+s, s, 1), 0) := by simp [k, u, w, z]
  have hz : Continuous (fun x : ℝ × ℝ => z x.1 x.2) :=
    continuous_fst.mul (continuous_sin.comp continuous_snd)
  have hu := d.continuous_u r
  have hk : Continuous k := (hu.prodMk (continuous_snd.prodMk (continuous_w r))).prodMk hz
  have ht : ContinuousAt (Function.uncurry (d.tail C W)) (k (0,s)) :=
    hk0.symm ▸ d.continuous_tail hc (p := (d.t+s,s,1)) hs
  have hr : ContinuousAt (fun x : ℝ × ℝ => d.remainder r C W x.1 x.2) (0,s) := by
    unfold remainder
    have hp : ContinuousAt (fun x : ℝ × ℝ => sin x.2 ^ 3) (0,s) :=
      ((continuous_sin.comp continuous_snd).pow 3).continuousAt
    refine ((hp.mul (ht.comp hk.continuousAt)).sub ?_).sub ?_
    · exact (continuous_const.mul (r.continuous_f.comp continuous_snd)).continuousAt
    · have := continuous_b r
      unfold correction
      fun_prop
  have hn0 : d.remainder r C W 0 s < 0 := by
    simpa [remainder, u, w, z, correction, density] using hn
  have he : d.curve r 0 s = (0, d.c s) := by simp [curve, z, u, c]
  have hx : ContinuousAt (fun x : ℝ × ℝ => d.curve r x.1 x.2) (0,s) :=
    (hz.prodMk (hu.prodMk (hθ.comp continuous_snd))).continuousAt
  have ho := hc.regular.isOpen
  have hob : IsOpen C.base := ho.preimage (continuous_const.prodMk continuous_id')
  exact (hx.eventually (ho.eventually_mem (by dsimp only; rw [he]; exact hs))).and
    ((hx.snd.eventually (hob.eventually_mem (by dsimp only; rw [he]; exact hs))).and
      (hr.eventually (gt_mem_nhds hn0)))

variable [FGAPI] [HemAPI] [Lor.PathTheory]

lemma absurd_shortcut (h : W.Good 100 U) (hb : W.Causality U)
    (hc : C.Valid W 8 U) (hs : MapsTo d.c I C.base)
    (hn : ∀ s ∈ I, d.density C W s < 2 * r.f s) : False := by
  have he : ∀ᶠ ε in 𝓝 0, ∀ s ∈ I,
      d.curve r ε s ∈ C.D ∧ (d.curve r ε s).2 ∈ C.base ∧
      d.remainder r C W ε s < 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun s hI => d.works_locally r hc (hs hI) (hn s hI))
  have ht : ∀ᶠ ε in 𝓝 0, 0 < π + ε ^ 3 * r.F π :=
    (show Continuous (fun ε : ℝ => π + ε ^ 3 * r.F π) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using pi_pos))
  obtain ⟨ε, hε, he, ht⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))).and
    ((he.and ht).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < ε at hε
  have hm : MapsTo (d.curve r ε) I {p | p ∈ C.D ∧ (0 : ℝ) ≤ p.1} :=
    fun s hs => ⟨(he s hs).1, mul_nonneg hε.le
      (sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)⟩
  have comp := comparableWall hc pi_pos.le hm (fun s _ => d.curve_vel r ε s)
    (d.curve_speed_continuous r ε) (by
      intro s hs
      obtain ⟨hD,h0,hneg⟩ := he s hs
      rw [d.norm_curve r h hc h0 hD]
      exact mul_neg_of_pos_of_neg (pow_pos hε 3) hneg)
  have left : d.curve r ε 0 = (0, d.q d.t 0) := by simp [curve, u, z, r.left]
  have right : d.curve r ε π = (0, d.q (d.t + π + ε^3 * r.F π) π) := by simp [curve, u, z]
  have h0 := (he 0 (left_mem_Icc.mpr pi_pos.le)).1
  have hπ := (he π (right_mem_Icc.mpr pi_pos.le)).1
  rw [left] at comp h0
  rw [right] at comp hπ
  have step {p q} (hp : p ∈ C.base) (hq : q ∈ C.base)
      (hdot : p.2.1 ⬝ᵥ q.2.1 = -1) (hpq : W.h.Causal U (C.edge p) (C.edge q)) :
      π ≤ (q.1 : ℝ) - p.1 := by
    have hh := (hb _ (hc.param.maps hp) _ (hc.param.maps hq)).mp hpq
    rwa [hc.param.mark p hp, hc.param.mark q hq, hdot, arccos_neg_one] at hh
  rcases comp with comp|comp
  · have hbad := step h0 hπ d.antipodal comp
    simp only [ArcData.q] at hbad
    linarith only [hbad, mul_neg_of_pos_of_neg (pow_pos hε 3) r.right]
  · have hbad := step hπ h0 ((dotProduct_comm ..).trans d.antipodal) comp
    simp only [ArcData.q] at hbad
    linarith only [hbad, pi_pos, ht]

end ArcData

/-- Boundary causality implies nonnegative null averages. -/
public theorem average [FGAPI] [HemAPI] [Lor.PathTheory]
    (h : W.Good 100 U) (hb : W.Causality U) : Average (W.dom U) (W.stress U) := by
  intro c hc hm
  obtain ⟨d, rfl⟩ := ArcData.exists_data hc
  change ContinuousOn (d.target (W.stress U)) I ∧
    0 ≤ ∫ s in 0..π, d.target (W.stress U) s
  obtain ⟨x, _, _⟩ := hm (left_mem_Icc.mpr pi_pos.le)
  have : Nonempty M := ⟨x⟩
  obtain ⟨C, hc, _, _, hC⟩ := h.compact_collar (r := 8) (by decide) (by decide)
    (isCompact_Icc.image d.continuous_c) hm.image_subset
  have hs : MapsTo d.c I C.base := fun _ hI => hC ⟨_, hI, rfl⟩
  have hd : ContinuousOn (d.density C W) I :=
    fun _ hI => (d.continuous_density hc (hs hI)).continuousWithinAt
  have he : EqOn (d.target (W.stress U)) (d.density C W) I :=
    fun _ hI => (d.density_eq h hc (hs hI)).symm
  refine ⟨hd.congr he, ?_⟩
  rw [intervalIntegral.integral_congr (uIcc_of_le pi_pos.le ▸ he)]
  by_contra! hn
  obtain ⟨r, hr⟩ := ArcData.primitive hd hn
  exact d.absurd_shortcut r h hb hc hs hr

public theorem averageAPI [FGAPI] [HemAPI] [Lor.PathTheory] : AverageAPI :=
  ⟨average⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.Index.averageAPI

end Record.Index

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
