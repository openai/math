module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Tab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelFoldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.VICoreOut
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalHearth
import Mathlib.Analysis.Calculus.Deriv.Slope
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Threshold
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.FaceOptic

/-!
# Timelike test directions and old tiles
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
noncomputable section

/-!
## Probing corners with timelike directions

We often have a closed tile defined locally by several weak time inequalities.
When active inequalities have nonzero differential of causal sign we can
simultaneously decide the truth of all the inequalities just to the timelike
left or right: they switch strictly even at null faces.
This lets us check pastness and identify the true outer boundary through
corners, including where *several* tiles have incoming and outgoing faces at
once. Doesn't require the tile to have interior or smooth corners.

Here is filter language so the arguments lift between coordinates and manifold
at the level of the whole tile.
-/

namespace SmoothBranching.Lor

open Matrix Filter Set
open scoped Topology

variable {M N : Mfd 4} {g : Lor M} {h : Lor N} {x : M} {U : Set M}

/-- Eventuality along every C¹ germ pointing to the timelike future. -/
def probe (g : Lor M) (x : M) : Filter M where
  sets := {U | ∀ (p : ℝ → M) (t : ℝ), p t = x → CdAt line M 1 p t →
    ∀ c : ℝ, 0 < c → g.time x (c • vel M p t) → ∀ᶠ s in 𝓝[>] t, p s ∈ U}
  univ_sets _ _ _ _ _ _ _ := Eventually.of_forall fun _ => mem_univ _
  sets_of_superset h k p t e d c cp v := (h p t e d c cp v).mono fun _ hx => k hx
  inter_sets h k p t e d c cp v := (h p t e d c cp v).and (k p t e d c cp v)

lemma probe_le_nhds : g.probe x ≤ 𝓝 x := by
  rintro U h p t rfl d c _ _
  exact d.continuousAt.continuousWithinAt h

lemma probe_map {F : M → N} (d : CdAt M N 1 F x)
    (time : ∀ v, g.time x v → h.time (F x) (jac M N F x *ᵥ v)) :
    Tendsto F (g.probe x) (h.probe (F x)) := by
  rintro V k p t rfl dp c cp v
  apply k (F ∘ p) t rfl (d.comp _ dp) c cp
  rw [vel_comp t d dp, ← mulVec_smul]
  exact time _ v

lemma probe_map_reverse {F : M → N} (d : CdAt M N 1 F x)
    (time : ∀ v, g.time x v → h.time (F x) (jac M N F x *ᵥ v)) :
    Tendsto F (g.reverse.probe x) (h.reverse.probe (F x)) :=
  probe_map d fun v hv => by
    change h.time (F x) (-_)
    rw [← mulVec_neg]
    exact time (-v) hv

lemma probe_gt {f : M → ℝ} (d : CdAt M line 1 f x)
    (pos : ∀ v, g.time x v → 0 < (jac M line f x *ᵥ v) 0) :
    ∀ᶠ y in g.probe x, f x < f y := by
  rintro p t rfl dp c cp v
  have der := hasVelAt_line_iff.mp
    ((d.hasJacAt le_rfl).comp_hasVelAt _ (dp.hasVelAt le_rfl))
  have hp := pos _ v
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left cp] at hp
  filter_upwards [(der.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually
    (eventually_gt_nhds hp), self_mem_nhdsWithin] with s hs st
  exact (slope_pos_iff_of_le (f := f ∘ p) (le_of_lt (show t < s from st))).mp hs

lemma probe_lt {f : M → ℝ} (d : CdAt M line 1 f x)
    (pos : ∀ v, g.time x v → 0 < (jac M line f x *ᵥ v) 0) :
    ∀ᶠ y in g.reverse.probe x, f y < f x := by
  rintro p t rfl dp c cp v
  have der := hasVelAt_line_iff.mp
    ((d.hasJacAt le_rfl).comp_hasVelAt _ (dp.hasVelAt le_rfl))
  have hp := pos (-_) v
  rw [mulVec_neg, Pi.neg_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul,
      ← mul_neg, mul_pos_iff_of_pos_left cp, neg_pos] at hp
  filter_upwards [(der.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually
    (eventually_lt_nhds hp), self_mem_nhdsWithin] with s hs st
  exact (slope_neg_iff_of_le (f := f ∘ p) (le_of_lt (show t < s from st))).mp hs

lemma TimelikeOn.probe {p : ℝ → M} {a b t : ℝ} (hp : g.TimelikeOn p (Icc a b))
    (ht : t ∈ Ico a b) :
    Tendsto p (𝓝[>] t) (g.probe (p t)) := by
  obtain ⟨q, hq, d, c, cp, v⟩ := hp.right t (Ico_subset_Icc_self ht)
  have le : 𝓝[>] t ≤ 𝓝[Icc a b ∩ Ici t] t :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT ht.2)
      fun s hs => ⟨⟨ht.1.trans hs.1.le, hs.2⟩, hs.1.le⟩)
  rw [hq.eq_of_nhdsWithin ⟨Ico_subset_Icc_self ht, le_refl t⟩]
  exact Tendsto.congr' (hq.symm.filter_mono le) (fun _ h => h q t rfl d c cp v)

/-- Choosing a small timelike step with any probe property. -/
lemma probe_exists_chron [PathTheory] (hg : g.GoodOn U) (hx : U ∈ 𝓝 x)
    {P : M → Prop} (h : ∀ᶠ y in g.probe x, P y) :
    ∃ y, g.Chron U x y ∧ P y := by
  obtain ⟨y, p, hp, m, rfl, _⟩ := (hg.frequent_chron hx).1.exists
  obtain ⟨t, ht, ht'⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    ((hp.probe ⟨le_rfl, zero_lt_one⟩).eventually h)).exists
  exact ⟨_, hp.chron_of_lt m ht.1 (Icc_subset_Icc le_rfl ht.2), ht'⟩

end SmoothBranching.Lor

/-!
## Incoming/outgoing calculus

A convenient gluing rule: at any point of a closed tile in spacetime we
have an incoming and outgoing flag. Timelike probes to the past (future)
leave the tile iff the incoming (outgoing) flag is raised.

Two tiles with compatible flags can combine. After combining, if there are
no incoming faces left, we get an actual past set; and identify its boundary
from the outgoing flags. This needs no global causality.
-/

namespace SmoothBranching.Lor
open Set Filter
open scoped Topology

variable {M : Mfd 4} {g : Lor M} {x y : M} {K L D : Set M} {i o i' o' : Prop}

/-- Local flags, typically at a point of K. -/
structure Flags (g : Lor M) (x : M) (K : Set M) (i o : Prop) : Prop where
  back : ∀ᶠ y in g.reverse.probe x, y ∈ K ↔ ¬ i
  forward : ∀ᶠ y in g.probe x, y ∈ K ↔ ¬ o

lemma Flags.congr (hk : g.Flags x K i o) (hl : K =ᶠ[𝓝 x] L) :
    g.Flags x L i o := by
  constructor
  · filter_upwards [hk.back, hl.filter_mono probe_le_nhds] with y hy e
      using (Iff.of_eq e.symm).trans hy
  · filter_upwards [hk.forward, hl.filter_mono probe_le_nhds] with y hy e
      using (Iff.of_eq e.symm).trans hy

lemma Flags.relabel (hk : g.Flags x K i o) (hi : i ↔ i') (ho : o ↔ o') :
    g.Flags x K i' o' := by
  rwa [← hi, ← ho]

lemma Flags.inter (hk : g.Flags x K i o) (hl : g.Flags x L i' o') :
    g.Flags x (K ∩ L) (i ∨ i') (o ∨ o') := by
  constructor
  · filter_upwards [hk.back, hl.back] with y h k
    rw [mem_inter_iff, h, k, not_or]
  · filter_upwards [hk.forward, hl.forward] with y h k
    rw [mem_inter_iff, h, k, not_or]

/-- Glue K (before) to L (after), with no condition on transversality
or non-existence of triple meetings. -/
lemma flags_union (ck : IsClosed K) (cl : IsClosed L) (hx : x ∈ K ∪ L)
    (hk : x ∈ K → g.Flags x K i (o ∨ x ∈ L))
    (hl : x ∈ L → g.Flags x L (i ∨ x ∈ K) o) :
    g.Flags x (K ∪ L) i o := by
  by_cases a : x ∈ K
  · by_cases b : x ∈ L
    · constructor
      · filter_upwards [(hk a).back, (hl b).back] with y h k
        simp only [mem_union, h, k, a, or_true, not_true_eq_false, or_false]
      · filter_upwards [(hk a).forward, (hl b).forward] with y h k
        simp only [mem_union, h, k, b, or_true, not_true_eq_false, false_or]
    · refine ((hk a).relabel Iff.rfl (or_iff_left b)).congr ?_
      filter_upwards [cl.isOpen_compl.mem_nhds b] with y h using propext (or_iff_left h).symm
  · refine ((hl (hx.resolve_left a)).relabel (or_iff_left a) Iff.rfl).congr ?_
    filter_upwards [ck.isOpen_compl.mem_nhds a] with y h using propext (or_iff_right h).symm

lemma flags_nhds (hk : K ∈ 𝓝 x) : g.Flags x K False False := by
  constructor <;> filter_upwards [probe_le_nhds hk] with y h using iff_of_true h not_false

/-- Active barrier. -/
def Switches (g : Lor M) (x : M) (f : M → ℝ) :=
  (∀ᶠ y in g.reverse.probe x, f y < f x) ∧
  (∀ᶠ y in g.probe x, f x < f y)

lemma switches_of_pos {f : M → ℝ} (d : CdAt M line 1 f x)
    (pos : ∀ v, g.time x v → 0 < (Matrix.mulVec (jac M line f x) v) 0) :
    g.Switches x f :=
  ⟨probe_lt d pos, probe_gt d pos⟩

lemma TemporalAt.switches {f : M → ℝ} (tf : g.TemporalAt f x)
    (hg : (g.cone x).Good) : g.Switches x f :=
  switches_of_pos tf.cdAt fun v hv =>
    tf.pos v (hg.causal_of_time hv) (hg.ne_zero hv)

lemma Switches.comp {N : Mfd 4} {h : Lor N} {f : N → ℝ} {e : M → N}
    (sf : h.Switches (e x) f) (d : CdAt M N 1 e x)
    (time : ∀ v, g.time x v → h.time (e x) (Matrix.mulVec (jac M N e x) v)) :
    g.Switches x (f ∘ e) :=
  ⟨(probe_map_reverse d time).eventually sf.1, (probe_map d time).eventually sf.2⟩

lemma flags_le {f : M → ℝ} {c : ℝ} (hx : f x ≤ c) (d : ContinuousAt f x)
    (pos : f x = c → g.Switches x f) :
    g.Flags x {y | f y ≤ c} False (f x = c) := by
  rcases hx.eq_or_lt with rfl | lt
  · constructor
    · filter_upwards [(pos rfl).1] with y h using iff_of_true h.le not_false
    · filter_upwards [(pos rfl).2] with y h using iff_of_false h.not_ge (fun h' => h' rfl)
  · rw [eq_false lt.ne]
    exact flags_nhds (d (Iic_mem_nhds lt))

lemma flags_ge {f : M → ℝ} {c : ℝ} (hx : c ≤ f x) (d : ContinuousAt f x)
    (pos : f x = c → g.Switches x f) :
    g.Flags x {y | c ≤ f y} (f x = c) False := by
  rcases hx.eq_or_lt with rfl | lt
  · constructor
    · filter_upwards [(pos rfl).1] with y h using iff_of_false h.not_ge (fun h' => h' rfl)
    · filter_upwards [(pos rfl).2] with y h using iff_of_true h.le not_false
  · rw [eq_false lt.ne']
    exact flags_nhds (d (Ici_mem_nhds lt))

lemma Flags.image {N : Mfd 4} {h : Lor N} {e : OpenPartialHomeomorph M N}
    (k : g.Flags x K i o) (hx : x ∈ e.source) (src : K ⊆ e.source)
    (d : CdAt N M 1 e.symm (e x))
    (time : ∀ v, h.time (e x) v → g.time x (Matrix.mulVec (jac N M e.symm (e x)) v)) :
    h.Flags (e x) (e '' K) i o := by
  have t : ∀ v, h.time (e x) v →
      g.time (e.symm (e x)) (Matrix.mulVec (jac N M e.symm (e x)) v) := by
    rwa [e.left_inv hx]
  have eq : ∀ᶠ y in 𝓝 (e x), y ∈ e '' K ↔ e.symm y ∈ K := by
    filter_upwards [e.open_target.mem_nhds (e.mapsTo hx)] with y hy
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [e.left_inv (src hq)]
    · exact fun hy' => ⟨_, hy', e.right_inv hy⟩
  constructor
  · have p := probe_map_reverse d t
    rw [e.left_inv hx] at p
    filter_upwards [p.eventually k.back, eq.filter_mono probe_le_nhds] with _ a b using b.trans a
  · have p := probe_map d t
    rw [e.left_inv hx] at p
    filter_upwards [p.eventually k.forward, eq.filter_mono probe_le_nhds] with _ a b using b.trans a

variable [PathTheory]

lemma Chron.exit_probe (hxy : g.Chron D x y) (hg : g.GoodOn D) (hk : IsClosed K)
    (hx : x ∈ K) (hy : y ∉ K) :
    ∃ z ∈ K, g.Causal (D ∩ K) x z ∧ g.Chron D z y ∧ K ∉ g.probe z := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := hxy
  have cp := hp.causalOn (fun _ ht => hg.good _ (m ht))
  have hc := hp.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hk
  rw [inter_comm] at hc
  by_contra n
  apply hy
  refine hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hx ?_ (right_mem_Icc.mpr zero_le_one)
  intro t ht h
  apply hp.probe ht
  by_contra f
  have s := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2.le
  refine n ⟨p t, h ⟨ht.1, le_rfl⟩, (cp.mono s).causal ht.1 (fun _ hs => ⟨m (s hs), h hs⟩),
    hp.chron_of_lt m ht.2 (Icc_subset_Icc ht.1 le_rfl), f⟩

lemma pastSet_of_probe [PushAPI] (hg : g.Regular 1 D) (hk : IsClosed K)
    (k : ∀ x ∈ D, x ∈ K → K ∈ g.reverse.probe x) :
    g.PastSet D K := by
  intro x y h hy
  apply hk.mem_of_frequently_of_tendsto _ tendsto_id
  refine (hg.toGoodOn.frequent_chron (hg.isOpen.mem_nhds h.left_mem)).2.mono ?_
  intro z hz
  by_contra n
  obtain ⟨w, hw, _, wz, f⟩ := (hg.pushUp.left hz h).reverse.exit_probe
    (PathTheory.good_reverse hg.toGoodOn) hk hy n
  exact f (k w wz.left_mem hw)

lemma PastSet.interior_of_chron (p : g.PastSet D K)
    (hg : g.GoodOn D) (ho : IsOpen D)
    (h : g.Chron D x y) (hy : y ∈ K) :
    x ∈ interior K := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h.eventually_left hg ho] with x hx using p (hx.causal hg) hy

lemma Flags.interior_iff (f : g.Flags x K i o)
    (p : g.PastSet D K) (hg : g.GoodOn D) (ho : IsOpen D) (hx : x ∈ D) :
    x ∈ interior K ↔ ¬ o := by
  constructor
  · intro h
    obtain ⟨y, _, h1, h2⟩ := probe_exists_chron hg (ho.mem_nhds hx)
      (f.forward.and (probe_le_nhds (mem_interior_iff_mem_nhds.mp h)))
    exact h1.mp h2
  · intro h
    obtain ⟨y, hxy, h1⟩ := probe_exists_chron hg (ho.mem_nhds hx) f.forward
    exact p.interior_of_chron hg ho hxy (h1.mpr h)

end SmoothBranching.Lor

/-!
## Transport on tiles

A footprint in a manifold, carried in by a single chart, with
pointwise positive multiples of the specified Lorentzian metric and
agreement of time orientation. Much like local conformal charts, but
not requiring any agreement beyond the closed tile.

This section also handles closedness, on the topology side of such
transports.
-/

namespace SmoothBranching.Lor

open Set Filter
open scoped Topology

variable {M : Mfd 4}

structure Portal (g : Lor M) (h : Lor (flat 4))
    (e : OpenPartialHomeomorph (V 4) M) (U : Set (V 4)) : Prop where
  source : U ⊆ e.source
  chart : IsChart M 1 e.symm
  scale : ∀ x ∈ U, ∃ a : ℝ, 0 < a ∧ (g.inChart e.symm).cone x = (h.cone x).scale a

namespace Portal

variable {g : Lor M} {h h' : Lor (flat 4)} {U K : Set (V 4)}
    {e : OpenPartialHomeomorph (V 4) M} (p : g.Portal h e U) {x y : V 4}
include p

lemma mono (s : K ⊆ U) : g.Portal h e K :=
  ⟨s.trans p.source, p.chart, fun x hx => p.scale x (s hx)⟩

lemma of_scale {r : ℝ} (rp : 0 < r) (k : ∀ x ∈ U, h.cone x = (h'.cone x).scale r) :
    g.Portal h' e U := by
  refine ⟨p.source, p.chart, fun x hx => ?_⟩
  obtain ⟨a, ap, eq⟩ := p.scale x hx
  exact ⟨a * r, mul_pos ap rp, by rw [eq, k _ hx, Cone.scale_scale]⟩

lemma time (hx : x ∈ U) {v : V 4} :
    (g.inChart e.symm).time x v ↔ h.time x v := by
  obtain ⟨_, _, eq⟩ := p.scale x hx
  unfold Lor.time
  rw [eq, Cone.scale_time]

lemma causal (hx : x ∈ U) {v : V 4} :
    (g.inChart e.symm).causal x v ↔ h.causal x v := by
  obtain ⟨_, ap, eq⟩ := p.scale x hx
  unfold Lor.causal
  rw [eq, Cone.scale_causal _ ap]

lemma target : e '' U ⊆ e.target := image_subset_iff.mpr fun _ hx => e.mapsTo (p.source hx)

lemma back : MapsTo e.symm (e '' U) U := by
  rintro _ ⟨x, hx, rfl⟩
  rwa [e.left_inv (p.source hx)]

lemma flags {i o : Prop} (hx : x ∈ U) (k : h.Flags x U i o) :
    g.Flags (e x) (e '' U) i o := by
  have j := g.isoEmb_chart₁ p.chart
  have m : e x ∈ e.symm.source := e.mapsTo (p.source hx)
  refine k.image (p.source hx) p.source (j.cdAt_one m) fun v hv => (p.time hx).mp ?_
  have q := (j.time_iff m).mpr hv
  rwa [e.left_inv (p.source hx)] at q

variable [PathTheory]

lemma causal_fwd (c : h.Causal U x y) :
    g.Causal (e '' U) (e x) (e y) :=
  Causal.of_inChart (e := e.symm)
    (c.change fun _ hx _ hv => (p.causal hx).mpr hv)
    p.chart p.source (mapsTo_image _ _)

lemma chron_fwd (c : h.Chron U x y) :
    g.Chron (e '' U) (e x) (e y) :=
  Chron.of_inChart (e := e.symm)
    (c.change fun _ hx _ hv => (p.time hx).mpr hv)
    p.chart p.source (mapsTo_image _ _)

lemma causal_back {x y} (c : g.Causal (e '' U) x y) :
    h.Causal U (e.symm x) (e.symm y) :=
  (c.inChart p.chart p.target p.back).change fun _ hx _ hv =>
    (p.causal hx).mp hv

lemma causal_iff (hx : x ∈ U) (hy : y ∈ U) :
    g.Causal (e '' U) (e x) (e y) ↔ h.Causal U x y := by
  refine ⟨fun h => ?_, p.causal_fwd⟩
  have h' := p.causal_back h
  rwa [e.left_inv (p.source hx), e.left_inv (p.source hy)] at h'

lemma temporal {f : V 4 → ℝ} (k : h.TemporalOn f U) :
    g.TemporalOn (f ∘ e.symm) (e '' U) := by
  intro x hx
  have t := k _ (p.back hx)
  refine (g.isoEmb_chart₁ p.chart).pull_temporalAt (p.target hx)
    ⟨t.cdAt, fun v hv => t.pos v ((p.causal (p.back hx)).mp hv)⟩

end Portal
end SmoothBranching.Lor

namespace SmoothBranching.Glue.Tab
open Set Lor

/-- Portal for a placement made in the physical metric. -/
lemma portal {X : Tab} {e : OpenPartialHomeomorph (V 4) X.N} {h : Lor (flat 4)} {U}
    (src : U ⊆ e.source) (chart : IsChart X.N 1 e.symm)
    (eq : EqOn (X.g.inChart e.symm).cone h.cone U) :
    X.h.Portal h e U := by
  refine ⟨src, chart, fun x hx => ?_⟩
  let a := if 0 < X.Ω (e x) then (X.Ω (e x) ^ 2)⁻¹ else 1
  have pos : 0 < a := by
    unfold a
    split
    · exact inv_pos.mpr (sq_pos_of_pos ‹_›)
    · exact one_pos
  have m : h.cone x = ((X.h.inChart e.symm).cone x).scale a := by
    refine (eq hx).symm.trans ?_
    change (X.g.cone (e x)).pull (jac (flat 4) X.N e x) = _
    rw [g_cone, Cone.pull_scale]
    rfl
  exact ⟨a⁻¹, inv_pos.mpr pos, by rw [m, Cone.scale_scale, inv_mul_cancel₀ pos.ne', Cone.scale_one]⟩

end SmoothBranching.Glue.Tab

namespace Extensions.OpenPartialHomeomorph
open _root_.OpenPartialHomeomorph.Set Filter

/-- Relative closedness suffices for closedness across an open partial homeomorphism,
if we know some closed container for the image stays in the target. -/
lemma closed_image_in {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : OpenPartialHomeomorph M N) {K : Set M} {L : Set N}
    (ck : IsClosed K) (src : K ⊆ e.source) (cl : IsClosed L) (tgt : L ⊆ e.target)
    (sub : e '' K ⊆ L) : IsClosed (e '' K) := by
  have eq : e '' K = L ∩ e.symm ⁻¹' K := by
    apply Set.Subset.antisymm
    · intro _ h
      refine ⟨sub h, ?_⟩
      obtain ⟨x, hx, rfl⟩ := h
      change e.symm (e x) ∈ K
      rwa [e.left_inv (src hx)]
    · exact fun _ h => ⟨_, h.2, e.right_inv (tgt h.1)⟩
  rw [eq]
  exact (e.continuousOn_invFun.mono tgt).preimage_isClosed_of_isClosed cl ck

end Extensions.OpenPartialHomeomorph

/-!
## Panel including its Cauchy horizon

As in World.Panel.Assemble, split the panel into three tiles (I, E and the
rounding). Here the E trim ends precisely at the horizon, and we need
evolution through and along that face. So instead of the local fills
of `Glue.Tile` (which test all causal sections), we use timelike flags to
include null faces naturally, then infer pastness after combining.
-/

namespace SmoothBranching.World.Panel

open Set Filter
open scoped Topology

structure Traffic (gi ge : Metric) (s : Trim) : Prop extends Wear gi ge s where
  continuous : ∀ p ∈ s.ann, ContinuousAt s.gap p
  horizon : ∀ p ∈ s.ann, s.gap p = 0 → (Lor.ofSlice ge).Switches p s.gap

namespace Traffic
variable [Lor.PathTheory] {gi ge : Metric} {s : Trim} (h : Traffic gi ge s) {q : V 4}
include h

lemma i_flags (hq : q ∈ iCoords) :
    (fabric gi ge).Flags q iCoords (tau q = 0) (radius q = 0) := by
  have good := h.good (i_core _ hq)
  have u := (h.i hq).switches good
  have r hr := (h.rim (i_core _ hq) hr).switches good
  have b := Lor.flags_ge (i_iff.mp hq).1 contDiff_tau.continuous.continuousAt (fun _ => u)
  have t := Lor.flags_le (i_iff.mp hq).2 contDiff_radius.continuous.continuousAt (fun h => r h)
  have f := b.inter t
  rw [or_false, false_or] at f
  rwa [show iCoords = _ from Set.ext fun _ => i_iff]

lemma e_flags (hq : switch q ∈ s.ann) :
    (fabric gi ge).Flags q (switch ⁻¹' s.ann) (radius q = 0)
      (time q = 0 ∨ s.gap (switch q) = 0) := by
  have good := h.good (core_of_switch hq)
  have u := (h.e hq).switches good
  have r hr := (h.rim (core_of_switch hq) hr).switches good
  have b := h.trim.extent.switch_bounds hq
  have t := Lor.flags_le b.1 contDiff_time.continuous.continuousAt (fun _ => u)
  have l := Lor.flags_ge b.2 contDiff_radius.continuous.continuousAt (fun h => r h)
  have wg (e : s.gap (switch q) = 0) : (fabric gi ge).Switches q (s.gap ∘ switch) := by
    refine (h.horizon _ hq e).comp
      (M := flat 4) (N := flat 4) (x := q) (e := switch) ((cd_switch q).of_le (by decide)) ?_
    intro v hv
    unfold Lor.time at hv
    rw [(h.agree_e hq).eq_of_nhds] at hv
    exact hv
  have g := Lor.flags_le (M := flat 4) (x := q) (f := s.gap ∘ switch) hq.2
    ((h.continuous _ hq).comp (continuous_switch.continuousAt)) wg
  have eq : switch ⁻¹' s.ann = ({y | time y ≤ 0} ∩ {y | 0 ≤ radius y}) ∩
      {y | (s.gap ∘ switch) y ≤ 0} := by
    ext y
    constructor
    · exact fun hy => ⟨h.trim.extent.switch_bounds hy, hy.2⟩
    · rintro ⟨⟨yt, yr⟩, yg⟩
      have hu : rad (sp (switch y)) ≤ stop :=
        (sub_nonpos.mp (show s.gap (switch y) ≤ 0 from yg)).trans
          (h.trim.bound yt (rad_angle _)).2
      refine ⟨⟨yt, ?_, hu⟩, yg⟩
      rw [sp_switch]
      exact radClock_nonneg.mp yr
  rw [eq]
  have f := (t.inter l).inter g
  simp only [false_or, or_false] at f
  exact f

lemma b_flags (hq : q ∈ bump) :
    (fabric gi ge).Flags q bump (tau q = 0 ∨ time q = 0) (roof q = 0) := by
  have good := h.good (bump_core _ hq)
  have t := Lor.flags_ge hq.1 contDiff_tau.continuous.continuousAt
    (fun _ => (h.tau_bump hq).switches good)
  have u := Lor.flags_ge hq.2.1 contDiff_time.continuous.continuousAt
    (fun _ => (h.time_bump hq).switches good)
  have r := Lor.flags_le hq.2.2.1 contDiff_roof.continuous.continuousAt
    (fun _ => (h.roof_bump hq).switches good)
  have f := (t.inter u).inter r
  simp only [false_or, or_false] at f
  by_cases n : (0 < tau q ∧ 0 < time q) ∨ roof q < 0
  · apply f.congr
    filter_upwards [bump_local hq n] with y hy
    apply propext
    constructor
    · exact fun h => hy h.1.1 h.1.2 h.2
    · exact fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩
  -- At the remaining corners there is no need for a local description:
  -- already the three inequalities give *both* flags.
  constructor
  · filter_upwards [f.back] with y hy
    exact ⟨(fun h => hy.mp ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩), fun k =>
      (n (.inl ⟨hq.1.lt_of_ne (fun e => k (.inl e.symm)),
        hq.2.1.lt_of_ne (fun e => k (.inr e.symm))⟩)).elim⟩
  · filter_upwards [f.forward] with y hy
    exact ⟨(fun h => hy.mp ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩), fun k =>
      (n (.inr (hq.2.2.1.lt_of_ne k))).elim⟩

/-- Before the rounding tile. -/
lemma ie_flags (hq : q ∈ iCoords ∪ switch ⁻¹' s.ann) :
    (fabric gi ge).Flags q (iCoords ∪ switch ⁻¹' s.ann) (tau q = 0)
      (time q = 0 ∨ q ∉ core s.phys) := by
  have c := h.trim.extent
  have hr := radius_eq q
  refine Lor.flags_union closed_iCoords (h.trim.closed_ann.preimage continuous_switch) hq ?_ ?_
  · intro hi
    obtain ⟨ht, hl⟩ := i_iff.mp hi
    refine (h.i_flags hi).relabel Iff.rfl ?_
    constructor
    · intro r
      exact .inr ((c.switch_mem (i_core _ hi)).mpr ⟨time_i hi, r.ge⟩)
    · rintro ((e | n) | e)
      · rw [e, add_zero] at hr
        exact hl.antisymm (ht.trans_eq hr.symm)
      · exact (n (i_core _ hi)).elim
      · exact hl.antisymm (c.switch_bounds e).2
  · intro he
    obtain ⟨ht, hl⟩ := c.switch_bounds he
    refine (h.e_flags he).relabel ?_ (or_congr Iff.rfl ?_)
    · constructor
      · exact fun r => .inr ((c.i_mem (core_of_switch he)).mpr r.le)
      · rintro (e | i)
        · rw [e, zero_add] at hr
          exact hl.antisymm' (hr.trans_le ht)
        · exact hl.antisymm' (i_iff.mp i).2
    · rw [← h.trim.switch_phys he]
      exact ⟨fun e p => p.2.ne e, fun n => he.2.eq_or_lt.resolve_right fun g => n ⟨he.1, g⟩⟩

/-- Including rounding: the panel has one incoming face, and the
outgoing flag is roof or horizon. -/
lemma core_flags (hq : q ∈ core s.ann) :
    (fabric gi ge).Flags q (core s.ann) (tau q = 0)
      (roof q = 0 ∨ q ∉ core s.phys) := by
  have c := h.trim.extent
  have bump_iff := c.bump_or_roof hq
  rw [core, ← union_assoc] at hq ⊢
  refine Lor.flags_union (closed_iCoords.union (h.trim.closed_ann.preimage continuous_switch))
    closed_bump hq ?_ ?_
  · intro hie
    refine (h.ie_flags hie).relabel Iff.rfl ?_
    have ht := hie.elim time_i (fun e => (c.switch_bounds e).1)
    rw [@or_comm _ (q ∈ bump), ← or_assoc, bump_iff]
    exact or_congr ⟨fun e => e.ge, fun h => ht.antisymm h⟩ Iff.rfl
  · intro hb
    refine (h.b_flags hb).relabel (or_congr Iff.rfl ?_) ?_
    · constructor
      · intro e
        have r := radius_eq q
        rw [e, add_zero] at r
        exact .inr ((c.switch_mem (bump_core _ hb)).mpr ⟨e.le, hb.1.trans_eq r.symm⟩)
      · exact fun hie => (hie.elim time_i (fun e => (c.switch_bounds e).1)).antisymm hb.2.1
    · exact (or_iff_left (not_not.mpr (bump_core _ hb))).symm

end Traffic
end SmoothBranching.World.Panel

/-!
## The old hearth as three tiles

Incoming/outgoing calculations before embedding. Opticality handles the
AP cutoff and the upper old horizon slab in much the same way as radial
outflow handles the chamber horizon.
-/

namespace BlackHoleFormation.Physical
open SmoothBranching

open Filter Set Matrix
open scoped Topology ContDiff
open SmoothBranching.World SmoothBranching.World.Panel Pulse.Old

variable {p : V 4}

private lemma switches {g : Lor (flat 4)} {f : V 4 → ℝ} (d : ContDiffAt ℝ 1 f p)
    (hp : ∀ v, g.time p v → 0 < grad f p ⬝ᵥ v) :
    g.Switches p f := by
  refine Lor.switches_of_pos ((cdAt_iff_contDiffAt (flat 4) line).mpr d) fun v hv => ?_
  rw [jac_mulVec]
  change 0 < fderiv ℝ f p v
  rw [← grad_dot]
  exact hp v hv

private lemma flags_optical {G : Metric} {K : Set (V 4)} {f : V 4 → ℝ}
    (hs : Sliced (G p)) (hp : p ∈ K) (lab : Label 42 K f)
    (opt : f p = 0 → Bichar.Optical G f p) :
    (Lor.ofSlice G).Flags p {x | f x ≤ 0} False (f p = 0) := by
  obtain ⟨h, e, d⟩ := lab hp
  rcases h.eq_or_lt with he | hn
  · have hd := d he
    obtain ⟨nil, neg⟩ := opt he
    have ne : grad f p ≠ 0 := by
      intro h0
      rw [h0, mulVec_zero] at neg
      exact lt_irrefl _ neg
    have mono : (Cone.ofSlice (G p)).mono (grad f p) := by
      apply hs.good.mono_iff.mpr
      refine hs.causal_iff.mpr ⟨?_, neg_nonneg.mpr neg.le⟩
      rw [bil_neg_neg, Cone.ofSlice_g, hs.toLorentz.bil_raise, nil]
    refine Lor.flags_le (M := flat 4) h hd.continuousAt fun _ => ?_
    exact switches (hd.of_le (by decide)) fun _ hv => hs.good.mono_dot_pos mono ne hv
  · rw [eq_false hn.ne]
    exact Lor.flags_nhds ((e hn).mono fun _ h => h.le)

namespace Hearth.Valid
variable {a : Hearth} (h : a.Valid)
include h

lemma later_sliced (hp : p ∈ a.b.late.K) : Sliced (a.f.G p) :=
  (h.matchAP.future.vacuum hp).self_of_nhds.2.1

lemma later_flags (hp : p ∈ a.b.late.K) :
    (Lor.ofSlice a.f.G).Flags p a.b.late.K (p 0 = 0)
      (a.b.h p = 0 ∨ a.b.late.f p = 0) := by
  have loc := h.shape.late.local_iff hp
  have ht := (loc.self_of_nhds.mp hp).1
  have hs := h.later_sliced hp
  have t := Lor.flags_ge (M := flat 4) (g := Lor.ofSlice a.f.G) (f := tau) (x := p) ht
    (continuous_apply _).continuousAt
    (fun _ => (temporal_tau_of_slice hs).switches hs.good)
  have c := flags_optical hs hp h.shape.late.label_h
    (fun e => (h.matchAP.future.optical hp e).self_of_nhds)
  have f := flags_optical hs hp h.shape.late.label
    (fun e => (h.matchAP.late_optical h.shape (by decide) h.eps hp e).self_of_nhds)
  have k := t.inter (c.inter f)
  simp only [false_or, or_false] at k
  exact k.congr (loc.mono fun _ e => propext e.symm)

lemma past_sliced (hp : p ∈ a.b.past.K) : Sliced (a.f.g p) :=
  (h.past.margin _ hp).self_of_nhds.2.1

lemma past_flags (hp : p ∈ a.b.past.K) (pi : p ∈ NP.inside) :
    a.pastRaw.Flags p a.b.past.K False (a.r.F p = 0 ∨ a.b.past.f p = 0) := by
  have loc := h.shape.past.local_iff hp
  obtain ⟨rig, ht, _⟩ := loc.self_of_nhds.mp hp
  have hs := h.past_sliced hp
  have d := h.past.rig.cd_F _ (h.past.rig.sub rig)
  have t : a.pastRaw.Flags p {x | -a.r.F x ≤ 0} False (-a.r.F p = 0) := by
    refine Lor.flags_le (M := flat 4) (f := fun y => - a.r.F y) (neg_nonpos.mpr ht)
      d.neg.continuousAt fun e => switches (d.neg.of_le (by decide)) fun v hv => ?_
    have pos := hs.good.temporal_dot_pos
      (h.past.temporal _ hp (neg_eq_zero.mp e)) hv
    change 0 < (- grad a.r.F p) ⬝ᵥ v at pos
    rw [neg_dotProduct, grad_dot] at pos
    rw [grad_dot, fderiv_fun_neg]
    exact pos
  have f := flags_optical hs hp h.shape.past.label
    (fun e => (h.matchAP.past_optical h.shape (by decide) h.eps hp e
      ((h.past.margin _ hp).mono fun _ h => h.2.1)).self_of_nhds pi.1.le)
  have k := t.inter f
  rw [neg_eq_zero, false_or] at k
  apply k.congr
  have openIn : IsOpen {y : V 4 | rad (sp y) < y 0} :=
    isOpen_lt (continuous_rad.comp continuous_sp) (continuous_apply 0)
  filter_upwards [loc, h.past.rig.local_iff _ rig, openIn.mem_nhds pi.1] with x loc rig hx
  apply propext
  change (-a.r.F x ≤ 0 ∧ a.b.past.f x ≤ 0) ↔ x ∈ a.b.past.K
  rw [loc, neg_nonpos]
  refine ⟨fun h' => ⟨rig.mpr ⟨le_of_lt hx, ?_⟩, h'⟩, And.right⟩
  exact (neg_nonpos.mpr h.past.rig.wall_pos.le).trans h'.1

lemma traffic {r : ℕ} (cert : CoreOut.Cert r a.c) :
    Traffic a.c.gi a.c.repaired a.trim := by
  have hreg := cert.horizon.reg.of_le (j := 1) (by exact_mod_cast Nat.succ_pos r)
  have ne {p} (hp : p ∈ a.trim.ann) : sp p ≠ 0 :=
    rad_pos_iff.mp (rim_pos.trans_le hp.1.2.1)
  refine ⟨h.fuel.payload.toWear, fun p hp => (hreg.cd_gap hp.1.1 (ne hp)).continuousAt, ?_⟩
  intro p hp e
  have d := hreg.cd_gap hp.1.1 (ne hp)
  have good := (h.fuel.payload.sliced_e p hp).good
  refine switches d fun v hv => good.mono_dot_pos ?_ ?_ hv
  · rw [cert.agrees hp.1 hp.2]
    intro w hw
    rw [grad_dot]
    exact cert.null_ge.outflow hp.1.1 e hw
  · intro zero
    change grad a.c.h.gap p = 0 at zero
    have ray := RadGraph.fderiv_gap_ray (ne hp) (d.differentiableAt one_ne_zero)
    rw [← grad_dot, zero, zero_dotProduct] at ray
    exact zero_ne_one ray

/-- On the labels through the edge, strictness is compatible across
the fold as well as membership. -/
lemma phys_label {r : ℕ} (cert : CoreOut.Cert r a.c)
    {x : V 3} (hx : x ∈ labels a.trim.ann) :
    x ∈ labels a.trim.phys ↔ a.c.sec x < rad x := by
  rcases lt_or_ge (radClock x) 0 with lt | ge
  · have lo := (radClock_of_mem_labels a.trim.ann_subset hx).le
    have yi := invert_of_mem_labels a.trim.ann_subset hx lt
    have eq : x ∈ labels a.trim.phys ↔ a.trim.gap (tx 0 (invert x)) < 0 :=
      ⟨fun p => (invert_of_mem_labels h.fuel.payload.trim.phys_extent.sub p lt).2,
        fun g => mem_exterior_of_invert ⟨lo, lt.le.trans (by norm_num)⟩ ⟨yi.1, g⟩⟩
    have rpos := cert.horizon.reg.pos (mem_Iic.mpr le_rfl) (rad_angle x)
    have xpos : 0 < rad x := lt_of_lt_of_le (by norm_num) (large_of_radClock lo)
    rw [eq, RadGraph.gap, sub_neg, RadGraph.base, sp_tx, tx_zero,
      Attach.rad_invert lo, Attach.angle_invert]
    change _ < a.c.h.r (0, angle x) ↔ _
    rw [ADS.Star.Core.sec, div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity),
      mul_left_comm (rad x), mul_comm (rad x), mul_left_comm]
  · exact iff_of_true (mem_labels_of_leg ge)
      ((cert.sec_lt_rim _).trans_le (radClock_nonneg.mp ge))

end Hearth.Valid
end BlackHoleFormation.Physical

end

end OAI.MathematicalPhysics.VacuumCollapse
