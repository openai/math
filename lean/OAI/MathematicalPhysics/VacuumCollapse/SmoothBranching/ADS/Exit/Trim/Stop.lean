module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIRail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APITrim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Stopping at a window

Abstract excision lemma for the cut-and-join step of ADd3 (also
reflecting exit). Suppose we have:

* a retained compactum with local past condition stopping at time zero;
* a spacelike "marker" with parameters in a compact spatial label set;
* an outer sphere mapped to the bottom, the rest of the marker
  boundary allowed to extend out of our retained region.

We stop on the marker. No a priori injectivity or graph condition.
The key is projection along a timelike threading. We check separation
just from the non-outer boundary. Then multiplicity one in projection
propagates in from the outer sphere. We stop below all sheets; the
local past condition is robust under such intersections by spacelike
graph barriers.

The second part specializes this to our particular exit marker.
It collects sufficient conditions for a trimmed piece (`Certificate`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Trim

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set
open scoped Topology _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Local past filters -/

abbrev MetricField := V 4 → Mat 4 4

/-- Short causal predecessors of p. -/
def prior (g : MetricField) (p : V 4) : Filter (V 4) where
  sets := {s | ∃ U ∈ 𝓝 p, ∀ q, (Lor.ofSlice g).Causal U q p → q ∈ s}
  univ_sets := ⟨_, univ_mem, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨U,a,b⟩ sub
    exact ⟨U,a,fun _ h => sub (b _ h)⟩
  inter_sets := by
    rintro _ _ ⟨U,a,b⟩ ⟨N,c,d⟩
    exact ⟨_, inter_mem a c, fun _ h => ⟨b _ (h.mono inter_subset_left),
      d _ (h.mono inter_subset_right)⟩⟩

variable {g : MetricField} {p : V 4}

lemma prior_le : prior g p ≤ 𝓝 p :=
  fun _ h => ⟨_,h,fun _ c => c.left_mem⟩

lemma prior_temporal {τ : V 4 → ℝ}
    (h : ∀ᶠ q in 𝓝 p, (Lor.ofSlice g).TemporalAt τ q) :
    ∀ᶠ q in prior g p, τ q ≤ τ p :=
  ⟨_,h,fun _ c => c.temporal_le (fun _ h => h)⟩

lemma prior_time (h : ∀ᶠ q in 𝓝 p, Sliced (g q)) :
    ∀ᶠ q in prior g p, q 0 ≤ p 0 :=
  prior_temporal (h.mono fun _ s => Lor.temporalAt_proj_iff.mpr s.temporal)

def cov (F : V 4 → ℝ) (p : V 4) : V 4 := fun i => pd i F p

lemma cov_dot (F : V 4 → ℝ) (p v) : cov F p ⬝ᵥ v = fderiv ℝ F p v := by
  rw [dotProduct_comm, fderiv_apply_eq_sum_pd]
  rfl

lemma continuousAt_cov {F : V 4 → ℝ} (cd : ContDiffAt ℝ 1 F p) :
    ContinuousAt (cov F) p :=
  continuousAt_pi.mpr fun i => (cd.pd i (m := 0) (by decide)).continuousAt

structure Healthy (g : MetricField) (p : V 4) : Prop where
  cont : ContinuousAt g p
  sliced : ∀ᶠ q in 𝓝 p, Sliced (g q)

lemma prior_clock {F : V 4 → ℝ} (hg : Healthy g p) (cd : ContDiffAt ℝ 1 F p)
    (h : (Cone.ofSlice (g p)).temporal (cov F p)) :
    ∀ᶠ q in prior g p, F q ≤ F p := by
  apply prior_temporal
  have c := hg.cont.tendsto.cone_ofSlice hg.sliced.self_of_nhds
    (hg.sliced.mono fun _ s => s.isSymm)
  have ev := (c.prodMk_nhds (continuousAt_cov cd).tendsto).eventually h.eventually
  filter_upwards [cd.eventually (by decide), ev] with q cq temp
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr cq, fun v hv vn => ?_⟩
  rw [jac_mulVec (flat 4) line]
  change 0 < fderiv ℝ F q v
  rw [← cov_dot]
  exact temp v hv vn

/-- Strictly outflowing barrier. -/
lemma prior_barrier {F : V 4 → ℝ} (hg : Healthy g p) (cd : ContDiffAt ℝ 1 F p)
    (h : (Cone.ofSlice (g p)).time ((g p)⁻¹ *ᵥ cov F p)) :
    ∀ᶠ q in prior g p, F p ≤ F q := by
  have e : cov (-F) p = -cov F p := by
    ext i
    simp [cov, pd, fderiv_neg]
  have t := e.symm ▸ hg.sliced.self_of_nhds.good.temporal_neg_iff.mpr h
  exact (prior_clock hg cd.neg t).mono fun _ h => neg_le_neg_iff.mp h

/-- Compactum with local past condition. -/
structure Base (g : MetricField) (K : Set (V 4)) : Prop where
  compact : IsCompact K
  healthy : ∀ p ∈ K, Healthy g p
  time : ∀ p ∈ K, 0 ≤ p 0
  down : ∀ p ∈ K, 0 < p 0 → K ∈ prior g p

theorem Base.vertical [RailAPI] {K : Set (V 4)} (h : Base g K) {r : Rail}
    (works : ∀ p ∈ K, r.Works g p)
    (hp : p ∈ K) {t} (ht : t ∈ Icc 0 (p 0)) :
    r.atT p t ∈ K :=
  RailAPI.vertical h.compact.isClosed (fun p hp => (h.healthy p hp).cont)
    (fun p hp => (h.healthy p hp).sliced) h.down works hp ht

/-! ## Window assumptions -/

/-- The marker is a surface S with labels in Z; the part we
need to reach has labels in M ⊆ Z. -/
structure Window where
  g : MetricField
  K : Set (V 4)
  r : Rail
  S : V 3 → V 4
  Z : Set (V 3)
  M : Set (V 3)
  C : ℝ
  D : ℝ

namespace Window

def phi (w : Window) (x : V 3) := w.r.proj (w.S x)

/-- The non-outer boundary. -/
def edge (w : Window) := {x ∈ w.Z | rad x < w.C ∧ x ∉ interior w.Z}

structure Good (w : Window) : Prop where
  base : Base w.g w.K
  works : ∀ p ∈ w.K, w.r.Works w.g p
  compact : IsCompact w.Z
  C : 0 < w.C
  D : 0 < w.D
  sub : w.M ⊆ w.Z
  radius : ∀ x ∈ w.Z, rad x ≤ w.C
  outer : ∀ x, rad x = w.C →
    (∀ᶠ y in 𝓝 x, rad y ≤ w.C → y ∈ w.Z) ∧
    w.S x = tx 0 (w.D • dir x)
  reaches : ∀ x ∈ w.M, ∃ T, IsPreconnected T ∧ T ⊆ w.M ∧ x ∈ T ∧ ∃ y ∈ T, rad y = w.C
  cd : ∀ x ∈ w.Z, ContDiffAt ℝ 1 w.S x
  spacelike : ∀ x ∈ w.Z, (pull (w.g (w.S x)) (jacmat w.S x)).PosDef
  rail : ∀ x ∈ w.Z, w.r.Works w.g (w.S x)
  nonneg : ∀ x ∈ w.Z, 0 ≤ w.S x 0
  edge : ∀ x ∈ w.edge,
    w.S x ∉ w.K ∧ rad (w.phi x) < w.D ∧ ∀ y ∈ w.M, w.phi x ≠ w.phi y
  main : ∀ x ∈ w.M, w.S x ∈ w.K

/-- Stop below all sheets. -/
def stop (w : Window) :=
  {p ∈ w.K | rad (w.r.proj p) ≤ w.D ∧
    ∀ x ∈ w.Z, w.phi x = w.r.proj p → p 0 ≤ w.S x 0}

/-! ## Projection -/

variable {w : Window} {x y : V 3}

structure Patch (w : Window) (x : V 3) (ψ : V 3 → V 3) : Prop where
  cd : ContDiffAt ℝ 1 ψ (w.phi x)
  right : ∀ᶠ z in 𝓝 (w.phi x), w.phi (ψ z) = z
  left : ∀ᶠ y in 𝓝 x, ψ (w.phi y) = y

lemma Patch.tends {ψ} (h : w.Patch x ψ) : Tendsto ψ (𝓝 (w.phi x)) (𝓝 x) := by
  simpa only [h.left.self_of_nhds] using h.cd.continuousAt.tendsto

namespace Good
variable (h : Good w)
include h

lemma patch (hx : x ∈ w.Z) : ∃ ψ, w.Patch x ψ := by
  have cd : CdAt (flat 3) (flat 3) 1 w.phi x :=
    (cdAt_iff_contDiffAt (flat 3) (flat 3)).mpr
      ((w.r.proj_cd.contDiffAt.of_le (by decide)).comp x (h.cd x hx))
  have det := (h.rail x hx).det_proj_comp (h.cd x hx).differentiableAt_one
  have hd : (jacmat w.phi x).det ≠ 0 := by
    apply det
    intro v hv
    have b := (h.spacelike x hx).bil_pos hv
    rw [bil_pull] at b
    exact ⟨fun e => by rw [e, bil_zero_left] at b; exact (lt_irrefl _ b), b.le⟩
  obtain ⟨e,mem,eq,cd⟩ := cd.local_inverse' le_rfl hd
  refine ⟨e.symm,(cdAt_iff_contDiffAt (flat 3) (flat 3)).mp cd, ?_, ?_⟩
  · rw [eq]
    exact eventually_of_mem (e.open_target.mem_nhds (e.map_source mem)) fun _ => e.right_inv
  · rw [eq]
    exact eventually_of_mem (e.open_source.mem_nhds mem) fun _ => e.left_inv

lemma cont (hx : x ∈ w.Z) : ContinuousAt w.phi x :=
  w.r.proj_cd.continuous.continuousAt.comp (h.cd x hx).continuousAt

lemma outer_phi (hx : rad x = w.C) : w.phi x = w.D • dir x := by
  simp [phi, (h.outer x hx).2]

lemma outer_rad (hx : rad x = w.C) : rad (w.phi x) = w.D := by
  have ne := rad_pos_iff.mp (h.C.trans_eq hx.symm)
  rw [h.outer_phi hx, rad_smul, abs_of_pos h.D, rad_dir ne, mul_one]

lemma outer_mem (hx : rad x = w.C) : x ∈ w.Z :=
  (h.outer x hx).1.self_of_nhds hx.le

lemma outer_surj (hy : rad y = w.D) : ∃ x, rad x = w.C ∧ w.phi x = y := by
  have ne := rad_pos_iff.mp (h.D.trans_eq hy.symm)
  have hx : rad (w.C • dir y) = w.C := by
    rw [rad_smul, abs_of_pos h.C, rad_dir ne, mul_one]
  exact ⟨_,hx,by rw [h.outer_phi hx, dir_smul h.C, dir_dir, ← hy, rad_smul_dir]⟩

omit h in
lemma dilate (v : V 3) (s : Set ℝ) :
    Tendsto (fun t : ℝ => t • v) (𝓝[s] 1) (𝓝 v) :=
  ((tendsto_id.smul (tendsto_const_nhds (x := v))).mono_right (by simp)).mono_left
    nhdsWithin_le_nhds

/-- The radius bound propagates from the boundary because of the local inverse. -/
lemma rad_le (hx : x ∈ w.Z) :
    rad (w.phi x) < w.D ∨ (rad x = w.C ∧ rad (w.phi x) = w.D) := by
  have key (v) (hv : v ∈ w.Z) (big : w.D ≤ rad (w.phi v))
      (max : ∀ u ∈ w.Z, rad (w.phi u) ≤ rad (w.phi v)) : rad v = w.C := by
    rcases (h.radius v hv).eq_or_lt with e | sm
    · exact e
    have i : v ∈ interior w.Z :=
      not_not.mp fun hc => (h.edge v ⟨hv,sm,hc⟩).2.1.not_ge big
    obtain ⟨ψ,j⟩ := h.patch hv
    have c : Tendsto (fun t : ℝ => t • w.phi v) (𝓝[>] 1) (𝓝 (w.phi v)) := dilate ..
    have gt : ∀ᶠ z in 𝓝 (w.phi v), rad z ≤ rad (w.phi v) :=
      ((j.tends.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp i))).and
        j.right).mono fun _ hz => hz.2 ▸ (max _ hz.1)
    obtain ⟨t,ht,lt⟩ := ((c.eventually gt).and (eventually_mem_set.mpr
      (self_mem_nhdsWithin (s := Ioi (1:ℝ))))).exists
    rw [rad_smul, abs_of_pos (zero_lt_one.trans lt)] at ht
    exact False.elim ((lt_mul_of_one_lt_left (h.D.trans_le big) lt).not_ge ht)
  rcases lt_or_ge (rad (w.phi x)) w.D with s | b
  · exact .inl s
  obtain ⟨y,hy,max⟩ := h.compact.exists_isMaxOn ⟨x,hx⟩ (f := rad ∘ w.phi)
    (fun _ hu => (continuous_rad.continuousAt.comp (h.cont hu)).continuousWithinAt)
  have e := h.outer_rad (key y hy (b.trans (max hx)) (fun _ hu => max hu))
  have xm := key x hx b (fun _ hu => (max hu).trans (e.trans_le b))
  exact .inr ⟨xm,h.outer_rad xm⟩

end Good

/-! ## Multiplicity one -/

def Single (w : Window) (x : V 3) :=
  ∀ y ∈ w.Z, w.phi y = w.phi x → y = x

lemma apart {A : Type*} {l : Filter A} {a b : A → V 3}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (n : x ≠ y) :
    ∀ᶠ z in l, a z ≠ b z :=
  (ha.prodMk_nhds hb) ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds n)

lemma gather {A B : Type*} [TopologicalSpace B] {l : Filter A} {K : Set B} {P : A → B → Prop}
    (hc : IsCompact K)
    (h : ∀ b ∈ K, ∀ᶠ z in l ×ˢ 𝓝 b, P z.1 z.2) :
    ∀ᶠ a in l, ∀ b ∈ K, P a b := by
  obtain ⟨U,hu,V,hv,sub⟩ := mem_prod_iff.mp (hc.mem_prod_nhdsSet_of_forall h)
  exact eventually_of_mem hu fun a ha b hb =>
    @sub (a,b) ⟨ha,subset_of_mem_nhdsSet hv hb⟩

namespace Good
variable (h : Good w)
include h

lemma outer_single (hx : rad x = w.C) : w.Single x := by
  intro y hy e
  have s := h.outer_rad hx
  rw [← e] at s
  have d := ((h.rad_le hy).resolve_left (not_lt_of_ge s.ge)).1
  rw [h.outer_phi d, h.outer_phi hx] at e
  have eq := smul_right_injective _ h.D.ne' e
  exact (rad_smul_dir y).symm.trans (by rw [d, eq, ← hx, rad_smul_dir])

lemma open_single (hx : x ∈ w.Z) (s : w.Single x) : ∀ᶠ y in 𝓝 x, w.Single y := by
  apply gather h.compact
  intro v hv
  by_cases e : w.phi v = w.phi x
  · obtain rfl := s v hv e
    obtain ⟨ψ,j⟩ := h.patch hv
    filter_upwards [tendsto_fst.eventually j.left, tendsto_snd.eventually j.left] with _ a b e
    exact b.symm.trans ((congrArg ψ e).trans a)
  · exact (apart ((h.cont hv).tendsto.comp tendsto_snd)
      ((h.cont hx).tendsto.comp tendsto_fst) e).mono fun _ he e' => False.elim (he e')

lemma open_multiple (hx : x ∈ w.M) (s : ¬ w.Single x) :
    ∀ᶠ y in 𝓝 x, ¬ w.Single y := by
  unfold Single at s
  push Not at s
  obtain ⟨v,hv,e,n⟩ := s
  -- The second preimage can't be boundary, by outer uniqueness
  -- or the separation from the non-outer edge.
  have lt : rad v < w.C :=
    (h.radius _ hv).lt_of_ne fun eq =>
      n (h.outer_single eq x (h.sub hx) e.symm).symm
  have i : v ∈ interior w.Z :=
    not_not.mp fun ni => (h.edge v ⟨hv,lt,ni⟩).2.2 x hx e
  obtain ⟨ψ,j⟩ := h.patch hv
  have a : Tendsto w.phi (𝓝 x) (𝓝 (w.phi v)) := e.symm ▸ (h.cont (h.sub hx)).tendsto
  have b := j.tends.comp a
  filter_upwards [b (mem_interior_iff_mem_nhds.mp i), a.eventually j.right,
    apart b tendsto_id n] with y m r d
  exact fun sy => d (sy _ m r)

lemma single (hx : x ∈ w.M) : w.Single x := by
  obtain ⟨T,c,sub,m,y,my,eq⟩ := h.reaches x hx
  let U := {x | w.Single x}
  have plus (z) (hz : z ∈ T) (s : w.Single z) : z ∈ interior U :=
    mem_interior_iff_mem_nhds.mpr (h.open_single (h.sub (sub hz)) s)
  have minus (z) (hz : z ∈ T) (s : ¬ w.Single z) : z ∈ interior Uᶜ :=
    mem_interior_iff_mem_nhds.mpr (h.open_multiple (sub hz) s)
  by_contra no
  obtain ⟨z,_,mp,mn⟩ := c _ _ isOpen_interior isOpen_interior
    (fun z hz => (em (w.Single z)).imp (plus z hz) (minus z hz))
    ⟨y,my,plus y my (h.outer_single eq)⟩ ⟨x,m,minus x m no⟩
  exact interior_subset mn (interior_subset mp)

variable {ψ : V 3 → V 3}

lemma pull_side (eq : rad x = w.C) (j : w.Patch x ψ) :
    ∀ᶠ z in 𝓝 (w.phi x), rad z ≤ w.D → ψ z ∈ w.Z := by
  obtain ⟨r,rp,ok⟩ := Metric.mem_nhds_iff.mp
    ((j.cd.eventually (by decide)).and j.right)
  let B := Metric.ball (w.phi x) r
  have nb : B ∈ 𝓝 (w.phi x) := Metric.ball_mem_nhds _ rp
  -- We know the side at at least one point, by the radius bound.
  obtain ⟨v,bv,s,d⟩ : ∃ v ∈ B, rad (ψ v) < w.C ∧ rad v < w.D := by
    have e := ((h.cont (h.outer_mem eq)).eventually (eventually_mem_set.mpr nb)).and
      (j.left.and (h.outer x eq).1)
    obtain ⟨t,ht,b,l,m⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).and
      ((dilate ..).eventually e)).exists
    have lt : rad (t • x) < w.C := by
      rw [rad_smul, abs_of_pos ht.1, eq]
      exact mul_lt_of_lt_one_left h.C ht.2
    exact ⟨_,b,l.symm ▸ lt,(h.rad_le (m lt.le)).resolve_right (fun he => lt.ne he.1)⟩
  -- From there along a segment: an offending point
  -- would force a sphere crossing already strictly inside.
  filter_upwards [nb, j.tends.eventually (h.outer x eq).1] with z bz m hz
  apply m
  by_contra! bad
  let p := fun t : ℝ => (1-t) • v + t • z
  have pc : Continuous p :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have bp (t) (ht : t ∈ Icc 0 1) : p t ∈ B :=
    convex_ball _ _ bv bz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)
  have c : ContinuousOn (rad ∘ ψ ∘ p) (Icc 0 1) := fun t ht =>
    (continuous_rad.continuousAt.comp ((ok (bp t ht)).1.continuousAt.comp
      pc.continuousAt)).continuousWithinAt
  obtain ⟨t,ht,e⟩ := intermediate_value_Ioo zero_le_one c (a := 0) (b := 1)
    (show w.C ∈ _ from by simpa [p] using And.intro s bad)
  have lt : rad (p t) < w.D := by
    refine (rad_add_le ..).trans_lt ?_
    rw [rad_smul, rad_smul, abs_of_pos (sub_pos.mpr ht.2), abs_of_pos ht.1]
    calc
      _ < (1-t)*w.D + t*w.D :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left d (sub_pos.mpr ht.2))
          (mul_le_mul_of_nonneg_left hz ht.1.le)
      _ = w.D := by ring
  apply lt.ne
  exact (congrArg rad (ok (bp t (Ioo_subset_Icc_self ht))).2).symm.trans (h.outer_rad e)

lemma usable (hx : x ∈ w.Z) (he : x ∉ w.edge) (j : w.Patch x ψ) :
    ∀ᶠ z in 𝓝 (w.phi x), rad z ≤ w.D → ψ z ∈ w.Z := by
  rcases (h.radius x hx).eq_or_lt with eq|lt
  · exact h.pull_side eq j
  have i := not_not.mp fun n => he ⟨hx,lt,n⟩
  exact eventually_of_mem (j.tends (mem_interior_iff_mem_nhds.mp i)) fun _ b _ => b

end Good

/-! ## Clock of a local graph -/

def clock (w : Window) (ψ : V 3 → V 3) (p : V 4) :=
  p 0 - w.S (ψ (w.r.proj p)) 0

variable {ψ : V 3 → V 3}

namespace Patch

lemma zero (j : w.Patch x ψ) : ∀ᶠ y in 𝓝 x, w.clock ψ (w.S y) = 0 :=
  j.left.mono fun _ e =>
    sub_eq_zero.mpr (congrArg (fun z => w.S z 0) e.symm)

lemma cd_clock (j : w.Patch x ψ) (cd : ContDiffAt ℝ 1 w.S x) (e : w.phi x = w.r.proj p) :
    ContDiffAt ℝ 1 (w.clock ψ) p := by
  have pp : ContDiffAt ℝ 1 ψ (w.r.proj p) := e ▸ j.cd
  have eq : ψ (w.r.proj p) = x := e ▸ j.left.self_of_nhds
  have c := (eq.symm ▸ cd : ContDiffAt ℝ 1 w.S (ψ (w.r.proj p))).comp p
    (pp.comp p (w.r.proj_cd.contDiffAt.of_le (by decide)))
  exact (contDiff_apply ℝ ℝ 0).contDiffAt.sub (contDiffAt_pi.mp c 0)

lemma vel_clock (j : w.Patch x ψ) (cd : ContDiffAt ℝ 1 w.S x) :
    fderiv ℝ (w.clock ψ) (w.S x) (w.r.vel (w.S x)) = 1 := by
  have d := (j.cd_clock cd (p := w.S x) rfl).differentiableAt_one
  let q := w.S x
  have da : DifferentiableAt ℝ (w.clock ψ) (w.r.atT q (q 0)) := by simpa using d
  have der := da.hasFDerivAt.comp_hasDerivAt _ (w.r.hasDerivAt_atT ..)
  have e : w.clock ψ ∘ w.r.atT q =
      fun t => t - w.S (ψ (w.r.proj q)) 0 := by
    funext t; simp [clock]
  rw [e, Rail.atT_self] at der
  exact der.unique ((hasDerivAt_id' _).sub_const _)

lemma zero_differential (j : w.Patch x ψ) (cd : ContDiffAt ℝ 1 w.S x) (u : V 3) :
    fderiv ℝ (w.clock ψ) (w.S x) (jacmat w.S x *ᵥ u) = 0 := by
  have e : w.clock ψ ∘ w.S =ᶠ[𝓝 x] fun _ => 0 := j.zero
  have d := (j.cd_clock cd (p := w.S x) rfl).differentiableAt_one
  have n := congrArg (fun f : V 3 →L[ℝ] ℝ => f u) e.fderiv_eq
  rw [jacmat_mulVec]
  simpa [fderiv_comp x d cd.differentiableAt_one] using n

/-- A patch expresses an actual local stopping inequality. -/
lemma stopping (j : w.Patch x ψ) (h : w.Good) (hx : x ∈ w.Z) (he : x ∉ w.edge)
    (e : w.phi x = w.r.proj p) :
    ∀ᶠ q in 𝓝 p, q ∈ w.stop → w.clock ψ q ≤ 0 := by
  have t : Tendsto w.r.proj (𝓝 p) (𝓝 (w.phi x)) := e.symm ▸ w.r.proj_cd.continuous.tendsto _
  filter_upwards [t.eventually (h.usable hx he j), t.eventually j.right] with q use eq s
  exact sub_nonpos.mpr (s.2.2 _ (use s.2.1) eq)

end Patch

namespace Good
variable (h : Good w)
include h

lemma temporal (j : w.Patch x ψ) (hx : x ∈ w.Z)
    (hs : Sliced (w.g (w.S x))) :
    (Cone.ofSlice (w.g (w.S x))).temporal (cov (w.clock ψ) (w.S x)) := by
  let c := Cone.ofSlice (w.g (w.S x))
  have hv : c.time (w.r.vel (w.S x)) := (h.rail x hx).time
  let M := prependCol (w.r.vel (w.S x)) (jacmat w.S x)
  have ha := h.spacelike x hx
  have d : M.det ≠ 0 := hs.good.prepend_det_ne ha hv
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr d))
  intro v hc vn
  obtain ⟨u,rfl⟩ := surj v
  have pu := (c.pull_causal d).mpr hc
  rw [hs.good.pull_prepend ha hv] at pu
  have pos := (hs.good.sliced_prepend ha hv).causal_pos pu
    (fun e => vn (by rw [e, Matrix.mulVec_zero]))
  have cd := h.cd x hx
  rw [cov_dot, prependCol_mulVec, map_add, map_smul,
    j.vel_clock cd, j.zero_differential cd, smul_eq_mul, mul_one, add_zero]
  exact pos

/-! ## Properties of the stopped set -/

lemma injOn : InjOn w.S w.M :=
  fun _ hx _ hy e => h.single hy _ (h.sub hx) (congrArg w.r.proj e)

lemma marker (hx : x ∈ w.M) : w.S x ∈ w.stop := by
  have s := h.single hx
  have r := h.rad_le (h.sub hx)
  exact ⟨h.main x hx, r.elim le_of_lt (fun b => b.2.le),
    fun y hy e => by rw [s y hy e]⟩

lemma bottom (y : V 3) : tx 0 y ∈ w.stop ↔ tx 0 y ∈ w.K ∧ rad y ≤ w.D := by
  rw [stop, mem_ofPred, Rail.proj_bottom]
  exact ⟨fun hp => ⟨hp.1,hp.2.1⟩, fun hp => ⟨hp.1,hp.2,fun _ hx _ => h.nonneg _ hx⟩⟩

lemma inside (hp : p ∈ w.stop) (ht : 0 < p 0) : rad (w.r.proj p) < w.D := by
  refine hp.2.1.lt_of_ne fun eq => ?_
  obtain ⟨x,hx,e⟩ := h.outer_surj eq
  have t := hp.2.2 x (h.outer_mem hx) e
  rw [(h.outer x hx).2, tx_zero] at t
  exact ht.not_ge t

lemma compact_stop [RailAPI] : IsCompact w.stop := by
  refine h.base.compact.of_isClosed_subset (isClosed_of_closure_subset ?_) (fun _ hp => hp.1)
  intro p hp
  have pk : p ∈ w.K := closure_minimal (fun _ hz => hz.1) h.base.compact.isClosed hp
  have : NeBot (𝓝[w.stop] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
  have c := (continuous_rad.comp w.r.proj_cd.continuous).continuousAt
    (x := p)
  refine ⟨pk, le_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s := w.stop)))
    (eventually_nhdsWithin_of_forall fun _ h => h.2.1), ?_⟩
  intro x hx e
  by_cases he : x ∈ w.edge
  · -- Inner boundary: inactive since the marker is nonnegative in
    -- time but already out, and K goes down on the vertical.
    by_contra! gt
    have v := h.base.vertical h.works pk ⟨h.nonneg x hx,gt.le⟩
    exact (h.edge x he).1 ((Rail.atT_of_proj_eq e.symm) ▸ v)
  · obtain ⟨ψ,j⟩ := h.patch hx
    have c := (j.cd_clock (h.cd x hx) e).continuousAt
    have n := le_of_tendsto
      (c.tendsto.mono_left (nhdsWithin_le_nhds (s := w.stop)))
      (eventually_nhdsWithin_iff.mpr (j.stopping h hx he e))
    rw [clock, ← e, j.left.self_of_nhds] at n
    exact sub_nonpos.mp n

lemma down_marker (hp : p ∈ w.stop) :
    ∀ᶠ q in prior w.g p, ∀ y ∈ w.Z, w.phi y = w.r.proj q → q 0 ≤ w.S y 0 := by
  apply gather h.compact
  intro x hx
  by_cases e : w.phi x = w.r.proj p
  swap
  · have a := (h.cont hx).tendsto
    have b := (w.r.proj_cd.continuous.tendsto p).mono_left (prior_le (g := w.g))
    exact (apart (a.comp tendsto_snd) (b.comp tendsto_fst) e).mono
      fun _ n eq => False.elim (n eq)
  obtain ⟨ψ,j⟩ := h.patch hx
  have cd := j.cd_clock (h.cd x hx) e
  have c : w.clock ψ p = p 0 - w.S x 0 := by
    rw [clock, ← e, j.left.self_of_nhds]
  have barrier : ∀ᶠ q in prior w.g p, w.clock ψ q ≤ 0 := by
    rcases (hp.2.2 x hx e).eq_or_lt with eq|lt
    · -- Binding sheet.
      have pe : p = w.S x :=
        (w.r.atT_self p).symm.trans (by rw [eq]; exact Rail.atT_of_proj_eq e.symm)
      subst p
      have hg := h.base.healthy _ hp.1
      have t := prior_clock hg cd (h.temporal j hx hg.sliced.self_of_nhds)
      rwa [j.zero.self_of_nhds] at t
    · exact (cd.continuousAt.eventually (ge_mem_nhds
        (c.trans_lt (sub_neg.mpr lt)))).filter_mono prior_le
  filter_upwards [tendsto_fst.eventually barrier, tendsto_snd.eventually j.left] with z b m eq
  rw [clock, ← eq, m] at b
  exact sub_nonpos.mp b

theorem stopped [RailAPI] : Base w.g w.stop where
  compact := h.compact_stop
  healthy _ hp := h.base.healthy _ hp.1
  time _ hp := h.base.time _ hp.1
  down p hp ht := by
    have radius := ((continuous_rad.comp w.r.proj_cd.continuous).continuousAt
      (x := p)).eventually (ge_mem_nhds (h.inside hp ht))
    have k : ∀ᶠ q in prior w.g p, q ∈ w.K := h.base.down _ hp.1 ht
    exact k.and ((radius.filter_mono prior_le).and (h.down_marker hp))

end Good
end Window

/-! ## The stop seen in marker-adapted coordinates -/

lemma time_mono {F : V 4 → ℝ} {x : V 3} {J : Set ℝ} (cv : Convex ℝ J)
    (good : ∀ t ∈ J, DifferentiableAt ℝ F (tx t x) ∧ 0 < pd 0 F (tx t x)) :
    StrictMonoOn (fun t => F (tx t x)) J := by
  apply strictMonoOn_of_deriv_pos cv
  · exact fun t ht =>
      (hasDerivAt_tx_left (good t ht).1).continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d,pos⟩ := good t (interior_subset ht)
    rwa [(hasDerivAt_tx_left d).deriv]

lemma time_test {F : V 4 → ℝ} {t : ℝ} {x : V 3}
    (cd : ContDiffAt ℝ 1 F (tx t x)) (pos : 0 < pd 0 F (tx t x))
    (zero : ∀ᶠ y in 𝓝 x, F (tx t y) = 0) :
    ∀ᶠ q in 𝓝 (tx t x), F q ≤ 0 → q 0 ≤ t := by
  have n := (cd.eventually (by decide)).and
    ((cd.pd 0 (m := 0) (by decide)).continuousAt.eventually (lt_mem_nhds pos))
  have c : Tendsto (fun z => tx z.1 z.2) (𝓝 t ×ˢ 𝓝 x) (𝓝 (tx t x)) := by
    rw [← nhds_prod_eq]
    exact (continuous_fst.tx continuous_snd).tendsto (t,x)
  obtain ⟨U,u,B,b,sub⟩ := mem_prod_iff.mp (c.eventually n)
  obtain ⟨l,r,m,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp u
  have sp' : Tendsto sp (𝓝 (tx t x)) (𝓝 x) := by simpa using continuous_sp.tendsto (tx t x)
  have tm : Tendsto (fun q => q 0) (𝓝 (tx t x)) (𝓝 t) :=
    (continuous_apply 0).tendsto _
  filter_upwards [tm (isOpen_Ioo.mem_nhds m), sp' b, sp'.eventually zero]
    with q hq qb z f
  by_contra! gt
  have lt : F (tx t (sp q)) < F (tx (q 0) (sp q)) :=
    time_mono (convex_Ioo ..) (fun a ha =>
      let e := @sub (a,sp q) ⟨s ha, qb⟩
      ⟨e.1.differentiableAt_one,e.2⟩) m hq gt
  rw [z, tx_sp] at lt
  exact lt.not_ge f

theorem Window.Good.below {w : Window} (h : w.Good) {x : V 3} (hx : x ∈ w.M)
    {X : V 4 → V 4} {t : ℝ}
    (marker : ∀ y, X (tx t y) = w.S y)
    (cd : ContDiffAt ℝ 1 X (tx t x))
    (timelike : (Cone.ofSlice (w.g (w.S x))).time (pd 0 X (tx t x))) :
    ∀ᶠ q in 𝓝 (tx t x), X q ∈ w.stop → q 0 ≤ t := by
  have z := h.sub hx
  have k := h.main x hx
  have ne : x ∉ w.edge := fun e => (h.edge x e).1 k
  obtain ⟨ψ,j⟩ := h.patch z
  have hs := (h.base.healthy _ k).sliced.self_of_nhds
  have c : ContDiffAt ℝ 1 (w.clock ψ) (X (tx t x)) :=
    (marker x).symm ▸ j.cd_clock (h.cd _ z) rfl
  have pos : 0 < pd 0 (w.clock ψ ∘ X) (tx t x) := by
    have p := hs.good.temporal_dot_pos (h.temporal j z hs) timelike
    rw [cov_dot] at p
    rw [pd, fderiv_comp _ c.differentiableAt_one cd.differentiableAt_one, marker]
    exact p
  have test := time_test (c.comp _ cd) pos (by simpa only [Function.comp_apply, marker] using j.zero)
  have stop := j.stopping h z ne (p := X (tx t x)) (by rw [marker]; rfl)
  filter_upwards [cd.continuousAt.eventually stop, test] with q s t m
  exact t (s m)

/-
Part II: applying window excision to exit.
-/

/-! ## Radial label sets -/

/-- Radius cutoff, and late cutoff with a margin δ. -/
def labels (m : Model) (t r δ : ℝ) :=
  {x : V 3 | rad x ≤ r ∧ (m.quiet = false → t - rad x ≤ m.late x - δ)}

/-- Nice arrangement of inner and outer cuts. -/
structure Nested (m : Model) (t r : ℝ) : Prop where
  pos : 0 < r
  inner (finite : m.quiet = false) (x) : m.late x + 1 ≤ t
  outer (finite : m.quiet = false) (x) (ne : x ≠ 0) : t - r < m.late x
  cont (finite : m.quiet = false) (x) (ne : x ≠ 0) : ContinuousAt m.late x

variable {m : Model} {b : Bend} {t r δ : ℝ} {x : V 3}

lemma labels_sub (pos : 0 ≤ δ) : labels m t r δ ⊆ labels m t r 0 :=
  fun _ h => ⟨h.1,fun f => (h.2 f).trans (sub_le_sub_left pos _)⟩

lemma tx_marker {R : ℝ} :
    tx (2*R) x ∈ m.Marker b δ R ↔ x ∈ labels m (2*R) (b.cut R) δ := by
  simp [Model.Marker, slip, angle, Model.late_dir, labels]

namespace Nested
variable (h : Nested m t r)
include h

lemma away (f : m.quiet = false) (hx : x ∈ labels m t r 0) : 1 ≤ rad x := by
  linarith only [hx.2 f,h.inner f x]

lemma ne (f : m.quiet = false) (hx : x ∈ labels m t r 0) : x ≠ 0 :=
  rad_pos_iff.mp (zero_lt_one.trans_le (h.away f hx))

lemma compact : IsCompact (labels m t r 0) := by
  refine (isCompact_rad_le r).of_isClosed_subset
    (isClosed_of_closure_subset ?_) (fun _ h => h.1)
  intro y hy
  have le := isClosed_le (continuous_rad (n := 3)) (continuous_const (y := r))
  refine ⟨closure_minimal (fun _ h => h.1) le hy, fun f => ?_⟩
  have a : 1 ≤ rad y :=
    closure_minimal (fun _ => h.away f) (isClosed_le continuous_const continuous_rad) hy
  have n := rad_pos_iff.mp (zero_lt_one.trans_le a)
  have : (𝓝[labels m t r 0] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
  apply le_of_tendsto_of_tendsto (b := 𝓝[labels m t r 0] y)
    ((continuous_const.sub continuous_rad).continuousAt.continuousWithinAt.tendsto)
    ((h.cont f y n).sub continuousAt_const).continuousWithinAt.tendsto
  exact eventually_nhdsWithin_of_forall (s := labels m t r 0) fun _ h => h.2 f

lemma roomy (strict : ∀ _ : m.quiet = false, x ≠ 0 ∧ t - rad x < m.late x) :
    ∀ᶠ y in 𝓝 x, rad y ≤ r → y ∈ labels m t r 0 := by
  by_cases f : m.quiet = false
  · obtain ⟨n,l⟩ := strict f
    have c := continuousAt_const.sub (continuous_rad.continuousAt (x := x))
      (f := fun _ => t)
    exact (c.eventually_lt (h.cont f x n) l).mono
      fun y e a => ⟨a,fun _ => by simpa using e.le⟩
  · exact .of_forall fun _ a => ⟨a,fun g => (f g).elim⟩

lemma full (eq : rad x = r) :
    ∀ᶠ y in 𝓝 x, rad y ≤ r → y ∈ labels m t r 0 :=
  have n := rad_pos_iff.mp (h.pos.trans_eq eq.symm)
  h.roomy fun f => ⟨n, eq.symm ▸ h.outer f x n⟩

lemma edge (hx : x ∈ labels m t r 0) (lt : rad x < r)
    (edge : x ∉ interior (labels m t r 0)) :
    m.quiet = false ∧ t - rad x = m.late x := by
  by_contra e
  have s (f : m.quiet = false) : x ≠ 0 ∧ t - rad x < m.late x :=
    ⟨h.ne f hx, lt_of_le_of_ne (by simpa using hx.2 f) fun eq => e ⟨f,eq⟩⟩
  exact edge (mem_interior_iff_mem_nhds.mpr ((continuous_rad.continuousAt.eventually (ge_mem_nhds lt)).mp
    (h.roomy s)))

lemma reaches (d : 0 ≤ δ) (hx : x ∈ labels m t r δ) :
    ∃ T, IsPreconnected T ∧ T ⊆ labels m t r δ ∧ x ∈ T ∧ ∃ y ∈ T, rad y = r := by
  obtain ⟨v,u,e⟩ : ∃ v : V 3, rad v = 1 ∧ rad x • v = x := by
    rcases eq_or_ne x 0 with rfl|n
    · obtain ⟨v,n⟩ := exists_ne (0 : V 3)
      exact ⟨dir v,rad_dir n,by simp⟩
    · exact ⟨_,rad_dir n,rad_smul_dir x⟩
  have ry (s : ℝ) (hs : 0 ≤ s) : rad (s • v) = s := by
    rw [rad_smul, abs_of_nonneg hs, u, mul_one]
  let F := fun s : ℝ => s • v
  refine ⟨F '' Icc (rad x) r, isPreconnected_Icc.image _
    (continuous_id.smul continuous_const).continuousOn, ?_,
    ⟨_,left_mem_Icc.mpr hx.1,e⟩, _, mem_image_of_mem F (right_mem_Icc.mpr hx.1), ry _ h.pos.le⟩
  rintro _ ⟨s,⟨a,b⟩,rfl⟩
  have re := ry s ((rad_nonneg _).trans a)
  refine ⟨re.trans_le b, fun f => ?_⟩
  have px := rad_pos_iff.mpr (h.ne f (labels_sub d hx))
  unfold F
  rw [re, m.late_smul (px.trans_le a), ← m.late_smul px, e]
  exact (sub_le_sub_left a t).trans (hx.2 f)

end Nested

/-! ## Certificate -/

variable {k : ℕ∞ω} {R ρ μ : ℝ} {f : Rig} {X : V 4 → V 4}

structure Sound (m : Model) (k : ℕ∞ω) (ρ : ℝ) (f : Rig) (μ : ℝ) (p : V 4) : Prop where
  regular : ∀ᶠ q in 𝓝 p, f.Regular k q
  mem : p ∈ m.Room ρ
  pos : 0 < f.Ω p
  vac : f.Vac μ p

def label (R : ℝ) (x : V 3) := tx (2*R) x

def slabLabels (m : Model) (b : Bend) (R δ : ℝ) := labels m (2*R) (b.cut R) δ
def depth (b : Bend) (R : ℝ) := b.index (b.cut R)

/-- Conditions on a retained piece and the incidence of the slab
marker sufficient to trim. -/
structure Certificate (m : Model) (b : Bend) (k : ℕ∞ω) (ρ δ R : ℝ)
    (f : Rig) (μ : ℝ) (X : V 4 → V 4) (r : Rail) (K : Set (V 4)) : Prop where
  low : 30 ≤ k
  high : k ≤ ∞
  positive : 0 < μ
  gap : 0 < δ
  base : Base f.g K
  works : ∀ p ∈ K, r.Works f.g p
  sound : ∀ p ∈ K, Sound m k ρ f μ p
  bottom : ∀ x, rad x ≤ depth b R → (tx 0 x ∈ K ↔ tx 0 x ∈ m.K)
  lane : ∀ p ∈ m.Lane (-δ) R, X p ∈ K
  nested : Nested m (2*R) (b.cut R)
  radius : 0 < depth b R
  surface : ∀ x ∈ slabLabels m b R 0,
    let p := label R x
    ContDiffAt ℝ 1 X p ∧
    Sliced (Coord.pullback X f.g p) ∧
    (Cone.ofSlice (f.g (X p))).time (pd 0 X p) ∧
    r.Works f.g (X p) ∧
    (rad x = b.cut R → X p = b.seat x) ∧
    (rad x < b.cut R → 0 < X p 0)
  main : ∀ x ∈ slabLabels m b R δ, X (label R x) ∈ K
  late : ∀ x ∈ slabLabels m b R 0,
    m.quiet = false → 2*R - rad x = m.late x →
    let p := X (label R x)
    p ∉ K ∧ rad (r.proj p) < depth b R ∧
      ∀ y ∈ slabLabels m b R δ, r.proj p ≠ r.proj (X (label R y))

/-! ## Passage to a wall piece -/

lemma base_piece {L : Set (V 4)} (base : Base f.g L) (low : 30 ≤ k) (high : k ≤ ∞)
    (pos : 0 < μ) (sound : ∀ p ∈ L, Sound m k ρ f μ p) :
    (f.piece μ L).Ok k := by
  let W := f.wall μ
  let U := interior {p | f.Regular k p ∧ 0 < W.Ω p ∧
    Coord.ricci f.phys p = (-3 * μ^2) • f.phys p}
  have op : IsOpen U := isOpen_interior
  have sub : L ⊆ U := by
    intro p hp
    have s := sound p hp
    have c := s.regular.self_of_nhds.cd_Ω.continuousAt.eventually (lt_mem_nhds s.pos)
    exact mem_interior_iff_mem_nhds.mpr
      (s.regular.and ((c.mono fun _ h => div_pos h pos).and s.vac))
  have reg (p) (hp : p ∈ U) : f.Regular k p := (interior_subset hp).1
  have positive (p) (hp : p ∈ U) : 0 < W.Ω p := (interior_subset hp).2.1
  have noface (p) (hp : p ∈ W.face U) : False := (positive p hp.1).ne' hp.2
  have wg (p) (hp : p ∈ U) : W.g.mat p = μ^2 • f.phys p := by
    change (if 0 < W.Ω p then (W.Ω p ^ 2)⁻¹ else 1) • f.g p =
      μ^2 • (f.Ω p)⁻¹^2 • f.g p
    rw [ite_eq_left (positive p hp), smul_smul]
    rw [show W.Ω p = f.Ω p / μ from rfl, div_pow, inv_div, inv_pow, div_eq_mul_inv]
  have d : W.Dirichlet k U := {
    low := le_trans (by decide) low
    high := high
    isOpen := ⟨fun p hp => (positive p hp).le, fun _ hp => mem_nhdsWithin_of_mem_nhds (op.mem_nhds hp)⟩
    regularNear := ⟨_,subset_rfl,
      Rep.regular_of_sliced f.g op
        (fun p hp => (reg p hp).cd_g.contDiffWithinAt) (fun p hp => (reg p hp).sliced)⟩
    cdNear := ⟨_,op,subset_rfl,(cdOn_iff_contDiffOn (flat 4) line).mpr
      (fun p hp => ((reg p hp).cd_Ω.div_const μ).contDiffWithinAt)⟩
    transverse := fun p hp => (noface p hp).elim
    param_exists := fun p hp => (noface p hp).elim
  }
  have ok : W.Local k U := by
    refine ⟨d, d.toBasic.phys, ?_⟩
    intro p hp
    replace hp := interior_subset hp
    have e : W.g.mat =ᶠ[𝓝 p] (μ^2) • f.phys := eventually_of_mem (op.mem_nhds hp) wg
    rw [Mfd.ricci_flat, Coord.ricci_congr e, Coord.ricci_smul (pow_ne_zero _ pos.ne'),
      (interior_subset hp).2.2, wg p hp, smul_smul]
  have slice (p) (hp : p ∈ L) := (base.healthy p hp).sliced.self_of_nhds
  refine {
    low := low
    around := ⟨U,ok,sub⟩
    compact := base.compact
    temporal := ⟨_,Lor.temporalOn_ofSlice slice⟩
    entry := fun _ h => h.1
    compact_entry := base.compact.inter_right
      (isClosed_eq (continuous_apply 0) continuous_const)
    down := ?_
  }
  rintro p ⟨hp,ne⟩
  have pt : 0 < p 0 := (base.time _ hp).lt_of_ne (fun e => ne ⟨hp,e.symm⟩)
  obtain ⟨V,v,down⟩ := base.down p hp pt
  exact ⟨V,mem_nhdsWithin_of_mem_nhds v,down⟩

/-! ## Sufficiency of the certificate -/

lemma slice_positive {g : MetricField} {x : V 3}
    (cd : DifferentiableAt ℝ X (tx t x))
    (s : Sliced (Coord.pullback X g (tx t x))) :
    (pull (g (X (tx t x))) (jacmat (X ∘ tx t) x)).PosDef := by
  have d : DifferentiableAt ℝ (tx t) x := (differentiableAt_const _).tx differentiableAt_id
  rw [jacmat_comp cd d, jacmat_tx_eq_sliceIncl, ← sliceMetric_pull]
  exact s.sliceMetric_posDef

theorem Certificate.finish [RailAPI] {r : Rail} {K : Set (V 4)}
    (h : Certificate m b k ρ δ R f μ X r K) :
    ∃ L, Stopped m b k ρ δ R f μ X L := by
  let w : Window := {
    g := f.g
    K := K
    r := r
    S := X ∘ label R
    Z := slabLabels m b R 0
    M := slabLabels m b R δ
    C := b.cut R
    D := depth b R
  }
  have hw : w.Good := by
    refine {
      base := h.base
      works := h.works
      compact := h.nested.compact
      C := h.nested.pos
      D := h.radius
      sub := labels_sub h.gap.le
      radius := fun _ hx => hx.1
      outer := ?_
      reaches := fun _ hx => h.nested.reaches h.gap.le hx
      cd := fun x hx => (h.surface x hx).1.comp _ (contDiffAt_const.tx contDiffAt_id)
      spacelike := fun x hx => slice_positive
        (h.surface x hx).1.differentiableAt_one (h.surface x hx).2.1
      rail := fun x hx => (h.surface x hx).2.2.2.1
      nonneg := ?_
      edge := ?_
      main := h.main
    }
    · intro x e
      have n := h.nested.full e
      have s := (h.surface x (n.self_of_nhds e.le)).2.2.2.2.1 e
      rw [Bend.seat, Bend.seat3, e] at s
      exact ⟨n,s⟩
    · intro x hx
      obtain ⟨eq,lt⟩ := (h.surface x hx).2.2.2.2
      rcases hx.1.eq_or_lt with e|l
      · exact (congrArg (· 0) (eq e)).ge
      · exact (lt l).le
    · rintro x ⟨m,lt,ni⟩
      obtain ⟨q,e⟩ := h.nested.edge m lt ni
      exact h.late x m q e
  have label_view (p) (hp : p ∈ m.Marker b δ R) :
      ∃ x ∈ w.M, x ∈ w.Z ∧ p = label R x := by
    have e : p = tx (2*R) (sp p) := by rw [← hp.1, tx_sp]
    have xm := tx_marker.mp (e ▸ hp)
    exact ⟨_,xm,hw.sub xm,e⟩
  refine ⟨w.stop,{
    piece := base_piece hw.stopped h.low h.high h.positive (fun _ hp => h.sound _ hp.1)
    mem := fun p hp => ⟨(h.sound p hp.1).mem,h.base.time _ hp.1,(h.sound p hp.1).pos⟩
    sliced := fun _ hp => (h.base.healthy _ hp.1).sliced.self_of_nhds
    bottom := fun x => (hw.bottom x).trans (and_congr_left (h.bottom x))
    marker := ?_
    injOn := ?_
    below := ?_
    pos := ?_
    seat := ?_
    sign := ?_
    slab := fun p hp => (h.sound _ (h.lane p hp)).vac
  }⟩
  all_goals
    intro p hp
    obtain ⟨x,xm,xz,rfl⟩ := label_view p hp
  · exact hw.marker xm
  · intro q hq e
    obtain ⟨y,ym,_,rfl⟩ := label_view q hq
    exact congrArg _ (hw.injOn xm ym e)
  · exact hw.below xm (fun _ => rfl) (h.surface x xz).1 (h.surface x xz).2.2.1
  · simpa only [label, sp_tx] using (h.surface x xz).2.2.2.2.2
  · simpa only [label, sp_tx] using (h.surface x xz).2.2.2.2.1
  · exact (h.surface x xz).2.2.1.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Trim
