module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search.ImEncode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnaRedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalClassical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchIFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerReport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffReal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalGeo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic

/-!
# Identifying computable observations by geometric uniqueness

Our variant of Im3. For the late launches in the
asymptotically flat construction, we show the conditions of
`Ana.ImEncode` hold for the search problem of `Ana.Search`, and obtain
the red trajectory observables as computable reals/functions if
the data are computable.

* Given a search candidate, place it in M by embedding the candidate
  cylinder (trimmed so the cylinder data are Cauchy). This provides
  a null geodesic in M with known launch position, velocity, lifetime,
  Jacobi norms. The decay test implies it's the red geodesic, hence the
  readings are unique.
* Check the contracting chamber estimates provide the bounds and the
  geodesic guaranteeing the search has a solution.
* Apply ImEncode (effective compactness) for the computational claim.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

section

open _root_.Set _root_.Filter Topology
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff

variable {d : Data} {δ j C : ℝ} {c : Cand}

abbrev Cand.gL (c : Cand) : Lor (flat 4) := Lor.ofSlice c.g

lemma Weak.ricciFlat (h : Weak d δ j C c) : c.gL.RicciFlat 40 (cyl δ) where
  toRegular := Lor.regular_ofSlice (fun _ hx => h.sliced hx) (isOpen_cyl _)
    (fun x hx => (h.reg x hx).contDiffWithinAt)
  ricci x hx := by
    rw [Mfd.ricci, Mfd.inChart_flat]
    exact h.vac x hx

lemma Weak.temporal (h : Weak d δ j C c) :
    c.gL.TemporalOn (fun x : V 4 => x 0) (cyl δ) :=
  Lor.temporalOn_ofSlice fun _ hx => h.sliced hx

namespace Cut

/-! ## The truncated cylinder and collar

Take a weak search candidate. On a slightly smaller disk `D` we
construct an open development `U` of the data restricted to `D`,
containing the entire candidate ray. Keeping the same disk at each
positive time works because causality along the rim is outward,
but at negative times we use a collar whose lateral edge is a
temporal level set, to make the time-zero surface Cauchy.
-/

def R : ℝ := 0.1255

lemma R_pos : 0 < R := by norm_num [R]
lemma R_lt : R < 0.126 := by norm_num [R]

def r (x : V 4) := rad (sp x)
def r2 (x : V 4) := r x ^ 2

lemma r_nonneg (x) : 0 ≤ r x := rad_nonneg _
lemma continuous_r : Continuous r := continuous_rad.comp continuous_sp
lemma smooth_r2 : ContDiff ℝ 1 r2 := contDiff_sq_rad.comp contDiff_sp

def slab (a b s : ℝ) : Set (V 4) := {x | x 0 ∈ Icc a b ∧ r x ≤ s}

lemma compact_slab (a b s) : IsCompact (slab a b s) := by
  have : slab a b s = (fun z : ℝ × V 3 => tx z.1 z.2) '' (Icc a b ×ˢ {y | rad y ≤ s}) := by
    ext x
    refine ⟨fun hx => ⟨(x 0, sp x), hx, tx_sp _⟩, ?_⟩
    rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    exact ⟨ht, by simpa only [mem_ofPred_eq, r, sp_tx] using hy⟩
  rw [this]
  exact (isCompact_Icc.prod (isCompact_rad_le _)).image (continuous_fst.tx continuous_snd)

def barrier (ε : ℝ) (x : V 4) := x 0 + ε * (R ^ 2 - r2 x)

def U (δ ε : ℝ) : Set (V 4) :=
  {x | -δ / 2 < x 0 ∧ r x < R ∧ 0 < barrier ε x}

lemma continuous_barrier (ε) : Continuous (barrier ε) :=
  (continuous_apply 0).add (continuous_const.mul (continuous_const.sub smooth_r2.continuous))

lemma isOpen_U (δ ε) : IsOpen (U δ ε) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_r continuous_const).inter
      (isOpen_lt continuous_const (continuous_barrier _)))

variable {ε : ℝ} {x : V 4}

lemma sub (hδ : 0 < δ) : U δ ε ⊆ cyl δ :=
  fun _ hx => ⟨lt_trans (by linarith only [hδ]) hx.1, hx.2.1.trans R_lt⟩

lemma mem_pos (hδ : 0 < δ) (hε : 0 < ε) (ht : 0 ≤ x 0) (hr : r x < R) :
    x ∈ U δ ε :=
  ⟨by linarith only [hδ, ht], hr,
    add_pos_of_nonneg_of_pos ht (mul_pos hε (sub_pos.mpr
      ((sq_lt_sq₀ (r_nonneg _) R_pos.le).mpr hr)))⟩

lemma mem_neg (hε : 0 < ε) (ht : x 0 ∈ Ioc (-δ / 2) 0) (hb : 0 < barrier ε x) :
    x ∈ U δ ε := by
  refine ⟨ht.1, (sq_lt_sq₀ (r_nonneg _) R_pos.le).mp ?_, hb⟩
  by_contra! h
  exact hb.not_ge (add_nonpos ht.2 (mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr h)))

lemma exists_barrier [Lor.PathTheory] (h : Weak d δ j C c) (hδ : 0 < δ) :
    ∃ ε > 0, c.gL.TemporalOn (barrier ε) (slab (-δ / 2) 0 R) := by
  have hs : slab (-δ / 2) 0 R ⊆ cyl δ :=
    fun _ hx => ⟨lt_of_lt_of_le (by linarith only [hδ]) hx.1.1, hx.2.trans_lt R_lt⟩
  have hsmooth : ContDiff ℝ 1 (fun y => R ^ 2 - r2 y) := contDiff_const.sub smooth_r2
  have ev : ∀ᶠ ε in 𝓝 0, c.gL.TemporalOn (barrier ε) (slab (-δ / 2) 0 R) :=
    (h.temporal.mono hs).perturb (h.ricciFlat.toGoodOn.mono hs) (compact_slab ..)
      (fun _ _ => (cdAt_iff_contDiffAt (flat 4) line).mpr hsmooth.contDiffAt)
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
  exact (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists

/-! ## Outward condition -/

lemma temporal_r2 (h : Weak d δ j C c) (hx : x ∈ cyl δ)
    (ht : 0 < x 0) (hr : 0.125 < r x) :
    c.gL.TemporalAt r2 x := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr smooth_r2.contDiffAt, fun v hv hv0 => ?_⟩
  rw [jac_mulVec, linChart_symm_flat, linChart_line]
  have he : fderiv ℝ r2 x v = 2 * (sp x ⬝ᵥ sp v) := by
    have ds : Differentiable ℝ (fun y : V 3 => rad y ^ 2) :=
      (contDiff_sq_rad (k := 1)).differentiable one_ne_zero
    change fderiv ℝ ((fun y => rad y ^ 2) ∘ spCLM 3) x v = _
    rw [fderiv_comp x (ds _) (spCLM 3).differentiableAt, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, fderiv_sq_rad]; rfl
  rw [he]
  have hv0' := (h.sliced hx).causal_pos hv hv0
  have hv' : v 0 ≤ 1000000 * (sp x ⬝ᵥ sp v) := by
    have hc : IsClosed {w : V 4 | w 0 ≤ 1000000 * (sp x ⬝ᵥ sp w)} :=
      isClosed_le (continuous_apply 0)
        (continuous_const.mul (continuous_const.dotProduct continuous_sp))
    have hcl : v ∈ closure {w | (c.gL.cone x).time w} := by
      rw [(h.ricciFlat.good _ hx).closure_time]
      exact hv
    exact closure_minimal (fun w hw => h.out x hx ht hr w hw.1 hw.2) hc hcl
  linarith only [hv0', hv']

lemma clipped_le (h : Weak d δ j C c) {y : V 4} {s : ℝ} (hs : 0.125 < s)
    (hc : c.gL.Causal (cyl δ ∩ {p : V 4 | 0 < p 0}) x y) :
    max s (r x) ≤ max s (r y) := by
  refine hc.of_local (fun a b => max s (r a) ≤ max s (r b)) (fun h => h.trans) ?_
  intro p _
  rcases lt_or_ge (r p) s with hp | hp
  · refine ⟨{z | r z < s}, (isOpen_lt continuous_r continuous_const).mem_nhds hp, ?_⟩
    intro a b hab
    have ha : r a < s := hab.left_mem.2
    rw [max_eq_left ha.le]
    exact le_max_left ..
  · refine ⟨{z | 0.125 < r z},
      (isOpen_lt continuous_const continuous_r).mem_nhds (hs.trans_le hp), ?_⟩
    intro a b hab
    have le : r2 a ≤ r2 b := hab.temporal_le
      (fun _ hz => temporal_r2 h hz.1.1 hz.1.2 hz.2)
    exact max_le_max le_rfl ((sq_le_sq₀ (r_nonneg _) (r_nonneg _)).mp le)

/-! ## Cauchy property -/

def D : Set (V 3) := {x | rad x < R}

lemma sub_disk (hδ : 0 < δ) (hε : 0 < ε) : tx 0 '' D ⊆ U δ ε := by
  rintro _ ⟨x, hx, rfl⟩
  apply mem_pos hδ hε (le_of_eq (tx_zero ..).symm)
  rw [r, sp_tx]; exact hx

section

variable [Lor.LimitAPI] (h : Weak d δ j C c) (hδ : 0 < δ) (hε : 0 < ε)
  {p : ℝ → V 4} (hp : c.gL.Line (U δ ε) p)
include h hδ hε hp

lemma meets_pos (hb : c.gL.TemporalOn (barrier ε) (slab (-δ / 2) 0 R)) :
    ∃ t, 0 ≤ p t 0 := by
  by_contra! hall
  -- Would be trapped to the future where time and barrier are bounded below.
  let K := slab (p 0 0) 0 R ∩ {x | barrier ε (p 0) ≤ barrier ε x}
  have hc : IsCompact K := (compact_slab ..).inter_right
    (isClosed_le continuous_const (continuous_barrier _))
  have h0 := hp.mem 0
  have hK : K ⊆ U δ ε := fun _ hx =>
    mem_neg hε ⟨h0.1.trans_le hx.1.1.1, hx.1.1.2⟩ (h0.2.2.trans_le hx.2)
  have hs := sub (ε := ε) hδ
  have hT := h.temporal.mono hs
  have hS := hT.stronglyCausal (h.ricciFlat.toGoodOn.mono hs)
  obtain ⟨t, ht, hn⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hp.ray.escapes hS hc hK)).exists
  apply hn
  refine ⟨⟨⟨(hp.causal ht).temporal_le hT, (hall t).le⟩, (hp.mem t).2.1.le⟩, ?_⟩
  exact hp.causalOn.test_le (barrier ε) ht (subset_univ _) fun i _ =>
    (hb _ ⟨⟨(hp.mem i).1.le, (hall i).le⟩, (hp.mem i).2.1.le⟩).wTimeAt

lemma meets_neg : ∃ t, p t 0 ≤ 0 := by
  by_contra! hall
  -- Would be trapped to the past, by monotonicity of the clipped radius.
  obtain ⟨s, hs, hsR⟩ := exists_between (show (0.125 : ℝ) < R by norm_num [R])
  let K := slab 0 (p 0 0) (max s (r (p 0)))
  have hK : K ⊆ U δ ε := fun _ hx =>
    mem_pos hδ hε hx.1.1 (hx.2.trans_lt (max_lt hsR (hp.mem 0).2.1))
  have hu := sub (ε := ε) hδ
  have hT := h.temporal.mono hu
  have hS := hT.stronglyCausal (h.ricciFlat.toGoodOn.mono hu)
  obtain ⟨t, ht, hn⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hp.reverse.ray.escapes hS.reverse (compact_slab ..) hK)).exists
  have ht' := neg_nonpos.mpr ht
  apply hn
  refine ⟨⟨(hall (-t)).le, (hp.causal ht').temporal_le hT⟩,
    (le_max_right ..).trans (clipped_le h hs ?_)⟩
  exact hp.causalOn.causal_of_le (fun i _ => ⟨hu (hp.mem i), hall i⟩) ht' (subset_univ _)

end

lemma cauchy [Lor.PathTheory] [Lor.LimitAPI] (h : Weak d δ j C c)
    (hδ : 0 < δ) (hε : 0 < ε) (hb : c.gL.TemporalOn (barrier ε) (slab (-δ / 2) 0 R)) :
    c.gL.Cauchy (U δ ε) (tx 0 '' D) where
  subset := sub_disk hδ hε
  acausal := by
    have hs := sub (ε := ε) hδ
    have ht := h.temporal.mono hs
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ _ h₁ h₂
    by_contra ne
    have hlt := h₁.temporal_lt (h.ricciFlat.toGoodOn.mono hs) ht ne
    exact (lt_irrefl (0 : ℝ)) (hlt.trans_le (h₂.temporal_le ht))
  meets p hp := by
    obtain ⟨t, ht⟩ := meets_neg h hδ hε hp
    obtain ⟨u, hu⟩ := meets_pos h hδ hε hp hb
    obtain ⟨v, _, hv⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ u)
      ((continuous_apply (0 : Fin 4)).comp hp.continuous).continuousOn ⟨ht, hu⟩
    refine ⟨v, sp (p v), (hp.mem v).2.1, ?_⟩
    exact (show p v 0 = 0 from hv) ▸ tx_sp (p v)

lemma open_D : IsOpen D := isOpen_lt continuous_rad continuous_const

lemma connected_disk : IsConnected (tx 0 '' D) := by
  have hc : Convex ℝ D := by
    rintro x hx y hy a b ha hb hab
    refine (rad_add_le (a • x) (b • y)).trans_lt ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact convex_Iio R (show rad x < R from hx) (show rad y < R from hy) ha hb hab
  have h0 : 0 ∈ D := rad_zero.trans_lt R_pos
  exact (hc.isConnected ⟨_, h0⟩).image _ (continuous_const.tx continuous_id).continuousOn

end Cut

/-! ## Embedding and the launch vector -/

open Cut

lemma cd_tx {k : ℕ∞ω} (x : V 3) : CdAt (flat 3) (flat 4) k (tx 0) x :=
  (cdAt_iff_contDiffAt (flat 3) (flat 4)).mpr (contDiff_const.tx contDiff_id).contDiffAt

lemma emb_tx : IsEmbedding (D.domRestrict (tx 0)) :=
  (Function.LeftInverse.isEmbedding (sp_tx 0 (n := 3)) continuous_sp
    (continuous_const.tx continuous_id)).comp IsEmbedding.subtypeVal

lemma Weak.tx_base (h : Weak d δ j C c) : tx 0 c.base = c.p 0 := by
  calc
    tx 0 c.base = tx (c.p 0 0) c.base := congrArg (fun t => tx t c.base) h.seam.symm
    _ = _ := tx_sp _

lemma Weak.base_mem (h : Weak d δ j C c) : c.base ∈ D :=
  (h.stays 0 le_rfl).trans_lt (by norm_num [R])

lemma Weak.mem_U (h : Weak d δ j C c) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (q : ℝ) (hq : 0 ≤ q) : c.p q ∈ U δ ε :=
  mem_pos hδ hε (h.clock q hq) ((h.stays q hq).trans_lt (by norm_num [R]))

variable {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N}

section

variable [SecondAPI] [SurfaceAPI]

lemma first_tx (a : G) (x : V 3) :
    (Lor.ofSlice a).first (flat 3) (tx 0) x = sliceMetric (a (tx 0 x)) := by
  rw [Lor.flat_first, Coord.slice_pullback]; rfl

lemma data_tx {a : G} {x : V 3} (hx : Sliced (a (tx 0 x))) :
    (Lor.ofSlice a).data (tx 0) x = Coord.sliceData a 0 x := by
  rw [Lor.data, Lor.dataK, first_tx, Lor.flat_second, Lor.ofSlice_normal_tx _ _ _ hx]; rfl

lemma Weak.eq_data (h : Weak d δ j C c) (hδ : 0 < δ) :
    EqOn (c.gL.data (tx 0)) d D := by
  intro x hx
  have hx' := lt_trans hx R_lt
  exact (data_tx (h.sliced (tx_mem (neg_neg_of_pos hδ) hx'))).trans (h.data x hx')

lemma Weak.launch_push (h : Weak d δ j C c) (hδ : 0 < δ)
    (hM : g.MG M σ) {f : V 4 → N} {W : Set (V 4)}
    (hi : c.gL.LocalIso g 40 W M f) (he : EqOn (f ∘ tx 0) σ D)
    (h0 : c.p 0 ∈ W) :
    jac (flat 4) N f (c.p 0) *ᵥ c.v 0 =
      g.normal (flat 3) σ c.base + jac (flat 3) N σ c.base *ᵥ c.dir := by
  have he' : f ∘ tx 0 =ᶠ[𝓝 c.base] σ :=
    (open_D.eventually_mem h.base_mem).mono fun _ hx => he hx
  rw [h.launch]
  rw [← h.tx_base] at h0 ⊢
  have hs : Sliced (c.g (tx 0 c.base)) :=
    h.tx_base.symm ▸ h.sliced (h.p_mem hδ le_rfl)
  have hd : (c.gL.first (flat 3) (tx 0) c.base).PosDef := by
    unfold Cand.gL
    rw [first_tx]
    exact hs.sliceMetric_posDef
  have hn := hi.normal_comp (hM.good _ (hi.mapsTo h0)) (cd_tx _) h0 hd
  have hj : jac (flat 3) (flat 4) (tx 0) c.base *ᵥ c.dir = tx 0 c.dir :=
    jacmat_tx_mulVec 0 _ _
  rw [Matrix.mulVec_add, ← hj, ← Lor.ofSlice_normal_tx _ _ _ hs,
    ← Lor.normal_congr (g := g) EventuallyEq.rfl he', hn, ← jac_congr (M := flat 3) (N := N) he',
    jac_comp _ ((hi.cdAt h0).of_le (by decide)) (cd_tx _), Matrix.mulVec_mulVec]

lemma Weak.embed [Lor.PathTheory] [Lor.LimitAPI] [Cau.CBG40]
    (h : Weak d δ j C c) (hδ : 0 < δ) (hM : g.MG M σ) (hd : d = g.data σ)
    {ε : ℝ} (hε : 0 < ε) (hb : c.gL.TemporalOn (barrier ε) (slab (-δ / 2) 0 R)) :
    ∃ f : V 4 → N,
      c.gL.Regular 40 (U δ ε) ∧ c.gL.IsoEmb g 40 (U δ ε) M f ∧ EqOn (f ∘ tx 0) σ D ∧
      tangentMap (flat 4) N f ⟨c.p 0, c.v 0⟩ = Ana.launch g σ c.base c.dir := by
  subst d
  have hc := cauchy h hδ hε hb
  have ho := isOpen_U δ ε
  have hr := h.ricciFlat.mono ho (sub hδ)
  have hv : c.gL.Vacuum 40 (U δ ε) :=
    ⟨hr, hc.isConnected hr.toGoodOn ho connected_disk⟩
  obtain ⟨f, hf, he⟩ := hM.mg40.partial_terminal hv open_D
    (fun x _ => (cd_tx x).cdWithinAt)
    emb_tx hc (h.eq_data hδ)
  have hp := h.mem_U hδ hε
  refine ⟨f, hr.toRegular, hf, he,
    Tangent.ext ?_ (h.launch_push hδ hM hf.toLocalIso he (hp _ le_rfl))⟩
  rw [← h.tx_base]
  exact he h.base_mem

end

/-! ## Affine parametrization

Search works with a fixed domain [0,∞), using the log clock q.
Switch to [0,L) for the actual geodesic and Jacobi equations.
-/

section

/-- Elapsed affine time from log clock. -/
def aff (L q : ℝ) := L - rem L q

/-- Log clock from remaining affine time. -/
def fromRem (L s : ℝ) := Real.log L - Real.log s

def fromAff (L t : ℝ) := fromRem L (L - t)

variable {L q t s : ℝ}

lemma rem_pos (hL : 0 < L) (q) : 0 < rem L q := mul_pos hL (Real.exp_pos _)

lemma rem_zero (L) : rem L 0 = L := by simp [rem]

lemma rem_le (hL : 0 < L) (hq : 0 ≤ q) : rem L q ≤ L :=
  mul_le_of_le_one_right hL.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq))

lemma aff_maps (hL : 0 < L) : MapsTo (aff L) (Ici 0) (Ico 0 L) :=
  fun _ hq => ⟨sub_nonneg.mpr (rem_le hL hq), sub_lt_self _ (rem_pos hL _)⟩

lemma aff_zero (L) : aff L 0 = 0 := by rw [aff, rem_zero, sub_self]

lemma fromRem_nonneg (hs : s ∈ Ioc 0 L) : 0 ≤ fromRem L s :=
  sub_nonneg.mpr (Real.log_le_log hs.1 hs.2)

lemma fromAff_maps (L) : MapsTo (fromAff L) (Ico 0 L) (Ici 0) :=
  fun _ ht => fromRem_nonneg ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩

lemma fromAff_zero (L) : fromAff L 0 = 0 := by rw [fromAff, fromRem, sub_zero, sub_self]

lemma rem_fromRem (hL : 0 < L) (hs : 0 < s) : rem L (fromRem L s) = s := by
  rw [rem, fromRem, neg_sub, Real.exp_sub, Real.exp_log hL, Real.exp_log hs,
    mul_div_cancel₀ _ hL.ne']

lemma rem_fromAff (hL : 0 < L) (ht : t < L) : rem L (fromAff L t) = L - t :=
  rem_fromRem hL (sub_pos.mpr ht)

lemma fromRem_rem (hL : 0 < L) (q) : fromRem L (rem L q) = q := by
  rw [fromRem, rem, Real.log_mul hL.ne' (Real.exp_ne_zero _), Real.log_exp,
    ← sub_eq_add_neg _ q, sub_sub_cancel]

lemma fromAff_aff (hL : 0 < L) (q) : fromAff L (aff L q) = q := by
  rw [fromAff, aff, sub_sub_cancel, fromRem_rem hL]

lemma tendsto_rem (hL : 0 < L) : Tendsto (rem L) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [mul_zero] using! Real.tendsto_exp_neg_atTop_nhds_zero.const_mul L,
      .of_forall (rem_pos hL)⟩

lemma aff_deriv (L q) : HasDerivAt (aff L) (rem L q) q := by
  simpa only [mul_one, mul_neg, neg_neg] using!
    ((((hasDerivAt_id' q).neg).exp.const_mul L).const_sub L)

lemma fromAff_deriv (ht : t < L) : HasDerivAt (fromAff L) (L - t)⁻¹ t := by
  simpa only [neg_div, one_div, neg_neg] using!
    ((((hasDerivAt_id' t).const_sub L).log (sub_pos.mpr ht).ne').const_sub (Real.log L))

end

/-! ## Affine rays and isometries -/

section

/-- A null ray on `[0,L)`, not necessarily maximal. -/
structure Ray (g : Lor N) (M : Set N) (γ : ℝ → Tangent N) (L : ℝ) : Prop where
  pos : 0 < L
  reg : g.Regular 2 M
  geo : g.GeoOn γ (Ico 0 L)
  mem : ∀ t ∈ Ico 0 L, (γ t).base ∈ M
  causal0 : g.IsCausal (γ 0)
  null0 : g.normSq (γ 0) = 0
  ne0 : (γ 0).vec ≠ 0

/-- The Jacobi norm as a function of log clock. -/
def value (g : Lor N) (γ : ℝ → Tangent N) (L q : ℝ) :=
  g.jacNorm γ 0 (aff L q) (rem L q)

namespace Ray

variable {γ : ℝ → Tangent N} {L t q : ℝ} (h : Ray g M γ L)
include h

lemma zero_mem : 0 ∈ Ico 0 L := left_mem_Ico.mpr h.pos

lemma sub (ht : t ∈ Ico 0 L) : uIcc 0 t ⊆ Ico 0 L :=
  ordConnected_Ico.uIcc_subset h.zero_mem ht

lemma maps : MapsTo (fun t => (γ t).base) (Ico 0 L) M := fun _ => h.mem _

lemma lives [Lor.GeoCore] (ht : t ∈ Ico 0 L) : g.Lives M (γ 0) t := by
  simpa only [sub_zero] using h.geo.lives h.maps (h.sub ht)

lemma eq_flow [Lor.GeoCore] (ht : t ∈ Ico 0 L) : γ t = g.flow M (γ 0) t :=
  (h.geo.flow_eq h.reg h.maps (h.sub ht) rfl).symm

lemma value_eq [Lor.GeoCore] [Screen.API] (hq : 0 ≤ q) :
    value g γ L q = value g (g.flow M (γ 0)) L q :=
  g.jacNorm_congr fun _ ht => h.eq_flow (h.sub (aff_maps h.pos hq) ht)

lemma screen [Lor.GeoAPI] : g.ScreenPath γ (Ico 0 L) where
  ord := ordConnected_Ico
  geo := h.geo
  regular := ⟨_, h.reg, h.mem⟩
  null t ht := (h.geo.normSq h.reg h.maps (h.sub ht)).trans h.null0
  ne t ht := by
    rw [h.eq_flow ht]
    exact (h.lives ht).flow_vec_ne_zero h.reg h.ne0

lemma value_pos [Lor.GeoAPI] [Screen.API] (hq : 0 ≤ q) : 0 < value g γ L q :=
  h.screen.jacNorm_pos h.zero_mem (aff_maps h.pos hq) _

variable {N' : Mfd 4} {g' : Lor N'} {M' : Set N'} {f : N → N'}

lemma map [Lor.GeoCore] (hi : g.LocalIso g' 2 M M' f) (hg : g'.Regular 2 M') :
    Ray g' M' (tangentMap N N' f ∘ γ) L where
  pos := h.pos
  reg := hg
  geo := (hi.of_le (by decide)).geoOn h.reg hg h.geo h.maps
  mem t ht := hi.mapsTo (h.mem t ht)
  causal0 := (hi.causal_iff (h.maps h.zero_mem)).mpr h.causal0
  null0 := (hi.bil (h.maps h.zero_mem) ..).trans h.null0
  ne0 := mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (hi.det _ (h.maps h.zero_mem))) h.ne0

lemma value_map [Lor.GeoAPI] [Screen.API]
    (hi : g.LocalIso g' 2 M M' f) (hg : g'.Regular 2 M') (hq : 0 ≤ q) :
    value g' (tangentMap N N' f ∘ γ) L q = value g γ L q :=
  hi.jacNorm_map h.reg hg h.screen h.mem h.zero_mem (aff_maps h.pos hq) _

end Ray

end

/-! ## Records in coordinates -/

local notation "Curve" => ℝ → Tangent (flat 4)

section

variable {a : G} {γ : Curve} {L : ℝ} {w : ℝ → Table}
  {E : Fin 2 → V 4} {W : Set (V 4)}

structure Columns (a : G) (γ : Curve) (L : ℝ) (E : Fin 2 → V 4) (w : ℝ → Table) : Prop where
  frame : Screen.ONB (a (γ 0).base) (γ 0).vec E
  init : w 0 = start E
  pairs : ∀ b i, (Lor.ofSlice a).IsJacPair γ (Ico 0 L) (fun t => w t b i)

lemma Ray.columns [Lor.GeoAPI] [Screen.API] (h : Ray (Lor.ofSlice a) W γ L) :
    ∃ E w, Columns a γ L E w := by
  obtain ⟨E, hE⟩ := h.screen.exists_ONB h.zero_mem
  choose col hpair hinit using fun b i => h.screen.exists_jacPair h.zero_mem (start E b i)
  exact ⟨E, fun t b i => col b i t, hE, funext₂ hinit, hpair⟩

lemma Columns.norm_eq [Lor.GeoAPI] [Screen.API] (hw : Columns a γ L E w)
    (h : Ray (Lor.ofSlice a) W γ L) {q : ℝ} (hq : 0 ≤ q) :
    tableNorm (a (γ (aff L q)).base) (rem L q) (w (aff L q)) =
      value (Lor.ofSlice a) γ L q := by
  exact (h.screen.jacNorm_isGreatest h.zero_mem (aff_maps h.pos hq) hw.frame hw.pairs
    (by intro b i; rw [hw.init]; cases b <;> rfl) _).csSup_eq

def pack (γ : Curve) (w : ℝ → Table) (t : ℝ) : State :=
  (((γ t).base, (γ t).vec), w t)

lemma Columns.ode [Lor.GeoCore] [Screen.API] (hw : Columns a γ L E w)
    (h : Ray (Lor.ofSlice a) W γ L) (t : ℝ) (ht : t ∈ Ico 0 L) :
    HasDerivWithinAt (pack γ w) (rhs a (pack γ w t)) (Ico 0 L) t := by
  obtain ⟨dp, dv⟩ := (Lor.geoOn_flat_iff _).mp h.geo t ht
  unfold pack rhs
  refine (dp.prodMk dv).prodMk (hasDerivWithinAt_pi.mpr fun b =>
    hasDerivWithinAt_pi.mpr fun i => ?_)
  exact h.geo.isJacPair_flat_iff.mp (hw.pairs b i) t ht

/-- PDE tests and growth bounds aside, the ODE and its Jacobi output. -/
structure Record (γ : Curve) (c : Cand) : Prop where
  p_eq : ∀ q, c.p q = (γ (aff c.L q)).base
  v_eq : ∀ q, c.v q = (γ (aff c.L q)).vec
  frame : Screen.ONB (c.g (c.p 0)) (c.v 0) c.E
  init : (c.u 0).2 = start c.E
  ode : ∀ q : ℝ, 0 ≤ q → HasDerivWithinAt c.u (c.du q) (Ici 0) q
  value_eq : ∀ q : ℝ, 0 ≤ q → c.value q = value (Lor.ofSlice c.g) γ c.L q

/-- For building a search candidate from actual geometry. -/
theorem Ray.record [Lor.GeoAPI] [Screen.API] (h : Ray (Lor.ofSlice a) W γ L) :
    ∃ c : Cand, c.g = a ∧ c.L = L ∧ Record γ c := by
  obtain ⟨E, w, hw⟩ := h.columns
  refine ⟨⟨a, L, E, pack γ w ∘ aff L⟩, rfl, rfl,
    fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, fun _ hq => hw.norm_eq h hq⟩
  · change Screen.ONB (a (γ (aff L 0)).base) (γ (aff L 0)).vec E
    rw [aff_zero]; exact hw.frame
  · exact (congrArg w (aff_zero L)).trans hw.init
  · intro q hq
    exact (hw.ode h _ (aff_maps h.pos hq)).scomp q (aff_deriv L q).hasDerivWithinAt
      (aff_maps h.pos)

end

/-! ## Reading off the ray from a candidate -/

lemma split_deriv {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : ℝ → E × F} {y : E × F} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f y s t) :
    HasDerivWithinAt (fun r => (f r).1) y.1 s t ∧ HasDerivWithinAt (fun r => (f r).2) y.2 s t :=
  ⟨(ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h,
   (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h⟩

namespace Cand

variable (c : Cand)

def phase (q : ℝ) : Tangent (flat 4) := ⟨c.p q, c.v q⟩
def curve : Curve := c.phase ∘ fromAff c.L
def tableau (t : ℝ) := (c.u (fromAff c.L t)).2

lemma curve_zero : c.curve 0 = c.phase 0 := congrArg _ (fromAff_zero c.L)

end Cand

namespace Weak

variable (h : Weak d δ j C c) (hL : 0 < c.L)
include h hL

lemma ode_aff (t : ℝ) (ht : t ∈ Ico 0 c.L) :
    HasDerivWithinAt (c.u ∘ fromAff c.L) (rhs c.g (c.u (fromAff c.L t))) (Ico 0 c.L) t := by
  have D := (h.ode _ (fromAff_maps _ ht)).scomp t (fromAff_deriv ht.2).hasDerivWithinAt
    (fromAff_maps c.L)
  rwa [Cand.du, rem_fromAff hL ht.2, inv_smul_smul₀ (sub_pos.mpr ht.2).ne'] at D

lemma geo [Lor.GeoCore] : c.gL.GeoOn c.curve (Ico 0 c.L) :=
  (Lor.geoOn_flat_iff _).mpr fun t ht => split_deriv (split_deriv (h.ode_aff hL t ht)).1

lemma columns [Lor.GeoCore] [Screen.API] :
    Columns c.g c.curve c.L c.E c.tableau where
  frame := by rw [Cand.curve_zero]; exact ⟨h.orth, h.ortho⟩
  init := by rw [Cand.tableau, fromAff_zero, h.init]
  pairs b i := (h.geo hL).isJacPair_flat_iff.mpr fun t ht =>
    hasDerivWithinAt_pi.mp
      (hasDerivWithinAt_pi.mp (split_deriv (h.ode_aff hL t ht)).2 b) i

omit hL in
lemma initial_pos (hδ : 0 < δ) : 0 < c.v 0 0 := by
  rw [h.launch, Pi.add_apply, tx_zero, add_zero]
  exact (h.sliced (h.p_mem hδ le_rfl)).sliceNormal_time.2

lemma ray [Lor.GeoCore] (hδ : 0 < δ) {W : Set (V 4)}
    (hr : c.gL.Regular 2 W) (hm : ∀ q : ℝ, 0 ≤ q → c.p q ∈ W) :
    Ray c.gL W c.curve c.L where
  pos := hL
  reg := hr
  geo := h.geo hL
  mem _ ht := hm _ (fromAff_maps _ ht)
  causal0 := by
    rw [Cand.curve_zero]
    exact (h.sliced (h.p_mem hδ le_rfl)).causal_iff.mpr ⟨h.null.le, (h.initial_pos hδ).le⟩
  null0 := by rw [Cand.curve_zero]; exact h.null
  ne0 := by rw [Cand.curve_zero]; exact fun hz => (h.initial_pos hδ).ne' (congrFun hz 0)

lemma value_eq [Lor.GeoAPI] [Screen.API]
    {W : Set (V 4)} (hr : Ray c.gL W c.curve c.L) {q : ℝ} (hq : 0 ≤ q) :
    c.value q = value c.gL c.curve c.L q := by
  have e := (h.columns hL).norm_eq hr hq
  have hc : c.curve (aff c.L q) = c.phase q := congrArg _ (fromAff_aff hL q)
  rw [hc, Cand.tableau, fromAff_aff hL] at e
  exact e

omit hL in
/-- Place the candidate ray in M, preserving launch and Jacobi norm. -/
theorem lift [Lor.GeoAPI] [Screen.API] [Lor.PathTheory] [Lor.LimitAPI]
    [SecondAPI] [SurfaceAPI] [Cau.CBG40]
    (hδ : 0 < δ) (hC : 0 < C) (hM : g.MG M σ) (hd : d = g.data σ) :
    ∃ γ, Ray g M γ c.L ∧
      γ 0 = ⟨σ c.base, g.normal (flat 3) σ c.base + jac (flat 3) N σ c.base *ᵥ c.dir⟩ ∧
      ∀ q : ℝ, 0 ≤ q → c.value q = value g γ c.L q := by
  have hL := (inv_pos.mpr hC).trans_le h.Lb
  obtain ⟨ε, hε, hb⟩ := exists_barrier h hδ
  obtain ⟨f, hw, hi, -, hv⟩ := h.embed hδ hM hd hε hb
  have hr := h.ray hL hδ (hw.of_le (by decide)) (h.mem_U hδ hε)
  have hi' : c.gL.LocalIso g 2 (U δ ε) M f := hi.toLocalIso.of_le (by decide)
  have hg := hM.toRegular.two
  refine ⟨_, hr.map hi' hg, ?_, ?_⟩
  · rw [Function.comp_apply, Cand.curve_zero]
    exact hv
  · intro q hq
    exact (h.value_eq hL hr hq).trans (hr.value_map hi' hg hq).symm

end Weak

/-! ## Bounds for search

For geometry ⇒ search, we have a geodesic on [0,L) and a velocity bound
of the form V/s, s remaining affine time. The Jacobi equation in log
clock has coefficients growing at most exponentially: s times terms
at worst quadratic in velocity. This gives a crude double exponential
for the entire ODE record.
-/

open Real (exp)

lemma le_exp (x : ℝ) : x ≤ exp x := (le_add_of_nonneg_right zero_le_one).trans
  (Real.add_one_le_exp _)

/-- Gronwall at double exponential scale. -/
lemma double_exp_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f f' : ℝ → X} (h : ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt f (f' x) (Ici 0) x)
    {A : ℝ} (hA : 0 ≤ A)
    (h' : ∀ x : ℝ, 0 ≤ x → ‖f' x‖ ≤ A * exp x * ‖f x‖) :
    ∀ᶠ C in atTop, ∀ x : ℝ, 0 ≤ x →
      ‖f x‖ ≤ exp (expo C x) ∧ ‖f' x‖ ≤ exp (expo C x) := by
  obtain ⟨B, hB⟩ := exists_gt (max ‖f 0‖ A)
  obtain ⟨hB0, hBA⟩ := max_lt_iff.mp hB
  filter_upwards [eventually_ge_atTop (A + B), eventually_ge_atTop (1 : ℝ)] with C hC hC1
  intro x hx
  have hfx : ‖f x‖ ≤ exp (B * exp x) := by
    have D (t : ℝ) : HasDerivAt (fun x => exp (B * exp x)) (exp (B * exp t) * (B * exp t)) t :=
      ((Real.hasDerivAt_exp t).const_mul B).exp
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f' := f') ?_ ?_ ?_ D ?_
      (right_mem_Icc.mpr hx)
    · exact fun t ht => (h t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
    · exact fun t ht => (h t ht.1).mono (Ici_subset_Ici.mpr ht.1)
    · simpa only [Real.exp_zero, mul_one] using hB0.le.trans (le_exp _)
    · intro t ht he
      refine (h' t ht.1).trans_lt ?_
      rw [he, mul_comm (exp _)]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hBA (Real.exp_pos _))
        (Real.exp_pos _)
  have bound : A * exp x + B * exp x ≤ expo C x := by
    rw [← add_mul, expo, abs_of_nonneg hx, mul_add, mul_one, Real.exp_add]
    exact mul_le_mul (hC.trans (le_exp _)) (Real.exp_le_exp.mpr (le_mul_of_one_le_left hx hC1))
      (Real.exp_pos _).le (Real.exp_pos _).le
  constructor
  · exact hfx.trans (Real.exp_le_exp.mpr
      ((le_add_of_nonneg_left (mul_nonneg hA (Real.exp_pos x).le)).trans bound))
  · refine (h' x hx).trans (le_trans ?_ (Real.exp_le_exp.mpr bound))
    rw [Real.exp_add]
    exact mul_le_mul (le_exp _) hfx (norm_nonneg _) (Real.exp_pos _).le

/-- Pointwise coefficients of the affine geodesic and Jacobi equations are bounded. -/
structure CoeffBound (a : G) (x : V 4) (K : ℝ) : Prop where
  christ : ∀ v w, ‖Coord.christApply a x v w‖ ≤ K * ‖v‖ * ‖w‖
  curv : ∀ v w, ‖Coord.riemannOp a x v v w‖ ≤ K * ‖v‖ * ‖v‖ * ‖w‖

lemma CoeffBound.rhs_le {a : G} {K : ℝ} {u : State} (h : CoeffBound a u.1.1 K) (hK : 0 ≤ K) :
    ‖rhs a u‖ ≤ (1 + K * ‖u.1.2‖ * ‖u.1.2‖ + K * ‖u.1.2‖) * ‖u‖ := by
  let v := u.1.2
  let B := K * ‖v‖ * ‖v‖ * ‖u‖
  let D := K * ‖v‖ * ‖u‖
  have hkv : 0 ≤ K * ‖v‖ := by positivity
  have hkvv := mul_nonneg hkv (norm_nonneg v)
  have hB : 0 ≤ B := mul_nonneg hkvv (norm_nonneg _)
  have hD : 0 ≤ D := mul_nonneg hkv (norm_nonneg _)
  have ht := add_nonneg (norm_nonneg u) hB
  have hv : ‖v‖ ≤ ‖u‖ := (le_max_right ..).trans (le_max_left ..)
  have hc (w) (hw : ‖w‖ ≤ ‖u‖) : ‖Coord.christApply a u.1.1 v w‖ ≤ D :=
    (h.christ v w).trans (mul_le_mul_of_nonneg_left hw hkv)
  rw [add_mul, add_mul, one_mul]
  change ‖rhs a u‖ ≤ ‖u‖ + B + D
  refine max_le (max_le ?_ ?_) ?_
  · exact (hv.trans (le_add_of_nonneg_right hB)).trans (le_add_of_nonneg_right hD)
  · simpa only [rhs, norm_neg] using! (hc _ hv).trans (le_add_of_nonneg_left ht)
  · have ht' := add_nonneg ht hD
    refine (pi_norm_le_iff_of_nonneg ht').mpr fun b =>
      (pi_norm_le_iff_of_nonneg ht').mpr fun i => ?_
    have hw : ‖u.2 b i‖ ≤ ‖u‖ := (norm_le_pi_norm _ _).trans
      ((norm_le_pi_norm _ _).trans (le_max_right ..))
    obtain ⟨hw1, hw2⟩ : ‖(u.2 b i).1‖ ≤ ‖u‖ ∧ ‖(u.2 b i).2‖ ≤ ‖u‖ := max_le_iff.mp hw
    have hc' := (h.curv v _).trans (mul_le_mul_of_nonneg_left hw1 hkvv)
    change ‖columnResult ..‖ ≤ _
    exact max_le
      ((norm_sub_le ..).trans (add_le_add
        (hw2.trans (le_add_of_nonneg_right hB)) (hc _ hw1)))
      ((norm_sub_le ..).trans (add_le_add
        (hc'.trans (le_add_of_nonneg_left (norm_nonneg u))) (hc _ hw2)))

lemma Cand.growth {K V₀ : ℝ} (hL : 0 < c.L)
    (h : ∀ q : ℝ, 0 ≤ q → HasDerivWithinAt c.u (c.du q) (Ici 0) q)
    (hK : 0 ≤ K) (hk : ∀ q : ℝ, 0 ≤ q → CoeffBound c.g (c.p q) K)
    (hV : 0 ≤ V₀) (hv : ∀ q : ℝ, 0 ≤ q → rem c.L q * ‖c.v q‖ ≤ V₀) :
    ∀ᶠ C in atTop, ∀ q : ℝ, 0 ≤ q →
      ‖c.u q‖ ≤ exp (expo C q) ∧ ‖c.du q‖ ≤ exp (expo C q) := by
  let D := V₀ / c.L
  have hD : 0 ≤ D := div_nonneg hV hL.le
  apply double_exp_bound (A := c.L + K * V₀ * D + K * V₀) h (by positivity)
  intro q hq
  have hq1 := Real.one_le_exp hq
  have hs := rem_pos hL q
  rw [Cand.du, norm_smul, Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left ((hk q hq).rhs_le (u := c.u q) hK) hs.le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hd : ‖c.v q‖ ≤ D * exp q := by
    apply le_of_mul_le_mul_left _ hs
    rw [show rem c.L q * (D * exp q) = V₀ by
      unfold rem D; rw [Real.exp_neg]; field_simp]
    exact hv q hq
  have hkv : rem c.L q * (K * ‖c.v q‖) ≤ K * V₀ := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv q hq) hK
  rw [mul_add, mul_add, mul_one, add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (rem_le hL hq).trans (le_mul_of_one_le_right hL.le hq1)
  · rw [← mul_assoc, mul_assoc (K * V₀)]
    exact mul_le_mul hkv hd (norm_nonneg _) (mul_nonneg hK hV)
  · exact hkv.trans (le_mul_of_one_le_right (mul_nonneg hK hV) hq1)

/-! ## Producing the candidate -/

section

/-- Geometric input about the actual cylinder. -/
structure Cylinder (d : Data) (δ : ℝ) (a : G) : Prop where
  smooth : ∀ x ∈ cyl δ, ContDiffAt ℝ 41 a x
  bound : ∃ C, ∀ x ∈ cyl δ, jnorm 41 a x ≤ C
  test : ∃ C, ∀ x ∈ cyl δ, SliceTest (a x) ((expo C (x 0))⁻¹)
  coeff : ∃ K, 0 ≤ K ∧ ∀ x ∈ cyl δ, CoeffBound a x K
  out : ∀ x ∈ cyl δ, 0 < x 0 → 0.125 < rad (sp x) →
    ∀ v : V 4, bil (a x) v v < 0 → 0 < v 0 →
      v 0 ≤ 1000000 * (sp x ⬝ᵥ sp v)
  vac : ∀ x ∈ cyl δ, Coord.ricci a x = 0
  data : ∀ x : V 3, rad x < 0.126 → Coord.sliceData a 0 x = d x

variable {a : G}

lemma Cylinder.sliced (h : Cylinder d δ a) {x : V 4} (hx : x ∈ cyl δ) : Sliced (a x) :=
  let ⟨_, ht⟩ := h.test
  (ht x hx).sliced (inv_pos.mpr (expo_pos _ _))

lemma Cylinder.reg (h : Cylinder d δ a) : (Lor.ofSlice a).Regular 2 (cyl δ) :=
  Lor.regular_ofSlice (fun _ => h.sliced) (isOpen_cyl _)
    (fun x hx => ((h.smooth x hx).of_le (by decide)).contDiffWithinAt)

lemma expo_mono {B : ℝ} (h : B ≤ C) (t : ℝ) : expo B t ≤ expo C t :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))

lemma SliceTest.mono {m : Mat 4 4} {b b' : ℝ} (h : SliceTest m b) (hle : b' ≤ b) :
    SliceTest m b' :=
  ⟨h.symm, hle.trans h.det, hle.trans h.inv, h.nonneg⟩

/-- Geometric input about the actual ray in the cylinder. -/
structure Inner (a : G) (δ j : ℝ) (γ : Curve) (L : ℝ) : Prop
    extends Ray (Lor.ofSlice a) (cyl δ) γ L where
  seam : ((γ 0).base : V 4) 0 = 0
  clock : ∀ t ∈ Ico 0 L, 0 ≤ ((γ t).base : V 4) 0
  stays : ∀ t ∈ Ico 0 L, rad (sp (γ t).base) ≤ 0.125
  norm : (γ 0).vec 0 = sliceNormal (a (γ 0).base) 0
  speed : ∃ B, ∀ t ∈ Ico 0 L, (L - t) * ‖(γ t).vec‖ ≤ B
  decay : ∀ᶠ q in atTop, value (Lor.ofSlice a) γ L q ≤ exp (j * Real.log (rem L q))

variable {γ : Curve} {L : ℝ}

/-- With the geometric input, a strong candidate exists using the actual
metric, with bounded speed and a rational search bound. -/
theorem Inner.exists_strong [Lor.GeoAPI] [Screen.API] (h : Inner a δ j γ L)
    (hc : Cylinder d δ a) :
    ∃ (C : ℚ) (c : Cand), 1 < (C : ℝ) ∧ Strong d δ j C c ∧ c.g = a ∧
      ∃ B, ∀ q : ℝ, 0 ≤ q → rem c.L q * ‖c.v q‖ ≤ B := by
  obtain ⟨c, rfl, rfl, hr⟩ := h.toRay.record
  obtain ⟨K, hK, hk⟩ := hc.coeff
  obtain ⟨B, hb⟩ := h.speed
  have hB : 0 ≤ B := (mul_nonneg (sub_nonneg.mpr h.pos.le) (norm_nonneg _)).trans
    (hb 0 h.toRay.zero_mem)
  have hv (q : ℝ) (hq : 0 ≤ q) : rem c.L q * ‖c.v q‖ ≤ B := by
    have := hb _ (aff_maps h.pos hq)
    rw [← hr.v_eq, aff, sub_sub_cancel] at this
    exact this
  have grow := c.growth h.pos hr.ode hK (fun q hq => hk _ (by
    rw [hr.p_eq]; exact h.mem _ (aff_maps h.pos hq))) hB hv
  obtain ⟨A, hA⟩ := hc.bound
  obtain ⟨T, hT⟩ := hc.test
  obtain ⟨D, hD⟩ := eventually_atTop.mp h.decay
  have hp : c.p 0 = (γ 0).base := by rw [hr.p_eq, aff_zero]
  have hv0 : c.v 0 = (γ 0).vec := by rw [hr.v_eq, aff_zero]
  suffices hh : ∀ᶠ C in atTop, Strong d δ j C c by
    obtain ⟨B', hb'⟩ := eventually_atTop.mp hh
    obtain ⟨C, hC⟩ := exists_rat_gt (max 1 B')
    obtain ⟨hC1, hC2⟩ := max_lt_iff.mp hC
    exact ⟨C, c, hC1, hb' C hC2.le, rfl, B, hv⟩
  filter_upwards [grow, eventually_ge_atTop A, eventually_ge_atTop T,
    eventually_ge_atTop D, eventually_ge_atTop c.L⁻¹, eventually_ge_atTop c.L,
    eventually_ge_atTop ‖c.E‖] with C growth hCA hCT hCD hCL hCL' hCE
  have hC := h.pos.trans_le hCL'
  refine {
    reg x hx := (hc.smooth x hx).of_le (by decide)
    test x hx := (hT x hx).mono ((inv_le_inv₀ (expo_pos _ _) (expo_pos _ _)).mpr (expo_mono hCT _))
    out := hc.out
    vac := hc.vac
    data := hc.data
    Lb := (inv_le_comm₀ hC h.pos).mpr hCL
    seam := by rw [hp]; exact h.seam
    clock q hq := by rw [hr.p_eq]; exact h.clock _ (aff_maps h.pos hq)
    stays q hq := by rw [hr.p_eq]; exact h.stays _ (aff_maps h.pos hq)
    null := by rw [hp, hv0]; exact h.null0
    launch := ?_
    orth := hr.frame.1
    ortho := hr.frame.2
    init := hr.init
    ode := hr.ode
    decay q hq := (hr.value_eq q (hC.trans hq).le).trans_le (hD q (hCD.trans hq.le))
    smooth := hc.smooth
    bound x hx := (hA x hx).trans hCA
    Lt := hCL'
    frame := hCE
    state q hq := (growth q hq).1
    deriv q hq := (growth q hq).2
  }
  rw [Cand.dir, hp, hv0, ← sub_eq_iff_eq_add']
  have e := tx_sp ((γ 0).vec - sliceNormal (c.g (γ 0).base))
  rw [Pi.sub_apply, h.norm, sub_self] at e
  exact e.symm

end

/-! ## Rays sharing a tail -/

section Tails

variable {γ : ℝ → Tangent N} {p p' : Tangent N} {L L' : ℝ}

lemma tail_shift [Lor.GeoCore] (hg : g.Regular 2 M)
    (h : g.FinalNull M p L) (hs : g.SameTail M p L γ)
    (h' : g.FinalNull M p' L') (hs' : g.SameTail M p' L' γ) :
    ∃ r : ℝ, 0 < r ∧ g.Lives M p' (L' - r * L) ∧
      p = r • g.flow M p' (L' - r * L) := by
  obtain ⟨c, hc, hs⟩ := hs
  obtain ⟨c', hc', hs'⟩ := hs'
  let r := c / c'
  have hr := div_pos hc hc'
  have hrc : r * c' = c := div_mul_cancel₀ _ hc'.ne'
  have lim : Tendsto (fun s => r * s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by
        have : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa only [mul_zero] using this.const_mul r,
        eventually_mem_nhdsWithin.mono fun _ hx => mul_pos hr hx⟩
  obtain ⟨s, ⟨he, hmem⟩, he', hmem'⟩ :=
    ((hs.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT h.pos))).and
      (lim.eventually (hs'.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT h'.pos))))).exists
  let t := L - s
  let t' := L' - r * s
  have ht := h.lives t ⟨sub_nonneg.mpr hmem.2.le, sub_lt_self _ hmem.1⟩
  have ht' := h'.lives t' ⟨sub_nonneg.mpr hmem'.2.le, sub_lt_self _ hmem'.1⟩
  have hm : g.flow M p t = r • g.flow M p' t' := by
    dsimp only [t, t']
    rw [he, he', ← mul_assoc, mul_comm c' r, hrc, ← mul_smul, hrc]
  have hb : g.Lives M (g.flow M p' t') (r * -t) := hg.lives_smul.mp (hm ▸ ht.back hg)
  refine ⟨r, hr, ?_⟩
  rw [show L' - r * L = t' + r * -t by dsimp only [t, t']; ring]
  refine ⟨ht'.add hg hb, ?_⟩
  rw [ht'.flow_add hg hb, ← hb.flow_smul hg, ← hm, ht.flow_back hg]

lemma tail_lives [Lor.GeoCore] (hg : g.Regular 2 M)
    (h : g.FinalNull M p L) (hs : g.SameTail M p L γ)
    (h' : g.FinalNull M p' L') (hs' : g.SameTail M p' L' γ) :
    g.Lives M p L ↔ g.Lives M p' L' := by
  obtain ⟨r, -, ht, he⟩ := tail_shift hg h hs h' hs'
  rw [he, hg.lives_smul, ← ht.add_iff hg, sub_add_cancel]

lemma launch_normal (hM : g.MG M σ) (x : V 3) :
    IsUnitNormal (g.mat (σ x)) (jac (flat 3) N σ x) (g.normal (flat 3) σ x) :=
  (hM.good _ (hM.mem x)).normal_isUnitNormal (hM.spacelike x)

variable {x y v w : V 3}

lemma launch_unit (hM : g.MG M σ) (h : g.normSq (launch g σ x v) = 0) :
    bil ((g.data σ).h x) v v = 1 := by
  change bil (pull (g.mat (σ x)) (jac (flat 3) N σ x)) v v = 1
  have hn := launch_normal hM x
  dsimp only [Lor.normSq, launch] at h
  rw [bil_add_left, bil_add_right, bil_add_right,
    hn.unit, hn.perp, hn.perp', add_zero, zero_add] at h
  rw [bil_pull]
  exact (neg_add_eq_zero.mp h).symm

lemma launch_scale (hM : g.MG M σ) {r : ℝ} (he : launch g σ x v = r • launch g σ y w) :
    x = y ∧ r = 1 ∧ v = w := by
  have hxy : σ x = σ y := congrArg Tangent.base he
  obtain rfl := hM.embedding.injective hxy
  have hn := launch_normal hM x
  have hl (u : V 3) : bil (g.mat (σ x)) (g.normal (flat 3) σ x) (launch g σ x u).vec = -1 := by
    dsimp only [launch]
    rw [bil_add_right, hn.unit, hn.perp, add_zero]
  have hr := hl v
  rw [he] at hr
  change bil _ _ (r • (launch g σ x w).vec) = _ at hr
  rw [bil_smul_right, hl, mul_neg_one, neg_inj] at hr
  rw [hr, one_smul] at he
  exact ⟨rfl, hr, hn.injective (add_left_cancel (congrArg Tangent.vec he))⟩

lemma tail_unique [Lor.GeoAPI] [Lor.PathTheory] (hM : g.MG M σ)
    (h : g.FinalNull M (launch g σ x v) L) (hs : g.SameTail M (launch g σ x v) L γ)
    (h' : g.FinalNull M (launch g σ y w) L') (hs' : g.SameTail M (launch g σ y w) L' γ) :
    L = L' ∧ x = y ∧ v = w := by
  have hg := hM.toRegular.two
  obtain ⟨r, -, ht, he⟩ := tail_shift hg h hs h' hs'
  have h₁ : g.pos M (launch g σ y w) (L' - r * L) ∈ range σ :=
    ⟨x, congrArg Tangent.base he⟩
  have h₂ : g.pos M (launch g σ y w) 0 ∈ range σ := by
    rw [Lor.pos_zero]
    exact mem_range_self _
  have hc := hM.cauchy
  have hp := Lor.subset_past (g := g) hc.subset
  have hf := Lor.subset_future (g := g) hc.subset
  have hz := le_antisymm
    (hc.acausal.time_le hg h'.causal h'.ne ht ht.zero (hp h₁) (hf h₂))
    (hc.acausal.time_le hg h'.causal h'.ne ht.zero ht (hp h₂) (hf h₁))
  rw [hz, Lor.flow_zero] at he
  obtain ⟨hxy, rfl, hvw⟩ := launch_scale hM he
  rw [one_mul, sub_eq_zero] at hz
  exact ⟨hz.symm, hxy, hvw⟩

end Tails

/-! ## The exponent threshold

The Jacobi hypothesis gives a gap and a threshold strictly inside it.
Applying this to the lifted ray of a candidate tells us that it really
is red, hence the candidate measurements have been of the desired ray,
in our desired normalization (`Certified`). Thus in particular the
readings are independent of which candidate we use.
-/

section Gap

variable {γ δ' : ℝ → Tangent N} {L q : ℝ} {p : Tangent N}

lemma Ray.finalNull [Lor.GeoCore] (h : Ray g M γ L) :
    g.FinalNull M (γ 0) L :=
  ⟨h.causal0, h.null0, h.ne0, h.pos, fun _ => h.lives⟩

lemma ray_flow [Lor.GeoCore] (hg : g.Regular 2 M) (h : g.FinalNull M p L) :
    Ray g M (g.flow M p) L where
  pos := h.pos
  reg := hg
  geo := (hg.geoOn_flow p).mono fun _ => h.lives _
  mem t ht := (h.lives t ht).pos_mem
  causal0 := by rw [Lor.flow_zero]; exact h.causal
  null0 := by rw [Lor.flow_zero]; exact h.null
  ne0 := by rw [Lor.flow_zero]; exact h.ne

/-- The decay threshold picks out exactly the incomplete maximizing tail. -/
structure Threshold (g : Lor N) (M : Set N) (γ : ℝ → Tangent N) (j : ℝ) : Prop where
  iff {p : Tangent N} {L : ℝ} : g.FinalNull M p L →
    (g.SameTail M p L γ ↔
      ∀ᶠ q in atTop, value g (g.flow M p) L q ≤ exp (j * Real.log (rem L q)))
  incomplete {p : Tangent N} {L : ℝ} : g.FinalNull M p L → g.SameTail M p L γ → ¬g.Lives M p L

lemma decay_iff [Lor.GeoAPI] [Screen.API] (hg : g.Regular 2 M) (h : g.FinalNull M p L)
    (hq : 0 ≤ q) (hq' : rem L q < 1) :
    value g (g.flow M p) L q ≤ exp (j * Real.log (rem L q)) ↔ j ≤ g.j M p L (rem L q) := by
  rw [Lor.j, le_div_iff_of_neg (Real.log_neg (rem_pos h.pos q) hq'),
    ← Real.log_le_iff_le_exp ((ray_flow hg h).value_pos hq)]
  rfl

theorem exists_threshold [Lor.GeoAPI] [Screen.API]
    (hg : g.Regular 2 M) {f : Firmware} {scr : Script} {a : ℝ}
    (h : Obs.Jacobi f scr g M a γ) :
    ∃ j : ℚ, Threshold g M γ j := by
  obtain ⟨b, hb, hb'⟩ := h.others
  obtain ⟨j, hj, hj'⟩ := exists_rat_btwn hb
  refine ⟨j, ?_, ?_⟩
  · intro p L hp
    have ht := tendsto_rem hp.pos
    have hu := (tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds zero_lt_one)
    constructor
    · intro hs
      have ht' := (h.red _ _ hp hs).tends.comp ht
      filter_upwards [eventually_ge_atTop 0, hu, ht'.eventually (lt_mem_nhds hj')] with q hq hq' hle
      exact (decay_iff hg hp hq hq').mpr (le_of_lt hle)
    · intro hd
      by_contra he
      obtain ⟨k, hk, hk'⟩ := hb' p L hp he
      apply (hk.trans_lt hj).not_ge
      refine ge_of_tendsto (hk'.comp ht) ?_
      filter_upwards [eventually_ge_atTop 0, hu, hd] with q hq hq' hd
      exact (decay_iff hg hp hq hq').mp hd
  · intro p L hp hs hl
    obtain ⟨t, ht, ht'⟩ := exists_between h.neg
    obtain ⟨hr, hn, hr'⟩ := h.ray t ⟨ht, ht'⟩
    exact hn ((tail_lives hg hp hs hr hr').mp hl)

def startPhase (g : Lor N) (σ : V 3 → N) (c : Cand) :=
  launch g σ c.base c.dir

/-- Agreement of the search readouts with the intrinsic quantities. -/
structure Certified (g : Lor N) (M : Set N) (σ : V 3 → N)
    (γ : ℝ → Tangent N) (c : Cand) : Prop where
  finalNull : g.FinalNull M (startPhase g σ c) c.L
  same : g.SameTail M (startPhase g σ c) c.L γ
  incomplete : ¬g.Lives M (startPhase g σ c) c.L
  value_eq : ∀ q : ℝ, 0 ≤ q →
    c.value q = value g (g.flow M (startPhase g σ c)) c.L q

theorem Weak.certified [Lor.GeoAPI] [Screen.API] [Lor.PathTheory] [Lor.LimitAPI]
    [SecondAPI] [SurfaceAPI] [Cau.CBG40]
    (h : Weak d δ j C c)
    (hδ : 0 < δ) (hC : 0 < C) (hM : g.MG M σ) (hd : d = g.data σ)
    (ht : Threshold g M γ j) :
    Certified g M σ γ c := by
  obtain ⟨α, hr, he, hv⟩ := h.lift hδ hC hM hd
  change α 0 = startPhase g σ c at he
  have hn := he ▸ hr.finalNull
  have hv' (q : ℝ) (hq : 0 ≤ q) : c.value q = value g (g.flow M (startPhase g σ c)) c.L q := by
    rw [hv q hq, ← he]
    exact hr.value_eq hq
  have hs : g.SameTail M (startPhase g σ c) c.L γ := by
    apply (ht.iff hn).mpr
    filter_upwards [eventually_gt_atTop C] with q hq
    rw [← hv' q (hC.trans hq).le]
    exact h.decay q hq
  exact ⟨hn, hs, ht.incomplete hn hs, hv'⟩

theorem Certified.agree [Lor.GeoAPI] [Lor.PathTheory] {c' : Cand}
    (h : Certified g M σ γ c) (h' : Certified g M σ γ c') (hM : g.MG M σ) :
    c.L = c'.L ∧ c.base = c'.base ∧ c.dir = c'.dir ∧
      ∀ q : ℝ, 0 ≤ q → c.value q = c'.value q := by
  obtain ⟨hL, hb, hv⟩ := tail_unique hM h.finalNull h.same h'.finalNull h'.same
  refine ⟨hL, hb, hv, fun q hq => ?_⟩
  rw [h.value_eq q hq, h'.value_eq q hq, startPhase, startPhase, hL, hb, hv]

end Gap

end

open _root_.Set _root_.Filter Real
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff

open scoped EffTactic
open Coord hiding P

/-! ## Bounds on a window

Now to produce a candidate in the actual chamber. First we check the
quantitative cylinder hypotheses. We'll establish bounds on the normalized
windows by compactness; when reverting to physical metric, the window
units are ≤1 and at least an exponential, which suffices.
-/

/-- Regularity, uniform bound, and nondegeneracy with margin `m`. -/
structure Guard (g : G) (x : V 4) (B m : ℝ) : Prop where
  nonneg : 0 ≤ B
  reg : ContDiffAt ℝ 41 g x
  jet : jnorm 41 g x ≤ B
  chr : ‖christ g x‖ ≤ B
  curv : ‖riemannUp g x‖ ≤ B
  det : m ≤ |(g x).det|
  time : m ≤ -((g x)⁻¹ 0 0)

namespace Guard

variable {g : G} {x : V 4} {B m : ℝ}

lemma mono {B' m' : ℝ} (h : Guard g x B m) (hb : B ≤ B') (hm : m' ≤ m) :
    Guard g x B' m' where
  nonneg := h.nonneg.trans hb
  reg := h.reg
  jet := h.jet.trans hb
  chr := h.chr.trans hb
  curv := h.curv.trans hb
  det := hm.trans h.det
  time := hm.trans h.time

section

variable {ι : Type*} {l : Filter ι} {f : ι → G}

lemma bound_upper {u : ι → ℝ} {v : ℝ} (h : Tendsto u l (𝓝 v)) :
    ∀ᶠ B in atTop, ∀ᶠ i in l, u i ≤ B :=
  (eventually_gt_atTop v).mono fun _ => h.eventually_le_const

lemma bound_lower {u : ι → ℝ} {v : ℝ} (h : Tendsto u l (𝓝 v)) (hv : 0 < v) :
    ∀ᶠ B in atTop, ∀ᶠ i in l, exp (-B) ≤ u i :=
  (tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hv).mono fun _ => h.eventually_const_le

lemma of_tends (h : TendsCAt 41 l f g x) (hs : Sliced (g x)) :
    ∃ B, ∀ᶠ z in l ×ˢ 𝓝 x, Guard (f z.1) z.2 B (exp (-B)) := by
  have hd := hs.det_ne
  have hj := bound_upper (h.tendsto_jnorm (k := 41) (by decide))
  have hc := bound_upper (h.christ (k := 0) (by decide) hd).tendsto.norm
  have hr := bound_upper (h.riemannUp (k := 0) (by decide) hd).tendsto.norm
  have hb := bound_lower h.tendsto.matrix_det.abs (abs_pos.mpr hd)
  have ht := bound_lower ((h.tendsto.matrix_inv hd).matrix_elem 0 0).neg
    (neg_pos.mpr hs.inv_neg)
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop 0, hj, hc, hr, hb, ht] with B hB hj hc hr hb ht
  filter_upwards [h.eventually_contDiffAt le_rfl (by decide), hj, hc, hr, hb, ht]
    with z hreg hj hc hr hb ht
  exact ⟨hB, hreg, hj, hc, hr, hb, ht⟩

lemma uniform {s : Set (V 4)} (hs : IsCompact s)
    (h : ∀ x ∈ s, TendsCAt 41 l f g x ∧ Sliced (g x)) :
    ∃ B, ∀ᶠ i in l, ∀ x ∈ s, Guard (f i) x B (exp (-B)) := by
  obtain ⟨B, hb⟩ := hs.exists_uniform_bound
    (p := fun B z => Guard (f z.1) z.2 B (exp (-B)))
    (fun _ _ e _ hz => hz.mono e (exp_le_exp.mpr (neg_le_neg e)))
    (fun x hx => of_tends (h x hx).1 (h x hx).2)
  exact ⟨B, hb.all_of_nhdsSet⟩

end

/-! Translation and shrinkage. -/

lemma translate {y b : V 4} (h : Guard g (y + b) B m) :
    Guard (fun z => g (z + b)) y B m where
  nonneg := h.nonneg
  reg := h.reg.comp y (contDiffAt_id.add contDiffAt_const)
  jet := (jnorm_comp_add_right _ g b y).trans_le h.jet
  chr := by rw [christ_comp_add_right]; exact h.chr
  curv := by rw [riemannUp_comp_add_right]; exact h.curv
  det := h.det
  time := h.time

lemma smul {c : ℝ} (h : Guard g x B m) (hm : 0 ≤ m) (hc : 0 < c) (hc' : c ≤ 1) :
    Guard (c • g) x B (c ^ 4 * m) where
  nonneg := h.nonneg
  reg := h.reg.const_smul c
  jet := by
    rw [jnorm_const_smul c h.reg, norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left h.jet hc.le).trans
      (mul_le_of_le_one_left h.nonneg hc')
  chr := by rw [christ_smul hc.ne']; exact h.chr
  curv := by rw [riemannUp_smul hc.ne']; exact h.curv
  det := by
    rw [Pi.smul_apply, Matrix.det_smul, Fintype.card_fin,
      abs_mul, abs_of_nonneg (pow_nonneg hc.le _)]
    exact mul_le_mul_of_nonneg_left h.det (pow_nonneg hc.le _)
  time := by
    rw [Pi.smul_apply, mat_inv_real_smul, Matrix.smul_apply, smul_eq_mul, ← mul_neg]
    have he : c ^ 4 ≤ c⁻¹ := (pow_le_one₀ hc.le hc').trans (one_le_inv₀ hc |>.mpr hc')
    exact mul_le_mul he h.time hm (inv_pos.mpr hc).le

lemma of_window {a L : ℝ} (ha : a ≤ |x 0|) (lo : exp (-2 * a) ≤ L) (hi : L ≤ 1)
    (h : Guard (window g a L) (x - tx a 0) B (exp (-B))) :
    Guard g x B ((expo (16 + B) (x 0))⁻¹) := by
  have hL : 0 < L := (exp_pos _).trans_le lo
  have hp : 0 < L ^ 2 := pow_pos hL _
  rw [sub_eq_add_neg] at h
  have hs := h.translate.smul (exp_pos _).le hp (pow_le_one₀ hL.le hi)
  have eq : L ^ 2 • (fun z => window g a L (z + -tx a 0)) = g := by
    funext z
    rw [Pi.smul_apply, window, smul_inv_smul₀ hp.ne', add_comm z, add_neg_cancel_left]
  rw [eq] at hs
  apply hs.mono le_rfl
  calc
    _ ≤ exp (-2 * a) ^ 8 * exp (-B) := by
      rw [expo, ← exp_neg, ← exp_nat_mul, ← exp_add, exp_le_exp]
      rw [Nat.cast_ofNat]
      linarith only [ha, mul_nonneg h.nonneg (abs_nonneg (x 0))]
    _ ≤ (L ^ 2) ^ 4 * exp (-B) := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (exp_pos _).le lo 8) (exp_pos _).le

/-! Extract pointwise estimates for the cylinder. -/

lemma test (h : Guard g x B m) (hs : Sliced (g x)) : SliceTest (g x) m where
  symm := hs.isSymm
  det := h.det
  inv := h.time
  nonneg v := by
    by_cases he : tx 0 v = 0
    · rw [he, bil_zero_left]
    · exact (hs.bil_pos rfl he).le

lemma sum_bound {u : Fin 4 → ℝ} {b : ℝ} (h : ∀ i, ‖u i‖ ≤ b) :
    ‖∑ i, u i‖ ≤ 4 * b := by
  refine (norm_sum_le_of_le _ (fun i _ => h i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

lemma apply_bound {E : Type*} [NormedAddCommGroup E] {u : Fin 4 → E}
    {b : ℝ} (h : ‖u‖ ≤ b) (i : Fin 4) : ‖u i‖ ≤ b :=
  (norm_le_pi_norm u i).trans h

lemma mul_bound {a b : ℝ} (h : ‖a‖ ≤ b) (v : V 4) (i : Fin 4) :
    ‖a * v i‖ ≤ b * ‖v‖ :=
  (norm_mul ..).trans_le (mul_le_mul h (norm_le_pi_norm v i) (norm_nonneg _)
    ((norm_nonneg _).trans h))

lemma coeff (h : Guard g x B m) : CoeffBound g x (64 * B) := by
  have hb := h.nonneg
  constructor <;> intro v w <;> refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  · calc
      _ ≤ 4 * (4 * (B * ‖v‖ * ‖w‖)) := sum_bound fun j => sum_bound fun k =>
        mul_bound (mul_bound
          (apply_bound (apply_bound (apply_bound h.chr i) j) k) v j) w k
      _ ≤ _ := by
        simp only [← mul_assoc]
        gcongr
        norm_num
  · calc
      _ ≤ 4 * (4 * (4 * (B * ‖v‖ * ‖v‖ * ‖w‖))) :=
        sum_bound fun j => sum_bound fun k => sum_bound fun l =>
        mul_bound (mul_bound (mul_bound
          (apply_bound (apply_bound (apply_bound (apply_bound h.curv i) j) k) l) v j) v k) w l
      _ = _ := by norm_num [← mul_assoc]

end Guard

/-! ## Checking outflow on the `.125 < r < .126` ring -/

open World

section

variable {x : V 4}

lemma ring {z : V 3} (hz : rad z ∈ Ioo 0.125 0.126) : radClock z ∈ Icc 0 1 := by
  refine ⟨radClock_nonneg.mpr ((show rim = _ by norm_num [rim]).trans_le hz.1.le),
    (radClock_le_iff (by norm_num)).mpr (hz.2.le.trans ?_)⟩
  rw [radiusAt]
  exact le_trans (by norm_num [rim]) (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (1/100)) rim_pos.le)

lemma switch_deriv (hx : 0.125 < rad (sp x)) (v : V 4) :
    fderiv ℝ (fun q => switch q 0) x v =
      (100 / rad (sp x) ^ 2) * (sp x ⬝ᵥ sp v) - v 0 := by
  have hr : 0 < rad (sp x) := lt_trans (by norm_num) hx
  have hn := rad_pos_iff.mp hr
  have hs : HasFDerivAt sp (spCLM 3) x := (spCLM 3).hasFDerivAt
  have d := (((((differentiableAt_rad hn).hasFDerivAt.comp x hs).const_mul 8).log
    (show 8 * rad (sp x) ≠ 0 by positivity)).const_mul 100).sub (hasFDerivAt_apply 0 x)
  have e : (fun q => switch q 0) =ᶠ[𝓝 x] fun q =>
      100 * Real.log (8 * rad (sp q)) - q 0 := by
    have ht := (continuous_rad.comp continuous_sp).tendsto x
    filter_upwards [ht.eventually_const_le (show (1/32:ℝ) < _ from lt_trans (by norm_num) hx)]
      with q hq
    rw [switch_time, radClock_eq_log hq]
  rw [(d.congr_of_eventuallyEq e).fderiv]
  change 100 * ((8 * rad (sp x))⁻¹ * (8 * fderiv ℝ rad (sp x) (sp v))) - v 0 = _
  rw [fderiv_rad hn, dir, smul_dotProduct, smul_eq_mul, mul_inv_rev]
  ring

lemma outflow {v : V 4} (hx : 0.125 < rad (sp x))
    (hv : 0 < v 0) (h : 0 < fderiv ℝ (fun q => switch q 0) x v) :
    v 0 ≤ 1000000 * (sp x ⬝ᵥ sp v) := by
  rw [switch_deriv hx, sub_pos] at h
  have hr : 0 < rad (sp x) := lt_trans (by norm_num) hx
  have hp := pos_of_mul_pos_right (hv.trans h) (by positivity)
  refine h.le.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by norm_num) hx.le 2)).trans (by norm_num)

end

/-! ## Applying chamber comparison -/

open Merger BaseStation

section
variable {δ : ℝ} [BaseStation]

/-- Compact window for station comparison. -/
def cell (δ : ℝ) := Cut.slab (-δ) P 0.126

lemma cover [BaseOK] (hδ : 0 < δ) (x) (hx : x ∈ cyl δ) :
    ∃ k : ℕ, x - tx (k * P) 0 ∈ cell δ ∧ k * P ≤ |x 0| := by
  have hP := BaseOK.P_pos
  suffices h : ∃ k : ℕ, x 0 - k * P ∈ Icc (-δ) P ∧ k * P ≤ |x 0| by
    obtain ⟨k, ht, ha⟩ := h
    refine ⟨k, ⟨ht, ?_⟩, ha⟩
    change rad (sp (x - _)) ≤ _
    rw [sp_sub, sp_tx, sub_zero]
    exact hx.2.le
  rcases le_total (x 0) 0 with ht | ht
  · refine ⟨0, ?_⟩
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact ⟨⟨hx.1.le, ht.trans hP.le⟩, abs_nonneg _⟩
  have lo := (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg ht hP.le))
  have hi := (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one (x 0 / P))
  rw [add_mul, one_mul] at hi
  exact ⟨⌊x 0 / P⌋₊,
    ⟨(neg_nonpos.mpr hδ.le).trans (sub_nonneg.mpr lo), sub_le_iff_le_add'.mpr hi.le⟩,
    lo.trans (le_abs_self _)⟩

variable [Run] [IField] [ITracks]

omit [BaseStation] [IField] [ITracks] in
lemma high : (41 : ℕ∞ω) ≤ (Merger.order Run.r : ℕ∞ω) := by
  exact_mod_cast (show 41 ≤ Run.r + 11300 from le_trans (by decide) (Nat.le_add_left ..))

def view (n k : ℕ) :=
  window (IField.phys n) (k * P) (IField.unit n (k * P))

lemma views [IBase] (hδ : δ < IField.margin) :
    ∃ B, ∀ᶠ n in atTop, ∀ k, ∀ x ∈ cell δ, Guard (view n k) x B (exp (-B)) := by
  have h (x) (hx : x ∈ cell δ) :
      TendsCAt 41 deepI (fun nk => view nk.1 nk.2) BaseStation.gi x ∧
      Sliced (BaseStation.gi x) := by
    have ht := (neg_lt_neg hδ).trans_le hx.1.1
    have hx : rad (sp x) < 0.1302 := lt_of_le_of_lt hx.2 (by norm_num)
    exact ⟨(ITracks.window ht hx).of_le high,
      (IBase.sliced _ (hx.trans (by norm_num))).smul (exp_pos _)⟩
  have hc : IsCompact (cell δ) := Cut.compact_slab ..
  obtain ⟨B, hb⟩ := Guard.uniform hc h
  exact ⟨B, (eventually_deeper.mp hb).1⟩

variable [BaseOK]

lemma units :
    ∀ᶠ n in atTop, ∀ k : ℕ,
      IField.unit n (k * P) ∈ Icc (exp (-2 * (k * P))) 1 := by
  have hlo : exp (-2 * P) < exp (-P) := exp_lt_exp.mpr (by linarith only [BaseOK.P_pos])
  have hhi := exp_lt_one_iff.mpr (neg_neg_of_pos BaseOK.P_pos)
  have h := (ITracks.unit_ratio P).eventually (eventually_mem_set.mpr (Icc_mem_nhds hlo hhi))
  filter_upwards [ITracks.drift, (eventually_deeper.mp h).1] with n hn he
  intro k
  induction k with
  | zero => simp [IField.unit, stamp, hn.1]
  | succ k ih =>
    have hp := IField.unit_pos n (k * P)
    have lo := (le_div_iff₀ hp).mp (he k).1
    have hi := (div_le_one hp).mp (he k).2
    rw [Nat.cast_succ, add_mul, one_mul]
    refine ⟨?_, hi.trans ih.2⟩
    rw [mul_add, exp_add, mul_comm]
    exact (mul_le_mul_of_nonneg_left ih.1 (exp_pos _).le).trans lo

variable [IBase]

lemma guards (hδ : δ ∈ Ioo 0 IField.margin) :
    ∃ B, ∀ᶠ n in atTop, ∀ x ∈ cyl δ,
      Guard (IField.phys n) x B ((expo (16 + B) (x 0))⁻¹) := by
  obtain ⟨B, hb⟩ := views hδ.2
  refine ⟨B, ?_⟩
  filter_upwards [hb, units] with n hg hu x hx
  obtain ⟨k, hy, hk⟩ := cover hδ.1 x hx
  exact Guard.of_window hk (hu k).1 (hu k).2 (hg k _ hy)

open PDE.Ein

theorem cylinders [CauchyAPI] [IFacts] [FlatRun] (hδ : δ ∈ Ioo 0 IField.margin) :
    ∀ᶠ n in atTop, Cylinder (Run.d n) δ (IField.phys n) := by
  obtain ⟨B, hg⟩ := guards hδ
  filter_upwards [hg, ITracks.temporal, IFacts.smooth, IFacts.vac, IFacts.data]
    with n hg ht h hv hd
  have time (x) (hx : x ∈ cyl δ) := (neg_lt_neg hδ.2).trans hx.1
  have num : (0.126 : ℝ) < 0.1302 := by norm_num
  have hs (x) (hx : x ∈ cyl δ) := (h x (time x hx) (hx.2.trans num)).2
  have hzero := neg_neg_of_pos hδ.1
  have hB := (hg _ (tx_mem hzero (x := 0) (by rw [rad_zero]; norm_num))).nonneg
  refine {
    smooth := fun x hx => (hg x hx).reg
    bound := ⟨B, fun x hx => (hg x hx).jet⟩
    test := ⟨_, fun x hx => (hg x hx).test (hs x hx)⟩
    coeff := ⟨64 * B, by positivity, fun x hx => (hg x hx).coeff⟩
    out := ?_
    vac := ?_
    data := ?_ }
  · intro x hx ht0 hr v hn hv0
    apply outflow hr hv0
    refine ht x ht0.le (ring ⟨hr, hx.2⟩) v ((hs x hx).causal_iff.mpr ⟨hn.le, hv0.le⟩) ?_
    rintro rfl
    exact hv0.false
  · intro x hx
    rw [hv x (time x hx) (hx.2.trans num), FlatRun.zero, zero_smul]
  · intro x hx
    have he := tx_mem hzero hx
    have hm : IsMetricAt 1 (IField.phys n) (tx 0 x) :=
      ⟨(hg _ he).reg.of_le (by decide),
       ((isOpen_cyl _).eventually_mem he).mono (fun y hy => (hs y hy).isSymm),
       (hs _ he).det_ne⟩
    rw [sliceData, ← CauchyAPI.dataK_slice hm]
    exact hd x (hx.trans num)

end

/-! ## Mapping red into the search cylinder

The contracting chart gives a local isometry into our cylinder, on some
neighborhood of the box I. Thus the actual red trajectory from the data
surface (within the box) gives an inner ray; we are free in the choice
of affine normalization and so impose the one for search.

Note how little is needed to know about that launch in M. Even the
identification of data coordinates there with cylinder coordinates
isn't needed here; only that the ray starts at cylinder time zero.
On taking candidate ⇒ geometry again, we get the launch data
identification *there*, by CBG.
-/

section

variable {w : Workspace} {g : G} {δ j : ℝ}

lemma box_iso (hw : w.Frame) (hm : BoxMatchGerm w.g w.ic iCoords g) (hδ : 0 < δ) :
    ∃ U, w.I ⊆ U ∧ w.g.Regular 2 U ∧ w.g.LocalIso (Lor.ofSlice g) 2 U (cyl δ) w.ic := by
  let E : Set (V 4) := {p | (w.g.inChart w.ic).cone p = (Lor.ofSlice g).cone p}
  let W := interior E ∩ cyl δ
  have hi : iCoords ⊆ W := fun p hp =>
    ⟨mem_interior_iff_mem_nhds.mpr (hm p hp), (neg_neg_of_pos hδ).trans_le hp.1,
      (mem_disk.mp hp.2).trans_lt (by norm_num [rim])⟩
  let U := w.P ∩ (w.ic.source ∩ w.ic ⁻¹' W)
  have hu : IsOpen U := hw.regular.isOpen.inter
    (w.ic.isOpen_inter_preimage (isOpen_interior.inter (isOpen_cyl _)))
  refine ⟨U, fun _ hx =>
    ⟨hw.i_subset hx, hw.ibox.source hx, hi (hw.ibox.mapsTo hx)⟩,
    hw.regular.mono hu inter_subset_left, ?_⟩
  have hi := (w.g.isoEmb_chart (k := 2)
    (hw.ibox.chart.of_le (by decide))).toLocalIso.mono hu
      (fun _ hx => hx.2.1) (W' := W) (fun _ hx => hx.2.2)
  have he : EqOn (w.g.inChart w.ic).cone (Lor.ofSlice g).cone W :=
    fun p hp => show p ∈ E from interior_subset hp.1
  exact (hi.congr_cone (eqOn_refl ..) he.symm).maps fun _ hx => hx.2.2.2

variable {M : Set w.N} {γ : ℝ → Tangent w.N} {d : Data} [Lor.GeoAPI] [Screen.API]

lemma map_runs (h : Cylinder d δ g) (hδ : 0 < δ)
    (hw : w.Frame) (hm : BoxMatchGerm w.g w.ic iCoords g)
    (hg : w.g.Regular 2 M) (ht : Threshold w.g M γ j)
    {q : Tangent w.N} {L : ℝ} (hq : q.base ∈ range w.σ)
    (hr : Obs.RunsRed w M γ q L) :
    0 < q.coord w.N w.ic 0 ∧ 0 < sliceNormal (g (w.ic q.base)) 0 ∧
    (q.coord w.N w.ic 0 = sliceNormal (g (w.ic q.base)) 0 →
      ∃ α, Inner g δ j α L) := by
  obtain ⟨U, hu, hreg, hi⟩ := box_iso hw hm hδ
  let p := w.g.flow M q
  have hp : Ray w.g U p L := { ray_flow hg hr.finalNull with
    reg := hreg
    mem := fun t ha => hu (hr.stays t ha) }
  have he : p 0 = q := Lor.flow_zero ..
  let α := tangentMap w.N (flat 4) w.ic ∘ p
  have ha : Ray (Lor.ofSlice g) (cyl δ) α L := hp.map hi h.reg
  have hs := h.sliced (ha.mem 0 ha.zero_mem)
  rw [← he]
  have hv : 0 < (α 0).vec 0 := hs.causal_pos ha.causal0 ha.ne0
  have hn : 0 < sliceNormal (g (α 0).base) 0 := hs.sliceNormal_zero.symm ▸
    inv_pos.mpr hs.lapse_pos
  refine ⟨hv, hn, fun hz => ⟨α, ?_⟩⟩
  have box (t) (hb : t ∈ Ico 0 L) : (α t).base ∈ iCoords := hw.ibox.mapsTo (hr.stays t hb)
  refine {
    toRay := ha
    seam := ?_
    clock := fun t hb => (box t hb).1
    stays := fun t hb => (mem_disk.mp (box t hb).2).trans (by norm_num [rim])
    norm := hz
    speed := hr.vel
    decay := ?_ }
  · rw [hw.range_σ, ← he] at hq
    exact (hw.start_i (hr.stays 0 hp.zero_mem)).mp hq.2
  · filter_upwards [(ht.iff hr.finalNull).mp hr.same, eventually_ge_atTop 0] with t hv ht'
    exact (hp.value_map hi h.reg ht').trans_le hv

theorem Cylinder.exists_inner [Obs.FlatAJ]
    (h : Cylinder d δ g) (hδ : 0 < δ)
    (hw : w.Good) (hm : BoxMatchGerm w.g w.ic iCoords g)
    (hM : w.g.MG M w.σ) (hP : M ⊆ w.P)
    {p : Emitter.Profile} {a : ℝ} (hc : w.Chip p M true false a γ) (hr : Obs.Tracker w p M γ)
    (ht : Threshold w.g M γ j) :
    ∃ α L, Inner g δ j α L := by
  have hg : w.g.Regular 2 M := hM.toRegular.of_le (by decide)
  obtain ⟨q, hq, hrun⟩ := Obs.FlatAJ.launch hw hP hM hc hr
  obtain ⟨L, h1⟩ := hrun 1 zero_lt_one
  rw [one_smul] at h1
  obtain ⟨hv, hn, -⟩ := map_runs h hδ hw.toFrame hm hg ht hq h1
  let c := sliceNormal (g (w.ic q.base)) 0 / q.coord w.N w.ic 0
  obtain ⟨L', hc⟩ := hrun c (div_pos hn hv)
  have he : (c • q).coord w.N w.ic 0 = sliceNormal (g (w.ic (c • q).base)) 0 := by
    rw [Tangent.coord_smul, Pi.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ hv.ne'
  obtain ⟨α, hα⟩ := (map_runs h hδ hw.toFrame hm hg ht (q := c • q) hq hc).2.2 he
  exact ⟨α, L', hα⟩

end

/-! ## Effective readout -/

namespace Frame

/-! A computable unit spatial direction in a computable positive definite
form extends to a computable orthonormal screen basis.

We project off a pivot coordinate to find vectors orthogonal to the
launch direction, then orthogonalize those vectors. -/

variable {h : Mat 3 3} {v : V 3}

def axis (a : Fin 3) : V 3 := Pi.single a 1

def unit (h : Mat 3 3) (x : V 3) : V 3 :=
  (√(bil h x x))⁻¹ • x

@[local effective] lemma eff_axis : Eff axis := by unfold axis; effective

@[local effective] lemma eff_bil : Eff (bil : Mat 3 3 → V 3 → V 3 → ℝ) := by
  unfold bil
  effective

lemma eff_unit (hh : h.PosDef) (hv : v ≠ 0) (eh : Eff h) (ev : Eff v) :
    Eff (unit h v) := by
  unfold unit
  effective
  exact fun _ => (Real.sqrt_pos.2 ((posDef_iff_bil.mp hh).2 hv)).ne'

lemma unit_norm (hh : h.PosDef) (hv : v ≠ 0) :
    bil h (unit h v) (unit h v) = 1 := by
  have hp := (posDef_iff_bil.mp hh).2 hv
  rw [unit, bil_smul_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

lemma unit_orth {x : V 3} (he : bil h v x = 0) :
    bil h v (unit h x) = 0 := by
  rw [unit, bil_smul_right, he, mul_zero]

lemma pivot (hh : h.PosDef) (hv : bil h v v = 1) :
    ∃ a, bil h v (axis a) ≠ 0 := by
  by_contra! he
  have hz : h *ᵥ v = 0 := by
    funext i
    have hi := he i
    rwa [axis, bil_single_right, (posDef_iff_bil.mp hh).1.eq] at hi
  rw [bil, hz, dotProduct_zero] at hv
  exact zero_ne_one hv

lemma exists_frame (hh : h.PosDef) (hv : bil h v v = 1)
    (eh : Eff h) (ev : Eff v) :
    ∃ e, ScreenData h v e ∧ Eff e := by
  obtain ⟨a, ha⟩ := pivot hh hv
  let b := a.succAbove 0
  let c := a.succAbove 1
  have hb : b ≠ a := Fin.succAbove_ne a _
  have hc : c ≠ a := Fin.succAbove_ne a _
  have hcb : c ≠ b := Fin.succAbove_right_injective.ne (by decide)
  let x (i : Fin 3) := axis i - (bil h v (axis i) / bil h v (axis a)) • axis a
  have ex (i) : Eff (x i) := by
    unfold x
    effective
    exact fun _ => ha
  have ox (i) : bil h v (x i) = 0 := by
    rw [bil_sub_right, bil_smul_right, div_mul_cancel₀ _ ha, sub_self]
  have val (i j) (hj : j ≠ a) : x i j = if j = i then 1 else 0 := by
    simp [x, axis, Pi.single_apply, hj]
  have xb : x b ≠ 0 := by
    intro hz
    have := val b b hb
    rw [hz, Pi.zero_apply, ite_eq_left rfl] at this
    exact zero_ne_one this
  let w := unit h (x b)
  have ew : Eff w := eff_unit hh xb eh (ex b)
  have hw : bil h w w = 1 := unit_norm hh xb
  have ow : bil h v w = 0 := unit_orth (ox b)
  have wc : w c = 0 := by simp only [w, unit, Pi.smul_apply, val b c hc, ite_eq_right hcb, smul_zero]
  let y := x c - bil h w (x c) • w
  have ey : Eff y := by
    have := ex c
    unfold y
    effective
  have hy : y ≠ 0 := by
    intro hz
    have e : y c = 1 := by simp [y, wc, val c c hc]
    exact zero_ne_one ((congrFun hz.symm c).trans e)
  have ov : bil h v (unit h y) = 0 := unit_orth (by
    rw [bil_sub_right, bil_smul_right, ox, ow, mul_zero, sub_zero])
  have o : bil h w (unit h y) = 0 := unit_orth (by
    rw [bil_sub_right, bil_smul_right, hw, mul_one, sub_self])
  have := eff_unit hh hy eh ey
  refine ⟨![w, unit h y], ⟨hv, ?_, ?_⟩, by effective⟩
  · exact Fin.forall_fin_two.mpr ⟨ow, ov⟩
  · rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    have o' := (bil_comm (posDef_iff_bil.mp hh).1 _ w).trans o
    exact ⟨⟨hw, o⟩, ⟨o', unit_norm hh hy⟩⟩

end Frame

lemma eff_first {d : Data} {x : V 3} (hd : Eff d) (hx : Eff x) : Eff (d.h x) := by
  unfold Data.h
  effective

lemma eff_j {L : ℝ} (hL : 0 < L) (eL : Eff L)
    {f : ℝ → ℝ} (ef : Eff (fun q : Ici (0 : ℝ) => f q))
    (hf : ∀ q, 0 ≤ q → 0 < f q) :
    Eff (fun s : {s : ℝ // s ∈ Ioc 0 L ∧ s < 1} =>
      Real.log (f (fromRem L s)) / Real.log s) := by
  let input := {s : ℝ // s ∈ Ioc 0 L ∧ s < 1}
  let shift (s : input) : Ici (0 : ℝ) := ⟨fromRem L s, fromRem_nonneg s.property.1⟩
  have es : Eff shift := by
    apply Eff.subtype
    change Eff (fun s : input => fromRem L s.val)
    unfold fromRem
    effective
    · exact fun _ => hL.ne'
    · exact fun s => s.property.1.1.ne'
  let r (q : Ici (0 : ℝ)) := f q
  have er : Eff r := ef
  change Eff (fun s : input => Real.log (r (shift s)) / Real.log s)
  effective
  · exact fun s => (hf _ (shift s).property).ne'
  · exact fun s => s.property.1.1.ne'
  · exact fun s => (Real.log_neg s.property.1.1 s.property.2).ne

lemma eff_advise (r : ℚ) : Eff (r : ℝ) := by effective

section

variable [Lor.GeoAPI] [Screen.API]

lemma Certified.effective {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N}
    {γ : ℝ → Tangent N} {c : Cand} (h : Certified g M σ γ c) (hM : g.MG M σ)
    (eL : Eff c.L) (eb : Eff c.base) (ev : Eff c.dir)
    (ef : Eff (fun q : Ici (0 : ℝ) => c.value q)) :
    RedComputable g M σ γ := by
  intro ed
  obtain ⟨e, he, ee⟩ := Frame.exists_frame (hM.spacelike c.base)
    (launch_unit hM h.finalNull.null) (eff_first ed eb) ev
  refine ⟨c.base, c.dir, e, c.L, he, h.finalNull, h.same, h.incomplete, eb, ev, ee, eL, ?_⟩
  have hL := h.finalNull.pos
  have hf (q : ℝ) (hq : 0 ≤ q) : 0 < c.value q := by
    rw [h.value_eq q hq]
    exact (ray_flow (hM.toRegular.of_le (by decide)) h.finalNull).value_pos hq
  refine Eq.mp (congrArg Eff ?_) (eff_j hL eL ef hf)
  funext s
  rw [h.value_eq _ (fromRem_nonneg s.property.1), value, aff, rem_fromRem hL s.property.1.1]
  rfl

variable [Lor.PathTheory] [Lor.LimitAPI] [SecondAPI] [SurfaceAPI]
    [Cau.CBG40] [Obs.FlatAJ] [ImEncode]

/-- For a workspace with the cylinder estimates, the compact search is
nonempty and identifies the red observations. -/
theorem Cylinder.effective
    {w : Workspace} {g : G} {δ : ℝ} {M : Set w.N}
    (h : Cylinder (w.g.data w.σ) δ g) (hδ : 0 < δ) (eδ : Eff δ)
    (hw : w.Good) (hm : BoxMatchGerm w.g w.ic iCoords g)
    (hM : w.g.MG M w.σ) (hP : M ⊆ w.P)
    {p : Emitter.Profile} {a : ℝ} {γ : ℝ → Tangent w.N}
    (hc : w.Chip p M true false a γ) (hr : Obs.Tracker w p M γ)
    {f : Firmware} {scr : Script} (hJ : Obs.Jacobi f scr w.g M a γ) :
    RedComputable w.g M w.σ γ := by
  obtain ⟨j, ht⟩ := exists_threshold (hM.toRegular.of_le (by decide)) hJ
  obtain ⟨α, L, hi⟩ := h.exists_inner hδ hw hm hM hP hc hr ht
  obtain ⟨C, c, hC1, hc, -⟩ := hi.exists_strong h
  have cert {c'} (hw : Weak (w.g.data w.σ) δ j C c') :=
    hw.certified hδ (zero_lt_one.trans hC1) hM rfl ht
  have hcert := cert hc.toWeak
  intro ed
  obtain ⟨eL, eb, ev, ef⟩ := ImEncode.run ed eδ (eff_advise j) (eff_advise C)
    hδ hC1 ⟨c, hc⟩ (fun c' hw => (cert hw).agree hcert hM)
  exact hcert.effective hM eL eb ev ef ed

open scoped Assembly.Merger

theorem provideRedGO [Run] [FlatRun] [BaseStation] [BaseOK] [Stride] [IField] [EField]
    [IBase] [ITracks] [IFacts] [PDE.Ein.CauchyAPI] : RedGO where
  success := by
    obtain ⟨δ, hδ, hδ'⟩ := exists_rat_btwn IField.margin_pos
    filter_upwards [cylinders ⟨hδ, hδ'⟩] with n hcyl w hw hm hd M hM hP p a γ f scr hc hr hJ
    rw [← hd] at hcyl
    exact hcyl.effective hδ (eff_advise δ) hw hm hM hP hc hr hJ

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ana.Search.provideRedGO

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search
