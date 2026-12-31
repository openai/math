module

public import OAI.MathematicalPhysics.NavierStokes.AncientLimits.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Statement
import OAI.MathematicalPhysics.NavierStokes.AncientLimits.Extract
import OAI.MathematicalPhysics.NavierStokes.AncientLimits.AncientDuhamel
import OAI.MathematicalPhysics.NavierStokes.TerminalTrace.Results
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Holder
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Unforced
import OAI.Analysis.VectorCalculus.Adjugate
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Ancient limits: putting it together

Upgrade the extraction to each norm; bootstrap to properties of the set of
limiting profiles. For the rotation conclusion, rotate the family itself.
Finally specialize to a singular solution from the main theorem.
-/

open OAI.Analysis

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Filter _root_.MeasureTheory Set Topology
open scoped ContDiff Real ENNReal BoundedContinuousFunction

namespace AncientLimits

open scoped FastVector FastLp FastSob
open TerminalTrace

variable {ν B : ℝ}

/-! ## Extraction with convergence in each norm -/

@[expose] public def Extracts (ν B b : ℝ) : Prop :=
  ∀ z : ℕ → Zoom ν B, Shrinks z →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, AncientLimit b (z ∘ φ) v

/-- Log estimate passed to each snapshot. -/
theorem snapshot {z : ℕ → Zoom ν B} {v : ℝ → Profile} (hz : Shrinks z) (hv : Tracks z v)
    (C : Bounds) (hC : LogEstimates ν B C) (s : ℝ) (hs : s < 0) (R : ℝ)
    (hR : C.K * √(-s) ≤ R) :
    C.logGrowth (v s) (Metric.ball 0 R) (√(-s)) R := by
  intro q hq
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hv.point hs)
  apply isClosed_Icc.mem_of_tendsto (mass_tendsto h (v s).continuous Metric.isBounded_ball
    (by positivity))
  filter_upwards [hz.start.eventually (eventually_le_atBot s),
    (hz.mul_const R).eventually_le_const (by simp : 0 * R < 1)] with j hj h1
  rw [funext ((z j).eval s), mass_zoom (z j).pos]
  have sub := (hC _ _ ((z j).valid ⟨hj, hs⟩)).2.1 _ (by
    rw [(z j).root, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hR (z j).pos.le) h1 q hq
  rwa [(z j).root, mul_div_mul_left _ _ (z j).pos.ne'] at sub

public theorem extracts (hν : 0 < ν) : ∃ b > (0 : ℝ), ∀ B : ℝ, 0 < B → Extracts ν B b := by
  obtain ⟨b, hb, ext⟩ := Extract.extract ν hν
  refine ⟨_, hb, fun B hB z hz => ?_⟩
  obtain ⟨φ, hφ, v, hv, sol, env, lo⟩ := ext B z hz
  refine ⟨_, hφ, v, ?_⟩
  let q := z ∘ φ
  have hq : Shrinks q := hz.comp hφ.tendsto_atTop
  obtain ⟨C, hC⟩ := critical ν B hν hB
  have nm s (hs : s < 0) := not_mem C (Real.sqrt_pos.mpr (neg_pos.mpr hs))
    (snapshot hq hv C hC s hs)
  exact ⟨hq.start, lp_converges hν hB hq hv, Dot.converges hν hB hq hv, sol, env, lo,
    snapshot hq hv, nm, fun s hs h => nm s hs (Dot.Embedding.embedding h)⟩

theorem half : (-1 / 2 : ℝ) < 0 := by norm_num

namespace AncientLimit

variable {b : ℝ} {z : ℕ → Zoom ν B} {v : ℝ → Profile}

public theorem sup (hv : AncientLimit b z v) {s : ℝ} (hs : s < 0) :
    Tendsto (fun j => (z j).v s) atTop (𝓝 (v s)) := by
  apply (bcfToLp ℝ).isometry.tendsto_nhds_iff.mpr
  simpa only [Function.comp_def, lp_top] using
    (hv.lp_conv ⊤ (by norm_num)).convergence.tendsto_at hs

public theorem profile (hv : AncientLimit b z v) :
    Tendsto (fun j => (z j).W) atTop (𝓝 (v (-1 / 2))) :=
  hv.sup half

end AncientLimit

namespace Extracts

variable {b : ℝ}

/-! ## Compactness of the set of limits -/

/-- Diagonal approximation at small scales, controlling two norms together. -/
theorem compact_embedding (he : Extracts ν B b) (A : Set (Sample ν B))
    {E : Type} [MetricSpace E] {mem : Profile → Prop} {F : Profile → E}
    (cv : ∀ {z : ℕ → Zoom ν B} {v : ℝ → Profile}, AncientLimit b z v → Converges mem F z v)
    (inj : InjOn F {w | mem w}) :
    IsCompact (K A) ∧ ((∀ w ∈ K A, mem w) ∧ IsEmbedding ((K A).domRestrict F)) := by
  let g := fun w => (w, F w)
  have subseq {z : ℕ → Zoom ν B} (mz : ∀ j, (z j).sample ∈ A) (hz : Shrinks z) :
      ∃ w ∈ K A, mem w ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => g (z (φ j)).W) atTop (𝓝 (g w)) := by
    obtain ⟨φ, hφ, v, lim⟩ := he z hz
    have base := lim.profile
    exact ⟨_, ⟨z ∘ φ, fun j => mz _, hz.comp hφ.tendsto_atTop, base⟩, (cv lim).limit _ half,
      φ, hφ, base.prodMk_nhds ((cv lim).convergence.tendsto_at half)⟩
  have approx w (hw : w ∈ K A) : mem w ∧ ∀ ε > 0, ∃ z : Zoom ν B,
      z.sample ∈ A ∧ z.r < ε ∧ dist (g z.W) (g w) < ε := by
    obtain ⟨z, mz, hz, wz⟩ := hw
    obtain ⟨w', _, m, φ, hφ, l⟩ := subseq mz hz
    have eq : w = w' := tendsto_nhds_unique (wz.comp hφ.tendsto_atTop) l.fst_nhds
    subst w'
    refine ⟨m, fun ε hε => ?_⟩
    obtain ⟨j, h₁, h₂⟩ := (((hz.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hε)).and
      (Metric.tendsto_nhds.mp l _ hε)).exists
    exact ⟨_, mz _, h₁, h₂⟩
  have comp T (ht : IsClosed T) : IsCompact (F ⁻¹' T ∩ K A) := by
    apply IsSeqCompact.isCompact
    intro w hw
    obtain ⟨ε, _, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose z mz hz gw using fun n => (approx _ (hw n).2).2 _ (hε n)
    obtain ⟨v, hv, _, φ, hφ, l⟩ := subseq mz
      (squeeze_zero (fun n => (z n).pos.le) (fun n => (hz n).le) hε')
    have lim : Tendsto (fun j => g (w (φ j))) atTop (𝓝 (g v)) :=
      (tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg)
        (fun j => (gw (φ j)).le) (hε'.comp hφ.tendsto_atTop))).mp l
    exact ⟨_, ⟨ht.mem_of_tendsto lim.snd_nhds (.of_forall fun _ => (hw _).1), hv⟩,
      φ, hφ, lim.fst_nhds⟩
  have hk : IsCompact (K A) := by simpa using comp univ isClosed_univ
  let : CompactSpace (K A) := isCompact_iff_compactSpace.mp hk
  have hc : ContinuousOn F (K A) :=
    continuousOn_iff_isClosed.mpr fun s hs =>
      ⟨_, (comp s hs).isClosed, by rw [inter_assoc, inter_self]⟩
  have hi : InjOn F (K A) := inj.mono fun _ hw => (approx _ hw).1
  exact ⟨hk, fun _ hw => (approx _ hw).1,
    (hc.domRestrict.isClosedEmbedding hi.injective).isEmbedding⟩

theorem lp_inj (p : ℝ≥0∞) : InjOn (lp p) {w | MemLp w p volume} := by
  intro w hw v hv eq
  change MemLp w p volume at hw
  change MemLp v p volume at hv
  rw [lp_eq hw, lp_eq hv] at eq
  have h := hw.coeFn_toLp
  rw [eq] at h
  exact DFunLike.coe_fn_eq.mp ((w.continuous.ae_eq_iff_eq volume v.continuous).mp
    (h.symm.trans hv.coeFn_toLp))

/-! ## Dynamics -/

def rescale (l : ℝ) (w : Profile) : Profile :=
  l • w.compContinuous ⟨fun y => l • y, by fun_prop⟩

def dt (l : ℝ) := -(l ^ 2) / 2 - (-1 / 2)

def next (ν l : ℝ) (w : Profile) : Profile :=
  rescale l (contRep (BoundedMild.solution ν (bcfToLp ℝ w) (dt l)))

theorem shrink_scale {z : ℕ → Zoom ν B} (hz : Shrinks z) (l : ℝ) (hl : 0 < l) :
    Shrinks (fun j => (z j).scale l hl) := by
  simpa only [Shrinks, Zoom.scale, mul_zero] using hz.const_mul l

section

variable {A : Set (Sample ν B)} (he : Extracts ν B b)
include he

/-- Pair two scales along a sequence. Both profiles converge by extraction
at scale r and continuity of the fixed (spatial) dilation. -/
theorem pair {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1)
    {z : ℕ → Zoom ν B} (mz : ∀ j, (z j).sample ∈ A) (hz : Shrinks z) :
    ∃ w ∈ K A, (next ν l w ∈ K A) ∧
      (dt l : EReal) < BoundedMild.lifespan ν (bcfToLp ℝ w) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => (z (φ j)).W) atTop (𝓝 w) ∧
        Tendsto (fun j => ((z (φ j)).scale l hl.1).W) atTop (𝓝 (next ν l w)) := by
  obtain ⟨φ, hφ, v, h⟩ := he z hz
  have ht : -(l ^ 2) / 2 ∈ Ioo (-1 / 2) (0 : ℝ) := by
    constructor <;> nlinarith [hl.1, hl.2]
  obtain ⟨life, sol⟩ := h.solution.step ht.1 ht.2
  have base := h.profile
  have step : Tendsto (fun j => ((z (φ j)).scale l hl.1).W) atTop
      (𝓝 (next ν l (v (-1 / 2)))) := by
    rw [next, dt, ← sol, contRep_bcfToLp]
    have cv : Continuous (rescale l) := by
      unfold rescale
      exact (BoundedContinuousFunction.continuous_compContinuous _).const_smul l
    apply (cv.continuousAt.tendsto.comp (h.sup ht.2)).congr'
    filter_upwards with j
    ext1 y
    rw [Zoom.W, Zoom.rescale]
    rw [show l ^ 2 * (-1 / 2) = -(l ^ 2) / 2 by ring]
    rfl
  have hφz : Shrinks (z ∘ φ) := hz.comp hφ.tendsto_atTop
  exact ⟨_, ⟨_, fun j => mz _, hφz, base⟩,
    ⟨fun j => (z (φ j)).scale l hl.1, fun j => mz _, shrink_scale hφz l hl.1, step⟩, life,
    φ, hφ, base, step⟩

theorem onto {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    next ν l '' K A = K A ∧ ∀ w ∈ K A, (dt l : EReal) < BoundedMild.lifespan ν (bcfToLp ℝ w) := by
  have fwd w (hw : w ∈ K A) :
      next ν l w ∈ K A ∧ (dt l : EReal) < BoundedMild.lifespan ν (bcfToLp ℝ w) := by
    obtain ⟨z, mz, hz, lim⟩ := hw
    obtain ⟨_, _, h1, h2, φ, hφ, base, _⟩ := he.pair hl mz hz
    rw [tendsto_nhds_unique (lim.comp hφ.tendsto_atTop) base]
    exact ⟨h1, h2⟩
  refine ⟨Subset.antisymm (image_subset_iff.mpr fun w hw => (fwd w hw).1) ?_,
    fun w hw => (fwd w hw).2⟩
  rintro w ⟨z, mz, hz, lim⟩
  have hp := inv_pos.mpr hl.1
  obtain ⟨v, hv, _, _, φ, hφ, _, step⟩ := he.pair hl (z := fun j => (z j).scale _ hp)
    (A := A) (fun j => mz j) (shrink_scale hz _ hp)
  have cancel (z' : Zoom ν B) : (z'.scale _ hp).scale _ hl.1 = z' := by
    simp [Zoom.scale, mul_inv_cancel_left₀ hl.1.ne']
  simp only [cancel] at step
  exact ⟨_, hv, tendsto_nhds_unique step (lim.comp hφ.tendsto_atTop)⟩

theorem nontrivial (sep : Separation ν B) (ha : A.Nonempty) : (K A).Nontrivial := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨c, hc, _, _, r, hr, δ, hδ, sep⟩ := sep
  obtain ⟨h, hh, neg⟩ := exists_between (neg_lt_zero.mpr hδ)
  obtain ⟨s, _, hs, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let z (j : ℕ) : Zoom ν B := ⟨f, s j, hs j⟩
  obtain ⟨w, m, n, _, φ, hφ, base, step⟩ := he.pair (l := Real.exp h)
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr neg⟩
    (z := z) (A := A) (fun _ => hf) lim
  refine ⟨_, n, _, m, dist_pos.mp ((mul_pos hc (abs_pos.mpr neg.ne)).trans_le ?_)⟩
  refine ge_of_tendsto (step.dist base) ?_
  filter_upwards [(lim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hr)] with j hj
  obtain ⟨y, _, hy⟩ := (sep (z (φ j)) hj).2 h ⟨hh, neg⟩
  rw [← dist_eq_norm] at hy
  exact hy.le.trans (BoundedContinuousFunction.dist_coe_le_dist y)

end

/-! ## Connectedness -/

theorem preconnected_of_thickenings {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {s : Set X} (hs : IsClosed s)
    (thick : ∀ O : Set X, IsOpen O → s ⊆ O → ∃ t, s ⊆ t ∧ t ⊆ O ∧ IsPreconnected t) :
    IsPreconnected s := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hs]
  intro a b ha hb hab hd
  obtain ⟨u, v, hu, hv, au, bv, disj⟩ := normal_separation ha hb hd
  obtain ⟨t, st, ts, ht⟩ := thick _ (hu.union hv) (hab.trans (union_subset_union au bv))
  refine (ht.subset_or_subset hu hv disj ts).imp (fun tu x hx => ?_) (fun tv x hx => ?_)
  · exact (hab hx).resolve_right fun bx => disj.le_bot ⟨tu (st hx), bv bx⟩
  · exact (hab hx).resolve_left fun ax => disj.le_bot ⟨au ax, tv (st hx)⟩

/-- Capture of sufficiently small scales by any neighborhood of K. -/
theorem small (he : Extracts ν B b) (A : Set (Sample ν B))
    {O : Set Profile} (ho : IsOpen O) (hk : K A ⊆ O) :
    ∃ h > 0, ∀ z : Zoom ν B, z.sample ∈ A → z.r < h →
      z.start < -1 / 2 ∧ z.W ∈ O := by
  by_contra! fail
  obtain ⟨r, _, hr, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose z mz rz bad using (fun j => fail (r j) (hr j))
  have hz : Shrinks z := squeeze_zero (fun j => (z j).pos.le) (fun j => (rz j).le) lim
  obtain ⟨φ, hφ, v, h⟩ := he z hz
  have base := h.profile
  have mem := hk ⟨z ∘ φ, fun _ => mz _, hz.comp hφ.tendsto_atTop, base⟩
  obtain ⟨j, st, inside⟩ := ((h.start.eventually (eventually_lt_atBot (-1 / 2))).and
    (base.eventually (ho.mem_nhds mem))).exists
  exact bad _ st inside

variable [StableCascade.EventTheory]

theorem continuous_event (hν : 0 < ν)
    {X : Type} [TopologicalSpace X] (f : X → Sample ν B)
    (hf : Continuous fun x => (f x).data) :
    Continuous fun x => ((f x).T, (f x).z) := by
  obtain ⟨α, ha, M, _, est⟩ := ViscosityControl.fixed_holder hν B
  have hit (x : X) : ViscosityControl.Hits B ν (f x).data ((f x).T, (f x).z) :=
    ⟨(f x).env, (f x).life⟩
  let g x := (f x).data.toBoundedContinuous
  have cg : Continuous g := HartleySpace.toBoundedContinuous.continuous.comp hf
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have lim : Tendsto (fun y => M * ‖g y - g x‖ ^ α) (𝓝 x) (𝓝 0) := by
    have t := ((cg.continuousAt (x := x)).tendsto.sub_const (g x)).norm
    rw [sub_self, norm_zero] at t
    simpa [Real.zero_rpow ha.ne'] using (t.rpow_const (Or.inr ha.le)).const_mul M
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => est _ _ _ _ (hit y) (hit x)) lim

theorem conn (he : Extracts ν B b) (hν : 0 < ν) (A : Set (Sample ν B))
    (ca : IsPreconnected (Sample.data '' A)) (ck : IsClosed (K A)) :
    IsPreconnected (K A) := by
  apply preconnected_of_thickenings ck
  intro O ho hk
  obtain ⟨h, hh, m⟩ := he.small A ho hk
  -- Give samples the topology induced by data and connect using A × (0,h).
  let : TopologicalSpace (Sample ν B) := .induced Sample.data inferInstance
  have d : IsInducing (Sample.data (ν := ν) (B := B)) := ⟨rfl⟩
  let X := A × Ioo (0 : ℝ) h
  let z : X → Zoom ν B := fun x => ⟨x.1, x.2, x.2.prop.1⟩
  let U := range (Zoom.W ∘ z)
  have cl : K A ⊆ closure U := by
    rintro w ⟨p, mp, hp, lim⟩
    exact isClosed_closure.mem_of_tendsto lim ((hp.eventually (gt_mem_nhds hh)).mono fun j hj =>
      subset_closure ⟨(⟨_, mp j⟩, ⟨_, (p j).pos, hj⟩), rfl⟩)
  have mx (x : X) := m (z x) x.1.prop x.2.prop.2
  refine ⟨K A ∪ U, subset_union_left, union_subset hk (range_subset_iff.mpr fun x => (mx x).2),
    IsPreconnected.subset_closure (s := U) ?_ subset_union_right (union_subset cl subset_closure)⟩
  let : PreconnectedSpace A :=
    isPreconnected_iff_preconnectedSpace.mp (d.isPreconnected_image.mp ca)
  let : PreconnectedSpace (Ioo (0 : ℝ) h) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have c : Continuous (fun x => (z x).sample.data) :=
    d.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have e := continuous_event hν _ c
  exact isPreconnected_range
    (HartleySpace.toBoundedContinuous.continuous.comp (Zoom.continuous_series hν z
    (fun _ => -1 / 2) (fun x => ⟨(mx x).1.le, half⟩)
    continuous_const (continuous_subtype_val.comp continuous_snd) c e.fst e.snd))

/-! ## The conclusions about K -/

theorem profiles (he : Extracts ν B b) (hν : 0 < ν) (sep : Separation ν B)
    (A : Set (Sample ν B)) {P : Prop} (ca : P → IsConnected (Sample.data '' A)) :
    Profiles ν P (K A) := by
  have comp := (he.compact_embedding A (fun h => h.lp_conv 4 (by norm_num)) (lp_inj _)).1
  refine ⟨comp, fun hp =>
    ⟨(he.nontrivial sep (image_nonempty.mp (ca hp).nonempty)).nonempty,
      he.conn hν A (ca hp).isPreconnected comp.isClosed⟩,
    fun p _ hp => (he.compact_embedding A (fun h => h.lp_conv p hp) (lp_inj p)).2, ?_, ?_⟩
  · intro a ha
    exact (he.compact_embedding A (fun h => h.dot_conv a ha)
      (fun _ hw _ hv eq => DFunLike.coe_fn_eq.mp (Dot.injOn_coeff a hw hv eq))).2
  · intro l hl
    obtain ⟨eq, life⟩ := he.onto (A := A) hl
    exact ⟨_, eq, fun w hw => ⟨life w hw, fun _ => rfl⟩⟩

end Extracts

/-!
## Saturation by rotations

Saturating the set of profiles by rotations amounts
to saturating the original family. This avoids having to develop rotation
actions on multiple spaces (e.g. the homogeneous norms).

Rotate Sobolev data by conjugating their weighted Hartley spectra by the
orthogonal map (i.e., rotate frequency and rotate the output vector). This is
jointly continuous by continuity of pullback on L² and by finite dimensionality.
Sobolev weights being radial, it rotates actual Hartley spectra too. This gives
the evaluation formula by synthesis, and commutations with operators by symbols.
In particular (for determinant 1) we can rotate unforced strong solutions in
the vorticity formulation, hence also maximal solutions and `Sample`s, and
the rescaled slices `W` are covariant.

`forward` and `reverse` are the two inclusions. For reverse, take a convergent
slice sequence from the saturated family. By extraction and compactness, along
a subsequence the slices before rotation and the rotation parameters also
converge. Passing to the limit pointwise concludes.
-/

namespace Rotation

/-! ### Compact connected parametrization of rotations

By generation by reflections, each rotation is the product of two
hyperplane reflections. So we can parametrize by two unit vectors,
without using a topology on the group itself. -/

open scoped InnerProductSpace

abbrev Dir : Type := Metric.sphere (0 : R3) 1
abbrev Param := Dir × Dir

lemma dim : Module.finrank ℝ R3 = 3 := by simp [R3, V]

local instance : ConnectedSpace Dir := by
  rw [← isConnected_iff_connectedSpace]
  exact (isPathConnected_sphere (by rw [← Module.finrank_eq_rank, dim]; norm_num)
    0 zero_le_one).isConnected

abbrev O := R3 ≃ₗᵢ[ℝ] R3

def det (U : O) := U.toLinearMap.det
def R (x : R3) := (ℝ ∙ x)ᗮ.reflection
def Q (p : Param) : O := R p.1 * R p.2

lemma det_mul (U V : O) : det (U * V) = det U * det V :=
  LinearMap.det_comp U.toLinearMap V.toLinearMap

lemma det_R (x : Dir) : det (R x) = -1 := by
  rw [det, R, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (show x.val ≠ 0 from norm_ne_zero_iff.mp (by simp)), pow_one]

lemma det_Q (p : Param) : det (Q p) = 1 := by
  rw [Q, det_mul, det_R, det_R]; norm_num

lemma symm_Q (p : Param) : (Q p).symm = Q p.swap := by
  change (R p.1 * R p.2)⁻¹ = R p.2 * R p.1
  simp [R, Submodule.reflection_inv]

lemma param {U : O} (h : det U = 1) : ∃ p, Q p = U := by
  have aux (l : List R3) :
      ∃ k : List Dir, k.length ≤ l.length ∧
      (l.map R).prod = (k.map (fun x : Dir => R x)).prod := by
    induction l with
    | nil => exact ⟨[], le_rfl, rfl⟩
    | cons x l ih =>
      obtain ⟨k, hk, he⟩ := ih
      simp only [List.map_cons, List.length_cons, List.prod_cons, he]
      by_cases hx : x = 0
      · have e : R x = 1 := by
          ext1 y
          simp [R, Submodule.reflection_orthogonal_apply,
            Submodule.reflection_singleton_apply]; simp [hx]
        exact ⟨k, Nat.le_succ_of_le hk, by rw [e, one_mul]⟩
      have hx' := norm_ne_zero_iff.mpr hx
      let d : Dir := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx']⟩
      have e : R d = R x := by
        simp [R, d, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hx'))]
      exact ⟨d :: k, Nat.succ_le_succ hk, by rw [List.map_cons, List.prod_cons, e]⟩
  obtain ⟨l, hl, he⟩ := U.reflections_generate_dim
  obtain ⟨k, hk, he'⟩ := aux l
  rw [dim] at hl
  have hn := hk.trans hl
  rw [he.trans he'] at h ⊢
  rcases k with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty Dir)
    exact ⟨(x, x), Submodule.reflection_mul_reflection _⟩
  · norm_num [det_R] at h
  · exact ⟨(x, y), by simp [Q]⟩
  · norm_num [det_mul, det_R] at h
  · simp at hn; omega

lemma cont_Q {X : Type} [TopologicalSpace X] {p : X → Param} {x : X → R3}
    (hp : Continuous p) (hx : Continuous x) :
    Continuous (fun z => Q (p z) (x z)) := by
  have h {d : X → Dir} {y : X → R3} (hd : Continuous d) (hy : Continuous y) :
      Continuous (fun z => R (d z) (y z)) := by
    simp [R, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      two_smul]
    fun_prop
  have e (U V : O) (x) : (U * V) x = U (V x) := rfl
  simp only [Q, e]
  exact h hp.fst (h hp.snd hx)

/-! ### Rotation of Sobolev fields via Hartley synthesis -/

variable {w v : Weight}

local notation "L" => SpatialL2 R3

def pull (U : O) : L →ₗᵢ[ℝ] L :=
  Lp.compMeasurePreservingₗᵢ ℝ _ U.symm.measurePreserving

def post : (R3 →L[ℝ] R3) →L[ℝ] L →L[ℝ] L :=
  (ContinuousLinearMap.id ℝ (R3 →L[ℝ] R3)).compLpL₂ 2 volume

def mat (U : O) : R3 →L[ℝ] R3 :=
  U.toLinearIsometry.toContinuousLinearMap

def rot (U : O) : HartleySpace w R3 →L[ℝ] HartleySpace w R3 :=
  (HartleySpace.coeffLIE ℝ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    post (mat U) ∘L (pull U).toContinuousLinearMap ∘L
    (HartleySpace.coeffLIE ℝ).toLinearIsometry.toContinuousLinearMap

lemma coeff_rot (U : O) (f : HartleySpace w R3) :
    (rot U f).coeff = post (mat U) (pull U f.coeff) := rfl

lemma mat_apply (U : O) (x) : mat U x = U x := rfl

lemma cont_pull {X : Type} [TopologicalSpace X] {p : X → Param} {g : X → L}
    (hp : Continuous p) (hg : Continuous g) :
    Continuous (fun z => pull (Q (p z)) (g z)) := by
  let F : C(X × R3, R3) := ⟨fun z => (Q (p z.1)).symm z.2, by
    simp_rw [symm_Q]
    exact cont_Q (continuous_swap.comp (hp.comp continuous_fst)) continuous_snd⟩
  exact hg.compMeasurePreservingLp F.curry.continuous
    (μ := volume) (fun z => (Q (p z)).symm.measurePreserving) (by simp)

lemma cont_rot : Continuous (fun z : Param × HartleySpace w R3 => rot (Q z.1) z.2) := by
  apply (HartleySpace.coeffLIE ℝ).isometry.isEmbedding.continuous_iff.mpr
  change Continuous (fun z : Param × HartleySpace w R3 => (rot (Q z.1) z.2).coeff)
  simp_rw [coeff_rot]
  have hm : Continuous (fun p => mat (Q p)) := by
    refine continuous_clm_apply.mpr fun x => ?_
    simp_rw [mat_apply]
    exact cont_Q continuous_id continuous_const
  exact (post.continuous.comp (hm.comp continuous_fst)).clm_apply
    (cont_pull continuous_fst ((HartleySpace.coeffLIE ℝ).continuous.comp continuous_snd))

lemma norm_rot (U : O) (f : HartleySpace w R3) : ‖rot U f‖ ≤ ‖f‖ := by
  rw [← HartleySpace.norm_coeff (rot U f), coeff_rot]
  apply ((mat U).norm_compLp_le (pull U f.coeff)).trans
  simp [mat]

variable (U : O)

lemma hart {f : HartleySpace w R3} {g} (hf : HartleySpace.HasHartleyTransform f g) :
    HartleySpace.HasHartleyTransform (rot U f) (fun ξ => U (g (U.symm ξ))) := by
  have h : ((rot U f).coeff : R3 → R3) =ᵐ[volume]
      fun ξ => mat U (pull U f.coeff ξ) := by
    rw [coeff_rot]
    exact (mat U).coeFn_compLpL _
  have h' : (pull U f.coeff : R3 → R3) =ᵐ[volume] f.coeff ∘ U.symm :=
    Lp.coeFn_compMeasurePreserving _ U.symm.measurePreserving
  unfold HartleySpace.HasHartleyTransform
  filter_upwards [h, h', (rot U f).coeff_ae,
    U.symm.measurePreserving.quasiMeasurePreserving.ae hf.coeff] with ξ e e' hr hf'
  apply smul_right_injective R3 (w.pos ξ).ne'
  have ew : w (U.symm ξ) = w ξ := by simp [Weight.val]
  dsimp only
  rw [← hr, e, e', Function.comp_apply, mat_apply, hf', ew, map_smul]

lemma eval (hw : 2 ≤ w.order) (f : HartleySpace w R3) (x : R3) :
    rot U f x = U (f (U.symm x)) := by
  rw [← HartleySpace.integral_eq (HartleySpace.integrable_hartleyTransform hw (rot U f)),
    ← HartleySpace.integral_eq (HartleySpace.integrable_hartleyTransform hw f)]
  unfold hartleyIntegral
  rw [← U.symm.measurePreserving.integral_comp
    U.symm.toHomeomorph.measurableEmbedding (fun ξ => cas (U.symm x) ξ • f.hartleyTransform ξ)]
  refine Eq.trans (integral_congr_ae ?_) (U.toLinearIsometry.integral_comp_comm _)
  filter_upwards [(hart U f.hasHart).ae] with ξ e
  simp [e, cas]

lemma weight (h : v ≤ w) (f : HartleySpace w R3) :
    HartleySpace.toWeight v (rot U f) = rot U (HartleySpace.toWeight v f) :=
  ((hart U f.hasHart).toWeight h).eq (hart U (f.hasHart.toWeight h)) fun _ => rfl

lemma lap_rot (h : v.up 2 ≤ w) (f : HartleySpace w R3) :
    HartleySpace.coordLaplacian v (rot U f) = rot U (HartleySpace.coordLaplacian v f) := by
  refine ((hart U f.hasHart).coordLaplacian h).eq (hart U (f.hasHart.coordLaplacian h)) fun _ => ?_
  rw [map_smul, LinearIsometryEquiv.norm_map]

lemma leray (f : HartleySpace w R3) :
    HartleySpace.leray (rot U f) = rot U (HartleySpace.leray f) := by
  refine (hart U f.hasHart).leray.eq (hart U f.hasHart.leray) ?_
  intro ξ
  obtain ⟨x, rfl⟩ := U.surjective ξ
  simp [leraySymbol_apply, dot_eq_inner]

lemma solenoidal {f : HartleySpace w R3} (h : Solenoidal f) : Solenoidal (rot U f) := by
  rw [HartleySpace.solenoidal_iff] at *
  rw [leray, h]

variable {U} (hU : det U = 1)
include hU

lemma map_cross (x y : R3) : U (cross x y) = cross (U x) (U y) := by
  apply ext_inner_right ℝ
  intro z
  obtain ⟨z, rfl⟩ := U.surjective z
  have hm : (mat U).det = 1 := hU
  have := triple_mat (mat U) x y z
  rw [hm, one_mul, dot_eq_inner, dot_eq_inner, mat_apply, mat_apply, mat_apply] at this
  rw [this, U.inner_map_map]

lemma curl_rot (h : v.up 1 ≤ w) (f : HartleySpace w R3) :
    HartleySpace.curl v (rot U f) = rot U (HartleySpace.curl v f) := by
  refine ((hart U f.hasHart).curl h).eq (hart U (f.hasHart.curl h)) fun _ => ?_
  simp [curlSymbol, map_cross hU]

/-! ### Unforced strong evolution: rotate its vorticity formulation -/

open SobolevSolution
local notation "H" => Sobolev 3 R3

lemma solves {T : ℝ} {f : H} {u} (hu : CurlSolves ν 1 0 f T u) :
    CurlSolves ν 1 0 (rot U f) T (fun t => rot U (u t)) := by
  have c (v : H) : ContDiff ℝ 1 v := v.contDiff (k := 1) le_rfl
  refine ⟨congrArg _ hu.init, (rot U).continuous.comp_continuousOn hu.continuous, ?_, ?_, ?_⟩
  · simp_rw [weight U (Weight.polynomial_mono (show 1 ≤ 3 by decide))]
    exact (rot U).contDiff.comp_contDiffOn hu.c1
  · intro t ht
    have h := solenoidal U ((solenoidal_iff_coordDivergence (c _)).mpr (funext (hu.div t ht)))
    exact congrFun ((solenoidal_iff_coordDivergence (c _)).mp h)
  · dsimp only
    intro t ht
    obtain ⟨-, b, hb, hd⟩ := hu.equation t ht
    have h : (Weight.polynomial 2).up 1 ≤ .polynomial 3 := le_rfl
    refine ⟨HartleySpace.curl_apply h (c _), rot U b, ?_, ?_⟩
    · intro x
      rw [curl_rot hU h, eval, eval, eval, hb, map_cross hU] <;> simp
    · simp_rw [curl_rot hU h, weight U (Weight.polynomial_mono (Nat.zero_le 2))]
      have h2 : (Weight.polynomial 0).up 2 ≤ .polynomial 2 := le_rfl
      rw [curl_rot hU (Weight.polynomial_le (by decide)), lap_rot U h2,
        ← map_smul, ← map_add]
      exact (rot U).hasFDerivAt.comp_hasDerivWithinAt t hd

variable (hν : 0 < ν)
include hν

lemma evolve {f : H} (hf : Solenoidal f) (t : ℝ) (ht : 0 ≤ t)
    (ht' : (t : EReal) < lifespan ν 1 f) :
    (t : EReal) < lifespan ν 1 (rot U f) ∧
    ∀ x, solution ν 1 (rot U f) t x = U (solution ν 1 f t (U.symm x)) := by
  obtain ⟨r, tr, hr⟩ := EReal.exists_between_coe_real ht'
  have tr' := EReal.coe_lt_coe_iff.mp tr
  have h := (unforced_bridge le_rfl hν 1 hf).solves (ht.trans_lt tr') hr
  have h' := solves hU h
  rw [← weight U le_rfl] at h'
  obtain ⟨hl, he⟩ := (unforced_bridge le_rfl hν 1 (solenoidal U hf)).maximal
    (ht.trans_lt tr') h'
  refine ⟨tr.trans hl, fun x => ?_⟩
  rw [← he t ⟨ht, tr'.le⟩ x, eval, HartleySpace.coe_toWeight le_rfl]
  decide

lemma bound {f : H} (hf : Solenoidal f) : lifespan ν 1 f ≤ lifespan ν 1 (rot U f) := by
  by_contra! hl
  obtain ⟨t, ht, ht'⟩ := EReal.exists_between_coe_real hl
  have pos := (unforced_bridge le_rfl hν 1 (solenoidal U hf)).positive.trans ht
  exact ht.not_gt (evolve hU hν hf t (by exact_mod_cast pos.le) ht').1

lemma lifespan {f : H} (hf : Solenoidal f) : lifespan ν 1 (rot U f) = lifespan ν 1 f := by
  have h' : det U.symm = 1 := by
    obtain ⟨p, rfl⟩ := param hU
    rw [symm_Q, det_Q]
  have inv : rot U.symm (rot U f) = f := by
    refine HartleySpace.ext fun x => ?_
    have hw : 2 ≤ (Weight.polynomial 3).order := by decide
    rw [eval _ hw, eval _ hw]
    simp
  exact le_antisymm ((bound h' hν (solenoidal U hf)).trans_eq (by rw [inv]))
    (bound hU hν hf)

/-! ### Saturating the family -/

def sample (s : Sample ν B) : Sample ν B where
  data := rot U s.data
  T := s.T
  z := U s.z
  norm_le := (norm_rot U _).trans s.norm_le
  sol := solenoidal U s.sol
  life := (lifespan hU hν s.sol).trans s.life
  env := by
    refine ⟨s.env.pos, s.env.lower, s.env.upper, by simpa using s.env.loc, ?_⟩
    intro t ht x
    obtain ⟨x, rfl⟩ := U.surjective x
    have ht' : (t : EReal) < SobolevSolution.lifespan ν 1 s.data := by simpa [s.life] using ht.2
    rw [(evolve hU hν s.sol t ht.1.le ht').2, ← map_sub]
    simpa only [U.norm_map, U.symm_apply_apply] using s.env.speed t ht x

def zoom (z : Zoom ν B) : Zoom ν B := { z with sample := sample hU hν z.sample }

lemma zoom_v (z : Zoom ν B) (s : ℝ) (hs : s ∈ Ico z.start 0) (x : VectorCalculus.R3) :
    (zoom hU hν z).v s x = U (z.v s (U.symm x)) := by
  rw [Zoom.eval, Zoom.eval, map_smul]
  change z.r • solution ν 1 (rot U z.sample.data) (z.time s) (U z.sample.z + z.r • x) = _
  rw [(evolve hU hν z.sample.sol _ (z.valid hs).1 (z.lives hs)).2,
    map_add, map_smul, U.symm_apply_apply]
  rfl

lemma zoom_W (z : Zoom ν B) (hz : z.start ≤ -1 / 2) (x : R3) :
    (zoom hU hν z).W x = U (z.W (U.symm x)) :=
  zoom_v hU hν z _ ⟨hz, half⟩ x

omit hU
variable (A : Set (Sample ν B))

def saturation : Set (Sample ν B) :=
  {s' | ∃ p, ∃ s ∈ A, sample (det_Q p) hν s = s'}

lemma connected (h : IsConnected (Sample.data '' A)) :
    IsConnected (Sample.data '' saturation hν A) := by
  convert (isConnected_univ.prod h).image _ cont_rot.continuousOn using 1
  ext f
  constructor
  · rintro ⟨_, ⟨p, s, hs, rfl⟩, rfl⟩
    exact ⟨(p, s.data), ⟨trivial, s, hs, rfl⟩, rfl⟩
  · rintro ⟨⟨p, g⟩, ⟨-, s, hs, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, s, hs, rfl⟩, rfl⟩

lemma forward : rotations (K A) ⊆ K (saturation hν A) := by
  rintro w' ⟨w, ⟨z, hzA, hz, hw⟩, U, hU, e⟩
  obtain ⟨p, rfl⟩ := param hU
  refine ⟨fun j => zoom (det_Q p) hν (z j), fun j => ⟨p, _, hzA j, rfl⟩, hz, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hw ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hw
  filter_upwards [hz.start.eventually (eventually_le_atBot (-1 / 2))] with j hj
  refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x => ?_
  rw [zoom_W _ _ _ hj, e, LinearIsometryEquiv.dist_map]
  exact BoundedContinuousFunction.dist_coe_le_dist _

omit hν in
lemma joint (x : R3) :
    Continuous (fun z : Param × Profile => Q z.1 (z.2 ((Q z.1).symm x))) := by
  simp_rw [symm_Q]
  exact cont_Q continuous_fst
    (continuous_snd.eval (cont_Q (continuous_swap.comp continuous_fst) continuous_const))

lemma reverse {b : ℝ} (he : Extracts ν B b) :
    K (saturation hν A) ⊆ rotations (K A) := by
  rintro w' ⟨z', h, hz', hw'⟩
  choose p s hs e using h
  let z (j : ℕ) : Zoom ν B := { z' j with sample := s j }
  have ez (j) : zoom (det_Q (p j)) hν (z j) = z' j := by
    simp [zoom, z, e]
  have hz : Shrinks z := hz'
  obtain ⟨φ, hφ, v, hv⟩ := he z hz
  have hw : Tendsto (fun j => (z (φ j)).W) atTop (𝓝 (v (-1 / 2))) :=
    hv.profile
  obtain ⟨q, ψ, hψ, hq⟩ := CompactSpace.tendsto_subseq (p ∘ φ)
  have hzφ := Tendsto.comp hz hφ.tendsto_atTop
  refine ⟨_, ⟨z ∘ φ, fun _ => hs _, hzφ, hw⟩,
    Q q, det_Q _, fun x => ?_⟩
  have m := (hφ.comp hψ).tendsto_atTop
  refine tendsto_nhds_unique ((hw'.comp m).eval (tendsto_const_nhds (x := x)))
    ((((joint x).tendsto _).comp (hq.prodMk_nhds (hw.comp hψ.tendsto_atTop))).congr' ?_)
  filter_upwards [(hz.start.comp m).eventually
    (eventually_le_atBot (-1 / 2))] with j hj
  dsimp only [Function.comp_apply]
  simpa only [ez] using (zoom_W (det_Q (p (φ (ψ j)))) hν (z (φ (ψ j))) hj x).symm

end Rotation

/-- A rotated zoom. -/
public theorem Zoom.exists_rotated (z : Zoom ν B) (hν : 0 < ν)
    (U : VectorCalculus.R3 ≃ₗᵢ[ℝ] VectorCalculus.R3) (hU : U.toLinearMap.det = 1) :
    ∃ z' : Zoom ν B, z'.r = z.r ∧ z'.start = z.start ∧
      ∀ t ∈ Ico z.start 0, ∀ x, z'.v t x = U (z.v t (U.symm x)) :=
  ⟨Rotation.zoom hU hν z, rfl, rfl, Rotation.zoom_v hU hν z⟩

/-! ## Theorems -/

variable [HarmTheory] [StableCascade.EventTheory]

public theorem limitsProof : Theorem := by
  intro ν hν
  obtain ⟨b, hb, ext⟩ := extracts hν
  refine ⟨b, hb, fun B hB => ?_⟩
  have he := ext B hB
  have sep := Extract.separation ν B hν
  refine ⟨Zoom.eval, he, critical ν B hν hB, fun A => ?_, sep,
    fun f => he.nontrivial sep (singleton_nonempty f)⟩
  rw [(Rotation.forward hν A).antisymm (Rotation.reverse hν A he)]
  exact ⟨he.profiles hν sep A id, he.profiles hν sep _ (Rotation.connected hν A)⟩

/-! ## A bounded nonconstant ancient solution -/

public theorem counterexampleProof [StableCascade.StableSingularityTheorem] : Counterexample := by
  intro ν hν
  obtain ⟨b, hb, results⟩ := limitsProof ν hν
  obtain ⟨a, _, _, sol, _, _, _, _, _, C, hC, ball, _⟩ :=
    StableCascade.StableSingularityTheorem.result ν hν 0
  obtain ⟨r, hr, e, h, _⟩ := ball
  have event := h a sol (by simpa)
  let B := max ‖a‖ C
  have hB := hC.trans_le (le_max_right ‖a‖ _)
  let f : Sample ν B := ⟨a, (e a).1, (e a).2, le_max_left .., sol, event.lifespan,
    event.envelope.mono (le_max_right ..)⟩
  obtain ⟨t, _, ht, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨_, _, v, hv⟩ := (results B hB).extract (fun j => ⟨f, t j, ht j⟩) lim
  have neg : ∀ s : ℝ, s < 0 → s - 1 < 0 := by intros; linarith
  refine ⟨fun s => v (s - 1), ⟨fun s hs => hv.solution.div _ (neg s hs), ?_⟩,
    ⟨B, ?_⟩, ?_⟩
  · intro s t hst ht
    simpa using hv.solution.step (sub_lt_sub_right hst 1) (neg t ht)
  · intro s hs
    refine ((v _).norm_le hB.le).mpr fun y =>
      (hv.envelope _ (neg s hs) y).trans (div_le_self hB.le ?_)
    exact (Real.one_le_sqrt.mpr (by linarith)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro s hs
    by_contra! const
    have n := neg s hs
    have eq : (v (s - 1) : R3 → R3) = fun _ => v (s - 1) 0 := funext fun x => const x 0
    have four := (hv.lp_conv 4 (by norm_num)).limit _ n
    apply hv.not_lp _ n
    rw [eq, memLp_const_iff (by norm_num) (by norm_num)] at four ⊢
    exact four

end AncientLimits

end

end OAI.MathematicalPhysics.NavierStokes
