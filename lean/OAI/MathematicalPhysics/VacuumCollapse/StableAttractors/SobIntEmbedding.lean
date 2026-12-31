module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HLiftVec -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns

-- internal

/-!
# Extension and embedding for integer Sobolev fields

On bounded Lipschitz domains (`HGeom`), via torus lifting. Includes
germ API and expressing the regularity of a classical derivative.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set (X d)} {f g : X d → E}

/-! ## Extension from Lipschitz domains -/

def hExtExp (d : ℕ) : ℕ := /-impl-/ d + liftExp d

def hExtCost (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d n : ℕ) (L : ℝ) : ℝ := /-impl-/
  Module.finrank ℝ E * (unpackCost d n * |L| ^ d * liftCost d n L)

variable [FiniteDimensional ℝ E] {n k : ℕ} {L : ℝ} {x : X d}

variable (E) in
lemma hExtCost_nonneg (d n : ℕ) (L : ℝ) : 0 ≤ hExtCost E d n L := /-impl-/
  mul_nonneg (by positivity) (mul_nonneg
    (mul_nonneg (unpackCost_nonneg ..) (by positivity)) (liftCost_nonneg ..))

variable (E) in
lemma hExtCost_bound (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → hExtCost E d n L ≤ C * L ^ (hExtExp d * (n+1)) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := liftCost_bound d n
  have hu := unpackCost_nonneg d n
  refine ⟨Module.finrank ℝ E * (unpackCost d n * C), by positivity, fun L hL => ?_⟩
  rw [hExtCost, abs_of_nonneg (zero_le_one.trans hL), mul_assoc _ (unpackCost d n * C)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ unpackCost d n * L ^ d * (C * L ^ (liftExp d * (n+1))) :=
      mul_le_mul_of_nonneg_left (h L hL) (mul_nonneg hu (pow_nonneg (zero_le_one.trans hL) _))
    _ = unpackCost d n * C * L ^ (d + liftExp d * (n+1)) := by
      rw [pow_add]
      exact mul_mul_mul_comm _ _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ hL (by unfold hExtExp; ring_nf; omega)

-- begin internal

open HLiftVec

-- end internal

/-- Global extension from domain of geometry parameter `L`. -/
def hExt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Set (X d)) (L : ℝ) (f : X d → E) : X d → E := /-impl-/
  unpack E L (pack s L f)

lemma hExt_support (hL : 1 ≤ L) :
    tsupport (hExt s L f) ⊆ Metric.closedBall 0 (2 * L) := /-impl-/
  unpack_support hL

lemma hExt_congr (hs : HGeom s L) (he : f =ᵐ[volIn s] g) :
    hExt s L f = hExt s L g := /-impl-/ by rw [hExt, hExt, pack_congr hs he]

lemma MemH.extend (hf : MemH n f s) (hs : HGeom s L) :
    MemH n (hExt s L f) univ := /-impl-/
  unpack_mem (pack_has hs hf) hs.one_le

lemma MemH.ae_extend (hf : MemH n f s) (hs : HGeom s L) :
    hExt s L f =ᵐ[volIn s] f := /-impl-/
  unpack_pack hs hf

lemma MemH.norm_extend (hf : MemH n f s) (hs : HGeom s L) :
    hNorm n (hExt s L f) univ ≤ hExtCost E d n L * hNorm n f s := /-impl-/ by
  apply (unpack_bound' (pack_bd hs hf) hs.one_le).trans
  rw [hExtCost, abs_of_pos hs.pos]
  simp only [mul_assoc, le_refl]

/-- Classical bound on the *same* extension when the input is regular enough. -/
lemma MemH.embed (hf : MemH n f s) (hs : HGeom s L) (hn : d + 2*k < 2*n) :
    CBd k (hExt s L f) (hExtCost E d n L * hNorm n f s) := /-impl-/ by
  apply (unpack_embed (pack_bd hs hf) hs.one_le hn).mono
  rw [hExtCost, abs_of_pos hs.pos, mul_assoc (Module.finrank ℝ E : ℝ) _ (hNorm ..),
    mul_assoc _ (liftCost ..)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (unpackCost_nonneg ..) (one_le_pow₀ hs.one_le))
    (mul_nonneg (liftCost_nonneg ..) (hNorm_nonneg ..))) (by positivity)

-- begin internal

private lemma contExt (hf : MemH n f s) (hs : HGeom s L) (hn : d < 2*n) :
    Continuous (hExt s L f) :=
  (hf.embed hs (k := 0) (by simpa)).continuous

private lemma denseExt (hs : HGeom s L) : s ⊆ closure (interior s) := by
  rw [hs.lipDomain.closure_interior]
  exact subset_closure

-- end internal

lemma MemH.extend_high (hf : MemH n f s) (hs : HGeom s L) (hn : d < 2*n) :
    HOn n (hExt s L f) univ := /-impl-/
  ⟨hf.extend hs, (contExt hf hs hn).continuousOn⟩

lemma HOn.eq_extend (hf : HOn n f s) (hs : HGeom s L) (hn : d < 2*n) :
    EqOn (hExt s L f) f s := /-impl-/
  eqOn_of_volIn (contExt hf.mem hs hn).continuousOn hf.continuousOn
    (denseExt hs) (hf.mem.ae_extend hs)

lemma hExt_smooth (hf : ∀ n, MemH n f s) (hs : HGeom s L) :
    ContDiff ℝ ∞ (hExt s L f) := /-impl-/
  contDiff_infty.mpr (fun k => ((hf (d + k + 1)).embed hs (k := k) (by omega)).reg)

lemma MemH.extend_add_ae (hf : MemH n f s) (hg : MemH n g s)
    (hs : HGeom s L) :
    hExt s L (f + g) =ᵐ[volume] hExt s L f + hExt s L g := /-impl-/ by
  unfold hExt
  rw [pack_add hs hf hg]
  exact unpack_add (pack_has₀ hs hf) (pack_has₀ hs hg) hs.one_le

lemma MemH.extend_sub_ae (hf : MemH n f s) (hg : MemH n g s)
    (hs : HGeom s L) :
    hExt s L (f - g) =ᵐ[volume] hExt s L f - hExt s L g := /-impl-/ by
  have e := (hf.sub hg).extend_add_ae hg hs
  rw [sub_add_cancel] at e
  exact e.mono fun _ hx => eq_sub_of_add_eq hx.symm

lemma MemH.extend_smul_ae (hf : MemH n f s)
    (hs : HGeom s L) (a : ℝ) :
    hExt s L (a • f) =ᵐ[volume] a • hExt s L f := /-impl-/ by
  unfold hExt
  rw [pack_smul hs hf]
  exact unpack_smul (pack_has₀ hs hf) hs.one_le a

lemma MemH.extend_add (hf : MemH n f s) (hg : MemH n g s)
    (hs : HGeom s L) (hn : d < 2*n) :
    hExt s L (f + g) = hExt s L f + hExt s L g := /-impl-/
  Measure.eq_of_ae_eq (hf.extend_add_ae hg hs) (contExt (hf.add hg) hs hn)
    ((contExt hf hs hn).add (contExt hg hs hn))

lemma MemH.extend_sub (hf : MemH n f s) (hg : MemH n g s)
    (hs : HGeom s L) (hn : d < 2*n) :
    hExt s L (f - g) = hExt s L f - hExt s L g := /-impl-/
  Measure.eq_of_ae_eq (hf.extend_sub_ae hg hs) (contExt (hf.sub hg) hs hn)
    ((contExt hf hs hn).sub (contExt hg hs hn))

lemma MemH.extend_smul (hf : MemH n f s)
    (hs : HGeom s L) (hn : d < 2*n) (a : ℝ) :
    hExt s L (a • f) = a • hExt s L f := /-impl-/
  Measure.eq_of_ae_eq (hf.extend_smul_ae hs a) (contExt (hf.smul a) hs hn)
    (continuous_const.smul (contExt hf hs hn))

/-! ## High regularity and local embedding -/

lemma HOn.eval (hf : HOn n f s) (hs : HGeom s L) (hn : d < 2*n) (hx : x ∈ s) :
    ‖f x‖ ≤ hExtCost E d n L * hNorm n f s := /-impl-/ by
  rw [← hf.eq_extend hs hn hx]
  exact (hf.mem.embed hs (k := 0) (by simpa)).le x

lemma HOn.hNear (hf : HOn n f s) (hs : HGeom s L) (hn : d < 2*n) :
    HNear n f s := /-impl-/
  fun _ _ => ⟨_, univ_mem, _, hf.mem.extend_high hs hn,
    fun _ hx => (hf.eq_extend hs hn hx.1).symm⟩

lemma HOn.pds_le (hf : HOn n f s) (hs : HGeom s L) {w : List (Fin d)}
    (hn : d + 2*w.length < 2*n) (hx : x ∈ interior s) :
    ‖pds w f x‖ ≤ hExtCost E d n L * hNorm n f s := /-impl-/ by
  have he := hf.mem.embed hs hn
  have eq : f =ᶠ[𝓝 x] hExt s L f :=
    (hf.eq_extend hs (by omega)).symm.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)
  rw [pds_congr w eq]
  exact he.bound _ le_rfl _

lemma HOn.pds_le_of_cOn (hf : HOn n f s) (hs : HGeom s L) {w : List (Fin d)}
    (hn : d + 2*w.length < 2*n) (hc : COn w.length f s) (hx : x ∈ s) :
    ‖pds w f x‖ ≤ hExtCost E d n L * hNorm n f s := /-impl-/ by
  have he := hf.mem.embed hs hn
  rw [pds_eq_boundary (denseExt hs hx)
    ((hf.eq_extend hs (by omega)).symm.eventuallyEq_nhdsWithin) w (hc x hx) he.reg.contDiffAt]
  exact he.bound _ le_rfl _

lemma HAt.cAt (hf : HAt n f x) (hn : d + 2*k < 2*n) :
    CAt k f x := /-impl-/ by
  obtain ⟨t, ht, h⟩ := hf
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨L, hs⟩ := (lipDomain_ball x hr).hGeom Metric.isBounded_ball
  exact (((h.mono hb).mem.embed hs hn).cAt x).congr
    (((h.mono hb).eq_extend hs (by omega)).symm.eventuallyEq_of_mem (Metric.ball_mem_nhds x hr))

lemma HOn.cOn (hf : HOn n f s) (hn : d + 2*k < 2*n) :
    COn k f (interior s) := /-impl-/
  fun _ hx => (hf.hAt (mem_interior_iff_mem_nhds.mp hx)).cAt hn

lemma HNear.contDiffOn (hf : HNear n f s) (hn : d + 2*k < 2*n) :
    ContDiffOn ℝ k f s := /-impl-/ by
  intro x hx
  obtain ⟨g, hg, e⟩ := hNear_iff.mp hf x hx
  exact (hg.cAt hn).contDiffWithinAt.congr_of_eventuallyEq_of_mem e hx

/-! ## Derivatives and local regularity -/

lemma HAt.pd_high (hf : HAt (n+1) f x) (hn : d < 2*n) (i : Fin d) :
    HAt n (StableAttractors.pd i f) x := /-impl-/
  hf.pder (by simpa using hf.cAt (k := 1) (by omega)) i

-- begin internal

omit [FiniteDimensional ℝ E] in
private lemma column_le (i : Fin d) : ‖columnL (X d) E i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun e x => ?_
  rw [one_mul, columnL_apply, norm_smul, Axes.coord_pi, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg _)

omit [FiniteDimensional ℝ E] in
private lemma fd_sum : fderiv ℝ f = ∑ i, columnL (X d) E i ∘ pd i f := by
  funext x
  rw [Finset.sum_apply]
  exact (sum_columnL_pd f x).symm

private lemma hAt_fd (h : ∀ i, HAt n (pd i f) x) : HAt n (fderiv ℝ f) x := by
  rw [fd_sum]
  exact hAt_sum fun i _ => (h i).clm _

-- end internal

lemma HAt.fder_high (hf : HAt (n+1) f x) (hn : d < 2*n) :
    HAt n (fderiv ℝ f) x := /-impl-/ hAt_fd (hf.pd_high hn)

lemma hAt_succ_iff (hc : CAt 1 f x) :
    HAt (n+1) f x ↔ ∀ i, HAt n (pd i f) x := /-impl-/ by
  refine ⟨fun h => h.pder hc, ?_⟩
  intro h
  choose t ht hm using h
  obtain ⟨u, hu, hf⟩ : HAt 1 f x := CAt.hAt (by simpa)
  let s := (u ∩ ⋂ i, t i) ∩ {y | CAt 1 f y}
  have hs : s ∈ 𝓝 x :=
    inter_mem (inter_mem hu (iInter_mem.mpr ht)) (hc.ev (by simp))
  have hf' := hf.mono (show s ⊆ u from fun _ hy => hy.1.1)
  refine ⟨s, hs, ?_, hf'.continuousOn⟩
  exact memH_of_pd (fun _ hy => (interior_subset hy).2) hf'.mem.lp
    (fun i => (hm i).mem.mono fun _ hy => mem_iInter.mp hy.1.2 i)

lemma hAt_fderiv_iff (hc : CAt 1 f x) :
    HAt n (fderiv ℝ f) x ↔ HAt (n+1) f x := /-impl-/ by
  rw [hAt_succ_iff hc]
  exact ⟨fun h i => h.clm (ContinuousLinearMap.apply ℝ E (axis _ i)), hAt_fd⟩

lemma cAt_top_iff_hAt :
    CAt ⊤ f x ↔ ∀ n, HAt n f x := /-impl-/
  ⟨fun h _ => CAt.hAt (h.lower le_top),
    fun h => contDiffAt_infty.mpr (fun k => (h (d+k+1)).cAt (k := k) (by omega))⟩

lemma MemH.fder (hf : MemH (n+1) f s) (hc : COn 1 f (interior s)) :
    MemH n (fderiv ℝ f) s := /-impl-/ by
  rw [fd_sum]
  exact memH_sum fun i _ => (hf.pder hc i).clm _

lemma MemH.norm_fderiv (hf : MemH (n+1) f s) (hc : COn 1 f (interior s)) :
    hNorm n (fderiv ℝ f) s ≤ d * hNorm (n+1) f s := /-impl-/ by
  rw [fd_sum]
  apply (hNorm_sum_le (fun i _ => (hf.pder hc i).clm _)).trans
  rw [show _ * _ = ∑ _i : Fin d, hNorm (n+1) f s by simp]
  apply Finset.sum_le_sum
  intro i _
  exact ((hf.pder hc i).norm_clm _).trans
    ((mul_le_of_le_one_left (hNorm_nonneg ..) (column_le i)).trans (hf.norm_pd_le hc i))

lemma HOn.fder (hf : HOn (n+1) f s) (hc : COn 1 f s) :
    HOn n (fderiv ℝ f) s := /-impl-/
  ⟨hf.mem.fder (fun _ hx => hc _ (interior_subset hx)), fun y hy =>
    ((hc y hy).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
