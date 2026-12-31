module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.Analysis.AsymptoticField.SpatialIntegral.SpaceIntegralRepresentatives
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Unit readers

In either geometric configuration, one has a smooth compact kernel,
supported strictly inside the relevant region. In particular, the
choice of domain here is a little smaller than the geometric ball or
shell. As a result we can apply to fields known only some distance
from the outer edges.

`Reader` here packages what we need from the real kernels for use at
Col level (`Harmonic.SolidHarmonic.HarmProof.Region` is the corresponding choice within
the proof of the real assertions).

* Support and realization by compact kernel (`represents_apply`).
* Linearity, NI dependence, unit budget. Hence smooth dependence on
  parameters and differentiation rules (`Reader.Family`).
* Compatibility with truncation (also through `cup`), and auxiliary
  shift identities for the outgoing coefficients.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

noncomputable section
namespace SolidHarmonic.VJet
open Set Metric Filter AsymptoticField
open scoped FastNormed FastVector FastRealJet FastCol FastVJet ContDiff Topology

@[expose] public section

namespace Reader

def realDomain : Reader → Set R3
  | ball => {x | ‖x‖ < 4 / 5}
  | shell => {x | 21 / 20 < ‖x‖ ∧ ‖x‖ < 39 / 20}

def realApply (s : Reader) (d : ℕ) : (R3 → R3) → VJet d :=
  match s with
  | ball => fit d
  | shell => readOut d

end Reader
end

public section
variable [Scale] {x : AsymptoticVector3}

lemma Reader.clen_ball (hx : x ∈ cball) : clen x < 1 :=
  lt_trans hx (by norm_num)

lemma Reader.clen_shell (hx : x ∈ cshell) : 1 < clen x ∧ clen x < 2 :=
  ⟨lt_trans (by norm_num) hx.1, lt_trans hx.2 (by norm_num)⟩

lemma norm_cball (hx : x ∈ cball) : ‖x‖ ≤ 1 := by
  simpa using norm_mono (clen_nonneg x) (Reader.clen_ball hx).le

lemma norm_cshell (hx : x ∈ cshell) : ‖x‖ = 1 := by
  obtain ⟨l, u⟩ := Reader.clen_shell hx
  exact le_antisymm (by simpa using norm_mono (clen_nonneg x) u.le)
    (by simpa using norm_mono zero_le_one l.le)

lemma Reader.norm_le_one (s : Reader) (hx : x ∈ s.domain) : ‖x‖ ≤ 1 := by
  cases s
  · exact norm_cball hx
  · exact (norm_cshell hx).le

end

namespace Reader
section

variable (s : Reader)
variable [HarmFrame] (d : ℕ)

public theorem smooth : ContDiff ℝ ∞ (s.realKernel d) := by
  cases s
  · exact contDiff_fitKernel d
  · exact contDiff_outKernel d

private def core : Reader → Set R3
  | ball => {x | ‖x‖ ≤ 3 / 4}
  | shell => {x | 11 / 10 ≤ ‖x‖ ∧ ‖x‖ ≤ 19 / 10}

omit [HarmFrame] in
private theorem closed : IsClosed s.core := by
  cases s
  · exact isClosed_le continuous_norm continuous_const
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)

omit [HarmFrame] in
private theorem subset : s.core ⊆ s.realDomain := by
  cases s <;> simp only [core, realDomain, subset_def, mem_ofPred_eq]
  · exact fun _ h => lt_of_le_of_lt h (by norm_num)
  · exact fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩

private theorem zero_core {x} (hx : x ∉ s.core) : s.realKernel d x = 0 := by
  cases s
  · exact fitKernel_zero d (lt_of_not_ge hx).le
  · exact outKernel_zero d ((not_and_or.mp hx).imp (fun h => (lt_of_not_ge h).le)
      (fun h => (lt_of_not_ge h).le))

omit [HarmFrame] in
private theorem realDomain_open : IsOpen s.realDomain := by
  cases s
  · exact isOpen_lt continuous_norm continuous_const
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)

public theorem realKernel_zero {x} (hx : 2 < ‖x‖) : s.realKernel d x = 0 := by
  apply s.zero_core
  cases s
  · exact not_le.mpr (lt_trans (by norm_num) hx)
  · exact fun h => (lt_trans (by norm_num) hx).not_ge h.2

public theorem compact : HasCompactSupport (s.realKernel d) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
    (fun _ h => mem_closedBall_zero_iff.mpr <|
      le_of_not_gt fun hx => h (s.realKernel_zero d hx))

private theorem continuous {w : R3 → R3} (hc : ContinuousOn w s.realDomain) :
    Continuous (fun x => s.realKernel d x (w x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ s.core
  · exact (s.smooth d).continuous.continuousAt.clm_apply
      (hc.continuousAt (s.realDomain_open.mem_nhds (s.subset hx)))
  refine continuousAt_const (y := 0) |>.congr ?_
  filter_upwards [s.closed.isOpen_compl.mem_nhds hx] with y hy
  rw [s.zero_core d hy]
  rfl

variable [Scale]

section
omit [HarmFrame]

public theorem domain_open : IsOpen s.domain := by
  have h := continuous_clen (d := 3)
  cases s
  · exact isOpen_lt h continuous_const
  · exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

public theorem domain_nonempty : s.domain.Nonempty := by
  cases s
  · exact ⟨0, by simp only [domain, mem_ofPred_eq, clen_zero]; norm_num⟩
  · let x : AsymptoticVector3 := Pi.single 0 (3 / 2)
    have h : clen x = 3 / 2 := by
      apply (sq_eq_sq₀ (clen_nonneg _) (by norm_num)).mp
      rw [sq_clen]
      norm_num [x, sq]
    exact ⟨x, by norm_num [domain, h]⟩

private theorem ratio (a b : ℕ) (h : (b : 𝓡) ≠ 0) :
    Represents (fun _ => (a : ℝ) / b) ((a : 𝓡) / b) :=
  (Represents.natCast a).div (.natCast b) h

private theorem outside {x : AsymptoticVector3}
    {y : RepresentativeSequence R3} (hy : VRep y x) (hx : x ∉ s.domain) :
    Ev i, y i ∉ s.core := by
  by_contra h
  have hc : Ev i, y i ∈ s.core := by simpa using h
  apply hx
  cases s <;> simp only [domain, mem_ofPred_eq]
  · exact (hy.clen.le (ratio 3 4 (by norm_num)) hc).trans_lt (by norm_num)
  · exact ⟨lt_of_lt_of_le (by norm_num) ((ratio 11 10 (by norm_num)).le hy.clen
      (hc.mono fun _ hi => hi.1)),
      (hy.clen.le (ratio 19 10 (by norm_num)) (hc.mono fun _ hi => hi.2)).trans_lt (by norm_num)⟩

/- A smooth compactly supported map lifts, with unit bound. -/
private theorem lift_compact {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) {x : Col E} {y : RepresentativeSequence E} (hy : Represents y x) :
    let z := DCol.lift (fun i => f (reprSeq x i))
    Represents (fun i => f (y i)) z ∧ ‖z‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf.continuous
  have hp := DCol.represents_lift (x := fun i => f (reprSeq x i))
    ((PolyGrowth.const C).mono (holds_of_all fun _ => (hC _).trans (le_abs_self _)))
  refine ⟨hp.congr_rapid ?_, (norm_mono_cmag ?_).trans (norm_fixed_le C)⟩
  · obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hs hf (by simp)
    refine (PolyGrowth.const (K : ℝ)).mul_bound_rapid
      ((hy.eq_iff (represents_reprSeq _)).mp rfl) (holds_of_all fun i => ?_)
    rw [Real.norm_of_nonneg K.coe_nonneg]
    exact hK.norm_sub_le ..
  · exact hp.cmag.le (represents_fixed C) (holds_of_all fun _ => hC _)

end

private theorem represents_lifted {x : AsymptoticVector3}
    {y : RepresentativeSequence R3} (hy : VRep y x) :
    Represents (fun i => s.realKernel d (y i)) (s.lifted d x) ∧ ‖s.lifted d x‖ ≤ 1 :=
  lift_compact (s.smooth d) (s.compact d) hy.rep

public theorem represents_kernel {x v : AsymptoticVector3}
    {y u : RepresentativeSequence R3} (hy : VRep y x) (hu : VRep u v) :
    Represents (fun i => s.realKernel d (y i) (u i)) (s.kernel d x v) :=
  (s.represents_lifted d hy).1.actCLM _ hu.rep

public theorem norm_kernel_le (x v : AsymptoticVector3) : ‖s.kernel d x v‖ ≤ ‖v‖ := by
  obtain ⟨_, hy⟩ := VRep.exists_rep x
  refine (norm_actCLM_le _ (s.lifted d x) (toVc.symm v)).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) (s.represents_lifted d hy).2

public theorem kernel_zero {x : AsymptoticVector3} (hx : x ∉ s.domain)
    (v : AsymptoticVector3) : s.kernel d x v = 0 := by
  obtain ⟨_, hy⟩ := VRep.exists_rep x
  obtain ⟨_, hu⟩ := VRep.exists_rep v
  exact (s.represents_kernel d hy hu).eq_of_eq Represents.zero ((s.outside hy hx).mono fun i hi => by
    rw [s.zero_core d hi]
    rfl)

public theorem support {x : AsymptoticVector3} (hx : 1 < ‖x‖)
    (v : AsymptoticVector3) : s.kernel d x v = 0 :=
  s.kernel_zero d (fun h => hx.not_ge (s.norm_le_one h)) v

private theorem represents_kernel_of {x v : AsymptoticVector3}
    {y u : RepresentativeSequence R3} (hy : VRep y x)
    (hu : x ∈ s.domain → VRep u v) :
    Represents (fun i => s.realKernel d (y i) (u i)) (s.kernel d x v) := by
  by_cases hx : x ∈ s.domain
  · exact s.represents_kernel d hy (hu hx)
  rw [s.kernel_zero d hx]
  exact Represents.zero.congr ((s.outside hy hx).mono fun i hi => by rw [s.zero_core d hi]; rfl)

/-- The Col aperture reader realizes the ordinary reading on continuous representatives.
Only local information is needed, strictly within the geometric ball or shell. -/
public theorem represents_apply {v : AsymptoticVector3 → AsymptoticVector3}
    {w : RepresentativeSequence (R3 → R3)}
    (hc : Ev i, ContinuousOn (w i) s.realDomain)
    (h : ∀ (y : RepresentativeSequence R3) (x : AsymptoticVector3), x ∈ s.domain → VRep y x →
      VRep (fun i => w i (y i)) (v x)) :
    Represents (fun i => s.realApply d (w i)) (s.apply d v) := by
  rw [s.apply_eq]
  have he (i) : s.realApply d (w i) = ∫ x, s.realKernel d x (w i x) := by cases s <;> rfl
  simp only [he]
  refine spaceIntegral_represents_v (g := fun i x => s.realKernel d x (w i x))
    (fun _ _ hx => s.represents_kernel_of d hx (fun hm => h _ _ hm hx)) (PolyGrowth.const (2 : ℝ))
    ?_ (hc.mono (fun _ => s.continuous d))
  exact holds_of_all fun i x hx => by rw [s.realKernel_zero d hx]; rfl

public section

variable {v w : AsymptoticVector3 → AsymptoticVector3}

theorem space (hv : NearlyInternalOn v s.domain) :
    Spaceable (fun x => s.kernel d x (v x)) := by
  obtain ⟨f, hf⟩ := hv
  exact ⟨⟨fun i x => s.realKernel d (.toLp _ x) (.toLp _ (f i x)),
      fun _ _ _ hx => s.represents_kernel_of d hx (fun h => hf h hx)⟩,
    1, fun _ h => s.support d h _⟩

theorem apply_congr (h : EqOn v w s.domain) : s.apply d v = s.apply d w := by
  rw [apply_eq, apply_eq]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ s.domain
  · rw [h hx]
  rw [s.kernel_zero d hx, s.kernel_zero d hx]

theorem norm_apply_le {A : ℝ} (hv : NearlyInternalOn v s.domain) (h : ∀ x ∈ s.domain, ‖v x‖ ≤ A) :
    ‖s.apply d v‖ ≤ A := by
  rw [apply_eq]
  refine (norm_spaceIntegral_le (s.space d hv).ni zero_le_one
    (fun _ h => s.support d h _) (A := A) ?_).trans (by rw [one_pow, one_mul])
  intro x
  by_cases hx : x ∈ s.domain
  · exact (s.norm_kernel_le d x _).trans (h _ hx)
  obtain ⟨z, hz⟩ := s.domain_nonempty
  rw [s.kernel_zero d hx, norm_zero]
  exact (norm_nonneg _).trans (h z hz)

theorem apply_add (hv : NearlyInternalOn v s.domain) (hw : NearlyInternalOn w s.domain) :
    s.apply d (v + w) = s.apply d v + s.apply d w := by
  simp only [apply_eq, Pi.add_apply, map_add]
  exact spaceIntegral_add (s.space d hv) (s.space d hw)

theorem apply_smul (hv : NearlyInternalOn v s.domain)
    (a : 𝓡) : s.apply d (a • v) = a • s.apply d v := by
  simp only [apply_eq, Pi.smul_apply, map_smul]
  exact spaceIntegral_smul (s.space d hv) a

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}

theorem niOn_kernel {f : X × AsymptoticVector3 → AsymptoticVector3}
    (hf : NearlyInternalOn f (S ×ˢ s.domain)) :
    NearlyInternalOn (fun p => s.kernel d p.2 (f p)) (S ×ˢ univ) := by
  obtain ⟨g, hg⟩ := hf
  exact ⟨fun i p => s.realKernel d (.toLp _ p.2) (.toLp _ (g i p)),
    fun _ _ hp hx => s.represents_kernel_of d hx.2 (fun h => hg ⟨hp.1, h⟩ hx)⟩

theorem niOn_apply {f : X → AsymptoticVector3 → AsymptoticVector3}
    (hf : NearlyInternalOn (Function.uncurry f) (S ×ˢ s.domain)) :
    NearlyInternalOn (fun p => s.apply d (f p)) S := by
  simp only [apply_eq]
  apply NearlyInternalOn.spaceIntegral
  · exact s.niOn_kernel d hf
  · exact ⟨1, fun _ _ _ h => s.support d h _⟩

end

theorem functional : IsNIFunctional s.domain (s.apply d) where
  congr := s.apply_congr d
  add := s.apply_add d
  smul := s.apply_smul d
  ni hv := s.niOn_apply d hv

theorem apply_sub (hv : NearlyInternalOn v s.domain) (hw : NearlyInternalOn w s.domain) :
    s.apply d (v - w) = s.apply d v - s.apply d w :=
  (s.functional d).sub hv hw

end
end

public section
variable [Scale] [HarmFrame]

/-- A jointly regular input with parameter on an open set.
See also `IsNIFunctional.regOn` (via `Reader.functional`) for
more general parameter sets or inputs not jointly regular. -/
structure Family {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (s : Reader) (f : X → AsymptoticVector3 → AsymptoticVector3) (S : Set X) : Prop where
  isOpen : IsOpen S
  reg : RegularOn (Function.uncurry f) (S ×ˢ s.domain)

namespace Family

section
variable {s : Reader} {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
variable {f : X → AsymptoticVector3 → AsymptoticVector3} {S : Set X}
variable (h : s.Family f S) (d : ℕ) {x : X}
include h

theorem reg_apply : RegularOn (fun x => s.apply d (f x)) S :=
  ((s.functional d).regularOn_joint_open h.isOpen h.reg).1

theorem cds_apply (hx : x ∈ S) (vs) :
    cds univ vs (fun z => s.apply d (f z)) x =
      s.apply d (fun y => cds univ vs (fun z => f z y) x) :=
  ((s.functional d).regularOn_joint_open h.isOpen h.reg).2 _ hx vs

omit [HarmFrame] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
theorem ni_cds (hx : x ∈ S) (vs) :
    NearlyInternalOn (fun y => cds univ vs (fun z => f z y) x) s.domain :=
  (h.reg.sliceCds_left_prod h.isOpen vs).ni.holdLeft hx

theorem norm_cds_apply_le (hx : x ∈ S) (vs) {A}
    (hl : ∀ y ∈ s.domain, ‖cds univ vs (fun z => f z y) x‖ ≤ A) :
    ‖cds univ vs (fun z => s.apply d (f z)) x‖ ≤ A := by
  rw [h.cds_apply d hx]
  exact s.norm_apply_le d (h.ni_cds hx vs) hl

theorem apply_cjet (hx : x ∈ S) {P A}
    (hj : ∀ y ∈ s.domain, JetBound P (fun z => f z y) x A) :
    JetBound P (fun z => s.apply d (f z)) x A :=
  ⟨(h.reg_apply d).regAt (h.isOpen.mem_nhds hx),
    fun vs hv => h.norm_cds_apply_le d hx vs (fun y hy => (hj y hy).bound vs hv)⟩

end

theorem hasDerivAt_apply {s : Reader} {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {S : Set 𝓡}
    (h : s.Family f S) (d : ℕ) {x} (hx : x ∈ S) {v}
    (hv : ∀ y ∈ s.domain, HasDerivAt (fun z => f z y) (v y) x) :
    HasDerivAt (fun z => s.apply d (f z)) (s.apply d v) x := by
  have e : deriv (fun z => s.apply d (f z)) x = s.apply d v := by
    rw [deriv, ← dirDerivWithin_univ, ← cds_singleton, h.cds_apply d hx]
    simp only [cds_singleton, dirDerivWithin_univ]
    exact s.apply_congr d (fun y hy => (hv y hy).deriv)
  exact e ▸ ((h.reg_apply d).regAt (h.isOpen.mem_nhds hx)).diff.hasDerivAt

end Family

end
end Reader

/-! ## Truncation and outgoing shift identities -/

public section
section
variable [Scale] {d : ℕ}

theorem ccut_cscaleOut [ColShiftAlgebra] (j : Col (VJet d)) (e r) :
    ccut e (cscaleOut r j) = cscaleOut r (ccut e j) := by
  simp only [cscaleOut, smul_apply, map_smul, ccut_cscale]

theorem ccut_ctranslateOut [HarmShift] [ColShiftRep] (j : Col (VJet d)) {e : ℕ}
    (h : e ≤ d) (p : AsymptoticVector3) :
    ccut e (ctranslateOut p j) = ctranslateOut p (ccut e j) := by
  obtain ⟨_, hp⟩ := VRep.exists_rep p
  have hj := represents_reprSeq j
  exact (represents_ccut e (represents_ctranslateOut hp hj)).eq_of_eq
    (represents_ctranslateOut hp (represents_ccut e hj))
    (.of_forall fun _ => translateOut_cut _ h _)

theorem ccut_cup [HarmShift] [ColShiftRep] [ColShiftAlgebra] (j : Col (VJet d)) {e : ℕ}
    (h : e ≤ d) (n p) :
    ccut e (cup n p j) = cup n p (ccut e j) := by
  simp only [cup, smul_apply, ContinuousLinearMap.comp_apply, map_smul,
    ccut_ctranslateOut _ h, ccut_cscaleOut]

omit [Scale] in
theorem translateOut_zero [HarmShift] [Projection] (j : VJet d) :
    translateOut 0 j = j := by
  have := read_outer_shift j d (show ‖(0 : R3)‖ < 1 by simp)
  simpa only [zero_add, readOutAt_outer _ _ one_pos, scaleOut_one, cut_self] using this.symm

theorem ctranslateOut_zero [HarmShift] [Projection] [ColShiftRep] (j : Col (VJet d)) :
    ctranslateOut 0 j = j := by
  exact (represents_ctranslateOut VRep.zero (represents_reprSeq j)).eq_of_eq (represents_reprSeq j)
    (.of_forall fun _ => translateOut_zero _)

theorem cscaleOut_ctranslateOut [HarmShift] [ColShiftRep] (j : Col (VJet d))
    {r : 𝓡} (hr : 0 < r) (p) :
    cscaleOut r (ctranslateOut (r • p) j) = ctranslateOut p (cscaleOut r j) := by
  obtain ⟨_, hp⟩ := VRep.exists_rep p
  have hj := represents_reprSeq j
  have hr' := represents_reprSeq r
  exact (represents_cscaleOut hr' (represents_ctranslateOut (hp.smul hr') hj) hr.ne').eq_of_eq
    (represents_ctranslateOut hp (represents_cscaleOut hr' hj hr.ne'))
    ((Represents.zero.lt hr' hr).mono fun i hi => scaleOut_translateOut _ hi _)

theorem cscaleOut_cup [HarmShift] [ColShiftRep] [ColShiftAlgebra] (j : Col (VJet d))
    {r : 𝓡} (hr : 0 < r) (n p) :
    cscaleOut r (cup n p j) = cup n (r⁻¹ • p) (cscaleOut r j) := by
  simp only [cup, smul_apply, ContinuousLinearMap.comp_apply, map_smul]
  have h := cscaleOut_ctranslateOut (cscaleOut n j) hr (-(r⁻¹ • p))
  rw [smul_neg, smul_inv_smul₀ hr.ne'] at h
  rw [h, cscaleOut_cscaleOut, cscaleOut_cscaleOut, mul_comm n r]

end

variable {d e : ℕ}

theorem Reader.cut_realKernel (s : Reader) (h : e ≤ d) (x v : R3) :
    cut e (s.realKernel d x v) = s.realKernel e x v := by
  funext i
  have hi : i.1 < d + 1 := lt_of_lt_of_le i.2 (Nat.succ_le_succ h)
  rw [cut_apply, dite_eq_left hi]
  cases s <;> rfl

variable [Scale] [HarmFrame] [ColShiftRep]

theorem Reader.ccut_kernel (s : Reader) (h : e ≤ d) (x v : AsymptoticVector3) :
    ccut e (s.kernel d x v) = s.kernel e x v := by
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  obtain ⟨_, hv⟩ := VRep.exists_rep v
  exact (represents_ccut e (s.represents_kernel d hx hv)).eq_of_eq (s.represents_kernel e hx hv)
    (.of_forall fun _ => s.cut_realKernel h _ _)

variable {v : AsymptoticVector3 → AsymptoticVector3}

theorem Reader.ccut_apply (s : Reader) (hv : NearlyInternalOn v s.domain) (h : e ≤ d) :
    ccut e (s.apply d v) = s.apply e v := by
  rw [apply_eq, apply_eq, ← spaceIntegral_clm (s.space d hv)]
  simp only [s.ccut_kernel h]

variable [ColShiftAlgebra] {r R : 𝓡}

theorem ccut_cin (hv : NearlyInternalOn (fun x => v (r • x)) Reader.ball.domain) (h : e ≤ d) :
    ccut e (cin d r R v) = cin e r R v := by
  rw [cin, cin, ccut_cscale, Reader.ball.ccut_apply hv h]

theorem ccut_cout (hv : NearlyInternalOn (fun x => v (r • x)) Reader.shell.domain) (h : e ≤ d) :
    ccut e (cout d r R v) = cout e r R v := by
  rw [cout, cout, ccut_cscaleOut, Reader.shell.ccut_apply hv h]

end
end SolidHarmonic.VJet

end

end OAI.Analysis.Harmonic
