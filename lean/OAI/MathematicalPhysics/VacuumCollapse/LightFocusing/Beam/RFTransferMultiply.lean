module

public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferZone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Multiplication and masks on Fourier arrays
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix
open Set SmoothBranching.Micro SmoothBranching.Ultra Pack
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {b : Budget} {s : ℝ}

section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V n → E}

lemma jet_fixed (hc : ContDiff ℝ ∞ f) (hp : TPer f) (x) : AllJetAt b 1 f x := by
  intro k
  have hc' : ContDiff ℝ k f := hc.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C, hC⟩ := hp.exists_jnorm hc'
  exact ⟨.of_forall hc'.contDiffAt, Budget.Bound.trans
    (.of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (hC x))) (.const C)⟩

lemma symb_fixed (hc : ContDiff ℝ ∞ f) (hp : TPer f) :
    Symb b 1 0 0 (fun z => f z.1) :=
  .position le_rfl (fun _ => .of_forall hp) fun x j _ => jet_fixed hc hp x j

end

variable {I J : Type} [Fintype I] [Fintype J]
variable {f : V 3 → Matrix J I ℂ}

lemma leading_vmul (hc : ContDiff ℝ ∞ f) (hp : TPer f) :
    Leading b 0 (vmulOp f) (fun z => f z.1) :=
  .vmul (symb_fixed hc hp)

lemma zone_vmul (hc : ContDiff ℝ ∞ f) (hp : TPer f) :
    PZone b 0 (Prod.fst ⁻¹' tsupport f) (vmulOp f) :=
  .vmul (symb_fixed hc hp) (.of_forall (fun h => h))

lemma vmul_maps (hc : ContDiff ℝ ∞ f) (hp : TPer f) (s) :
    Maps (vsob s) (vsob s) (vmulOp f) :=
  let ⟨_, hk⟩ := exists_nat_ge |s|
  maps_vmulOp_sob hp (hc.of_le (WithTop.coe_le_coe.mpr le_top)) hk

omit [Fintype J] in
lemma vmul_vanalyze (hc : Continuous f) {g} (hg : Continuous g) :
    vmulOp f (vanalyze g) = vanalyze (fun x => f x *ᵥ g x) :=
  vmulOp_vanalyze (matLp hc _) (memLp_tvol hg _)

lemma adj_vmul (hc : ContDiff ℝ ∞ f) (hp : TPer f) {x} (hx : Fits (vsob s) x) :
    adj (vmulOp f) x = vmulOp (fun z => (f z)ᴴ) x :=
  (vmul_maps hc hp (-s)).adj_vmulOp (by simpa only [vsob_neg, inv_inv])

variable {m : V 3 → ℝ}

lemma byField_eq [DecidableEq I] (m) :
    byField (I := I) m = vmulOp (fun x => (m x : ℂ) • 1) := by
  rw [byField]
  congr 1
  funext x
  congr 1
  ext i j
  simp only [Matrix.one_apply]; split <;> simp_all

omit [Fintype I] in
private lemma per_diag [DecidableEq I] (hp : TPer m) :
    TPer (fun x => (m x : ℂ) • (1 : Matrix I I ℂ)) :=
  fun x k => by simp only [hp x k]

private lemma cd_diag [DecidableEq I] (hc : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (fun x => (m x : ℂ) • (1 : Matrix I I ℂ)) :=
  (Complex.ofRealCLM.contDiff.comp hc).smul contDiff_const

lemma leading_byField [DecidableEq I] (hc : ContDiff ℝ ∞ m) (hp : TPer m) :
    Leading b 0 (byField (I := I) m) (fun z => (m z.1 : ℂ) • 1) := by
  simp only [byField_eq]
  exact leading_vmul (cd_diag hc) (per_diag hp)

open Classical

lemma zone_byField (hc : ContDiff ℝ ∞ m) (hp : TPer m) :
    PZone b 0 (Prod.fst ⁻¹' tsupport m) (byField (I := I) m) := by
  simp only [byField_eq]
  refine (zone_vmul (cd_diag hc) (per_diag hp)).mono_set (.of_forall ?_)
  intro
  exact preimage_mono (tsupport_comp_subset
    (g := fun x : ℝ => (x : ℂ) • (1 : Matrix I I ℂ)) (by simp) m)

lemma byField_maps (hc : ContDiff ℝ ∞ m) (hp : TPer m) (s) :
    Maps (vsob s) (vsob s) (byField (I := I) m) := by
  rw [byField]
  exact vmul_maps (cd_diag hc) (per_diag hp) s

lemma byField_vanalyze (hc : Continuous m) {g : V 3 → Arr I} (hg : Continuous g) :
    byField m (vanalyze g) = vanalyze (fun x => m x • g x) := by
  rw [byField, vmul_vanalyze (by fun_prop) hg]
  simp [Matrix.smul_mulVec]

lemma adj_byField (hc : ContDiff ℝ ∞ m) (hp : TPer m)
    {x : FSeq 3 I} (hx : Fits (vsob s) x) :
    adj (byField m) x = byField m x := by
  rw [byField, adj_vmul (cd_diag hc) (per_diag hp) hx]
  simp

lemma byField_real (m) (x : FSeq 3 I) :
    vflipConj (byField m x) = byField m (vflipConj x) := by
  rw [byField, vflipConj_vmulOp]
  congr 2
  ext y i j
  by_cases h : i = j <;> simp [h]

/-! ## Operator equality by testing on continuous periodic fields -/

omit [Fintype I] [Fintype J] in
lemma eq_of_cont {T U : FOp 3 I J} {w v v'}
    (hT : Maps w v T) (hU : Maps w v' U)
    {x} (hx : Fits w x) (he : ∀ g, Continuous g → TPer g → T (vanalyze g) = U (vanalyze g)) :
    T x = U x := by
  refine hT.eq_of_mat hU.byRows (fun j i => ?_) hx
  have hi := (FinSupp.unit i).summable
  have h := he _ (continuous_vsynth hi) (tper_vsynth _)
  rw [vanalyze_vsynth' hi] at h
  exact congrFun h j

lemma summable_two {x : FSeq 3 I} (hx : Fits (vsob 2) x) : Summable x :=
  hx.summable_vsob (by norm_num)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
