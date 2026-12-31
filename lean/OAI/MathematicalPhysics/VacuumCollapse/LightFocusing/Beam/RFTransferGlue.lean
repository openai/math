module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferMultiply
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun.RFTransferView

/-!
# Packing on Fourier arrays

The array operator `PBun.glue m n` acts by `PBun.glueView` on analyzed fields.
In particular, for the square partition of unity `pcut` sending to itself,
this is an orthogonal projection and intertwines aligned bundle maps.
We also consider one summand `strip` at a time.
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

variable {Y : Mfd 3} [Pack Y]

variable {I J : Type} [Fintype I] [Fintype J]
variable {b : Budget} {r s t : ℝ} {m n : PM Y}

lemma pmask_pcut' (Y : Mfd 3) [Pack Y] : PMask 0.9 (pcut Y) :=
  (pmask_pcut Y).mono (by norm_num)

namespace PBun

variable (F : PBun Y I)

def strip (m n : PM Y) (i j : Disk Y) : FOp 3 I I :=
  byField (m i) ∘ₗ vmulOp (F.cmat i j) ∘ₗ deliver i j ∘ₗ byField (n j)

lemma glue_sum (m n) : F.glue m n = ∑ i, ∑ j, F.strip m n i j := rfl

variable [DeliveryAPI]

lemma strip_real (m n i j x) :
    vflipConj (F.strip m n i j x) = F.strip m n i j (vflipConj x) := by
  open scoped ComplexConjugate in
  have e : (fun y => (F.cmat i j y).map conj) = F.cmat i j := by
    ext; simp [cmat_apply]
  simp only [strip, LinearMap.comp_apply, byField_real, vflipConj_vmulOp, e, deliver_real]

lemma glue_real (m n x) :
    vflipConj (F.glue m n x) = F.glue m n (vflipConj x) := by
  simp only [glue_sum, LinearMap.sum_apply, map_sum, strip_real]

lemma proj_real (x) : vflipConj (F.proj x) = F.proj (vflipConj x) :=
  F.glue_real _ _ x

lemma strip_maps (hm : PMask r m) (hn : PMask s n) (i j t) :
    Maps (vsob t) (vsob t) (F.strip m n i j) :=
  (byField_maps (hm.cd i) (hm.per i) t).comp
    ((vmul_maps (F.cmat_cd i j) (F.cmat_per i j) t).comp
      ((deliver_maps i j t).comp (byField_maps (hn.cd j) (hn.per j) t)))

lemma glue_maps (hm : PMask r m) (hn : PMask s n) (t) :
    Maps (vsob t) (vsob t) (F.glue m n) :=
  .sum fun i _ => .sum fun j _ => F.strip_maps hm hn i j t

lemma proj_maps (t) : Maps (vsob t) (vsob t) F.proj :=
  F.glue_maps (pmask_pcut Y) (pmask_pcut Y) t

lemma glue_ord (hm : PMask r m) (hn : PMask s n) :
    OrdOp b 0 (F.glue m n) :=
  ord_const_zero_iff.mpr (F.glue_maps hm hn)

lemma proj_ord : OrdOp b 0 F.proj :=
  ord_const_zero_iff.mpr F.proj_maps

/-! ## Physical-space action -/

variable {f : V 3 → Arr I}

lemma strip_vanalyze (hm : PMask r m) (hn : PMask s n) (i j)
    (hc : Continuous f) (hp : TPer f) :
    F.strip m n i j (vanalyze f) =
      vanalyze (fun x => m i x • n j (move i j x) • (F.cmat i j x *ᵥ f (move i j x))) := by
  have hn' : Continuous (fun x => n j x • f x) := (hn.cd j).continuous.smul hc
  have hp' : TPer (fun x => n j x • f x) := fun x k => by simp only [hn.per j x k, hp x k]
  have hc' := hn'.comp (move_cd i j).continuous
  have hF := (F.cmat_cd i j).continuous
  rw [strip, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    byField_vanalyze (hn.cd j).continuous hc,
    deliver_vanalyze i j hn' hp', vmul_vanalyze hF hc',
    byField_vanalyze (hm.cd i).continuous (hF.matrix_mulVec hc')]
  simp only [Function.comp_apply, Matrix.mulVec_smul]

lemma glue_vanalyze (hm : PMask r m) (hn : PMask s n)
    (hc : Continuous f) (hp : TPer f) :
    F.glue m n (vanalyze f) = vanalyze (F.glueView m n f) := by
  simp only [glue_sum, LinearMap.sum_apply, strip_vanalyze F hm hn _ _ hc hp, ← map_sum]
  congr 1
  funext x
  simp only [Finset.sum_apply, glueView, readAt, Finset.smul_sum]

lemma proj_vanalyze (hc : Continuous f) (hp : TPer f) :
    F.proj (vanalyze f) = vanalyze (F.glueView (pcut Y) (pcut Y) f) :=
  F.glue_vanalyze (pmask_pcut Y) (pmask_pcut Y) hc hp

lemma vsynth_glue (hm : PMask r m) (hn : PMask s n) {x} (hx : Fits (vsob 2) x) :
    vsynth (F.glue m n x) = F.glueView m n (vsynth x) := by
  have hc := continuous_vsynth (summable_two hx)
  have hp := tper_vsynth x
  have e := F.glue_vanalyze hm hn hc hp
  rw [vanalyze_vsynth' (summable_two hx)] at e
  rw [e, vsynth_vanalyze (F.glueView_per hm hn hp) (F.glueView_cont hm hn hc)]
  rw [← e]
  exact summable_two ((F.glue_maps hm hn 2).ap hx)

lemma vsynth_proj {x} (hx : Fits (vsob 2) x) :
    vsynth (F.proj x) = F.glueView (pcut Y) (pcut Y) (vsynth x) :=
  F.vsynth_glue (pmask_pcut Y) (pmask_pcut Y) hx

/-! ## Packets and projection -/

lemma Coh.glue_pack {F : PBun Y I} (hf : F.Coh r f) (hc : Continuous f) (hp : TPer f)
    (hlo : 0.5 ≤ r) (hhi : r ≤ 1) (hm : PMask r m) :
    F.glue m (pcut Y) (vanalyze (joined (pcut Y) • f)) = vanalyze (joined m • f) := by
  have hn := pmask_pcut Y
  rw [F.glue_vanalyze hm hn (hn.joined_cd.continuous.smul hc), hf.glueView_pcut hlo hhi hm]
  intro x k
  change joined _ _ • f _ = joined _ _ • f _
  rw [hn.joined_per, hp]

lemma Coh.proj_pack {F : PBun Y I} (hf : F.Coh 0.5 f) (hc : Continuous f) (hp : TPer f) :
    F.proj (vanalyze (joined (pcut Y) • f)) = vanalyze (joined (pcut Y) • f) :=
  hf.glue_pack hc hp le_rfl (by norm_num) (pmask_pcut Y)

lemma glue_glue (hm : PMask 0.9 m) (hn : PMask 0.9 n) {x} (hx : Fits (vsob t) x) :
    F.glue m (pcut Y) (F.glue (pcut Y) n x) = F.glue m n x := by
  have hp := pmask_pcut Y
  refine eq_of_cont ((F.glue_maps hm hp t).comp (F.glue_maps hp hn t))
    (F.glue_maps hm hn t) hx fun g hc hg => ?_
  rw [LinearMap.comp_apply, F.glue_vanalyze hp hn hc hg, F.glue_vanalyze hm hp
    (F.glueView_cont hp hn hc) (F.glueView_per hp hn hg), F.glueView_glueView hm hn,
    F.glue_vanalyze hm hn hc hg]

lemma proj_proj {x} (hx : Fits (vsob t) x) :
    F.proj (F.proj x) = F.proj x :=
  F.glue_glue (pmask_pcut' Y) (pmask_pcut' Y) hx

end PBun

variable [DeliveryAPI]

/-! ## Intertwining -/

namespace Aligned

variable {F : PBun Y I} {G : PBun Y J} {a : V 3 → Matrix J I ℂ}

lemma glue_vmul_maps (ha : Aligned r F G a) (hm : PMask r m) (hn : PMask r n)
    (hc : Continuous a) (hp : TPer a) (hv : Maps (vsob s) (vsob t) (vmulOp a))
    {x} (hx : Fits (vsob s) x) :
    G.glue m n (vmulOp a x) = vmulOp a (F.glue m n x) := by
  refine eq_of_cont ((G.glue_maps hm hn t).comp hv) (hv.comp (F.glue_maps hm hn s)) hx
    fun f cf pf => ?_
  have h : TPer (fun y => a y *ᵥ f y) := fun y k => by simp only [hp y k, pf y k]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, vmul_vanalyze hc cf,
    G.glue_vanalyze hm hn (hc.matrix_mulVec cf) h, F.glue_vanalyze hm hn cf pf,
    vmul_vanalyze hc (F.glueView_cont hm hn cf)]
  exact congrArg _ (funext (F.glueView_aligned ha hm hn f))

lemma proj_vmul_maps (ha : Aligned 0.5 F G a)
    (hc : Continuous a) (hp : TPer a) (hv : Maps (vsob s) (vsob t) (vmulOp a))
    {x} (hx : Fits (vsob s) x) :
    G.proj (vmulOp a x) = vmulOp a (F.proj x) :=
  ha.glue_vmul_maps (pmask_pcut Y) (pmask_pcut Y) hc hp hv hx

lemma proj_vmul_cont (ha : Aligned 0.5 F G a)
    (hc : Continuous a) (hp : TPer a) {x} (hx : Fits 1 x) :
    G.proj (vmulOp a x) = vmulOp a (F.proj x) :=
  ha.proj_vmul_maps (s := 0) (t := 0) hc hp (by simpa using maps_vmulOp hc) (by simpa)

end Aligned

/-! ## Masking -/

omit [DeliveryAPI] in
lemma byField_vanalyze' {a : V 3 → ℝ} (hc : Continuous a) {f : V 3 → Arr I} (hf : Continuous f) :
    byField a (vanalyze f) = vanalyze (a • f) :=
  byField_vanalyze hc hf

omit [DeliveryAPI] in
private lemma smul_per {a : V 3 → ℝ} {E : Type} [SMul ℝ E] {f : V 3 → E}
    (ha : TPer a) (hf : TPer f) : TPer (a • f) := by
  intro x k
  change a _ • f _ = a _ • f _
  rw [ha, hf]

namespace PBun
variable (F : PBun Y I) {a d : V 3 → ℝ}

lemma glue_localized (hm : PMask 0.9 m) (hn : PMask 0.9 n)
    (ca : ContDiff ℝ ∞ a) (pa : TPer a) (cd : ContDiff ℝ ∞ d) (pd : TPer d)
    (h : ∀ i j x, m i x ≠ 0 → n j (move i j x) ≠ 0 →
      a x ≠ 0 → d (move i j x) ≠ 0 → i = j)
    {x} (hx : Fits (vsob t) x) :
    byField a (F.glue m n (byField d x)) =
      byField (a * joined m * joined n * d) x := by
  have hc : ContDiff ℝ ∞ (a * joined m * joined n * d) :=
    ((ca.mul hm.joined_cd).mul hn.joined_cd).mul cd
  have hp : TPer (a * joined m * joined n * d) := by
    intro x k
    simp only [Pi.mul_apply, pa x k, pd x k, hm.joined_per x k, hn.joined_per x k]
  refine eq_of_cont ((byField_maps ca pa t).comp ((F.glue_maps hm hn t).comp
    (byField_maps cd pd t))) (byField_maps hc hp t) hx fun f cf pf => ?_
  have cf' := cd.continuous.smul cf
  rw [LinearMap.comp_apply, LinearMap.comp_apply, byField_vanalyze' cd.continuous cf,
    F.glue_vanalyze hm hn cf' (smul_per pd pf),
    byField_vanalyze' ca.continuous (F.glueView_cont hm hn cf'),
    F.glueView_localized hm hn h, byField_vanalyze' hc.continuous cf]

end PBun

/-! ## Formal adjoint -/

omit [Fintype I] [Fintype J] [DeliveryAPI] in
private lemma adj_maps {T : FOp 3 I J} (h : Maps (vsob (-t)) (vsob (-s)) T) :
    Maps (vsob s) (vsob t) (adj T) := by
  simpa only [vsob_neg, inv_inv] using h.adj

omit [Fintype I] [Fintype J] [DeliveryAPI] in
private lemma adj_comp_maps {K : Type} {T : FOp 3 I J} {S : FOp 3 J K}
    (hS : Maps (vsob (-s)) (vsob (-r)) S)
    (hT : Maps (vsob (-t)) (vsob (-s)) T) {x} (hx : Fits (vsob r) x) :
    adj (S ∘ₗ T) x = adj T (adj S x) :=
  hS.adj_comp hT (by simpa only [vsob_neg, inv_inv])

omit [Fintype I] [Fintype J] [DeliveryAPI] in
private lemma adj_sum {ι : Type*} (p : Finset ι) (f : ι → Op I J) :
    adj (∑ i ∈ p, f i) = ∑ i ∈ p, adj (f i) := by
  classical
  induction p using Finset.induction_on with
  | empty => simpa using (adj_add (I := I) (J := J) 0 0)
  | insert i p hi ih => simp [hi, adj_add, ih]

namespace PBun

variable (F : PBun Y I)

private lemma adj_strip_formula (hm : PMask r m) (hn : PMask s n) (i j)
    {x} (hx : Fits (vsob t) x) :
    adj (F.strip m n i j) x = byField (n j) (byField (moveDet j i)
      (deliver j i (vmulOp (fun z => (F.cmat i j z)ᴴ) (byField (m i) x)))) := by
  have hu := byField_maps (I := I) (hm.cd i) (hm.per i) (-t)
  have hv := byField_maps (I := I) (hn.cd j) (hn.per j) (-t)
  have hc := vmul_maps (F.cmat_cd i j) (F.cmat_per i j) (-t)
  have hd := deliver_maps (I := I) i j (-t)
  have hy := (adj_maps hu).ap hx
  have hz := (adj_maps hc).ap hy
  rw [strip, adj_comp_maps hu (hc.comp (hd.comp hv)) hx,
    adj_comp_maps hc (hd.comp hv) hy, adj_comp_maps hd hv hz,
    adj_byField (hn.cd j) (hn.per j) ((adj_maps hd).ap hz), adj_deliver i j hz,
    adj_vmul (F.cmat_cd i j) (F.cmat_per i j) hy, adj_byField (hm.cd i) (hm.per i) hx]

lemma adj_strip (hm : PMask 0.9 m) (hn : PMask 0.9 n) (i j)
    {x} (hx : Fits (vsob t) x) :
    adj (F.strip m n i j) x = F.strip n m j i x := by
  refine eq_of_cont (adj_maps (F.strip_maps hm hn i j (-t)))
    (F.strip_maps hn hm j i t) hx fun f cf pf => ?_
  have hy : Fits (vsob 0) (vanalyze f) := by
    simpa using fits_vanalyze (memLp_tvol cf _)
  have hc := (F.cmat_cd i j).continuous.matrix_conjTranspose
  have hu : Continuous (fun z => m i z • f z) := (hm.cd i).continuous.smul cf
  have hv := (moveDet_cd j i).continuous
  have hg := hc.matrix_mulVec hu
  have hp : TPer (fun z => (F.cmat i j z)ᴴ *ᵥ (m i z • f z)) := by
    intro z k
    simp only [F.cmat_per i j z k, hm.per i z k, pf z k]
  have hd := hg.comp (move_cd j i).continuous
  rw [F.strip_vanalyze hn hm j i cf pf, F.adj_strip_formula hm hn i j hy,
    byField_vanalyze (hm.cd i).continuous cf, vmul_vanalyze hc hu,
    deliver_vanalyze j i hg hp, byField_vanalyze' hv hd,
    byField_vanalyze (hn.cd j).continuous (hv.smul hd)]
  congr 1
  funext z
  simp only [Pi.smul_apply', Function.comp_apply]
  rw [Matrix.mulVec_smul]
  by_cases h : n j z = 0
  · simp [h]
  by_cases g : m i (move j i z) = 0
  · simp [g]
  have ho : Overlap j i 0.9 z := ⟨hn.mem h, hm.mem g⟩
  rw [ho.det (by norm_num), one_smul, F.cmat_swap ho.rev, move_inv]

lemma adj_glue (hm : PMask 0.9 m) (hn : PMask 0.9 n) {x} (hx : Fits (vsob t) x) :
    adj (F.glue m n) x = F.glue n m x := by
  simp only [glue_sum, adj_sum, LinearMap.sum_apply, F.adj_strip hm hn _ _ hx]
  rw [Finset.sum_comm]

lemma adj_proj {x} (hx : Fits (vsob t) x) :
    adj F.proj x = F.proj x :=
  F.adj_glue (pmask_pcut' Y) (pmask_pcut' Y) hx

end PBun

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
