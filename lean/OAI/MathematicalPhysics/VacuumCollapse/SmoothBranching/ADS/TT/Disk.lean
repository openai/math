module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.FluxTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI

/-!
# Free Weyl on the disk

Translate the doubled chiral system between the half Einstein-static
cylinder and the compact disk in stereographic coordinates.
This gives also its projective symmetry on the disk.

Note the distinction: `DiskFree` requires smoothness to each order at
each point of the closed disk, not on a neighborhood. A global smooth
representative is however available.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix WCart
open scoped ContDiff Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

local notation "I" => Complex.I
local notation "σ" => ESU.stereo
local notation "τ" => ESU.stereo.symm
local notation "ι" => algebraMap ℝ ℂ

structure DiskFree (v : V 4 → R4 ℂ) : Prop where
  smooth : ∀ x, 0 ≤ Collar.z x → ContDiffAt ℝ ∞ v x
  isW : ∀ x, 0 ≤ Collar.z x → IsW (v x)
  plus : ∀ x, 0 ≤ Collar.z x → ChiralEq I 0 v x
  minus : ∀ x, 0 ≤ Collar.z x → ChiralEq (-I) 0 v x
  reflects : ∀ x, Collar.z x = 0 → Reflects (ι ∘ Collar.tail x) (v x)

/-! ## Weyl algebra -/

noncomputable def chiralL (χ : ℂ) : R4 ℂ →L[ℂ] CM 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := chiral χ
      map_add' := chiral_add _
      map_smul' := chiral_smul _ }

noncomputable def bothL (χ : ℂ) : CM 3 × CM 3 →L[ℂ] R4 ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ab => both χ ab.1 ab.2
      map_add' := fun _ _ => both_add ..
      map_smul' := fun _ _ => both_smul .. }

theorem cmAt_chiral {w : ESU → R4 ℂ} {x} (χ : ℂ) (h : CmAt ESU ∞ w x) :
    CmAt ESU ∞ (chiral χ ∘ w) x :=
  h.postcomp (((chiralL χ).restrictScalars ℝ).contDiff.contDiffAt)

theorem cmAt_pack {f : ESU → CM 3} {x} (h : CmAt ESU ∞ f x) (g : CmAt ESU ∞ (flip f) x) :
    CmAt ESU ∞ (pack f) x :=
  (h.prodMk g).postcomp (((bothL I).restrictScalars ℝ).contDiff.contDiffAt)

theorem cm_weyl [Theory] {a : GravPair} (ha : a.State) : Cm ESU ∞ a.weyl :=
  let h := (Theory.free_field ha).smooth
  fun _ => cmAt_pack h.cmAt (Theory.cmAt_flip h.cmAt)

/-! ## Frame derivatives -/

variable {w : ESU → R4 ℂ} {v : V 4 → R4 ℂ} {x : V 4} {p : ESU}

theorem stereo_inv (x : V 4) : σ (τ x) = x :=
  (σ).right_inv (by rw [ESU.stereo_target]; trivial)

theorem cmAt_unstereo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {f : ESU → E} :
    CmAt ESU k f (τ x) ↔ ContDiffAt ℝ k (f ∘ τ) x := by
  rw [cmAt_iff ESU.isChart_stereo ((σ).map_target (by rw [ESU.stereo_target]; trivial)),
    stereo_inv]

section

variable [Hyp.RealAPI]

theorem fd_unstereo {f : ESU → ℂ} (hf : CmAt ESU 1 f (τ x)) (i : Fin 4) :
    fd (f ∘ τ) x i = Ederiv i f (τ x) := by
  rw [Hyp.Ederiv_unstereo hf]
  simp only [fd, Cal.D_real, ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem fdM_unstereo {f : ESU → CM 3} (hf : CmAt ESU 1 f (τ x)) :
    fdM (f ∘ τ) x = jet f (τ x) := by
  funext i
  ext j k : 1
  let L := (Matrix.entryLinearMap ℝ ℂ j k).toContinuousLinearMap
  exact (fd_unstereo (hf.postcomp L.contDiff.contDiffAt) i).trans (frD_clm _ hf L i)

theorem chiralEq_unstereo (hw : CmAt ESU ∞ w (τ x)) (χ : ℂ) :
    ChiralEq χ 0 (w ∘ τ) x ↔ d χ (chiral χ ∘ w) (τ x) = 0 := by
  rw [ChiralEq, source_zero]
  change dirac χ _ (fdM ((chiral χ ∘ w) ∘ τ) x) = 0 ↔ _
  rw [fdM_unstereo (cmAt_chiral χ hw).one]
  rfl

/-! ## Boundary -/

theorem z_unstereo (x : V 4) : ESU.z (τ x) = Collar.z x := by
  change reQ (τ x).2.1 = _
  rw [Hyp.val_unstereo, reQ_packQ]

theorem mem_half_unstereo (x : V 4) : τ x ∈ ESU.half ↔ 0 ≤ Collar.z x := by
  rw [← z_unstereo]
  rfl

omit [Hyp.RealAPI] in
theorem stereo_mem (hp : p ∈ ESU.half) : p ∈ (σ).source := by
  change 0 ≤ ESU.z p at hp
  rw [ESU.mem_stereo]
  positivity

private theorem exists_unstereo (hp : p ∈ ESU.half) : ∃ x, 0 ≤ Collar.z x ∧ p = τ x := by
  refine ⟨σ p, ?_, ((σ).left_inv (stereo_mem hp)).symm⟩
  rwa [← mem_half_unstereo, (σ).left_inv (stereo_mem hp)]

variable [Theory] [FluxTheory]

theorem reflects_unstereo (hx : Collar.z x = 0) (h : IsW (w (τ x))) :
    Reflects (ι ∘ Collar.tail x) (w (τ x)) ↔
      chiral I (w (τ x)) = flip (chiral (-I) ∘ w) (τ x) := by
  have hz : ESU.z (τ x) = 0 := (z_unstereo _).trans hx
  have h1 := FG.z_eq_zero.mp hx
  rw [reflects_iff Complex.I_sq _ h, flip, ESU.mirror_eq_self_iff.mpr hz]
  · let u : S2 := ⟨_, h1⟩
    have e : (τ x).2 = S3.equator u := by
      apply Subtype.ext
      change (τ x).2.1 = packQ (Collar.tail x) 0
      rw [Hyp.val_unstereo, Hyp.spatial, hx]
      norm_num [Collar.factor, h1]
    rw [Match, show refM (ι ∘ Collar.tail x) = flipO (τ x).2 from
      (Theory.flipO_equator u).symm.trans (congrArg flipO e.symm)]
    rfl
  · rw [← RingHom.map_dotProduct, h1, map_one]

/-! ## Equivalence -/

theorem WeakFree.disk (h : WeakFree w) : DiskFree (w ∘ τ) where
  smooth _ hx := cmAt_unstereo.mp (h.smooth _ ((mem_half_unstereo _).mpr hx))
  isW _ hx := h.isW _ ((mem_half_unstereo _).mpr hx)
  plus _ hx :=
    let hz := (mem_half_unstereo _).mpr hx
    (chiralEq_unstereo (h.smooth _ hz) _).mpr (h.plus _ hz)
  minus _ hx :=
    let hz := (mem_half_unstereo _).mpr hx
    (chiralEq_unstereo (h.smooth _ hz) _).mpr (h.minus _ hz)
  reflects _ hx := (reflects_unstereo hx (h.isW _ ((mem_half_unstereo _).mpr hx.ge))).mpr
    (h.matching _ ((z_unstereo _).trans hx))

theorem weak_iff_disk : WeakFree w ↔ DiskFree (w ∘ τ) := by
  refine ⟨WeakFree.disk, fun h => ?_⟩
  constructor
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := exists_unstereo hp
    exact cmAt_unstereo.mpr (h.smooth _ hx)
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := exists_unstereo hp
    exact h.isW _ hx
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := exists_unstereo hp
    exact (chiralEq_unstereo (cmAt_unstereo.mpr (h.smooth _ hx)) _).mp (h.plus _ hx)
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := exists_unstereo hp
    exact (chiralEq_unstereo (cmAt_unstereo.mpr (h.smooth _ hx)) _).mp (h.minus _ hx)
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := exists_unstereo (show p ∈ ESU.half from hp.ge)
    rw [z_unstereo] at hp
    exact (reflects_unstereo hp (h.isW _ hx)).mp (h.reflects _ hp)

theorem DiskFree.esu (h : DiskFree v) : WeakFree (v ∘ σ) := by
  rw [weak_iff_disk, show (v ∘ σ) ∘ τ = v from funext fun x => congrArg v (stereo_inv x)]
  exact h

theorem DiskFree.extension (h : DiskFree v) :
    ∃ u, DiskFree u ∧ ContDiff ℝ ∞ u ∧ ∀ x, 0 ≤ Collar.z x → u x = v x := by
  let a := GravPair.ofWeyl (v ∘ σ)
  have ha := Theory.state_ofWeyl h.esu
  refine ⟨a.weyl ∘ τ, (Theory.weak_pack (Theory.free_field ha)).disk,
    contDiff_iff_contDiffAt.mpr fun _ => cmAt_unstereo.mp (cm_weyl ha _), ?_⟩
  intro x hx
  exact (Theory.weyl_ofWeyl h.esu ((mem_half_unstereo _).mpr hx)).trans
    (congrArg v (stereo_inv x))

end

/-! ## Projective symmetry -/

theorem pull_both_reflection [FluxTheory] {O : CM 3} (hO : Oᵀ * O = 1) (hd : O.det = -1)
    (χ : ℂ) (A B : CM 3) :
    WCart.pull (Collar.border O) (both χ A B) = both χ (pullC O B) (pullC O A) := by
  rw [both, both, pull_pack hO, hd, neg_one_smul]
  simp only [pullC, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_mul, Matrix.sub_mul, ← smul_neg, neg_sub, add_comm]

theorem flipO_mirrorO (p : ESU) :
    flipO p.2 = (ESU.mirrorO p).map ι := rfl

theorem flipO_neg (q : S3) : flipO (-q) = flipO q := by
  change (-S3.rotate (-q)⁻¹).map ι = (-S3.rotate q⁻¹).map ι
  rw [S3.rotate_inv, S3.rotate_neg, S3.rotate_inv]

theorem map_mirrorRot (p : ESU) :
    (ESU.mirrorRot p).map ι = Collar.border (flipO p.2) := by
  rw [flipO_mirrorO p, ESU.mirrorRot_eq]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> rfl

theorem flipO_orth (q : S3) : (flipO q)ᵀ * flipO q = 1 := by
  let p : ESU := (0, q)
  change ((ESU.mirrorO p)ᵀ.map ι) * ((ESU.mirrorO p).map ι) = 1
  rw [← Matrix.map_mul, ESU.mirrorO_transpose_mul, Matrix.map_one] <;> simp

theorem flipO_det (q : S3) : (flipO q).det = -1 := by
  change ((ι).mapMatrix (ESU.mirrorO (0, q))).det = -1
  rw [← RingHom.map_det, ESU.mirrorO_det, map_neg, map_one]

theorem flip_pullC (f : ESU → CM 3) (p : ESU) :
    flip f p = pullC (flipO p.2) (f (ESU.mirror p)) := rfl

private theorem inversion_eq (p : ESU) :
    ESU.inversion p = ESU.opposite (ESU.mirror p) := by
  simp [ESU.inversion, ESU.opposite, ESU.mirror, S3.mirror]
  exact Subtype.ext (neg_neg _).symm

private theorem mirror_shift_inversion (p : ESU) :
    ESU.mirror (ESU.shift π (ESU.inversion p)) = ESU.shift π (ESU.opposite p) := by
  simp [ESU.inversion, ESU.shift, ESU.opposite, ESU.mirror, S3.mirror]

private theorem pullC_neg (A B : CM 3) : pullC A (-B) = -pullC A B := by
  simp [pullC]

private theorem both_neg (A B : CM 3) : both I (-A) (-B) = -both I A B := by
  simpa using both_smul I (-1) A B

variable [Theory] [FluxTheory]

theorem Free.projective_pack {f} (h : Free f) (p : ESU) :
    WCart.pull ((ESU.mirrorRot p).map ι)
      (pack f (ESU.shift π (ESU.inversion p))) = -pack f p := by
  have hf : f (ESU.shift π (ESU.inversion p)) = -f (ESU.mirror p) := by
    rw [inversion_eq]
    exact Theory.projective h _
  have hg : flip f (ESU.shift π (ESU.inversion p)) = -flip f (ESU.mirror p) := by
    rw [flip_pullC, mirror_shift_inversion, Theory.projective h, pullC_neg, flip_pullC,
      ESU.mirror_mirror, inversion_eq]
    rw [show (ESU.shift π (ESU.opposite (ESU.mirror p))).2 = -(ESU.mirror p).2 from rfl, flipO_neg]
  rw [map_mirrorRot, pack, pull_both_reflection (flipO_orth _) (flipO_det _),
    hf, hg, pullC_neg, pullC_neg, both_neg, ← flip_pullC, ← flip_pullC, Theory.flip_flip]
  rfl

theorem WeakFree.projective (h : WeakFree w) (hp : p ∈ ESU.half) :
    WCart.pull ((ESU.mirrorRot p).map ι)
      (w (ESU.shift π (ESU.inversion p))) = -w p := by
  have hp' : ESU.shift π (ESU.inversion p) ∈ ESU.half := by
    change 0 ≤ ESU.z (ESU.inversion p)
    rw [ESU.z_inversion]
    exact hp
  rw [← Theory.weyl_ofWeyl h hp, ← Theory.weyl_ofWeyl h hp']
  exact (Theory.free_field (Theory.state_ofWeyl h)).projective_pack p

variable [Hyp.RealAPI]

omit [Theory] [FluxTheory] in
theorem unstereo_transform_inv (t : ℝ) (x : V 4) :
    τ (Hyp.transform t (-1) x) = ESU.shift t (ESU.inversion (τ x)) := by
  rw [← Hyp.unstereo_inversion, ESU.stereo_symm, ESU.stereo_symm]
  simp [Hyp.transform, ESU.shift]
  rfl

theorem DiskFree.projective (h : DiskFree v) (x : V 4) (hx : 0 ≤ Collar.z x) :
    WCart.pull ((Hyp.frameRot (-1) x).map ι) (v (Hyp.transform π (-1) x)) = -v x := by
  have e := h.esu.projective ((mem_half_unstereo _).mpr hx)
  rw [← unstereo_transform_inv, Function.comp_apply, Function.comp_apply, stereo_inv,
    stereo_inv] at e
  rwa [Hyp.frameRot_inv]

omit [Theory] [FluxTheory] [Hyp.RealAPI] in
theorem pull_disk [Hyp.API] (t : ℝ) (O : Mat 3 3) (x : V 4) (R : R4 ℂ) :
    WCart.pull ((Collar.border O).map ι) (WCart.disk (Hyp.transform t O x) R) =
      WCart.disk x (WCart.pull ((Hyp.frameRot O x).map ι) R) := by
  rw [WCart.disk, WCart.disk, pull_pull, pull_pull, ← Matrix.map_mul, ← Matrix.map_mul, Hyp.co_transform]

theorem DiskFree.projective_disk [Hyp.API] (h : DiskFree v) (x : V 4) (hx : 0 ≤ Collar.z x) :
    WCart.pull ((Collar.border (-1)).map ι)
      (WCart.disk (Hyp.transform π (-1) x) (v (Hyp.transform π (-1) x))) = -WCart.disk x (v x) := by
  rw [pull_disk, h.projective x hx]
  simpa using disk_smul x (-1) (v x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT
