module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFBlocked
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Duplicate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.FreezeDef

/-!
# Properties of a valid setup

* Reconstruction (`PBun.unpack`) in unweighted slots
* Coat (operator and coefficient bounds)
* Frozen structure
* Principal linear generator

These are the basic inputs the specialized backends (energy,
covariance, division etc.) can use together with the FIO calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf Beam
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {Y : Mfd 3} [Pack Y] {m n : ℝ} {b : Budget}

/-! ## Unpacking -/

lemma pmask_unpack (Y : Mfd 3) [Pack Y] : PMask Rad.wide (pad Y Rad.reach Rad.wide) :=
  pmask_pad Y Rad.reach_lt_wide Rad.wide.lt_one.le

lemma FIO.unpack [FIO.API] (F : PBun Y I) : FIO Y .wide b 0 F.unpack :=
  .glue F (pmask_unpack Y) (pmask_pcut_wide Y)

namespace PBun

variable (F : PBun Y I) [DeliveryAPI]

lemma real_unpack : RealOp F.unpack :=
  F.glue_real _ _

lemma vsynth_unpack {u} (hu : Fits (vsob 2) u) :
    vsynth (F.unpack u) =
      joined (pad Y Rad.reach Rad.wide) • F.read (pcut Y) (vsynth u) :=
  (F.vsynth_glue (pmask_unpack Y) (pmask_pcut Y) hu).trans
    (F.glueView_joined ((pmask_unpack Y).mono Rad.wide_ok) _ _)

lemma unpack_at {u} (hu : Fits (vsob 2) u)
    {x : V 3} {i : Disk Y} (hx : x ∈ orbit i Rad.reach) :
    vsynth (F.unpack u) x = F.read (pcut Y) (vsynth u) x := by
  rw [F.vsynth_unpack hu, Pi.smul_apply',
    joined_pad_eq Rad.reach_lt_wide Rad.wide.lt_one.le hx, one_smul]

lemma unpack_coh {u} (hu : Fits (vsob 2) u) :
    F.Coh Rad.reach (vsynth (F.unpack u)) := by
  rw [unpack, F.vsynth_glue (pmask_unpack Y) (pmask_pcut Y) hu]
  exact F.glueView_pad_coh (pmask_pcut' Y) _ Rad.reach_lt_wide Rad.wide.lt_one.le
    (by norm_num [Rad.reach])

lemma unpack_proj {u} {s} (hu : Fits (vsob s) u) :
    F.unpack (F.proj u) = F.unpack u :=
  F.glue_glue ((pmask_unpack Y).mono Rad.wide_ok) (pmask_pcut' Y) hu

end PBun

namespace RF

section
variable {A : ℝ → FOp 3 I J} {a} {F : PBun Y I} {G : PBun Y J}

lemma BlockedLayer.comm_unpack [FIO.API] (h : BlockedLayer F G m A a) (t : Hy ℝ) :
    FIO Y .wide sharp (m - 1) ((A t ∘ₗ F.unpack) - (G.unpack ∘ₗ A t)) :=
  ((h.front t).mono_rad Rad.core_lt_wide.le).comm_glue
    (.of_homCut (.of_forall fun [_] => (h.sync t).mono Rad.wide_lt_buffer.le) Rad.wide.lt_one.le)
    (pmask_unpack Y) (pmask_pcut_wide Y)

lemma Layer.slot_wide (h : Layer Y m A a) : SmoothSlot (paint Y .wide) m ⟨A, a⟩ :=
  h.slot.mono_rad Rad.core_lt_wide.le

lemma Layer.unpacked [FIO.API] [QTAPI] [DeliveryAPI]
    (h : Layer Y m A a) (G : PBun Y J) :
    SmoothSlot (paint Y .wide) m ⟨fun t => G.unpack ∘ₗ A t, a⟩ where
  top := h.top
  real := .of_forall fun t => G.real_unpack.comp (h.real t)
  smooth k :=
    ((OpSmooth.steady (paint := paint Y .wide) (FIO.unpack G)).comp
      (h.slot_wide.smooth k)).cong_order (zero_add _)

end

/-! ## Duplication -/

open scoped Kronecker

omit [Fintype I] in
lemma pick_real (b : Bool) : RealMatrix (pick (I := I) b) := by
  intro i j
  rw [pick, Matrix.of_apply]
  split
  · exact map_one _
  · exact map_zero _

private lemma inject (b : Bool) (u : FSeq 3 J) (k) (c : Bool) (j) :
    mmulOp (fun _ => (pick b)ᵀ) u (k,c,j) = if c = b then u (k,j) else 0 := by
  rw [mmulOp_eq, block_apply]
  classical
  simp only [diagOp_apply, pr_apply, Matrix.transpose_apply, pick, Matrix.of_apply,
    Prod.mk.injEq, ite_mul, one_mul, zero_mul]
  by_cases e : c = b <;> simp [e]

omit [Fintype I] in
lemma tandem_eq (A B : FOp 3 I J) :
    tandem A B =
      (mmulOp (fun _ => (pick false)ᵀ) ∘ₗ A) +
      (mmulOp (fun _ => (pick true)ᵀ) ∘ₗ B) := by
  refine LinearMap.ext fun u => funext ?_
  rintro ⟨k,b,j⟩
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Pi.add_apply, inject, inject]
  cases b
  · exact (add_zero _).symm
  · exact (zero_add _).symm

private lemma duplicate_slot [FIO.API] [QTAPI]
    {A B : ℝ → FOp 3 I J} {a}
    (h : SmoothSlot (paint Y .wide) m ⟨A, a⟩)
    (g : SmoothSlot (paint Y .wide) m ⟨B, a⟩) :
    SmoothSlot (paint Y .wide) m
      ⟨fun t => tandem (A t) (B t), fun t z => repeatTwo * a t z⟩ := by
  have s (b : Bool) := Layer.matrix (Y := Y) (M := (pick (I := J) b)ᵀ)
    (fun _ _ => pick_real b _ _)
  simp only [tandem_eq]
  exact {
    top := ((HomGood.const (.const _)).mm h.top).cong_degree (zero_add _)
    smooth k := ((((s _).slot_wide.smooth k).comp (h.smooth k)).add
      (((s _).slot_wide.smooth k).comp (g.smooth k))).cong_order (zero_add _)
    real := (h.real.and g.real).mono fun ⟨h,g⟩ t =>
      (((s _).real t).comp (h t)).add (((s _).real t).comp (g t))
  }

variable {X : Indices}

private lemma padded {c : Coeff X I J} (h : CoeffGood c)
    {M : Matrix I K ℂ} (hr : RealMatrix M) :
    CoeffGood (X := dup X) (fun t x b => c t x b * M) where
  toMacroParam := by
    simpa only [ContinuousLinearMap.flip_apply, mmB_apply] using!
      h.toMacroParam.map (mmB.flip M)
  real := h.real.mono fun r t x b i j => by
    rw [RingHom.map_matrix_mul,
      show (c t x b).map conj = c t x b from Matrix.ext (r t x b),
      show M.map conj = M from Matrix.ext hr]

namespace Valid

variable {p : StageSetup Y I X}

lemma coat_base (h : Valid p) : Coat (paint Y .core) p.base :=
  ⟨h.d, h.L.slot, h.U₀.slot, h.U₁.slot, h.V₀.slot, h.V₁.slot, h.c₀, h.c₁, h.c₂⟩

lemma free [FIO.API] [QTAPI] [DeliveryAPI] (h : Valid p) :
    SmoothSlot (paint Y .wide) 0 p.free :=
  h.U₀.unpacked p.u₀

lemma coat [FIO.API] [QTAPI] [DeliveryAPI] (h : Valid p) :
    Coat (paint Y .wide) p.sys where
  d := h.d
  L := h.L.unpacked p.ell
  U₀ := duplicate_slot h.U₀.slot_wide h.free
  U₁ := h.U₁.slot_wide
  V₀ := h.V₀.slot_wide
  V₁ := h.V₁.slot_wide
  c₀ := padded h.c₀ (pick_real false)
  c₁ := ⟨h.c₁.toMacroParam, h.c₁.real⟩
  c₂ := padded h.c₂ (M := pick true ⊗ₖ pick false) (fun i j => by
    rw [Matrix.kroneckerMap_apply, map_mul, pick_real, pick_real])

/-! ## Frozen structure -/

lemma perturbed_sys (h : Valid p) (t b z) (hn : z.2 ≠ 0) :
    Perturbed p.sys t b z where
  left_inv := (h.perturbed t b z hn).left_inv
  dissip := by rw [p.G]; exact (h.perturbed t b z hn).dissip
  wave i := by rw [p.G]; exact (h.perturbed t b z hn).wave i

lemma modes (h : Valid p) : Modes p.sys where
  phase := h.phase
  wave := h.wave
  damp := h.damp
  rate := h.rate
  length := h.length
  diagonal := h.diagonal.mono fun d t z hz =>
    let g := d t z hz
    ⟨g.total, g.idem, g.orth, by rw [p.G]; exact g.G_proj⟩
  dispersion :=
    let ⟨v,g,d⟩ := h.dispersion
    ⟨v,g, d.shift, d.form, d.symmetric, d.elliptic, d.phase⟩

lemma proj_sync (h : Valid p) (i t) :
    Synced Rad.buffer p.cell p.cell (p.sys.proj i t) := by
  cases i with
  | inl i => exact h.wave_sync i t 0
  | inr i => exact h.damp_sync i t

lemma eig_sync (h : Valid p) (k t) {i j : Disk Y} {z : PS 3}
    (ho : Overlap i j Rad.buffer z.1) (hn : z.2 ≠ 0) :
    p.sys.eig k t (jumpP i j z) = p.sys.eig k t z := by
  cases k with
  | inl k => exact congrArg (fun r : ℝ => Complex.I * (r : ℂ)) (h.phase_sync k t 0 i j z ho hn)
  | inr k =>
    exact congrArg (fun r : ℝ => -(p.base.rate k : ℂ) * (r : ℂ)) (h.length_sync i j z ho hn)

/-! ## Linear generator -/

variable [FIO.API] [QTAPI] [DeliveryAPI]

lemma H_base (h : Valid p) :
    BlockedLayer p.cell p.cell 1 p.base.H (fun t => p.base.G t 0) := by
  have c₀ := BlockedLayer.vmul Rad.core_lt_buffer.le (h.c₀.toMacroParam.freeze 0)
    (fun t x => ev_const.mp h.c₀.real t x _) (fun t => h.c₀_sync t 0)
  have c₁ := BlockedLayer.vmul Rad.core_lt_buffer.le (h.c₁.toMacroParam.freeze 0)
    (fun t x => ev_const.mp h.c₁.real t x _) (fun t => h.c₁_sync t 0)
  unfold Sys.H Sys.G
  simp only [Matrix.mul_assoc]
  exact ((h.V₁.comp (c₀.comp h.U₀)).cong_order (by simp)).add
    ((h.V₀.comp (c₁.comp h.U₁)).cong_order (by simp))

lemma H (h : Valid p) : BlockedLayer p.cell p.cell 1 p.sys.H (fun t => p.sys.G t 0) := by
  rw [p.H, p.G]
  exact h.H_base

lemma sound (h : Valid p) : SoundSys (paint Y .wide) p.sys where
  toModes := h.modes
  tree := h.H.top
  lead t := (h.H.front t).mono_rad Rad.core_lt_wide.le

end Valid

lemma Layer.sound {A : ℝ → FOp 3 I J} {a} (h : Layer Y m A a) :
    SoundSlot (paint Y .wide) m ⟨A, a⟩ :=
  ⟨h.slot_wide, fun t => (h.front t).mono_rad Rad.core_lt_wide.le⟩

lemma Layer.maps [FIO.API] {A : ℝ → FOp 3 I J} {a} (h : Layer Y m A a) (t s : ℝ) :
    Maps (vsob (s + m)) (vsob s) (A t) :=
  ev_const.mp ((h.front t).fio.ord.bd s).maps

/-! ## Low coherence -/

namespace Valid

variable [FIO.API] [DeliveryAPI] {p : StageSetup Y I X} {u : FSeq 3 I}

lemma free_coh (h : Valid p) (t) (hu : Fits (vsob 2) u) :
    p.u₀.Coh Rad.reach (p.free.read t u) :=
  p.u₀.unpack_coh ((h.U₀.maps t 2).ap (by simpa using hu))

lemma L_coh (h : Valid p) (t) (hu : Fits (vsob 1) u) :
    p.ell.Coh Rad.reach (p.sys.L.read t u) :=
  p.ell.unpack_coh ((h.L.maps t 2).ap (by norm_num; exact hu))

lemma L_sync (h : Valid p) (t) (hu : Fits (vsob 1) u)
    {i j : Disk Y} {x} (ho : Overlap i j Rad.reach x) :
    p.sys.L.read t u (Pack.move i j x) = p.sys.L.read t u x := by
  classical
  simpa only [StageSetup.ell, PBun.trivial_cmat, Matrix.one_mulVec] using h.L_coh t hu ho

lemma b_sync (h : Valid p) (t) (hu : Fits (vsob 1) u)
    {i j : Disk Y} {x} (ho : Overlap i j Rad.reach x) :
    p.sys.b t u (Pack.move i j x) = p.sys.b t u x := by
  unfold Sys.b
  rw [h.L_sync t hu ho]

end Valid
end RF

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
