module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Transport through the neck rechart

Xc1.1 continued.

* Bicharacteristic phase and endpoint mapping from the new to the old coordinates,
  and preservation of the Cartesian sector tests `cone`, `pin`. The launch tube
  is fixed, and pin labels at past entrance are tested wholly in the fixed chart.
  Rank preservation on the angular fiber takes account of positive
  momentum homogeneity.
* Chamber damping rate preservation `calm_i`, `calm_d`, `gentle`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart

set_option autoImplicit false

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Cyl Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise
sb_fix_matrix

variable (R : Rechart) {z : V 4} {s t : ℝ} {e : Phase} {g : Fabric}

/-! ## The momentum change -/

theorem jac_inv_map (hz : z ≠ 0) : (jacmat R.map z)⁻¹ = jacmat R.symm.map (R.map z) :=
  Matrix.inv_eq_left_inv (R.jac_symm_map hz)

/-- Vertical linear momentum change, new coordinates to old. -/
@[expose] def momentum (z : V 4) : V 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap {
    toFun p := sp ((jacmat R.map z)⁻¹ᵀ *ᵥ tx 0 p)
    map_add' p q := by
      rw [← sp_add, ← Matrix.mulVec_add, ← tx_add, add_zero]
    map_smul' r p := by
      rw [RingHom.id_apply, ← sp_smul, ← Matrix.mulVec_smul, ← tx_smul, mul_zero]
  }

theorem momentum_apply (z : V 4) (p : V 3) :
    R.momentum z p = sp ((jacmat R.map z)⁻¹ᵀ *ᵥ tx 0 p) := rfl

private theorem sp_ext {v w : V 4}
    (h : ∀ q, v ⬝ᵥ tx 0 q = w ⬝ᵥ tx 0 q) : sp v = sp w := by
  funext i
  simpa only [dot_tx_zero, dotProduct_single_one] using h (Pi.single i 1)

theorem momentum_sp (hz : z ≠ 0) (v : V 4) :
    R.momentum z (sp v) = sp ((jacmat R.map z)⁻¹ᵀ *ᵥ v) := by
  rw [momentum_apply]
  refine sp_ext fun q => ?_
  rw [transpose_mulVec_dot, transpose_mulVec_dot, jac_inv_map _ hz,
    ← tx_sp (_ *ᵥ _), R.symm.jac_map_time (R.map_ne_zero hz), tx_zero,
    dot_tx_zero, dot_tx_zero, sp_tx]

theorem symm_momentum_momentum (hz : z ≠ 0) (p : V 3) :
    R.symm.momentum (R.map z) (R.momentum z p) = p := by
  rw [R.momentum_apply, R.symm.momentum_sp (R.map_ne_zero hz),
    Matrix.mulVec_mulVec, ← Matrix.transpose_mul, R.symm.jac_inv_map (R.map_ne_zero hz),
    symm_map_map, symm_symm, mat_inv_mul (R.det_map hz), Matrix.transpose_one,
    Matrix.one_mulVec, sp_tx]

theorem momentum_injective (hz : z ≠ 0) : Function.Injective (R.momentum z) :=
  Function.LeftInverse.injective (R.symm_momentum_momentum hz)

theorem momentum_ne (hz : z ≠ 0) {p : V 3} (hp : p ≠ 0) : R.momentum z p ≠ 0 :=
  fun h => hp (R.momentum_injective hz (h.trans (_root_.map_zero _).symm))

theorem momentum_pos_smul {a : ℝ} (ha : 0 < a) (z : V 4) :
    R.momentum (a • z) = R.momentum z := by
  refine ContinuousLinearMap.ext fun p => ?_
  rw [momentum_apply, momentum_apply, R.jac_map_pos_smul ha]

theorem cd_momentum (hz : z ≠ 0) (p : V 3) :
    ContDiffAt ℝ ∞ (fun x : V 4 × V 3 => R.momentum x.1 x.2) (z,p) := by
  have h := (((R.cd_jac_map hz).matrix_inv (R.det_map hz)).matrix_transpose).comp (z,p)
    contDiffAt_fst
  exact (h.matrix_mulVec (contDiffAt_const.tx contDiffAt_snd)).sp

theorem momentum_id (hz : R.map =ᶠ[𝓝 z] id) (p : V 3) : R.momentum z p = p := by
  simp [momentum_apply, hz.jacmat_eq, jacmat_id]

/-- At fixed physical time s. -/
@[expose] def phase (s : ℝ) (e : Phase) : Phase :=
  (sp (R.map (tx s e.1)), R.momentum (tx s e.1) e.2)

theorem tx_phase (s : ℝ) (e : Phase) :
    tx s (R.phase s e).1 = R.map (tx s e.1) := by
  simpa only [phase, map_time, tx_zero] using tx_sp (R.map (tx s e.1))

theorem symm_phase_phase (hz : tx s e.1 ≠ 0) :
    R.symm.phase s (R.phase s e) = e := by
  rw [phase, tx_phase, symm_map_map, sp_tx]
  exact Prod.ext rfl (R.symm_momentum_momentum hz e.2)

theorem diff_phase (hz : tx s e.1 ≠ 0) : DifferentiableAt ℝ (R.phase s) e := by
  have ht : ContDiffAt ℝ ∞ (fun x : Phase => tx s x.1) e := contDiffAt_const.tx contDiffAt_fst
  have h₁ := ((R.cd_map hz).comp e ht).sp
  have h₂ := (R.cd_momentum hz e.2).comp e (ht.prodMk contDiffAt_snd)
  exact (h₁.prodMk h₂).differentiableAt (by simp)

theorem vertical_phase (hz : tx s e.1 ≠ 0) (v : V 3) :
    fderiv ℝ (R.phase s) e (0,v) = (0, R.momentum (tx s e.1) v) := by
  have h := (R.diff_phase hz).hasFDerivAt.comp (f := fun p => (e.1,p)) e.2
    ((hasFDerivAt_const e.1 e.2).prodMk (hasFDerivAt_id _))
  have h' := (hasFDerivAt_const (sp (R.map (tx s e.1))) e.2).prodMk (R.momentum (tx s e.1)).hasFDerivAt
  exact DFunLike.congr_fun (h.unique h') v

theorem phase_id (hz : R.map =ᶠ[𝓝 (tx s e.1)] id) : R.phase s e = e := by
  rw [phase, hz.self_of_nhds, id_eq, sp_tx, R.momentum_id hz]

/-! ## Rays -/

private def change : Change := ⟨R.map, fun _ => 1, 1⟩

private theorem change_phase (f : Met) (hz : tx s e.1 ≠ 0) : R.change.phase f s e = R.phase s e := by
  refine Prod.ext rfl ?_
  simp only [phase, Change.phase, Change.push, change, Change.jac, one_smul,
    ← R.momentum_sp hz, sp_wav]

private theorem change_time (s : ℝ) (x : V 3) :
    R.change.time (tx s x) = s := by rw [Change.time, change]; simp

/-- For the ray comparison arguments, package the regular pullback relation. -/
def Rel (b g : Fabric) : Prop :=
  ∀ z ∈ X, R.change.At (met b) (met g) z

private theorem isLive (hg : Good g) (hc : IsCd 2 g) : Live g :=
  hg.live fun _ hz => (hc.contDiffAt hz).contDiffWithinAt

theorem rel (hg : Good g) (hc : IsCd 2 g) : R.Rel (R.fabric g) g := by
  intro z hz
  refine ⟨isLive (R.good hg) (R.isCd hc (by decide)) z hz,
    isLive hg hc _ (R.map_ne_zero hz),
    (R.cd_map hz).of_le (by decide), contDiffAt_const, one_pos, one_pow _, ?_, ?_⟩
  · exact .of_forall fun y => by
      rw [met_fabric, Change.metric, Change.frame, change]; simp [Change.jac]
  · obtain ⟨v, hv⟩ := ((R.good hg) z hz).good.exists_time
    refine ⟨v, hv, ?_⟩
    change 0 < 1 * (jacmat R.map z *ᵥ v) 0
    rw [one_mul, R.jac_map_time hz]
    exact hv.2

section Rays

variable [ChangeAPI] {R : Rechart} {b : Fabric} (h : R.Rel b g)
include h

theorem Rel.symm : R.symm.Rel g b := by
  have he : R.symm.change = R.change.inverse R.symm.map := by
    simp [change, Change.inverse]
  intro z hz
  rw [he, ← R.map_symm_map z]
  refine (h _ (R.symm.map_ne_zero hz)).inverse ?_ (.of_forall R.symm_map_map)
  change ContDiffAt ℝ 2 _ (R.map _)
  rw [map_symm_map]
  exact (R.symm.cd_map hz).of_le (by decide)

theorem Rel.through {U W : Set (V 4)} (hu : U ⊆ X) (hm : MapsTo R.map U W)
    (ht : Through (met b) U s e t) :
    Through (met g) W s (R.phase s e) t := by
  have hp := ht.map (fun z hz => h _ (hu hz))
  rw [change_time, change_time, R.change_phase _ (hu ht.start)] at hp
  exact hp.mono hm.image_subset

theorem Rel.ray_phase (ht : Through (met b) X s e t) :
    ray (met g) s (R.phase s e) t = R.phase t (ray (met b) s e t) := by
  have hp := ht.ray_map (fun z hz => h z hz)
  rwa [change_time, change_time, R.change_phase _ ht.start, R.change_phase _ ht.finish] at hp

theorem Rel.tx_ray (ht : Through (met b) X s e t) :
    tx t (ray (met g) s (R.phase s e) t).1 = R.map (tx t (ray (met b) s e t).1) := by
  rw [h.ray_phase ht, tx_phase]

theorem Rel.ray_phase_invert (ht : Through (met b) X s e t) :
    R.symm.phase t (ray (met g) s (R.phase s e) t) = ray (met b) s e t := by
  rw [h.ray_phase ht, R.symm_phase_phase ht.finish]

end Rays

/-! ## Vertical rank -/

private theorem exists_perp (p : V 3) : ∃ v : V 3, v ≠ 0 ∧ p ⬝ᵥ v = 0 := by
  by_cases h : p 0 = 0
  · exact ⟨Pi.single 0 1, fun e => by simpa using congrFun e 0, by rw [dotProduct_single_one, h]⟩
  · refine ⟨Pi.single 1 (p 0) - Pi.single 0 (p 1), fun e => h ?_, ?_⟩
    · simpa using congrFun e 1
    · rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_comm, sub_self]

private def Rank (F : Phase → V 3) (e : Phase) : Prop :=
  ∀ v : V 3, e.2 ⬝ᵥ v = 0 → fderiv ℝ F e (0,v) = 0 → v = 0

variable {F : Phase → V 3}

private theorem Rank.diff (h : Rank F e) : DifferentiableAt ℝ F e := by
  by_contra hn
  obtain ⟨v,hv,hp⟩ := exists_perp e.2
  exact hv (h v hp (by rw [fderiv_zero_of_not_differentiableAt hn]; rfl))

private theorem Rank.radial_kernel (h : Rank F e)
    (hs : ∀ a : ℝ, 0 < a → F (rescale a e) = F e) :
    fderiv ℝ F e (0,e.2) = 0 := by
  have ht : HasDerivAt (fun a => rescale a e) (0,e.2) 1 :=
    (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id' (1:ℝ)).smul_const e.2)
  have hf : HasFDerivAt F (fderiv ℝ F e) (rescale 1 e) := by
    rw [rescale_one]
    exact h.diff.hasFDerivAt
  have hd := hf.comp_hasDerivAt 1 ht
  exact hd.unique ((hasDerivAt_const 1 (F e)).congr_of_eventuallyEq
    ((lt_mem_nhds (zero_lt_one' ℝ)).mono hs))

private theorem Rank.parallel (h : Rank F e)
    (hs : ∀ a : ℝ, 0 < a → F (rescale a e) = F e) {v : V 3}
    (hv : fderiv ℝ F e (0,v) = 0) :
    ∃ a : ℝ, v = a • e.2 := by
  let a := (e.2 ⬝ᵥ v) / (e.2 ⬝ᵥ e.2)
  refine ⟨a, sub_eq_zero.mp (h _ ?_ ?_)⟩
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    by_cases hp : e.2 = 0
    · simp [hp]
    dsimp only [a]
    rw [div_mul_cancel₀ _ (dotProduct_self_eq_zero.not.mpr hp), sub_self]
  · rw [show ((0,v - a • e.2) : Phase) = (0,v) - a • (0,e.2) by ext <;> simp,
      map_sub, map_smul, hv, h.radial_kernel hs, smul_zero, sub_self]

private theorem rank_phase (hz : tx s e.1 ≠ 0) (h : Rank F (R.phase s e))
    (hs : ∀ a : ℝ, 0 < a → F (rescale a (R.phase s e)) = F (R.phase s e)) :
    Rank (F ∘ R.phase s) e := by
  intro v hp hv
  rw [fderiv_comp e h.diff (R.diff_phase hz), ContinuousLinearMap.comp_apply,
    R.vertical_phase hz] at hv
  obtain ⟨a,hv'⟩ := h.parallel hs hv
  have he : v = a • e.2 := R.momentum_injective hz (hv'.trans (map_smul _ _ _).symm)
  apply dotProduct_self_eq_zero.mp
  calc
    _ = (a • e.2) ⬝ᵥ v := by rw [he]
    _ = 0 := by rw [smul_dotProduct, hp, smul_zero]

private theorem Rank.congr {G : Phase → V 3} (h : Rank F e) (he : F =ᶠ[𝓝 e] G) :
    Rank G e := by
  unfold Rank
  rw [← he.fderiv_eq]
  exact h

private theorem rank_of_post (hf : DifferentiableAt ℝ F e)
    {A : V 3 → V 3} (ha : DifferentiableAt ℝ A (F e))
    (h : Rank (A ∘ F) e) : Rank F e := by
  intro v hp hv
  apply h v hp
  rw [fderiv_comp e ha hf, ContinuousLinearMap.comp_apply, hv, _root_.map_zero]

open Geometry

private theorem diff_lens {f : Met} (hl : Lens f s e t) :
    DifferentiableAt ℝ (fun p => ray f s p t) e := by
  by_contra h
  obtain ⟨v,hv,hp⟩ := exists_perp e.2
  exact hv (hl v hp (by rw [phaseD, fderiv_zero_of_not_differentiableAt h]; rfl))

private theorem lens_iff {f : Met}
    (hd : DifferentiableAt ℝ (fun p => ray f s p t) e) :
    Lens f s e t ↔ Rank (fun p => (ray f s p t).1) e := by
  unfold Rank
  rw [hd.hasFDerivAt.fst.fderiv]
  rfl

private theorem ray_nbhd {f : Met} (ht : Through f X s e t) :
    ∀ᶠ p in 𝓝 e, Through f X s p t := by
  have hc : ContinuousAt (fun p => (s,p,t)) e :=
    continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
  exact hc.eventually (ht.eventually isOpen_X)

theorem Rel.lens [ChangeAPI] {R : Rechart} {b : Fabric} (h : R.Rel b g)
    (ht : Through (met b) X s e t) (hl : Lens (met g) s (R.phase s e) t) :
    Lens (met b) s e t := by
  have hd := diff_lens hl
  have ho := R.rank_phase ht.start ((lens_iff hd).mp hl)
    (fun _ ha => by rw [ray_rescale ha, rescale_fst])
  have hd' : DifferentiableAt ℝ (fun p => ray (met b) s p t) e := by
    have hw : tx t (ray (met g) s (R.phase s e) t).1 ≠ 0 := by
      rw [h.tx_ray ht]
      exact R.map_ne_zero ht.finish
    have hc := hd.comp e (R.diff_phase ht.start)
    refine ((R.symm.diff_phase hw).comp e hc).congr_of_eventuallyEq ?_
    exact (ray_nbhd ht).mono fun _ ht' => (h.ray_phase_invert ht').symm
  have ha : DifferentiableAt ℝ (fun x => sp (R.map (tx t x))) (ray (met b) s e t).1 :=
    (spCLM 3).differentiableAt.comp _ ((R.diff_map ht.finish).comp _
      ((txCLE 3).differentiableAt.comp _ (differentiableAt_const _ |>.prodMk differentiableAt_id)))
  refine (lens_iff hd').mpr (rank_of_post hd'.fst ha (ho.congr ?_))
  exact (ray_nbhd ht).mono fun _ ht' => congrArg Prod.fst (h.ray_phase ht')

/-! ## Stage restriction, tube and pin zone -/

variable {cap rho : ℝ} {locus locus' : Set (V 3)}

theorem stage_map (hc : 0.14 ≤ cap) :
    R.map z ∈ Sector.stage (R.r cap) ↔ z ∈ Sector.stage cap :=
  and_congr (R.map_eq_zero.not) (R.lat_map_le hc)

section Stage
variable [ChangeAPI] {R : Rechart} {b : Fabric} (h : R.Rel b g)
include h

theorem Rel.stage_through (hc : 0.14 ≤ cap) :
    Through (met b) (Sector.stage cap) s e t ↔
    Through (met g) (Sector.stage (R.r cap)) s (R.phase s e) t := by
  constructor
  · exact h.through inter_subset_left (fun _ => (R.stage_map hc).mpr)
  · intro ht
    have hz : tx s e.1 ≠ 0 := by
      have hh := ht.start
      rw [tx_phase, stage_map _ hc] at hh
      exact hh.1
    have hm : MapsTo R.symm.map (Sector.stage (R.r cap)) (Sector.stage cap) :=
      fun _ hv => (R.stage_map hc).mp (by rwa [map_symm_map])
    have ht' := h.symm.through inter_subset_left hm ht
    rwa [R.symm_phase_phase hz] at ht'

theorem Rel.exit (hc : 0.14 ≤ cap) (he : Sector.Exit g (R.r cap) s (R.phase s e)) :
    Sector.Exit b cap s e := by
  obtain ⟨t,ht,hp,hl⟩ := he
  have hp' := (h.stage_through hc).mpr hp
  rw [h.tx_ray (hp'.mono inter_subset_left)] at hl
  exact ⟨t, ht, hp', le_antisymm ((R.lat_map_le hc).mp hl.le) ((R.le_lat_map hc).mp hl.ge)⟩

end Stage

theorem zone_map (hm : MapsTo R.space locus locus') :
    MapsTo R.map (Sector.zone locus) (Sector.zone locus') := by
  intro z hz
  refine ⟨R.map_mem_domI.mpr hz.1, ?_⟩
  change sp (toI (R.map z)) ∈ locus'
  have he (w) : sp (toI w) = sp (toE w) := by rw [toE, World.sp_switch]
  rw [he, R.toE_map hz.1, sp_onE, ← he]
  exact hm hz.2

open World in
theorem tube_germ (hr : rho ≤ 0.14) (hz : z ∈ Sector.tube rho) :
    R.map =ᶠ[𝓝 z] id := by
  have hh : rad (sp (toI z)) < 0.145 :=
    lt_of_le_of_lt (le_trans hz.2 hr) (by norm_num)
  have hhalf : radiusAt (1/2) ≤ 0.145 := radiusAt_half.le.trans (by norm_num)
  apply R.germ_map_left (domI_subset_X hz.1)
  rw [← ofI_toI hz.1]
  exact lt_of_not_ge ((le_lat_ofI hhalf).not.mpr hh.not_ge)

theorem tube_map (hr : rho ≤ 0.14) : MapsTo R.map (Sector.tube rho) (Sector.tube rho) := by
  intro z hz
  rwa [(R.tube_germ hr hz).self_of_nhds]

theorem round (hr : rho ≤ 0.14) (hg : Sector.Round rho g) :
    Sector.Round rho (R.fabric g) := by
  intro z hz
  rw [met, R.fabric_id g (R.tube_germ hr hz)]
  exact hg z hz

theorem cone [ChangeAPI] {ok : Sector.Rule} (hg : Good g) (hc : IsCd 2 g)
    (hr : rho ≤ 0.14) (hb : 0.14 ≤ cap) (hm : MapsTo R.space locus locus')
    (ho : Sector.Cone rho ok locus' (R.r cap) g) :
    Sector.Cone rho ok locus cap (R.fabric g) := by
  have h := R.rel hg hc
  have hp {q e} (he : Sector.Allowed rho ok q e) : R.phase q e = e :=
    R.phase_id (R.tube_germ hr he.mem)
  have ha {q e} (he : Sector.Allowed rho ok q e) :
      Sector.Allowed rho ok q (R.phase q e) := by rwa [hp he]
  constructor
  · intro q e he
    exact h.exit hb (ho.exit (ha he))
  · intro q e he t hl ht
    exact h.lens (ht.mono inter_subset_left) (ho.lens (ha he) hl ((h.stage_through hb).mp ht))
  · intro q e he t hl ht hm'
    apply ho.avoids (ha he) hl ((h.stage_through hb).mp ht)
    rw [h.tx_ray (ht.mono inter_subset_left)]
    exact R.zone_map hm hm'
  · intro q e e' he he' hs t hl ht ht' hx
    rw [← hp he, ← hp he']
    refine ho.inj (ha he) (ha he') (by rw [hp he, hp he', hs]) hl
      ((h.stage_through hb).mp ht) ((h.stage_through hb).mp ht') ?_
    rw [h.ray_phase (ht.mono inter_subset_left), h.ray_phase (ht'.mono inter_subset_left)]
    simp only [phase, hx]

/-! ## Pin probes -/

section Probe
variable {h : Sheet} {f : Met} {q : ℝ}

theorem phase_nonpos (ht : s ≤ 0) (hz : tx s e.1 ≠ 0) : R.phase s e = e := by
  apply R.phase_id
  refine R.germ_map_left hz (lt_of_le_of_lt (not_lt.mp ?_) (cut_pos _))
  intro h
  have := pos_of_lat_pos h
  rw [tx_zero] at this
  exact this.not_ge ht

private theorem label_rescale (h : Sheet) (f : Met) {a : ℝ} (ha : 0 < a) :
    h.label f s (rescale a e) = h.label f s e := by
  rw [Sheet.label, Sheet.label]
  refine congrArg _ (funext fun t => ?_)
  rw [Sheet.project, Sheet.project, pRay_rescale ha]

private theorem enter_rescale (g : Fabric) (s q : ℝ) (e : Phase) {a : ℝ} (ha : 0 < a) :
    Sector.enter g s q (rescale a e) = rescale a (Sector.enter g s q e) := by
  rw [Sector.enter, Sector.enter, ray_rescale ha]
  exact Prod.ext rfl (smul_comm _ _ _)

variable [ChangeAPI]

theorem Rel.enter {R : Rechart} {b : Fabric} (hb : R.Rel b g)
    (ht : Through (met b) X q e (Sector.slice s)) :
    Sector.enter g s q (R.phase q e) = Sector.enter b s q e := by
  rw [Sector.enter, Sector.enter, hb.ray_phase ht, R.phase_nonpos _ ht.finish]
  exact neg_nonpos.mpr (Real.exp_pos _).le

theorem Rel.probe {R : Rechart} {b : Fabric} (hb : R.Rel b g)
    (hr : rho ≤ 0.14) (hc : 0.14 ≤ cap)
    (hp : Sector.Probe rho (R.r cap) g h f s q (R.phase q e)) :
    Sector.Probe rho cap b h f s q e := by
  have ht := (hb.stage_through hc).mpr hp.through
  have ht' := ht.mono inter_subset_left
  refine ⟨hb.exit hc hp.exit, ?_, ?_, hp.past, ht, ?_, ?_⟩
  · intro t hl hu
    exact hb.lens (hu.mono inter_subset_left) (hp.lens hl ((hb.stage_through hc).mp hu))
  · intro t hu hz
    apply hp.avoids ((hb.stage_through hc).mp hu)
    rw [hb.tx_ray (hu.mono inter_subset_left)]
    exact R.tube_map hr hz
  · rw [← hb.enter ht']
    exact hp.small
  · have ho : Rank (h.label f s ∘ Sector.enter g s q) (R.phase q e) := hp.rank
    have hk := R.rank_phase ht'.start ho (fun _ ha => by
      simp only [Function.comp_apply, enter_rescale _ _ _ _ ha, label_rescale _ _ ha])
    change Rank (h.label f s ∘ Sector.enter b s q) e
    exact hk.congr ((ray_nbhd ht').mono fun _ hu => congrArg (h.label f s) (hb.enter hu))

theorem pin (hg : Good g) (hc : IsCd 2 g)
    (hr : rho ≤ 0.14) (hb : 0.14 ≤ cap) (hm : MapsTo R.space locus locus')
    (hp : Sector.Pin rho locus' (R.r cap) g h f) :
    Sector.Pin rho locus cap (R.fabric g) h f := by
  intro z hz
  obtain ⟨s,p,hp⟩ := hp (R.map z) (R.zone_map hm hz)
  rw [map_time] at hp
  refine ⟨s, R.symm.momentum (R.map z) p, (R.rel hg hc).probe hr hb ?_⟩
  have he := R.symm.symm_momentum_momentum (R.map_ne_zero (domI_subset_X hz.1)) p
  rw [symm_symm, symm_map_map] at he
  simpa only [phase, tx_sp, he] using hp

end Probe

/-! ## Damping -/

open Damping World

theorem disk_coreD : MapsTo R.disk coreD coreD := by
  intro u hu
  rw [disk]
  by_cases hz : u = 0
  · rw [ofDisk_eq_zero.mpr hz, space_zero, toDisk_eq_zero.mpr rfl, ← hz]
    exact hu
  have hp : (0:ℝ) < 0.115 := by norm_num
  have h := R.strictMono_r.monotone ((le_ofDisk hz hp).mpr hu)
  rw [R.r_left (by norm_num : (0.115:ℝ) ≤ 0.145)] at h
  change rad (toDisk _) ≤ diskRadius 0.115
  rw [rad_toDisk, rad_space]
  exact diskRadius_strictAntiOn.antitoneOn hp (hp.trans_le h) h

private theorem regular_d (hb : Cyl.Base g) (hc : IsCd 2 g) (hz : sp z ∈ coreD) :
    Regular (gd g) z := by
  refine ⟨contDiffAt_back (by decide) (hc.contDiffAt (place_ne _ _)), ?_⟩
  have he : diskRadius 0.115 < diskRadius 0.112 :=
    diskRadius_strictAntiOn (by norm_num [mem_Ioi]) (by norm_num [mem_Ioi]) (by norm_num)
  have h : rad (sp z) < diskRadius 0.112 := lt_of_le_of_lt hz he
  exact ((continuous_rad.comp continuous_sp).continuousAt.eventually (ge_mem_nhds h)).mono
    fun _ => hb.sliced_d

variable [Damping.TransferAPI] {ν : ℝ}

theorem calm_i (hg : Calm ν (gi g) coreI) :
    Calm ν (gi (R.fabric g)) coreI := by
  refine hg.congr fun z hz => ?_
  have h : rad (sp z) < 0.145 := lt_of_le_of_lt hz (by norm_num)
  exact ((continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds h)).mono
    fun _ => R.gi_fabric g

theorem calm_d (hb : Cyl.Base g) (hb' : Cyl.Base (R.fabric g)) (hc : IsCd 2 g)
    (hg : Calm ν (gd g) coreD) :
    Calm ν (gd (R.fabric g)) coreD := by
  refine hg.spatial R.disk R.symm.disk (R.cd_disk.of_le (by decide))
    (R.symm.cd_disk.of_le (by decide)) R.symm_disk_disk R.disk_coreD
    isCompact_coreD fun z hz => ?_
  have hz' : sp (R.onD z) ∈ coreD := by rw [sp_onD]; exact R.disk_coreD hz
  exact ⟨regular_d hb' (R.isCd hc (by decide)) hz, regular_d hb hc hz',
    .of_forall (R.gd_fabric_apply g)⟩

theorem gentle {k : ℕ} (hg : Gentle k g) (hc : IsCd 2 g) (hb : Cyl.Base (R.fabric g)) :
    Gentle k (R.fabric g) :=
  ⟨hb, R.calm_i hg.i, R.calm_d hg.base hb hc hg.d⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart
