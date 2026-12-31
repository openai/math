module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateAuxiliaryRamp

/-!
# Basin geometry

Proofs for `BasinAPI` (except local attraction, which will use the wedge
estimate). The basin of the gentle sheet, its extension to all inward
rays in an arena by compactness, and the uniform causal lifetime bound
on the side away from the sheet. Also basic tools and shifts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open Bichar _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {h : Sheet} {g : Met} {P σ ξ r R : ℝ}

/-! ## Rates -/

lemma tame_weight (h : Sheet) (g : Met) (σ c : ℝ) : h.Tame g (weight σ c) := by
  have : weight σ c = exponential (c*σ) := by
    funext s x t
    exact congrArg Real.exp (mul_assoc ..).symm
  rw [this]
  exact tame_exponential _

lemma weight_zero (σ : ℝ) : weight σ 0 = 1 := by
  funext s x t
  simp [weight]

lemma weight_add (σ c d : ℝ) : weight σ (c+d) = weight σ c * weight σ d := by
  funext s x t
  simp [weight, add_mul, Real.exp_add]

lemma weight_weaken {c d : ℝ} {f : Score} (hf : Decay σ (weight σ c * f)) (hd : d ≤ c) :
    Decay σ (weight σ d * f) := by
  rw [← sub_add_cancel d c, weight_add, mul_assoc]
  intro ε hε
  obtain ⟨T, hT, hm⟩ := hf.pos hε
  refine ⟨T, fun s x t hx ht => ?_⟩
  have hw : weight σ (d-c) s x t ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) (hT.le.trans ht))
  exact (mul_le_mul_of_nonneg_left (hm s x t hx ht) (Real.exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right hw hε.le).trans (one_mul _).le)

lemma weight_product (H : h.Gentle g σ ξ) {d : ℝ} (hd : d ≤ 0.89*ξ) :
    Decay σ (weight σ d * (h.m g * h.a g)) := by
  apply weight_weaken (c := 0.9*ξ + -0.001*ξ) _ (by linarith only [hd, H.pos])
  rw [weight_add, mul_mul_mul_comm]
  exact H.m_hi.mul H.slow_a fun _ _ _ _ =>
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

lemma strict_of_gentle (H : h.Gentle g σ ξ) : h.Strict g σ 1 := by
  rintro (_ | _ | i) hi
  · rw [pow_zero, mul_one]
    have hf := weight_weaken (d := 0) H.m_hi (by linarith only [H.pos])
    rwa [weight_zero, one_mul] at hf
  · rw [pow_one]
    have hf := weight_product (d := 0) H (by linarith only [H.pos])
    rwa [weight_zero, one_mul] at hf
  · exact ((Nat.not_succ_le_zero i) (Nat.le_of_succ_le_succ hi)).elim

lemma gentle_normal_decay [QuotientAPI] (H : h.Gentle g σ ξ) (hσ : σ = -1 ∨ σ = 1)
    (hv : h.Valid g) (hp : h.Periodic g P) :
    Decay σ (weight σ (0.89*ξ) * fun s x t => ‖h.normal g s x t‖) := by
  rw [mul_comm]
  have hw := tame_weight h g σ (0.89*ξ)
  apply decay_normal hv hp (by rcases hσ with rfl|rfl <;> simp) hw.toFactor hw.short
  · rw [mul_comm]
    exact weight_weaken H.m_hi (by linarith only [H.pos])
  · rw [mul_comm]
    exact weight_product H le_rfl

/-! ## Time shifts -/

section Shifts

lemma step_shift (h : Sheet) (g : Met) (a s : ℝ) (x : V 3) (t : ℝ) :
    (h.shift a).step (Bichar.shift a g) s x t = h.step g (s+a) x (t+a) := by
  rw [step, pRay_shift, shift_phase]; rfl

lemma defect_shift (h : Sheet) (a s : ℝ) :
    (h.shift a).defect s = h.defect (s+a) := rfl

lemma shift_gentle (H : h.Gentle g σ ξ) (a : ℝ) :
    (h.shift a).Gentle (Bichar.shift a g) σ ξ where
  pos := H.pos
  m_hi := H.m_hi.shift a (by
    simp only [Pi.mul_apply, weight, m, mult_shift, shift_phase, add_sub_add_right_eq_sub,
      implies_true])
  m_lo := H.m_lo.shift a (by
    simp only [Pi.mul_apply, Pi.inv_apply, weight, m, mult_shift, shift_phase,
      add_sub_add_right_eq_sub, implies_true])
  slow_a := H.slow_a.shift a (by
    simp only [Pi.mul_apply, weight, Sheet.a, b, jac, step_shift, add_sub_add_right_eq_sub,
      implies_true])
  slow_b := H.slow_b.shift a (by
    simp only [Pi.mul_apply, weight, b, jac, step_shift, add_sub_add_right_eq_sub,
      implies_true])

lemma sp_shift (a : ℝ) (z : V 4) : sp (z + tx a 0) = sp z := by
  rw [sp_add, sp_tx, add_zero]

lemma shell_shift (r R a : ℝ) (z : V 4) : z ∈ shell r R ↔ z + tx a 0 ∈ shell r R :=
  (congrArg (fun x => rad x ∈ Icc r R) (sp_shift a z)).symm.to_iff

lemma radialAt_shift (a : ℝ) (z : V 4) :
    RadialAt (Bichar.shift a g) z ↔ RadialAt g (z + tx a 0) := by
  have he : grad (fun y => rad (sp y)) (z + tx a 0) = grad (fun y => rad (sp y)) z := by
    funext i
    unfold grad pd
    rw [← fderiv_comp_add_right]
    have he' : (fun x : V 4 => rad (sp (x + tx a 0))) = (fun y => rad (sp y)) :=
      funext fun x => congrArg rad (sp_shift a x)
    rw [he']
  unfold RadialAt
  rw [he]
  rfl

lemma setup_shift (hs : Setup g r R) (a : ℝ) : Setup (Bichar.shift a g) r R where
  inner_nonneg := hs.inner_nonneg
  lt := hs.lt
  reg z hz := (regular_shift a).mpr (hs.regular _ ((shell_shift r R a z).mp hz.2))
  inflow hr z _ he := (radialAt_shift a z).mpr (hs.inner hr _ (by rw [sp_shift, he]))
  outflow z _ he := (radialAt_shift a z).mpr (hs.outer _ (by rw [sp_shift, he]))

lemma cd_shift {k : ℕ∞ω} {a : ℝ} {z : V 4} (hc : ContDiffAt ℝ k g (z + tx a 0)) :
    ContDiffAt ℝ k (Bichar.shift a g) z :=
  hc.comp z (contDiffAt_id.add contDiffAt_const)

lemma shift_setting [RayAPI] (H : h.Setting g P r R) (a : ℝ) :
    (h.shift a).Setting (Bichar.shift a g) P r R where
  valid := H.valid.shift a
  periodic := H.periodic.shift a
  facing _ _ := H.facing _ _
  inside _ _ := H.inside _ _
  setup := setup_shift H.setup a
  cd z hz := cd_shift (H.cd _ ((shell_shift r R a z).mp hz))

lemma shift_labeling [RayAPI] (H : h.Labeling g P ξ) (a : ℝ) :
    (h.shift a).Labeling (Bichar.shift a g) P ξ where
  valid := H.valid.shift a
  periodic := H.periodic.shift a
  gentle := shift_gentle H.gentle a
  cd s x := cd_shift (by rw [shift_pt]; exact H.cd _ _)

lemma shift_only {K} (H : h.Only g K) (a : ℝ) :
    (h.shift a).Only (Bichar.shift a g) ((· + tx a 0) ⁻¹' K) := by
  intro s e ht
  apply H (s+a) e
  exact (Equiv.addRight a).forall_congr_right.mp fun t =>
    (through_shift a (fun _ => Iff.rfl)).mp (ht t)

lemma shift_arena [RayAPI] (H : h.Arena g P R ξ) (a : ℝ) :
    (h.shift a).Arena (Bichar.shift a g) P R ξ :=
  ⟨shift_setting H.setting a, shift_gentle H.gentle a,
    (shift_only H.only a).mono (fun z hz => (shell_shift 0 R a z).mp hz)⟩

variable (h g)

lemma shift_approaches (a s : ℝ) (e : Phase) :
    (h.shift a).Approaches (Bichar.shift a g) s e ↔ h.Approaches g (s+a) e := by
  have hl : (∀ t ≤ s, Lives (Bichar.shift a g) s e t) ↔
      (∀ t ≤ s + a, Lives g (s+a) e t) :=
    (Equiv.addRight a).forall_congr fun _ =>
      imp_congr (add_le_add_iff_right a).symm (lives_shift a)
  have hd : Tendsto
      (fun t => (h.shift a).defect t (pRay (Bichar.shift a g) s e t)) atBot (𝓝 0) ↔
      Tendsto (fun t => h.defect t (pRay g (s+a) e t)) atBot (𝓝 0) := by
    simp only [defect_shift, pRay_shift]
    conv_rhs => rw [← (OrderIso.addRight a).map_atBot, tendsto_map'_iff]
    rfl
  exact ⟨fun H => ⟨hl.mp H.lives, hd.mp H.defect⟩, fun H => ⟨hl.mpr H.lives, hd.mpr H.defect⟩⟩

lemma shift_project (a s : ℝ) (e : Phase) (t : ℝ) :
    (h.shift a).project (Bichar.shift a g) s e t = h.project g (s+a) e (t+a) := by
  rw [project, pRay_shift, step_shift]; rfl

lemma shift_label (a s : ℝ) (e : Phase) :
    (h.shift a).label (Bichar.shift a g) s e = h.label g (s+a) e := by
  unfold label limUnder
  conv_rhs => rw [← (OrderIso.addRight a).map_atBot, map_map]
  rw [funext (shift_project h g a s e)]
  rfl

lemma shift_rank (a s : ℝ) (e : Phase) :
    (h.shift a).SkyRank (Bichar.shift a g) s e ↔ h.SkyRank g (s+a) e := by
  unfold SkyRank
  rw [funext (shift_label h g a s)]

lemma shift_lens (a s : ℝ) (e : Phase) (t : ℝ) :
    Lens (Bichar.shift a g) s e t ↔ Lens g (s+a) e (t+a) := by
  simp only [Lens, phaseD, ray_shift]

lemma through_shift_shell (a s : ℝ) (e : Phase) (t : ℝ) :
    Through (Bichar.shift a g) (shell r R) s e t ↔ Through g (shell r R) (s+a) e (t+a) :=
  through_shift a (shell_shift _ _ a)

attribute [mk_iff vertex_iff] Vertex
attribute [mk_iff incidence_iff] Incidence

lemma shift_vertex (a R : ℝ) (z : V 4) :
    (h.shift a).Vertex (Bichar.shift a g) R z ↔ h.Vertex g R (z + tx a 0) := by
  rw [vertex_iff, vertex_iff, sp_shift]
  simp only [shift_gap, shift_rank, through_shift_shell, shift_lens, ray_shift, pRay_shift,
    tx_shift, Pi.add_apply, tx_zero]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr ?_ (and_congr ?_ ?_))))
  all_goals
    refine forall_congr' fun _ => imp_congr_right fun _ => (Equiv.addRight a).forall_congr ?_
  · exact fun _ => imp_congr ((add_left_inj a).not).symm Iff.rfl
  · exact fun _ => imp_congr ((add_left_inj a).not).symm Iff.rfl
  · exact fun _ => Iff.rfl

lemma shift_rail (a R : ℝ) (x : V 3) :
    (h.shift a).Rail (Bichar.shift a g) R x ↔ h.Rail g R x :=
  (Equiv.addRight a).forall_congr fun _ => by rw [shift_vertex, tx_shift]; rfl

lemma shift_incidence (a R d : ℝ) (z : V 4) (p : V 3) (y : V 4) :
    Incidence (Bichar.shift a g) R d z p y ↔ Incidence g R d (z + tx a 0) p (y + tx a 0) := by
  rw [incidence_iff, incidence_iff, sp_shift, sp_shift, through_shift_shell, ray_shift,
      Pi.add_apply, Pi.add_apply, tx_zero, add_sub_add_right_eq_sub]

end Shifts

/-! ## Gap barriers -/

variable {z y : V 4}

lemma zero_gap_pt (hz : h.gap z = 0) :
    h.pt (z 0) (angle (sp z)) = z := by
  rw [pt_eq _ _ (rad_angle _)]
  exact RadGraph.proj_eq hz

lemma sheet_regular_zero (hv : h.Valid g) (hz : h.gap z = 0) :
    Regular g z :=
  zero_gap_pt hz ▸ (hv.lives (z 0) (angle (sp z)) (z 0)).start.1

lemma regular_near {H : RadGraph} (hg : ∀ z, H.gap z = 0 → Regular g z) :
    H.RegularNear g univ :=
  fun z _ hz => ⟨(hg z hz).cd.of_le (by decide), (hg z hz).sliced_near⟩

lemma conormal_zero (hv : h.Valid g) (hz : h.gap z = 0) (v : V 4) :
    wav (g z) (h.p (z 0) (angle (sp z))) ⬝ᵥ v =
      h.facing (z 0) (angle (sp z)) * fderiv ℝ h.gap z v := by
  have hc := hv.conormal (z 0) (angle (sp z)) v
  change wav (g (h.pt _ _)) _ ⬝ᵥ v = _ at hc
  rw [zero_gap_pt hz] at hc
  exact hc

lemma sheet_outflow (hv : h.Valid g) (hf : ∀ s x, 0 < h.facing s x) :
    h.radGraph.Outflow g univ := by
  intro z _ hz v hc
  have hs := (sheet_regular_zero hv hz).sliced
  refine nonneg_of_mul_nonneg_right ?_ (hf (z 0) (angle (sp z)))
  rw [← conormal_zero hv hz v]
  exact (wav_spec hs (hv.p_ne _ _)).mono hs v hc

lemma gap_barrier [Graph.BarrierAPI] (hv : h.Valid g) (hf : ∀ s x, 0 < h.facing s x)
    {U} (hc : (Lor.ofSlice g).Causal U z y) :
    (h.gap y < 0 → h.gap z < 0) ∧ (h.gap y ≤ 0 → h.gap z ≤ 0) :=
  (sheet_outflow hv hf).causal_gap hv.radGraph_reg
    (regular_near fun _ => sheet_regular_zero hv) (fun _ _ => trivial) hc

lemma radius_barrier [Graph.BarrierAPI] (H : Setup g r R)
    {U} (hc : (Lor.ofSlice g).Causal U z y) :
    (rad (sp y) < R → rad (sp z) < R) ∧ (rad (sp y) ≤ R → rad (sp z) ≤ R) := by
  have hr : 0 < R := H.inner_nonneg.trans_lt H.lt
  have hg : (RadGraph.const R).RegularNear g univ :=
    regular_near fun w hw =>
      H.regular w (by
        have he := sub_eq_zero.mp hw
        exact ⟨H.lt.le.trans he.ge, he.le⟩)
  simpa only [RadGraph.gap_const, sub_neg, sub_nonpos] using
    (RadGraph.outflow_const H.outer).causal_gap (RadGraph.reg_const hr) hg
      (fun _ _ => trivial) hc

variable {s t u : ℝ} {e : Phase}

/-- Projection of a ray. -/
def loc (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : V 4 :=
  tx t (ray g s e t).1

@[simp] lemma loc_zero (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : loc g s e t 0 = t := rfl
@[simp] lemma sp_loc (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    sp (loc g s e t) = (ray g s e t).1 := sp_tx ..

@[simp] lemma loc_self (g : Met) (s : ℝ) (e : Phase) : loc g s e s = tx s e.1 := by
  simp [loc]

lemma loc_deriv (hl : Lives g s e t) :
    HasDerivAt (loc g s e) (tang (g (loc g s e t)) (ray g s e t).2) t :=
  hl.base_deriv

section RayCausal

variable [Lor.PathTheory] {U : Set (V 4)}

lemma ray_future (ht : Through g U s e t) (hle : s ≤ t) :
    (Lor.ofSlice g).Causal U (tx s e.1) (loc g s e t) := by
  rw [← loc_self g s e]
  have sub : Icc s t ⊆ uIcc s t := fun _ hw => mem_uIcc_of_le hw.1 hw.2
  have hl (w) (hw : w ∈ Icc s t) := ht.lives.sub (sub hw)
  refine Lor.CausalOn.causal (p := loc g s e) (.of_deriv (fun w hw =>
    (loc_deriv (hl w hw)).differentiableAt) ?_) hle (fun w hw => ht.mem w (sub hw))
  intro w hw
  rw [(loc_deriv (hl w hw)).deriv]
  have hf := (hl w hw).finish
  exact tang_causal hf.1.sliced hf.2

lemma ray_between (ht : Through g U s e t) (hu : Through g U s e u) (hle : t ≤ u) :
    (Lor.ofSlice g).Causal U (loc g s e t) (loc g s e u) := by
  have hc := ray_future (ht.changeStart hu) hle
  rwa [loc, ht.lives.comp hu.lives] at hc

lemma ray_past (ht : Through g U s e t) (hle : t ≤ s) :
    (Lor.ofSlice g).Causal U (loc g s e t) (tx s e.1) :=
  loc_self g s e ▸ ray_between ht (ht.sub left_mem_uIcc) hle

end RayCausal

/-! ## Cylinder with spacelike rim -/

lemma closed_shell (r R : ℝ) : IsClosed (shell r R) :=
  isClosed_Icc.preimage (continuous_rad.comp continuous_sp)

lemma compact_tube (r R : ℝ) {I : Set ℝ} (hI : IsCompact I) :
    IsCompact (tube r R I) := by
  refine IsCompact.of_isClosed_subset
    ((hI.prod (isCompact_rad_le R)).image (txCLE 3).continuous) ?_ ?_
  · exact (hI.isClosed.preimage (continuous_apply 0)).inter (closed_shell r R)
  · exact fun z hz => ⟨(txCLE 3).symm z, ⟨hz.1, hz.2.2⟩, (txCLE 3).apply_symm_apply z⟩

lemma mem_disk : z ∈ shell 0 R ↔ rad (sp z) ≤ R :=
  ⟨fun h => h.2, fun h => ⟨rad_nonneg _, h⟩⟩

lemma tx_mem_disk {x : V 3} : tx s x ∈ shell 0 R ↔ rad x ≤ R := by
  rw [mem_disk, sp_tx]

lemma interior_disk (hz : rad (sp z) < R) : z ∈ interior (shell 0 R) :=
  mem_interior_iff_mem_nhds.mpr <|
    ((continuous_rad.comp continuous_sp).continuousAt.eventually
      (ge_mem_nhds hz)).mono fun _ hw => mem_disk.mpr hw

lemma disk_from_endpoint [Graph.BarrierAPI] [Lor.PathTheory] (H : Setup g 0 R)
    (ht : Lives g s e t) (hle : s ≤ t) (he : loc g s e t ∈ shell 0 R) :
    Through g (shell 0 R) s e t := by
  refine ⟨ht, fun u hu => ?_⟩
  have hf := through_univ.mpr ht
  have hc := ray_between (hf.sub hu) hf (show u ≤ t by
    rw [uIcc_of_le hle] at hu
    exact hu.2)
  exact mem_disk.mpr ((radius_barrier H hc).2 he.2)

lemma disk_past [Graph.BarrierAPI] [Lor.PathTheory] (H : Setup g 0 R)
    (hr : rad e.1 ≤ R) (hp : e.2 ≠ 0) (ht : t ≤ s) :
    Through g (shell 0 R) s e t := by
  have hx : tx s e.1 ∈ shell 0 R := tx_mem_disk.mpr hr
  have hb (u : ℝ) (hu : u ∈ Icc t s) (hf : Through g univ s e u) :
      loc g s e u ∈ tube 0 R (Icc t s) :=
    ⟨hu, mem_disk.mpr ((radius_barrier H (ray_past hf hu.2)).2 hx.2)⟩
  have ht' := trap_compact (compact_tube 0 R isCompact_Icc)
    (fun z hz => H.regular z hz.2) isOpen_univ (subset_univ _) isPreconnected_Icc
    (right_mem_Icc.mpr ht) (left_mem_Icc.mpr ht) ⟨H.regular _ hx, hp⟩ trivial hb
  exact ⟨ht'.lives, fun u hu =>
    (hb u (by rwa [uIcc_of_ge ht] at hu) (ht'.sub hu)).2⟩

lemma arena_past [Graph.BarrierAPI] [Lor.PathTheory] (H : h.Arena g P R ξ)
    (hr : rad e.1 ≤ R) (hp : e.2 ≠ 0) : ∀ t ≤ s, Through g (shell 0 R) s e t :=
  fun _ ht => disk_past H.setting.setup hr hp ht

lemma disk_exit (H : Setup g 0 R)
    (hr : rad e.1 ≤ R) (hp : e.2 ≠ 0)
    (ht : ∃ t ≥ s, ¬ Through g (shell 0 R) s e t) :
    ∃ T ≥ s, Through g (shell 0 R) s e T ∧ rad (ray g s e T).1 = R ∧
      ∀ u > T, ¬ Through g (shell 0 R) s e u := by
  obtain ⟨t, hst, ht⟩ := ht
  let K := tube 0 R (Icc s t)
  have hc : IsCompact K := compact_tube 0 R isCompact_Icc
  have hg (z) (hz : z ∈ K) := H.regular z hz.2
  have hx : tx s e.1 ∈ K := ⟨⟨le_rfl, hst⟩, tx_mem_disk.mpr hr⟩
  have hs : Through g K s e s := through_refl ⟨hg _ hx, hp⟩ hx
  obtain ⟨T, hTK, hTm⟩ := (isCompact_through_locus hc hg).exists_isMaxOn
    ⟨s, hs⟩ continuousOn_id
  have hsT : s ≤ T := hTm hs
  have hT := Through.mono hTK (show K ⊆ shell 0 R from fun _ h => h.2)
  have hmax (u) (hu : T < u) (hw : Through g (shell 0 R) s e u) : False := by
    have hut : u < t := lt_of_not_ge fun h => ht (hw.sub (mem_uIcc_of_le hst h))
    apply hu.not_ge
    apply hTm
    refine ⟨hw.lives, fun w hw' => ⟨?_, hw.mem w hw'⟩⟩
    rw [uIcc_of_le (hsT.trans hu.le)] at hw'
    exact ⟨hw'.1, hw'.2.trans hut.le⟩
  refine ⟨T, hsT, hT, le_antisymm (tx_mem_disk.mp hT.finish) (le_of_not_gt fun hlt => ?_), hmax⟩
  have he := hT.extend (interior_disk (by rwa [sp_tx]))
  obtain ⟨u, hu, hw⟩ := ((frequently_gt_nhds T).and_eventually he).exists
  exact hmax u hu hw

lemma escape [Graph.BarrierAPI] [Lor.PathTheory] (H : h.Arena g P R ξ)
    (hr : rad e.1 ≤ R) (hp : e.2 ≠ 0) (ho : h.defect s (normed e) ≠ 0) :
    ∃ T ≥ s, Through g (shell 0 R) s e T ∧ rad (ray g s e T).1 = R ∧
      ∀ t > T, ¬ Through g (shell 0 R) s e t := by
  apply disk_exit H.setting.setup hr hp
  by_contra! ht
  apply ho
  apply H.only
  intro t
  exact (le_total t s).elim (arena_past H hr hp t) (ht t)

/-! ## Crossing the horizon -/

lemma wav_tang_pos {G : Mat 4 4} {p q : V 3} (hg : Sliced G)
    (hp : p ≠ 0) (hq : q ≠ 0) (hne : dir p ≠ dir q) :
    0 < wav G p ⬝ᵥ tang G q := by
  refine ((wav_spec hg hp).mono hg _ (tang_causal hg hq)).lt_of_ne' fun he => hne ?_
  rw [wav_dot hg hp] at he
  have hn : tang G p ≠ 0 := fun hh => one_ne_zero (congrFun hh 0)
  obtain ⟨b, hb⟩ := hg.collinear (tang_null hg hp).le hn (tang_null hg hq).le
    ((mul_eq_zero.mp he).resolve_left (aff_neg hg hp).ne)
  have h₁ : 1 = b := (show 1 = b * 1 from congrFun hb 0).trans (mul_one _)
  rw [← h₁, one_smul] at hb
  exact (vel_eq_iff hg hp hq).mp (by rw [← sp_tang, ← sp_tang, hb])

lemma defect_ne_later (hv : h.Valid g) (ho : h.defect s (normed e) ≠ 0)
    (ht : Lives g s e t) : h.defect t (pRay g s e t) ≠ 0 := by
  intro hd
  apply ho
  rw [← ht.p_back, (hv.defect_eq_zero ..).mp hd, hv.invariant, hv.defect_phase]

lemma gap_defect (h : Sheet) (s : ℝ) (e : Phase) :
    h.gap (tx s e.1) = (h.defect s (normed e)).1 := RadGraph.gap_tx ..

lemma of_gap_ne (hx : h.gap (tx s e.1) ≠ 0) : h.defect s (normed e) ≠ 0 := by
  intro hd
  apply hx
  rw [gap_defect, hd]
  rfl

lemma gap_transverse (hv : h.Valid g) (hf : ∀ s x, 0 < h.facing s x)
    (ho : h.defect s (normed e) ≠ 0) (ht : Lives g s e t)
    (hz : h.gap (loc g s e t) = 0) :
    0 < deriv (h.gap ∘ loc g s e) t := by
  have hd := hv.radGraph_reg.cd_gap_zero trivial hz
  rw [((hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (loc_deriv ht)).deriv]
  let z := loc g s e t
  refine pos_of_mul_pos_right ?_ (hf (z 0) (angle (sp z))).le
  rw [← conormal_zero hv hz]
  apply wav_tang_pos ht.finish.1.sliced (hv.p_ne _ _) ht.finish.2
  intro he
  apply defect_ne_later hv ho ht
  apply (hv.defect_eq_zero ..).mpr
  have hm := congrArg sp (zero_gap_pt hz)
  rw [sp_pt, loc_zero, sp_loc] at hm
  refine Prod.ext hm.symm ?_
  rw [dir_eq (hv.unit ..), loc_zero, sp_loc] at he
  exact he.symm

section StrictGap

variable [Graph.BarrierAPI] [Lor.PathTheory]

lemma loc_barrier (hv : h.Valid g) (hf : ∀ s x, 0 < h.facing s x)
    (ht : Lives g s e t) (hu : Lives g s e u) (htu : t ≤ u) :
    (h.gap (loc g s e u) < 0 → h.gap (loc g s e t) < 0) ∧
      (h.gap (loc g s e u) ≤ 0 → h.gap (loc g s e t) ≤ 0) :=
  gap_barrier hv hf (ray_between (through_univ.mpr ht) (through_univ.mpr hu) htu)

lemma strict_barrier (hv : h.Valid g) (hf : ∀ s x, 0 < h.facing s x)
    (ho : h.defect s (normed e) ≠ 0)
    (ht : Lives g s e t) (hu : Lives g s e u) (htu : t < u)
    (hx : h.gap (loc g s e u) ≤ 0) :
    h.gap (loc g s e t) < 0 := by
  by_contra! hng
  have hw {v} (hvu : v ∈ Ioo t u) : Lives g s e v :=
    ht.trans ((ht.changeStart hu).sub (mem_uIcc_of_le hvu.1.le hvu.2.le))
  have he {v} (hvu : v ∈ Ioo t u) : h.gap (loc g s e v) = 0 :=
    le_antisymm ((loc_barrier hv hf (hw hvu) hu hvu.2.le).2 hx)
      (le_of_not_gt fun h => hng.not_gt ((loc_barrier hv hf ht (hw hvu) hvu.1.le).1 h))
  obtain ⟨v, hvu⟩ := exists_between htu
  have he' : h.gap ∘ loc g s e =ᶠ[𝓝 v] (fun _ => 0) :=
    mem_of_superset (isOpen_Ioo.mem_nhds hvu) (fun _ => he)
  have hd := gap_transverse hv hf ho (hw hvu) (he hvu)
  rw [he'.deriv_eq, deriv_const] at hd
  exact lt_irrefl _ hd

end StrictGap

lemma open_neg (hv : h.Valid g) : IsOpen {z | h.gap z < 0} :=
  isOpen_iff_mem_nhds.mpr fun _ hz => hv.radGraph_reg.eventually_neg trivial hz

lemma open_pos (hv : h.Valid g) : IsOpen {z | 0 < h.gap z} :=
  isOpen_iff_mem_nhds.mpr fun _ hz => hv.radGraph_reg.eventually_pos trivial hz

lemma closed_nonneg (hv : h.Valid g) : IsClosed {z | 0 ≤ h.gap z} := by
  simpa only [compl_ofPred, not_lt] using (open_neg hv).isClosed_compl

lemma closed_nonpos (hv : h.Valid g) : IsClosed {z | h.gap z ≤ 0} := by
  simpa only [compl_ofPred, not_lt] using (open_pos hv).isClosed_compl

lemma loc_zero_gap (hv : h.Valid g) (ht : Lives g s e t)
    (hx : h.gap (tx s e.1) ≤ 0) (hx' : 0 ≤ h.gap (loc g s e t)) :
    ∃ u ∈ uIcc s t, h.gap (loc g s e u) = 0 := by
  have hc : IsPreconnected ((loc g s e) '' uIcc s t) :=
    isPreconnected_uIcc.image _ fun _ hu =>
      (loc_deriv (ht.sub hu)).continuousAt.continuousWithinAt
  obtain ⟨_, ⟨u, hu, rfl⟩, h₁, h₂⟩ :=
    isPreconnected_closed_iff.mp hc _ _ (closed_nonpos hv) (closed_nonneg hv)
      (fun z _ => le_total (h.gap z) 0)
      ⟨_, ⟨s, left_mem_uIcc, loc_self _ _ _⟩, hx⟩
      ⟨_, ⟨t, right_mem_uIcc, rfl⟩, hx'⟩
  exact ⟨u, hu, le_antisymm h₁ h₂⟩

lemma inside_radius (H : h.Setting g P r R) (hz : h.gap z ≤ 0) : rad (sp z) < R :=
  (sub_nonpos.mp hz).trans_lt (H.inside _ _).2

section Hit

variable [Graph.BarrierAPI] [Lor.PathTheory] (H : h.Arena g P R ξ)

include H

lemma hit (hx : h.gap (tx s e.1) < 0) (he : e.2 ≠ 0) :
    let u := h.hit g R s e
    let f := h.gap ∘ loc g s e
    s < u ∧ Through g (shell 0 R) s e u ∧ f u = 0 ∧ 0 < deriv f u ∧
      ∀ t, Through g (shell 0 R) s e t → (t < u → f t < 0) ∧ (u < t → 0 < f t) := by
  intro u f
  have hv := H.setting.valid
  have hf := H.setting.facing
  have ho := of_gap_ne hx.ne
  have hu : Through g (shell 0 R) s e u ∧ f u = 0 := by
    have hr := inside_radius H.setting hx.le
    rw [sp_tx] at hr
    obtain ⟨t, _, ht, hb, _⟩ := escape H hr.le he ho
    have hb' : 0 ≤ f t := le_of_not_gt fun hn => by
      have hr' := inside_radius H.setting hn.le
      rw [sp_loc, hb] at hr'
      exact lt_irrefl _ hr'
    obtain ⟨v, hv', he'⟩ := loc_zero_gap hv ht.lives hx.le hb'
    exact Classical.epsilon_spec (p := fun v => Through g (shell 0 R) s e v ∧ f v = 0)
      ⟨v, ht.sub hv', he'⟩
  obtain ⟨hu, hu₀⟩ := hu
  refine ⟨?_, hu, hu₀, gap_transverse hv hf ho hu.lives hu₀, fun t ht => ⟨?_, ?_⟩⟩
  · exact lt_of_not_ge fun hle => hu₀.not_lt
      ((gap_barrier hv hf (ray_past hu hle)).1 hx)
  · exact fun hlt => strict_barrier hv hf ho ht.lives hu.lives hlt hu₀.le
  · exact fun hlt => lt_of_not_ge fun hn =>
      hu₀.not_lt (strict_barrier hv hf ho hu.lives ht.lives hlt hn)

lemma hit_eq (hx : h.gap (tx s e.1) < 0) (ht : Lives g s e t)
    (hz : h.gap (loc g s e t) = 0) : h.hit g R s e = t := by
  obtain ⟨_, hw, hw₀, _⟩ := hit H hx ht.start.2
  have hv := H.setting.valid
  have hf := H.setting.facing
  have ho := of_gap_ne hx.ne
  rcases lt_trichotomy (h.hit g R s e) t with hlt|hEq|hgt
  · exact (hw₀.not_lt (strict_barrier hv hf ho hw.lives ht hlt hz.le)).elim
  · exact hEq
  · exact (hz.not_lt (strict_barrier hv hf ho ht hw.lives hgt hw₀.le)).elim

end Hit

lemma deriv_inv {f : ℝ → ℝ} {y : ℝ} (hf : deriv f y ≠ 0) :
    (fderiv ℝ f y).IsInvertible := by
  let c := Units.mk0 _ hf
  rw [← toSpanSingleton_deriv]
  refine ⟨c • ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
  ext
  exact mul_comm _ _

lemma implicit_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k : ℕ∞ω} {f : E × ℝ → ℝ} {x : E} {y : ℝ}
    (hk : 1 ≤ k) (hf : ContDiffAt ℝ k f (x,y)) (hz : f (x,y) = 0)
    (hd : deriv (fun w => f (x, w)) y ≠ 0) :
    ∃ a : E → ℝ, ContDiffAt ℝ k a x ∧ a x = y ∧ ∀ᶠ z in 𝓝 x, f (z, a z) = 0 := by
  obtain ⟨_, a, hc, he, _, hv, _⟩ :=
    (hf.tendsCAt (l := uf)).exists_implicit hk hz (deriv_inv hd)
  exact ⟨a, hc.contDiffAt, he, hv⟩

lemma loc_cd [RayAPI] (hl : Lives g s e t) :
    ContDiffAt ℝ 1 (inputs (loc g)) (s, e, t) := by
  exact contDiffAt_snd.snd.tx (RayAPI.cd hl).1.fst

lemma hit_cd [Graph.BarrierAPI] [Lor.PathTheory] [RayAPI] (H : h.Arena g P R ξ)
    (hx : h.gap (tx s e.1) < 0) (he : e.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun p : ℝ × Phase => h.hit g R p.1 p.2) (s, e) := by
  let u := h.hit g R s e
  let f (q : (ℝ × Phase) × ℝ) := h.gap (loc g q.1.1 q.1.2 q.2)
  have hv := H.setting.valid
  obtain ⟨_, hw, hw₀, hd, _⟩ := hit H hx he
  have hc : ContDiffAt ℝ 1 f ((s,e),u) := by
    have hz := (hv.radGraph_reg.cd_gap_zero trivial hw₀).of_le (show 1 ≤ _ by decide)
    exact (hz.comp (s,e,u) (f := inputs (loc g)) (loc_cd hw.lives)).comp ((s,e),u)
      (f := fun p => (p.1.1,p.1.2,p.2))
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  obtain ⟨a, ha, he', hz⟩ := implicit_time le_rfl hc hw₀ hd.ne'
  apply ha.congr_of_eventuallyEq
  have ht : Tendsto (fun p : ℝ × Phase => (p.1,p.2,a p)) (𝓝 (s,e)) (𝓝 (s,e,u)) := by
    rw [← he']
    exact continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds ha.continuousAt)
  have hb : ContinuousAt (fun p : ℝ × Phase => tx p.1 p.2.1) (s,e) :=
    (txCLE 3).continuous.continuousAt.comp (continuousAt_fst.prodMk continuousAt_snd.fst)
  filter_upwards [ht.eventually hw.lives.eventually, hb ((open_neg hv).mem_nhds hx), hz] with
    p hl hb' hz'
  exact hit_eq H hb' hl hz'

/-! ## Compactness of trapped segments -/

lemma near_unit_phase {e' : Hy Phase}
    (he : Ev (rad e'.2 = 1)) (hx : Ev (rad e'.1 ≤ R)) :
    ∃ f : Phase, rad f.2 = 1 ∧ Near (𝓝 f) e' := by
  obtain ⟨f, hf, hn⟩ := near_of_isCompact
    ((isCompact_rad_le R).prod (isCompact_rad_eq 1)) (x := e') (hx.and he)
  exact ⟨f, hf.2, hn⟩

lemma near_between {s' t' : Hy ℝ} (hs : Near (𝓝 s) s') (ht : Near (𝓝 t) t')
    (hu : u ∈ uIcc s t) :
    ∃ u' : Hy ℝ, Near (𝓝 u) u' ∧ Ev (u' ∈ uIcc s' t') := by
  refine ⟨max (min s' t') (min u (max s' t')), ?_, .of_forall ⟨le_max_left ..,
    max_le (min_le_left .. |>.trans (le_max_left ..)) (min_le_right ..)⟩⟩
  simpa only [Near, min_eq_left (show u ≤ max s t from hu.2),
    max_eq_right (show min s t ≤ u from hu.1)] using
    (hs.tendsto.min ht).max (tendsto_const_nhds (x := u) |>.min (hs.tendsto.max ht))

/-- Through a closed subset of the shell passes to the limit under
convergence of ray positions on any model segment staying over U. -/
lemma through_limit {K U : Set (V 4)}
    (hK : IsClosed K) (hks : K ⊆ shell r R)
    (hr : ∀ z ∈ shell r R, Regular g z)
    (ho : IsOpen U) (hu : shell r R ⊆ U)
    {g' : Hy Met} {s' t' : Hy ℝ} {e' : Hy Phase}
    (hseg : Ev (Through g' K s' e' t')) (hp : e.2 ≠ 0)
    (hs : Near (𝓝 s) s') (he : Near (𝓝 e) e') (ht : Near (𝓝 t) t')
    (hc : ∀ u, Through g U s e u →
      ∀ u' : Hy ℝ, Near (𝓝 u) u' → Near (𝓝 (loc g s e u)) (loc g' s' e' u')) :
    Through g K s e t := by
  have heK : tx s e.1 ∈ K :=
    hK.mem_of_tendsto
      ((txCLE 3).continuous.continuousAt.tendsto.comp
        (hs.tendsto.prodMk_nhds he.tendsto.fst_nhds))
      (hseg.mono fun h => h.start)
  have hb (u) (hb : u ∈ uIcc s t) (hl : Through g U s e u) : loc g s e u ∈ K := by
    obtain ⟨u', hu', hb'⟩ := near_between hs ht hb
    exact hK.mem_of_tendsto (hc u hl u' hu') ((hseg.and hb').mono fun h => h.1.mem _ h.2)
  have hf : Through g U s e t :=
    trap_compact (compact_tube r R (isCompact_uIcc (a := s) (b := t)))
      (fun z hz => hr z hz.2) ho (fun _ hz => hu hz.2)
      isPreconnected_uIcc left_mem_uIcc right_mem_uIcc
      ⟨hr _ (hks heK), hp⟩ (hu (hks heK))
      (fun u hu hl => ⟨hu, hks (hb u hu hl)⟩)
  exact ⟨hf.lives, fun u hu => hb u hu (hf.sub hu)⟩

lemma through_period {K : Set (V 4)} (hp : h.Periodic g P) (n : ℤ)
    (hk : ∀ z, z ∈ K ↔ z + tx (n • P) 0 ∈ K) :
    Through g K s e t ↔ Through g K (s + n • P) e (t + n • P) := by
  simpa only [regionShift_zsmul hp.metric n] using
    through_shift (g := g) (s := s) (e := e) (t := t) (n • P) hk

lemma defect_period (hp : h.Periodic g P) (s : ℝ) (n : ℤ) :
    h.defect (s + n • P) = h.defect s := by
  rw [← defect_shift, shift_zsmul hp.sheet]

lemma gap_period (hp : h.Periodic g P) (z : V 4) (n : ℤ) :
    h.gap (z + tx (n • P) 0) = h.gap z := by
  simpa only [shift_zsmul hp.sheet] using
    (congrFun (shift_gap h (n • P)) z).symm

lemma through_pchange {K : Set (V 4)} (ht : Through g K s e t)
    (hu : Through g K s e u) :
    Through g K t (pRay g s e t) u :=
  through_normed.mpr (ht.changeStart hu)

/-- Deep in a ray segment trapped in K, limiting through every
finite offset, one sees a point of the sheet. -/
lemma trapped_limit [RayAPI] (H : h.Setting g P r R)
    {K : Set (V 4)} (hK : IsClosed K) (hks : K ⊆ shell r R)
    (hk : ∀ (n : ℤ) z, z ∈ K ↔ z + tx (n • P) 0 ∈ K)
    (ho : h.Only g K)
    {s' t : Hy ℝ} {e' : Hy Phase}
    (ht : ∀ w : ℝ, Ev (Through g K s' e' (t+w))) :
    Near (𝓝 0) (h.defect t (pRay g s' e' t)) := by
  have ht' : Ev (Through g K s' e' t) := by simpa only [add_zero] using ht 0
  let e : Hy Phase := pRay g s' e' t
  obtain ⟨f, hf, he⟩ := near_unit_phase (R := R) (e' := e)
    (ht'.mono fun hw => hw.lives.rad_pRay) (ht'.mono fun hw => by
      have hm := (hks hw.finish).2
      rw [sp_tx] at hm
      exact hm)
  have hf' : f.2 ≠ 0 := rad_pos_iff.mp (hf.symm ▸ zero_lt_one)
  obtain ⟨a, n, ha⟩ := recenter H.periodic.pos t
  have hd : h.defect a (normed f) = 0 := by
    apply ho
    intro b
    let w := b - a
    have hb : Near (𝓝 b) (t + w + n • P) := by
      have hbw : a + w = b := add_sub_cancel ..
      exact hbw ▸ ((ha.tendsto.add_const w).congr fun _ => add_right_comm ..)
    refine through_limit (g' := g) hK hks H.setup.regular isOpen_univ (subset_univ _)
      ?_ hf' ha he hb ?_
    · exact (ht'.and (ht w)).mono fun hw =>
        (through_period H.periodic n (hk _)).mp (through_pchange hw.1 hw.2)
    · intro u hu u' hu'
      exact (loc_cd hu.lives).continuousAt.tendsto.comp
        (ha.tendsto.prodMk_nhds (he.tendsto.prodMk_nhds hu'))
  rw [normed_eq hf] at hd
  have hn : f.1 ≠ 0 := by
    rw [(H.valid.defect_eq_zero ..).mp hd]
    exact H.valid.phase_ne _ _
  have hv : Near (𝓝 (h.defect a f)) (h.defect (t + n • P) e) :=
    Near.map (x := (t + n • P, e)) (l := 𝓝 (a, f)) (f := fun p => h.defect p.1 p.2)
      (ha.tendsto.prodMk_nhds he.tendsto) (H.valid.reg.cd_defect a hn).continuousAt.tendsto
  rw [hd] at hv
  exact hv.tendsto.congr (fun i => congrFun (defect_period H.periodic _ _) _)

lemma arena_approaches [RayAPI] [Graph.BarrierAPI] [Lor.PathTheory]
    (H : h.Arena g P R ξ) (hr : rad e.1 ≤ R) (hp : e.2 ≠ 0) : h.Approaches g s e := by
  have ht := arena_past (s := s) H hr hp
  refine ⟨fun t hle => (ht t hle).lives, tendsto_iff_near.mpr fun t hn => ?_⟩
  refine trapped_limit (s' := s) (e' := e) H.setting (closed_shell 0 R)
    (Subset.refl _) (fun _ _ => shell_shift ..) H.only fun w => ?_
  exact (hn.ev (eventually_le_atBot (s-w))).mono fun hb => ht _ (le_sub_iff_add_le.mp hb)

/-! ## Uniform causal lifetime -/

lemma causal_repeat [Lor.PathTheory] (hp : h.Periodic g P) (n : ℤ)
    (hc : (Lor.ofSlice g).Causal (shell r R) z y) :
    (Lor.ofSlice g).Causal (shell r R) (z + tx (n • P) 0) (y + tx (n • P) 0) := by
  refine hc.map (F := fun w : V 4 => w + tx (n • P) 0)
    (fun _ hw => (shell_shift r R _ _).mp hw)
    (fun _ _ => cdAt_flat_iff.mpr (contDiffAt_id.add contDiffAt_const)) ?_
  intro w _ v hv
  rw [jac_flat_mulVec, fderiv_add_const, fderiv_fun_id]
  change (Cone.ofSlice (Bichar.shift (n • P) g w)).causal v
  rw [regionShift_zsmul hp.metric]
  exact hv

/-- The attraction estimate in `BasinAPI`. -/
def Attracting (h : Sheet) (g : Met) (σ : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s e, e.2 ≠ 0 → ‖h.defect s (normed e)‖ ≤ δ →
    (∀ t, 0 ≤ σ * (t - s) → Lives g s e t ∧ ‖h.defect t (pRay g s e t)‖ ≤ ε) ∧
    ∀ ε' > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ σ * (t - s) → ‖h.defect t (pRay g s e t)‖ ≤ ε'

lemma only_reverse_half [RayAPI] (H : h.Setting g P r R)
    {K : Set (V 4)} (hK : IsClosed K) (hks : K ⊆ shell r R)
    (hk : ∀ (n : ℤ) z, z ∈ K ↔ z + tx (n • P) 0 ∈ K)
    (ho : h.Only g K) (hσ : σ = -1 ∨ σ = 1) (ha : Attracting h g σ)
    (hall : ∀ t, 0 ≤ σ * (s - t) → Through g K s e t) :
    h.defect s (normed e) = 0 := by
  let T := fun x : ℝ => s - σ*x
  have hl : Tendsto (fun x => h.defect (T x) (pRay g s e (T x))) atTop (𝓝 0) := by
    refine tendsto_iff_near.mpr fun x hx =>
      trapped_limit (t := T x) (s' := s) (e' := e) H hK hks hk ho fun w =>
        (near_atTop.mp hx (σ * w)).mono fun hb => hall _ ?_
    dsimp only [T]
    rcases hσ with rfl|rfl <;> rarith [hb]
  apply norm_le_zero_iff.mp
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  obtain ⟨δ, hδ, hq⟩ := ha ε hε
  obtain ⟨x, hx, hd⟩ :=
    ((eventually_ge_atTop (0:ℝ)).and
      (hl.norm.eventually (ge_mem_nhds (by simpa using hδ)))).exists
  have hs : 0 ≤ σ * (s - T x) := by
    dsimp only [T]
    rcases hσ with rfl|rfl <;> rarith [hx]
  have ht := (hall _ hs).lives
  rw [← ht.p_back]
  exact ((hq _ _ ht.p_finish.2 (by rw [normed_eq ht.rad_pRay]; exact hd)).1 _ hs).2

def side (h : Sheet) (σ : ℝ) (z : V 4) : ℝ := -σ * h.gap z

lemma side_future (h : Sheet) : side h (-1) = h.gap := by
  funext z; simp [side]

lemma side_past (h : Sheet) (z : V 4) : side h 1 z = -h.gap z := by
  simp [side]

lemma closed_exterior (hv : h.Valid g) (hσ : σ = -1 ∨ σ = 1) :
    IsClosed (h.exterior σ) := by
  rcases hσ with rfl|rfl
  · simpa [exterior] using closed_nonneg hv
  · simpa [exterior] using closed_nonpos hv

lemma closure_side (hv : h.Valid g) (hσ : σ = -1 ∨ σ = 1) {ε : ℝ} (he : 0 < ε)
    (hz : z ∈ closure {w | ε ≤ side h σ w}) :
    0 < side h σ z := by
  have hge : 0 ≤ side h σ z :=
    closure_minimal (t := h.exterior σ) (fun _ hw => he.le.trans hw)
      (closed_exterior hv hσ) hz
  by_contra! hn
  have heq := le_antisymm hn hge
  have hgap : h.gap z = 0 := (mul_eq_zero.mp heq).resolve_left (by
    rcases hσ with rfl|rfl <;> simp)
  have hc : ContinuousAt (side h σ) z :=
    continuousAt_const.mul (hv.radGraph_reg.cd_gap_zero trivial hgap).continuousAt
  exact (mem_closure_iff_frequently.mp hz) ((hc.eventually (gt_mem_nhds
    (show side h σ z < ε from heq.trans_lt he))).mono (fun _ hw => not_le.mpr hw))

lemma carry_side [Graph.BarrierAPI] [Lor.PathTheory] (hv : h.Valid g)
    (hf : ∀ s x, 0 < h.facing s x) (hσ : σ = -1 ∨ σ = 1)
    (hs : 0 < side h σ (tx s e.1))
    (ht : Through g (shell r R) s e t) (hle : 0 ≤ σ * (s - t)) :
    Through g (shell r R ∩ h.exterior σ) s e t := by
  refine ⟨ht.lives, fun u hu => ⟨ht.mem u hu, ?_⟩⟩
  change 0 ≤ side h σ (loc g s e u)
  rcases hσ with rfl|rfl
  · rw [side_future] at hs ⊢
    rw [uIcc_of_le (show s ≤ t by rarith [hle])] at hu
    exact le_of_not_gt fun hneg => hs.asymm ((gap_barrier hv hf
      (ray_future (ht.sub (mem_uIcc_of_le hu.1 hu.2)) hu.1)).1 hneg)
  · have hu' := ht.sub hu
    rw [uIcc_of_ge (show t ≤ s by rarith [hle])] at hu
    rw [side_past] at hs ⊢
    exact neg_nonneg.mpr ((gap_barrier hv hf (ray_past hu' hu.2)).2 (neg_nonneg.mp hs.le))

lemma no_side_half [RayAPI] [Graph.BarrierAPI] [Lor.PathTheory]
    (H : h.Setting g P r R)
    (ho : h.Only g (shell r R ∩ h.exterior σ))
    (hσ : σ = -1 ∨ σ = 1) (ha : Attracting h g σ)
    (hz : 0 < side h σ z) (p : V 3)
    (hall : ∀ t, 0 ≤ σ * (z 0 - t) → Through g (shell r R) (z 0) (sp z, p) t) :
    False := by
  have hne : h.gap z ≠ 0 := right_ne_zero_of_mul hz.ne'
  apply of_gap_ne (s := z 0) (e := (sp z, p)) (by simpa using hne)
  refine only_reverse_half H
    ((closed_shell ..).inter (closed_exterior H.valid hσ)) inter_subset_left
    ?_ ho hσ ha ?_
  · intro n w
    refine and_congr (shell_shift r R _ _) ?_
    change 0 ≤ -σ * h.gap w ↔ 0 ≤ -σ * h.gap _
    rw [gap_period H.periodic]
  · intro t ht
    exact carry_side H.valid H.facing hσ (by simpa using hz) (hall t ht) ht

def band (h : Sheet) (P r R σ ε : ℝ) : Set (V 4) :=
  tube r R (Icc 0 P) ∩ closure {w | ε ≤ side h σ w}

lemma compact_band (h : Sheet) (P r R σ ε : ℝ) : IsCompact (band h P r R σ ε) :=
  (compact_tube _ _ isCompact_Icc).inter_right isClosed_closure

lemma move_band {ε : ℝ} (hp : h.Periodic g P) (hz : z ∈ shell r R)
    (he : ε ≤ side h σ z) :
    ∃ n : ℤ, z + tx (n • P) 0 ∈ band h P r R σ ε := by
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hp.pos (z 0) 0).exists
  rw [zero_add] at hn
  refine ⟨n, ⟨⟨hn.1, hn.2.le⟩, (shell_shift ..).mp hz⟩, subset_closure ?_⟩
  change ε ≤ -σ * h.gap _
  rwa [gap_period hp]

lemma lifetime [RayAPI] [Graph.BarrierAPI] [Lor.PathTheory] [ReachAPI]
    (H : h.Setting g P r R) (hσ : σ = -1 ∨ σ = 1)
    (ha : Attracting h g σ) (ho : h.Only g (shell r R ∩ h.exterior σ))
    (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, ∀ z y : V 4, (Lor.ofSlice g).Causal (shell r R) z y →
      (σ = -1 → ε ≤ h.gap z) → (σ = 1 → h.gap y ≤ -ε) → y 0 - z 0 ≤ T := by
  have hc := compact_band h P r R σ ε
  have hb {z} (hz : z ∈ band h P r R σ ε) := closure_side H.valid hσ he hz.2
  rcases hσ with hm|hp
  · subst σ
    have hbound (z) (hz : z ∈ band h P r R (-1) ε) :
        ∃ D, ∀ y, (Lor.ofSlice g).Causal (shell r R) z y → y 0 - z 0 ≤ D := by
      by_contra! hl
      have hr (y) (hy : (Lor.ofSlice g).Causal (shell r R) z y) : 0 < rad (sp y) := by
        have hgy : 0 < h.gap y := lt_of_not_ge fun hn =>
          (show 0 < h.gap z by rw [← side_future]; exact hb hz).not_ge
            ((gap_barrier H.valid H.facing hy).2 hn)
        exact (H.valid.pos _ _).trans (sub_pos.mp hgy)
      obtain ⟨p, _, ht⟩ := H.setup.future (fun D =>
        (hl D).imp fun _ h => ⟨h.1, h.2.le⟩) hr
      exact no_side_half H ho (.inl rfl) ha (hb hz) p (fun t h => ht t (by rarith [h]))
    obtain ⟨D, hD⟩ := H.setup.compactFuture hc hbound
    refine ⟨D, fun z y hzy hz _ => ?_⟩
    obtain ⟨n, hn⟩ := move_band (ε := ε) (σ := -1) H.periodic hzy.left_mem
      (by rw [side_future]; exact hz rfl)
    simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using
      hD _ hn _ (causal_repeat H.periodic n hzy)
  · subst σ
    have hbound (y) (hy : y ∈ band h P r R 1 ε) :
        ∃ D, ∀ z, (Lor.ofSlice g).Causal (shell r R) z y → y 0 - z 0 ≤ D := by
      by_contra! hl
      obtain ⟨p, _, ht⟩ := H.setup.past (fun D =>
        (hl D).imp fun _ h => ⟨h.1, h.2.le⟩)
      exact no_side_half H ho (.inr rfl) ha (hb hy) p (fun t h => ht t (by rarith [h]))
    obtain ⟨D, hD⟩ := H.setup.compactPast hc hbound
    refine ⟨D, fun z y hzy _ hy => ?_⟩
    obtain ⟨n, hn⟩ := move_band (ε := ε) (σ := 1) H.periodic hzy.right_mem
      (by rw [side_past]; rarith [hy rfl])
    simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using
      hD _ hn _ (causal_repeat H.periodic n hzy)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof
