module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBlend
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra

/-!
# The reference as a blend

Estimates and identities for the calibration curves, formulated also
for rather general approximants, can in particular be used on the
exact model. This file verifies the hypotheses in that constant case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Ultra
open scoped Topology Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

public theorem depth_nonempty : Nonempty Depth := by
  obtain ⟨h, ht, hp⟩ := Budget.base.exists_eps
  obtain ⟨R, rp, rg⟩ := (Budget.poly 0 h⁻¹).proper'
  exact ⟨h, R, hp, ht.strict, rp, fun h => rg ((Budget.bound_one _).mp h)⟩

lemma bound_std {x : Hy ℝ} {C : ℝ} (h : Ev (‖x‖ ≤ C)) : x ≲ 1 :=
  ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), h.mono fun hi => by
    rw [abs_one, mul_one]
    exact hi.trans (le_max_left ..)⟩

lemma inf_zero {x : Hy ℝ} {b : Budget} (h : Ev (x = 0)) : x ≺[b] 1 :=
  fun hb => ((hb.nz (.of_forall one_ne_zero)).and h).exists.elim fun _ hp => hp.1 hp.2

lemma affords_std {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : Depth} {k : ℕ∞ω} {g : V 4 → E} {K : Set (V 4)} {p : Hy (V 4)}
    (hc : IsCompact K) (h : ∀ x ∈ K, ContDiffAt ℝ k g x) (hp : Ev (p ∈ K)) :
    z.Affords k g p where
  cd := hp.mono fun hi => h _ hi
  bound n low := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
      (fun x hx => ((h x hx).of_le low).continuousAt_jnorm.continuousWithinAt)
    exact Budget.of_bound _ (bound_std (C := C) (hp.mono fun hi => hC _ hi))

public theorem Model.Valid.base_blend_any [PadAPI] {m : Model} {k} (h : m.Valid k) (lo : 32 ≤ k) :
    ∃ ρ, ∀ z, Blend m k ρ z m.f := by
  obtain ⟨η, hη, inc⟩ := h.compact.exists_cthickening_subset_open isOpen_interior
    (t := interior {q | m.f.Exact k q}) (fun x hx => mem_interior_iff_mem_nhds.mpr (h.exact_ hx))
  let K := Metric.cthickening η m.K
  have hc : IsCompact K := h.compact.cthickening
  have exact_ {p} (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, m.f.Exact k q :=
    mem_interior_iff_mem_nhds.mp (inc hp)
  have rig {p} (hp : p ∈ K) := (exact_ hp).self_of_nhds.toRegular
  obtain ⟨ρ, pad⟩ := (PadAPI.pad h hη).exists
  have sub : m.Room ρ ⊆ K := fun _ hp =>
    Metric.thickening_subset_cthickening _ _ (Metric.thickening_mono pad.lt.le _ hp.1)
  refine ⟨ρ, fun z => {
    valid := h
    low := lo
    pos := pad.pos
    regular := fun p hp => hp.mono fun hi => (exact_ (sub hi)).mono fun _ hq => hq.toRegular
    defect := ?_
    raw := fun p hp => affords_std hc (fun _ hx => (rig hx).cd_raw) (hp.mono fun hi => sub hi)
    B := fun p hp => affords_std hc (fun _ hx => (rig hx).cd_B) (hp.mono fun hi => sub hi)
    near_B := ?_
    near_I := ?_
    along := ?_
    sleeve := ?_
  }⟩
  · intro p hp
    apply inf_zero
    filter_upwards [hp] with i hi
    have hr := (exact_ (sub hi)).self_of_nhds.exact_
    rw [Rig.defect, hr.eqn, hr.normEq, norm_zero, abs_zero, add_zero]
  · intro p hp
    exact Budget.strict_base.mp (inf_zero (.of_forall (by intro; rw [sub_self, norm_zero])))
  · intro p hp
    exact Budget.strict_base.mp (inf_zero (.of_forall (by intro; rw [sub_self, norm_zero])))
  · let rate (q : V 4) := ‖fderiv ℝ m.f.B q‖ + ‖m.f.A q‖
    have cont : ContinuousOn rate K := by
      intro x hx
      have hk : k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide) lo)
      have ha : ContDiffAt ℝ k m.f.A x := CEFE.cd_rawconn (rig hx).cd_raw
      exact (((rig hx).cd_B.continuousAt_fderiv hk).norm.add
        ha.continuousAt.norm).continuousWithinAt
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn cont
    intro c p tracks
    have hall : Ev (∀ t ∈ uIcc (c 0) 1, p t ∈ m.Room ρ) := by
      rw [ev_forall]
      intro t
      rw [ev_imp]
      intro ht
      exact (tracks.2 t ht).1.mono fun hi => hi.1
    apply bound_std (C := C * |1 - c 0|)
    filter_upwards [hall] with i hi
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    exact fun t ht => hC _ (sub (hi _ (uIoc_subset_uIcc ht)))
  · exact .of_forall fun q hq => by
      obtain ⟨mem, -, gauge, still⟩ := pad.sleeve hq
      exact ⟨gauge, still, fun _ => exact_ (Metric.thickening_subset_cthickening _ _
        (interior_subset mem).1)⟩

public theorem Model.Valid.base_blend [PadAPI] {m : Model} {k} (h : m.Valid k) (lo : 32 ≤ k) :
    ∃ ρ z, Blend m k ρ z m.f := by
  obtain ⟨ρ, hρ⟩ := h.base_blend_any lo
  obtain ⟨z⟩ := depth_nonempty
  exact ⟨ρ, z, hρ z⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
