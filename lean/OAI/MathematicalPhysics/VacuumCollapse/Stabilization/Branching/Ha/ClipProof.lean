module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Retraction
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipProof

open scoped Names

open_stabilization_methods

/-! # Clipping API: proof -/

set_option autoImplicit false

noncomputable section
section
open scoped Extensions.Matrix
open SmoothBranching

open Set Filter Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

variable {γ γ' : ℕ} {q : G}

def gap (q : G) := Metric.infEDist q {z | Reduced.Good z}ᶜ

theorem gap_pos : 0 < gap q ↔ Reduced.Good q := by
  rw [gap, pos_iff_ne_zero, Ne, ← Metric.mem_closure_iff_infEDist_zero,
    Reduced.isOpen_good.isClosed_compl.closure_eq, mem_compl_iff, not_not]
  rfl

theorem gap_cont : Continuous gap := Metric.continuous_infEDist

theorem safe_good (hq : Safe γ q) : Reduced.Good q :=
  gap_pos.mp (lt_of_le_of_lt zero_le hq)

theorem safe_mono (hq : Safe γ q) (h : γ ≤ γ') : Safe γ' q :=
  lt_of_le_of_lt (ENNReal.inv_le_inv.mpr (add_le_add_left (by exact_mod_cast h) _)) hq

theorem isOpen_safe (γ) : IsOpen {q | Safe γ q} :=
  isOpen_lt continuous_const gap_cont

theorem eventually_safe {K : Set G} (hK : IsCompact K)
    (hg : ∀ q ∈ K, Reduced.Good q) :
    ∀ᶠ γ in atTop, ∀ q ∈ K, Safe γ q := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact .of_forall fun _ _ h => h.elim
  obtain ⟨q, hq, h⟩ := hK.exists_isMinOn hne gap_cont.continuousOn
  filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually
    (gt_mem_nhds (gap_pos.mpr (hg q hq)))] with γ hγ z hz
  exact lt_of_le_of_lt (ENNReal.inv_le_inv.mpr le_self_add) (hγ.trans_le (h hz))

variable {K : Set (V 3)} {u : U} {P : ℝ}

theorem compact (hK : IsCompact K) (hu : Continuous u.uncurry)
    (hP : 0 < P) (hp : Function.Periodic u P) :
    IsCompact {q | ∃ t x, x ∈ K ∧ q = u t x} := by
  have hc : Continuous (fun z : ℝ × V 3 => u z.1 z.2) := by
    exact (hu.comp (txCLE 3).continuous).congr (fun _ => Ground.uncurry_tx ..)
  convert (isCompact_Icc (a := 0) (b := 0 + P) |>.prod hK).image hc using 1
  ext q
  constructor
  · rintro ⟨t, x, hx, rfl⟩
    have ht := hp.image_Icc hP 0
    obtain ⟨s, hs, e⟩ := ht.ge (mem_range_self t)
    exact ⟨⟨s, x⟩, ⟨hs, hx⟩, congrFun e x⟩
  · rintro ⟨⟨t, x⟩, h, rfl⟩
    exact ⟨t, x, h.2, rfl⟩

theorem eventually_ready (hK : IsCompact K) (hu : Continuous u.uncurry)
    (hP : 0 < P) (hp : Function.Periodic u P)
    (hg : ∀ t x, x ∈ K → Reduced.Good (u t x)) :
    ∀ᶠ γ in atTop, Ready γ K u := by
  have h := eventually_safe (compact hK hu hP hp) (by rintro _ ⟨t, x, h, rfl⟩; exact hg t x h)
  exact h.mono fun _ he t x hx => he _ ⟨t, x, hx, rfl⟩

theorem ready_open (hK : IsCompact K) (hu : Continuous u.uncurry)
    (hP : 0 < P) (hp : Function.Periodic u P) (hg : Ready γ K u) :
    ∃ ε > 0, ∀ v : U, (∀ t x, x ∈ K → ‖v t x - u t x‖ < ε) → Ready γ K v := by
  obtain ⟨ε, he, h⟩ := (compact hK hu hP hp).exists_thickening_subset_open (isOpen_safe γ)
    (by rintro _ ⟨t, x, h, rfl⟩; exact hg t x h)
  refine ⟨ε, he, fun v hv t x hx => h ?_⟩
  exact Metric.mem_thickening_iff.mpr ⟨_, ⟨t, x, hx, rfl⟩, by rw [dist_eq_norm]; exact hv t x hx⟩

/-! ### Smooth clipping and regularity -/

theorem clips (γ) : Clips γ (clipValue γ) := by
  apply Classical.epsilon_spec
  let K := {q | (γ + 1 : ENNReal)⁻¹ ≤ gap q}
  have hc : IsClosed K := isClosed_le continuous_const gap_cont
  have hg : ∀ q ∈ K, Reduced.Good q :=
    fun _ h => gap_pos.mp (lt_of_lt_of_le (ENNReal.inv_pos.mpr (by simp)) h)
  obtain ⟨f, cd, he, hb⟩ := Reduced.clip_closed hc hg
  exact ⟨f, cd, hb, fun _ h => (he _ (le_of_lt h)).self_of_nhds⟩

section
variable (γ : ℕ)

theorem good (z) : (clip γ).form.good z := ((clips γ).good z.2).goodA

theorem a_cd : ContDiff ℝ ∞ (clip γ).form.a :=
  contDiff_iff_contDiffAt.mpr fun z =>
    Reduced.psym_cd ((clips γ).cd.comp contDiff_snd).contDiffAt ((clips γ).good z.2)

theorem cd_j1 : ContDiff ℝ ∞
    (fun z : Param × Jet1 G => (z.1, clipValue γ z.2.1, z.2.2)) :=
  contDiff_fst.prodMk (((clips γ).cd.comp contDiff_snd.fst).prodMk contDiff_snd.snd)

theorem rhs_cd : ContDiff ℝ ∞ (clip γ).form.rhs :=
  contDiff_iff_contDiffAt.mpr fun z =>
    Reduced.form_rhs_cd (cd_j1 γ).contDiffAt ((clips γ).good z.2.1)

theorem C_cd : ContDiff ℝ ∞ (clip γ).C :=
  contDiff_iff_contDiffAt.mpr fun z =>
    Reduced.C_cd (cd_j1 γ).contDiffAt ((clips γ).good z.2.1)

theorem regular [Reduced.ReducedAPI] : (clip γ).form.Regular where
  smooth _ := ⟨(a_cd γ).contDiffAt, fun _ => (rhs_cd γ).contDiffAt⟩
  tt z := (good γ z).2
  quad p q d := by
    let a := clipValue γ q
    refine ⟨Reduced.form.rhs (p, a, 0), Reduced.low (p, a) d,
      Reduced.quad a d d, fun r => ?_⟩
    change Reduced.form.rhs (p, a, r • d) = _
    rw [Reduced.rhs_quad, map_smul, map_smul, map_smul, smul_apply, pow_two, mul_smul]

open scoped Matrix in
theorem C_affine (p q d) :
    (clip γ).C (p, q, d) =
      (clip γ).C (p, q, 0) + fderiv ℝ (clip γ).C (p, q, 0) (0, 0, d) := by
  let a := clipValue γ q
  let s := ∑ i, Reduced.sC a (Pi.single i 1) *ᵥ d i
  have he (r : ℝ) : (clip γ).C (p, q, r • d) = (clip γ).C (p, q, 0) + r • s := by
    change Reduced.C (p, a, r • d) = Reduced.C (p, a, 0) + _
    rw [Reduced.C_sum ((clips γ).good q), Reduced.C_sum ((clips γ).good q)]
    simp only [Pi.smul_apply, Matrix.mulVec_smul, Pi.zero_apply, Matrix.mulVec_zero,
      Finset.sum_const_zero, zero_add, ← Finset.smul_sum]
    exact add_comm (r • s) _
  have hd : fderiv ℝ (clip γ).C (p, q, 0) (0, 0, d) = s :=
    fderiv_affine ((C_cd γ).differentiable (by decide) _) fun r => by
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, he]
  rw [hd]
  simpa only [one_smul] using he 1
end

/-! ### Agreement -/

theorem ev {B : Type*} [TopologicalSpace B] {f : B → G} {z : B}
    (hf : Continuous f) (hz : Safe γ (f z)) :
    ∀ᶠ b in 𝓝 z, clipValue γ (f b) = f b :=
  (hf.continuousAt.eventually ((isOpen_safe _).eventually_mem hz)).mono fun _ => (clips γ).eq _

theorem C_eq {z : Param × Jet1 G} (hz : Safe γ z.2.1) :
    (clip γ).C =ᶠ[𝓝 z] Reduced.C := by
  filter_upwards [ev (z := z) continuous_snd.fst hz] with x hx
  change Reduced.C (x.1, clipValue γ x.2.1, x.2.2) = _
  rw [hx]

theorem resid_eq {z : Param × Jet2 G} (hz : Safe γ z.2.1.1) :
    (clip γ).form.resid =ᶠ[𝓝 z] Reduced.form.resid := by
  filter_upwards [ev (z := z) continuous_snd.fst.fst hz] with x hx
  change Reduced.form.resid (x.1, (clipValue γ x.2.1.1, x.2.1.2), x.2.2) = _
  rw [hx]

theorem lin_eq {z : Param × Jet2 G} (hz : Safe γ z.2.1.1) :
    (clip γ).form.lin z = Reduced.form.lin z := by
  have ha : (clip γ).form.a =ᶠ[𝓝 (z.1, z.2.1.1)] Reduced.form.a :=
    (ev (z := (z.1, z.2.1.1)) continuous_snd hz).mono fun _ hx => congrArg Reduced.psym hx
  have hr : (clip γ).form.rhs =ᶠ[𝓝 (z.1, z.2.1)] Reduced.form.rhs :=
    (ev (z := (z.1, z.2.1)) continuous_snd.fst hz).mono fun x hx =>
      congrArg (fun q => Reduced.form.rhs (x.1, q, x.2.2)) hx
  refine Prod.ext ha.self_of_nhds (Prod.ext (funext fun i => ?_) ?_)
  · simp only [Form.lin, Form.linB, hr.fderiv_eq]
  · simp only [Form.lin, Form.linC, ha.fderiv_eq, hr.fderiv_eq]

theorem matchClip {s : Scene} (h : ∀ z ∈ s.setup.sensors, Safe γ (u.uncurry z)) :
    MatchClip γ s u := by
  have he (p t x) (hx : Safe γ (u t x)) := C_eq (z := (p, u.j1 t x)) hx
  have hc {a b : Ground (Vec ℝ)} (he : ∀ t x, Safe γ (u t x) → a t x = b t x) :
      s.setup.readC a = s.setup.readC b :=
    funext fun _ => funext fun i =>
      sample_dot_congr fun _ _ hz => he _ _ (h _ (s.setup.recvC_subset i hz))
  have hs : (clip γ).signals s u = orthodox.signals s u := by
    unfold Doctrine.signals
    rw [hc (a := (clip γ).localC s u) (b := orthodox.localC s u)
      fun t x hx => (he (s.envBase t x) t x hx).self_of_nhds]
  have hs' (v ξ) : (clip γ).dsignalsξ s u v ξ = orthodox.dsignalsξ s u v ξ := by
    unfold Doctrine.dsignalsξ
    rw [hc (a := (clip γ).dlocalC s u v) (b := orthodox.dlocalC s u v)
      fun t x hx => DFunLike.congr_fun ((he (s.envBase t x) t x hx).fderiv_eq (𝕜 := ℝ))
        (0, v.j1 t x)]
  have hv : (clip γ).env s u = orthodox.env s u := by unfold Doctrine.env; rw [hs]
  have hd (v ξ) : (clip γ).denvξ s u v ξ = orthodox.denvξ s u v ξ := by
    unfold Doctrine.denvξ; rw [hs']
  have ht : (clip γ).state s u = orthodox.state s u := by unfold Doctrine.state; rw [hv]
  refine ⟨hs, hv, ht, ?_, ?_, ?_, hs' _ _, hd _ _, ?_, ?_⟩
  · intro t x hx; unfold Doctrine.eval; rw [ht]
    exact (resid_eq (z := orthodox.state s u t x) hx).self_of_nhds
  · intro t x hx; unfold Doctrine.lc; rw [ht]; exact lin_eq (z := orthodox.state s u t x) hx
  · intro t x hx; unfold Doctrine.Cfull; rw [hv]
    exact (he (orthodox.env s u t x) t x hx).self_of_nhds
  · intro v ξ t x hx; unfold Doctrine.devalξ; rw [ht, hd]
    rw [(resid_eq (z := orthodox.state s u t x) hx).fderiv_eq]; rfl
  · intro v ξ t x hx; unfold Doctrine.dCfullξ; rw [hv, hd]
    rw [(he (orthodox.env s u t x) t x hx).fderiv_eq]; rfl

public theorem provide [Reduced.ReducedAPI] : ClipAPI where
  isOpen_safe := isOpen_safe
  safe_mono := safe_mono
  safe_good := safe_good
  eventually_safe := eventually_safe
  eventually_ready := eventually_ready
  ready_open := ready_open
  clips := clips
  regular γ := regular γ
  good := good
  a_cd := a_cd
  rhs_cd := rhs_cd
  resid_cd γ := contDiff_iff_contDiffAt.mpr fun _ => ((regular γ).smooth _).resid
  lin_cd γ := contDiff_iff_contDiffAt.mpr fun _ => ((regular γ).smooth _).lin
  C_cd := C_cd
  C_affine := C_affine
  resid_eq := resid_eq
  lin_eq := lin_eq
  C_eq := C_eq
  matchClip := matchClip
  match_ready h hK := matchClip (fun z hz => h _ _ (hK z hz))

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.ClipProof.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipProof
