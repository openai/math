module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Watching nearby stations

Here we unpack some consequences of the finite-order nearness tests.
This gives uniform approximation and low-order jet bounds, including
first-order approximation of the frame. In particular the solution values
on the shrinking chamber test a single compact subset of the good set.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

namespace Ultra.GBound
open SmoothBranching.Ultra SmoothBranching.Ultra.GBound
open SmoothBranching.Gauge

variable {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} {a : Hy ℝ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {k j : Hy ℕ}

section
variable {f : Hy (E → F)} {s : Hy (Set E)}

lemma cube_jet_lt_rel_on (h : GBound R (ofNorm.cube k s) f a)
    (hs : Ev (IsOpen s)) (hj : Ev (j < k)) :
    ∃ c, R c a ∧ ∀ x : Hy E, Ev (x ∈ s) → JetAt .base j c f x := by
  obtain ⟨c, hf, h⟩ := h
  refine ⟨c, h, fun x hx => ⟨?_, .of_le (.of_forall (jnorm_nonneg ..)) ?_⟩⟩
  · filter_upwards [hf, hs, hx, hj] with _ hf hs hx hj
    exact (Ground.cube_contDiffOn (cube_of_le hf hj) hs).contDiffAt (hs.mem_nhds hx)
  · filter_upwards [hf, hs, hx, hj] with _ hf hs hx hj
    exact Ground.cube_jnorm (cube_of_le hf hj) hs hx

lemma cube_jet_lt_rel (h : GBound R (ofNorm.cube k univ) f a) (hj : Ev (j < k)) :
    ∃ c, R c a ∧ ∀ x : Hy E, JetAt .base j c f x := by
  obtain ⟨c, hc, p⟩ := h.cube_jet_lt_rel_on (.of_forall isOpen_univ) hj
  exact ⟨c, hc, fun x => p x (.of_forall (mem_univ _))⟩

lemma cube_jet_lt (h : f ≲g[B, ofNorm.cube k univ] a) (hj : Ev (j < k)) (x : Hy E) :
    JetAt B j a f x := by
  obtain ⟨c, hc, p⟩ := h.cube_jet_lt_rel hj
  exact ((p x).mono_budget (Budget.base_le _)).mono hc

end

variable {u : Hy (Ground F)}

lemma iso_jet_lt_rel (h : GBound R (Ground.Iso k univ) u a) (hj : Ev (j < k)) :
    ∃ c, R c a ∧ ∀ x : Hy (V 4), JetAt .base j c u.uncurry x :=
  cube_jet_lt_rel (f := u.uncurry) h hj

lemma iso_jet_lt (h : u ≲g[B, Ground.Iso k univ] a) (hj : Ev (j < k)) (x : Hy (V 4)) :
    JetAt B j a u.uncurry x :=
  cube_jet_lt h hj x

end Ultra.GBound

namespace Stab.Take
open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.UPar

open Branching.Ultra SmoothBranching.Ultra SmoothBranching.Gauge Branching.EAlg SmoothBranching.EAlg

variable {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} [Cusp.Engine]

omit [Cusp.Engine] in
private lemma little_self {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) (x : E) : x - x ≺₀g[p] 1 := by
  simp only [sub_self]
  exact hp.evValid.zero

lemma Near.refl (τ : Take θ) : τ.Near τ where
  period := .of_forall rfl
  damp := .of_forall rfl
  cut := .of_forall rfl
  setup := Ha.Setup.Approx.refl
  freq := by simp only [sub_self]; exact .zero
  rates := by simp only [sub_self, norm_zero]; exact .zero
  tape := ⟨1, one_pos, little_self (Page.ink_valid _ _) _⟩
  image := little_self (brightness_valid θ) _

lemma Near.u_diff (h : τ.Near σ) :
    σ.u - τ.u ≺₀g[Ground.Iso (θ.S - 100) univ] 1 :=
  h.image.map (.of_forall fun _ h => h.1)

lemma Near.slots_diff (h : τ.Near σ) :
    σ.slots - τ.slots ≺₀g[ofNorm.cube θ.pitch univ] 1 :=
  h.image.map (.of_forall fun _ h => h.2.1)

omit [Cusp.Engine] in
lemma monitor_levels (h : θ.Valid) :
    θ.a + 3 < θ.pitch ∧ θ.pitch ≤ θ.sound ∧ θ.sound ≤ θ.S - 100 := by
  have : 100000 * (θ.a + 1) ≤ θ.S := by upar at h.tower
  unfold Turf.pitch Turf.sound Turf.cash
  omega

lemma Basic.wires_bound (h : τ.Basic) (k : ℕ) :
    τ.setup.wires ≲g[Ha.Setup.iso k] 1 :=
  Ha.Setup.iso_valid.bound_const (h.studio.setup.of_le le_top).iso

omit [Cusp.Engine] in
private lemma add_back {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    (hp : p.Valid) {x : Hy E} {y : E} (hx : x - y ≺₀g[p] 1) (hy : y ≲g[p] 1) :
    x ≲g[p] 1 := by
  simpa using hp.evValid.add hx.bound hy

lemma Near.wires_bound (h : τ.Near σ) (ht : τ.Basic) {k : ℕ} (hk : k ≤ 2 * θ.S) :
    σ.setup.wires ≲g[Ha.Setup.iso k] 1 :=
  add_back Ha.Setup.iso_valid (h.setup.of_le hk).wires (ht.wires_bound k)

variable {f : Ground (Ten ℝ)}

lemma Near.u_bound (h : τ.Near σ) (ht : τ.Playing f) :
    σ.u ≲g[Ground.Iso θ.sound univ] 1 :=
  add_back Ground.Iso_valid
    (h.u_diff.map (.of_forall fun _ g => Ground.Iso_of_le g (monitor_levels ht.valid).2.2))
    (Ground.Iso_valid.bound_const ht.sound)

lemma Near.slots_bound (h : τ.Near σ) (ht : τ.Playing f) :
    σ.slots ≲g[ofNorm.cube θ.pitch univ] 1 :=
  add_back (ofNorm_valid.cube ..) h.slots_diff
    ((ofNorm_valid.cube ..).bound_const ht.pitch)

lemma Near.u_jet (h : τ.Near σ) (ht : τ.Playing f) {j : ℕ} (hj : j < θ.sound)
    (x : Hy (V 4)) : JetAt .base j 1 σ.u.uncurry x :=
  (h.u_bound ht).iso_jet_lt (.of_forall hj) x

lemma Near.slots_jet (h : τ.Near σ) (ht : τ.Playing f) {j : ℕ} (hj : j < θ.pitch)
    (t : Hy ℝ) : JetAt .base j 1 σ.slots t :=
  (h.slots_bound ht).cube_jet_lt (.of_forall hj) t

lemma Near.u_close (h : τ.Near σ) (ht : τ.Playing f) (x : Hy (V 4)) :
    ‖σ.u.uncurry x - τ.u.uncurry x‖ ≺ 1 := by
  have q := monitor_levels ht.valid
  obtain ⟨c, hc, hj⟩ := h.u_diff.iso_jet_lt_rel (j := 0) (.of_forall (by omega))
  have v : ‖σ.u.uncurry x - τ.u.uncurry x‖ ≲[.base] c := (hj x).val
  exact little_one_iff.mp (Budget.little_base.mp (GRel.pre v hc))

lemma Near.u_near (h : τ.Near σ) (ht : τ.Playing f) {x : Hy (V 4)} {w : Ten ℝ}
    (hw : Ultra.Near (𝓝 w) (τ.u.uncurry x)) :
    Ultra.Near (𝓝 w) (σ.u.uncurry x) := by
  apply hw.trans_dist
  rw [near_zero_iff]
  simpa only [← dist_eq_norm_sub, dist_comm] using h.u_close ht x

lemma Near.u_cluster (h : τ.Near σ) (ht : τ.Playing f) (x : Hy (V 4)) :
    ∃ w, Ultra.Near (𝓝 w) (σ.u.uncurry x) := by
  have q := monitor_levels ht.valid
  obtain ⟨C, _, hc⟩ := Budget.bound_base.mp (h.u_jet ht (j := 0) (by omega) x).val
  exact exists_near_of_norm_le (C := C) (by simpa using hc)

lemma Near.I_jet (h : τ.Near σ) (ht : τ.Playing f) {j : ℕ} (hj : j < θ.sound)
    (x : Hy (V 4)) : JetAt .base j 1 σ.I x := by
  obtain ⟨w, hw⟩ := h.u_cluster ht x
  exact (h.u_jet ht hj x).comp_left
    (JetAt.of_near (f := Reduced.decode) (Reduced.decode_cd contDiffAt_id) hw) (.const _)

lemma Near.I_close (h : τ.Near σ) (ht : τ.Playing f) (x : Hy (V 4)) :
    ‖σ.I x - τ.I x‖ ≺ 1 := by
  obtain ⟨w, hw⟩ := (Near.refl τ).u_cluster ht x
  have hc : ContinuousAt Reduced.decode w :=
    (Reduced.decode_cd (n := 1) contDiffAt_id).continuousAt
  have a : Ultra.Near (𝓝 (Reduced.decode w)) (σ.I x) :=
    hc.tendsto.comp (h.u_near ht hw)
  have b : Ultra.Near (𝓝 (Reduced.decode w)) (τ.I x) :=
    hc.tendsto.comp hw
  rw [← near_zero_iff]
  simpa using (a.sub b).norm

lemma Near.good_compact (h : τ.Near σ) (ht : τ.Playing f) :
    ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ w ∈ K, Reduced.Good w) ∧
      Ev (∀ t x, x ∈ Ha.ki → σ.u t x ∈ K) := by
  let D := Function.uncurry τ.u '' (Icc 0 (0 + τ.P) ×ˢ Ha.ki)
  have hu : Continuous τ.u.uncurry :=
    continuous_iff_continuousAt.mpr fun x => (ht.smooth.at (mem_univ _)).continuousAt
  have hv : Continuous (Function.uncurry τ.u) := by
    have hz : Continuous (fun z : ℝ × V 3 => tx z.1 z.2) := (txCLE 3).continuous
    simpa [Ground.uncurry, Function.comp_def] using! hu.comp hz
  have hD : IsCompact D := (isCompact_Icc.prod Ha.isCompact_ki).image hv
  have hG : D ⊆ {w | Reduced.Good w} := by
    rintro _ ⟨⟨t, x⟩, hx, rfl⟩
    exact ht.studio.good t x hx.2
  obtain ⟨K, hK, hi, hg⟩ := exists_compact_between hD Reduced.isOpen_good hG
  refine ⟨K, hK, fun w hw => hg hw, ev_forall.mpr fun t => ev_forall.mpr fun x =>
    ev_imp.mpr fun hx => ?_⟩
  have ev : Ev (τ.u.uncurry (tx t x) ∈ D) := by
    filter_upwards [hx] with _ hx
    obtain ⟨s, hs, e⟩ := ht.period.exists_mem_Ico ht.pos t 0
    exact ⟨(s, x), ⟨Ico_subset_Icc_self hs, hx⟩, by simp [Ground.uncurry, e]⟩
  obtain ⟨w, hw, hu⟩ := hD.exists_near ev
  have hs := (h.u_near ht hu).eventually (mem_interior_iff_mem_nhds.mp (hi hw))
  simpa [Ground.uncurry] using! hs

lemma Near.frame_jet (h : τ.Near σ) (ht : τ.Playing f) {j : ℕ} (hj : j < θ.pitch)
    (t : Hy ℝ) : JetAt .base j 1 σ.frame t :=
  (h.slots_jet ht hj t).fst

lemma Near.differentiable_frame (h : τ.Near σ) (ht : τ.Playing f) :
    Ev (Differentiable ℝ σ.frame) := by
  refine ev_forall.mpr fun t => ?_
  have q := monitor_levels ht.valid
  filter_upwards [(h.frame_jet ht (j := 1) (by omega) t).cd] with _ h
  exact h.differentiableAt (by simp)

lemma Near.frame_close (h : τ.Near σ) (ht : τ.Playing f) (t : Hy ℝ) :
    ‖σ.frame t - τ.frame t‖ ≺ 1 ∧ ‖deriv σ.frame t - deriv τ.frame t‖ ≺ 1 := by
  have q := monitor_levels ht.valid
  obtain ⟨c, hc, hj⟩ := h.slots_diff.cube_jet_lt_rel (j := 1) (.of_forall (by omega))
  have d : JetAt .base (0 + 1) c (σ.frame - τ.frame) t := (hj t).fst
  constructor
  · exact little_one_iff.mp (Budget.little_base.mp (GRel.pre d.val hc))
  · refine little_one_iff.mp (Budget.little_base.mp (GRel.pre ?_ hc))
    have p : ‖fderiv ℝ (σ.frame - τ.frame) t‖ ≲[.base] c := d.fderiv.val
    refine (Budget.Bound.of_ev_eq ?_).trans p
    filter_upwards [h.differentiable_frame ht, (Near.refl τ).differentiable_frame ht]
      with _ h g
    rw [← deriv_sub (h t) (g t), norm_deriv_eq_norm_fderiv]

end Stab.Take

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
