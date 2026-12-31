module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Spherical flow

`SphereField.Good` implies that the angular ODE from any initial
point of the sphere lives throughout the given interval and that
the flow bijects the sphere to itself. Here we collect the basic API,
including labels `φ`, `label` used to identify generators.

For global existence we first solve an auxiliary field `box` composed
with radial projection, which has squared radius as first integral.
Compact-set continuation applies to that field; its trajectories
through the sphere solve the original ODE.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField

set_option autoImplicit false

noncomputable section
section
namespace Good

open Set Filter Topology
open scoped ContDiff

variable {n : ℕ} {v : ℝ × V n → V n} {k : ℕ∞ω} {I : Set ℝ} (h : Good v k I)
  {s t u : ℝ} {x : V n}

include h

/-- C¹ locus membership. -/
public lemma cd_one (ht : t ∈ I) (hx : rad x = 1) : ContDiffAt ℝ 1 v (t, x) :=
  h.one.cd ht hx

/-! ## Auxiliary projected field -/

def box (v : ℝ × V n → V n) (p : ℝ × V n) : V n :=
  v (p.1, dir p.2)

lemma tangent_box (ht : t ∈ I) (x : V n) : x ⬝ᵥ box v (t, x) = 0 := by
  obtain rfl | hne := eq_or_ne x 0
  · exact zero_dotProduct _
  · unfold box
    change x ⬝ᵥ v (t, dir x) = 0
    nth_rw 1 [← rad_smul_dir x]
    rw [smul_dotProduct, h.tangent ht (rad_dir hne), smul_zero]

lemma cd_box (ht : t ∈ I) (hx : rad x = 1) :
    ContDiffAt ℝ 1 (box v) (t, x) := by
  have hne := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
  have hf : ContDiffAt ℝ 1 (fun p => (p.1, dir p.2)) (t, x) :=
    contDiffAt_fst.prodMk ((contDiffAt_dir hne).comp (t, x) contDiffAt_snd)
  exact ContDiffAt.comp (t, x) (f := fun p => (p.1, dir p.2)) (h.cd_one ht (rad_dir hne)) hf

lemma rad_box (hs : s ∈ I) (ht : t ∈ I) (hl : (odeC (box v)).Lives s x t) :
    rad ((odeC (box v)).flow s x t) = rad x := by
  have g := odeC_good (box v)
  have sq (x : V n) := (contDiff_sq_rad (k := 1)).differentiable_one x
  let F := (odeC (box v)).flow s x
  have hd (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivAt (fun t => rad (F t) ^ 2) 0 u := by
    have hd₀ : HasDerivAt F (box v (u, F u)) u := g.hasDerivAt (g.uIcc_life hl hu)
    have hc := (sq (F u)).hasFDerivAt.comp_hasDerivAt u hd₀
    rw [fderiv_sq_rad, h.tangent_box (h.interval.ordConnected.uIcc_subset hs ht hu),
      mul_zero] at hc
    exact hc
  have hb := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (fun u hu => (hd u hu).hasDerivWithinAt)
    (fun _ _ => norm_zero.le) left_mem_uIcc right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, show F s = x from Evolution.flow_self ..,
    sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)] at hb
  exact hb

/-- The projected flow continues and solves the original equation. -/
lemma solve (hs : s ∈ I) (ht : t ∈ I) (hx : rad x = 1) :
    (odeC v).Lives s x t ∧ rad ((odeC v).flow s x t) = 1 := by
  let F := (odeC (box v)).flow s x
  have g := odeC_good (box v)
  have hl : I ⊆ (odeC (box v)).life s x :=
    g.subset_life_of_isCompact h.interval hs (h.cd_box hs hx) (isCompact_rad_eq 1)
      (fun _ hp => h.cd_box hp.1 hp.2)
      (fun _ hu hl => (h.rad_box hs hu hl).trans hx)
  have hr {u} (hu : u ∈ I) : rad (F u) = 1 :=
    (h.rad_box hs hu (hl hu)).trans hx
  have hf : (odeC v).Sol F I := by
    intro u hu
    refine ⟨h.cd_one hu (hr hu), ?_⟩
    have hd : HasDerivAt F (v (u, dir (F u))) u := g.hasDerivAt (hl hu)
    rw [dir_eq (hr hu)] at hd
    exact hd.hasDerivWithinAt
  have g' := odeC_good v
  rw [← show F s = x from Evolution.flow_self ..]
  exact ⟨g'.lives_of_sol h.interval hf hs ht,
    (congrArg rad (g'.eq_of_sol h.interval hf hs ht)).trans (hr ht)⟩

/-! ## Flow identities -/

public lemma lives (hs : s ∈ I) (ht : t ∈ I) (hx : rad x = 1) :
    (odeC v).Lives s x t :=
  (h.solve hs ht hx).1

public lemma rad_flow (hs : s ∈ I) (ht : t ∈ I) (hx : rad x = 1) :
    rad ((odeC v).flow s x t) = 1 :=
  (h.solve hs ht hx).2

public lemma hasDerivAt_flow (hs : s ∈ I) (ht : t ∈ I) (hx : rad x = 1) :
    HasDerivAt ((odeC v).flow s x) (v (t, (odeC v).flow s x t)) t :=
  (odeC_good v).hasDerivAt (h.lives hs ht hx)

public lemma flow_flow (hs : s ∈ I) (ht : t ∈ I) (hu : u ∈ I) (hx : rad x = 1) :
    (odeC v).flow t ((odeC v).flow s x t) u = (odeC v).flow s x u :=
  (odeC_good v).flow_flow (h.lives hs ht hx) (h.lives hs hu hx)

public lemma flow_back (hs : s ∈ I) (ht : t ∈ I) (hx : rad x = 1) :
    (odeC v).flow t ((odeC v).flow s x t) s = x :=
  (odeC_good v).flow_back (h.lives hs ht hx)

public lemma bijOn_flow (hs : s ∈ I) (ht : t ∈ I) :
    BijOn (fun x => (odeC v).flow s x t) {x | rad x = 1} {x | rad x = 1} :=
  BijOn.mk (fun _ => h.rad_flow hs ht)
    (fun _ hx _ hy => (odeC_good v).inj_flow (h.lives hs ht hx) (h.lives hs ht hy))
    (fun _ hx => ⟨_, h.rad_flow ht hs hx, h.flow_back ht hs hx⟩)

/-- Invariance under changing ambient extension. -/
public lemma flow_congr {w : ℝ × V n → V n} {l : ℕ∞ω} (h' : Good w l I)
    (he : ∀ t ∈ I, ∀ x, rad x = 1 → v (t, x) = w (t, x))
    (hs : s ∈ I) (ht : t ∈ I) (hx : rad x = 1) :
    (odeC v).flow s x t = (odeC w).flow s x t := by
  have sol : (odeC v).Sol ((odeC w).flow s x) I := by
    intro u hu
    have hr := h'.rad_flow hs hu hx
    exact ⟨h.cd_one hu hr, (he u hu _ hr).symm ▸ (h'.hasDerivAt_flow hs hu hx).hasDerivWithinAt⟩
  simpa only [Evolution.flow_self] using (odeC_good v).eq_of_sol h.interval sol hs ht

/-! ## Labels -/

public lemma rad_φ (ht : t ∈ I) (hx : rad x = 1) : rad (φ v (t, x)) = 1 :=
  h.rad_flow h.zero_mem ht hx

public lemma rad_label (ht : t ∈ I) (hx : rad x = 1) : rad (label v (t, x)) = 1 :=
  h.rad_flow ht h.zero_mem hx

public lemma label_φ (ht : t ∈ I) (hx : rad x = 1) : label v (t, φ v (t, x)) = x :=
  h.flow_back h.zero_mem ht hx

public lemma φ_label (ht : t ∈ I) (hx : rad x = 1) : φ v (t, label v (t, x)) = x :=
  h.flow_back ht h.zero_mem hx

public lemma hasDerivAt_φ (ht : t ∈ I) (hx : rad x = 1) :
    HasDerivAt (fun t => φ v (t, x)) (v (t, φ v (t, x))) t :=
  h.hasDerivAt_flow h.zero_mem ht hx

public lemma flow_φ (hs : s ∈ I) (ht : t ∈ I) (hx : rad x = 1) :
    (odeC v).flow s (φ v (s, x)) t = φ v (t, x) :=
  h.flow_flow h.zero_mem hs ht hx

public lemma label_flow (hs : s ∈ I) (ht : t ∈ I) (hx : rad x = 1) :
    label v (t, (odeC v).flow s x t) = label v (s, x) :=
  h.flow_flow hs ht h.zero_mem hx

public lemma eventually_label_φ (ht : t ∈ I) (hx : rad x = 1) :
    ∀ᶠ p in 𝓝 (t, x), label v (p.1, φ v p) = p.2 := by
  have hl : (0, x, t) ∈ (odeC v).flowSet := h.lives h.zero_mem ht hx
  have g := odeC_good v
  have hp : Continuous (fun p : ℝ × V n => ((0 : ℝ), p.2, p.1)) :=
    continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
  filter_upwards [hp.continuousAt (g.isOpen_flowSet.mem_nhds hl)] with p hl'
  exact g.flow_back hl'

public lemma eventually_φ_label (ht : t ∈ I) (hx : rad x = 1) :
    ∀ᶠ p in 𝓝 (t, x), φ v (p.1, label v p) = p.2 := by
  have hl : (t, x, 0) ∈ (odeC v).flowSet := h.lives ht h.zero_mem hx
  have g := odeC_good v
  have hp : Continuous (fun p : ℝ × V n => (p.1, p.2, (0 : ℝ))) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  filter_upwards [hp.continuousAt (g.isOpen_flowSet.mem_nhds hl)] with p hl'
  exact g.flow_back hl'

end Good
end

variable {n : ℕ}

public lemma φ_zero (v : ℝ × V n → V n) (x : V n) : φ v (0, x) = x :=
  Evolution.flow_self ..

public lemma label_zero (v : ℝ × V n → V n) (x : V n) : label v (0, x) = x :=
  Evolution.flow_self ..

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField
