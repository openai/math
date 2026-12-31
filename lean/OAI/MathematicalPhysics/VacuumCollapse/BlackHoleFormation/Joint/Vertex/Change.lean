module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Volume
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Vague limits by frame change

Continuous convergence of diffeomorphisms, with the limiting map again
a local diffeo. In a common little target neighborhood the inverse maps
are defined and converge as well. Thus pullbacks of continuously converging
densities converge against test functions; no derivative convergence needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open MeasureTheory

lemma flat_jac (F : X → X) (x : X) :
    jac (flat 4) (flat 4) F x = jacmat F x := by
  rw [jac_flat, ← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply]

def Local (F : X → X) (x : X) :=
  ContDiffAt ℝ 1 F x ∧ (jacmat F x).det ≠ 0

variable {F : X → X} {x : X} {U D S : Set X}

lemma Local.map (h : Local F x) : Filter.map F (𝓝 x) = 𝓝 (F x) :=
  (cdAt_flat_iff.mpr h.1).map_nhds_eq le_rfl (by rw [flat_jac]; exact h.2)

lemma Local.inj (h : Local F x) : ∃ U ∈ 𝓝 x, InjOn F U := by
  obtain ⟨e,hx,eq,-⟩ := (cdAt_flat_iff.mpr h.1).local_inverse' le_rfl
    (by rw [flat_jac]; exact h.2)
  exact ⟨e.source, e.open_source.mem_nhds hx, eq.symm ▸ e.injOn⟩

private lemma continuous_inv (o : IsOpen U) (i : InjOn F U)
    (h : ∀ y ∈ U, Local F y) (d : D ⊆ F '' U) :
    ContinuousOn (Function.invFunOn F U) D := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := d hz
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, i.leftInvOn_invFunOn hy, ← (h y hy).map, tendsto_map'_iff]
  exact tendsto_id.congr' ((o.eventually_mem hy).mono fun _ h' => (i.leftInvOn_invFunOn h').symm)

private lemma change_vars (o : IsOpen U) (i : InjOn F U) (h : ∀ y ∈ U, Local F y)
    (k : IsCompact D) (d : D ⊆ F '' U)
    {v σ φ : X → ℝ} {r : ℝ}
    (e : ∀ y ∈ U, v y / r = |(jacmat F y).det| * σ (F y))
    (hp : Probe (U ∩ F ⁻¹' D) φ) :
    mass φ v / r = ∫ z in D, φ (Function.invFunOn F U z) * σ z := by
  let W := U ∩ F ⁻¹' D
  have im : F '' W = D := by unfold W; rw [ image_inter_preimage, inter_eq_self_of_subset_right d]
  have m : MeasurableSet W := by
    have eq : Function.invFunOn F U '' D = W := by
      rw [← im, image_image]
      exact (image_congr (g := id) (fun y hy => i.leftInvOn_invFunOn hy.1)).trans (image_id W)
    rw [← eq]
    exact (k.image_of_continuousOn (continuous_inv o i h d)).measurableSet
  rw [hp.mass_eq v, ← integral_div]
  have j := integral_image_eq_integral_abs_det_fderiv_smul volume m
    (fun y hy => ((h y hy.1).1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (i.mono inter_subset_left) (fun z => φ (Function.invFunOn F U z) * σ z)
  rw [im] at j
  rw [j]
  refine setIntegral_congr_fun m fun y hy => ?_
  have det : (fderiv ℝ F y).det = (jacmat F y).det := by
    rw [← matCL_jacmat]
    exact LinearMap.det_toLin' _
  rw [Pi.mul_apply, mul_div_assoc, e _ hy.1, det, smul_eq_mul, i.leftInvOn_invFunOn hy.1]
  exact mul_left_comm ..

/-- Local profile volume convergence via a change of coordinates. -/
theorem vague_change {l : Filter ℕ} [l.NeBot] {q : Coeff} {w : ℕ → ℝ}
    {v : ℕ → X → ℝ} {H : ℕ → X → X} {σ : X → ℝ} {s : ℕ → X → ℝ}
    (lim : ∀ᶠ y in 𝓝 x, Tendsto (fun z => H z.1 z.2) (l ×ˢ 𝓝 y) (𝓝 (F y)))
    (approx : ∀ᶠ z in l ×ˢ 𝓝 x, Local (H z.1) z.2 ∧ ContinuousAt (v z.1) z.2 ∧
      v z.1 z.2 / w z.1 = |(jacmat (H z.1) z.2).det| * s z.1 (H z.1 z.2))
    (inj : ∃ B ∈ 𝓝 x, ∀ᶠ n in l, InjOn (H n) B)
    (model : ∀ᶠ y in 𝓝 x, Local F y ∧ 0 < Q q y ∧
      density q y = |(jacmat F y).det| * σ (F y))
    (slim : ∀ᶠ y in 𝓝 (F x), ContinuousAt σ y ∧
      Tendsto (fun z => s z.1 z.2) (l ×ˢ 𝓝 y) (𝓝 (σ y)))
    (sc : ∀ᶠ z in l ×ˢ 𝓝 (F x), ContinuousAt (s z.1) z.2) :
    ∃ S ∈ 𝓝 x, Vague S l v q w := by
  -- Fix common source U with open injections.
  obtain ⟨B,b,j⟩ := inj
  obtain ⟨C,c,i⟩ := model.self_of_nhds.1.inj
  obtain ⟨A,hA,E,hE,e⟩ := mem_prod_iff.mp approx
  obtain ⟨U,sub,o,xu⟩ := mem_nhds_iff.mp
    (inter_mem b (inter_mem c (inter_mem hE (lim.and model))))
  have iU : InjOn F U := i.mono fun _ hy => (sub hy).2.1
  have jU : ∀ᶠ n in l, InjOn (H n) U := j.mono fun _ jn => jn.mono fun _ hy => (sub hy).1
  have app (n) (hn : n ∈ A) (y) (hy : y ∈ U) := @e (n,y) ⟨hn, (sub hy).2.2.1⟩
  have tu (y) (hy : y ∈ U) := (sub hy).2.2.2.1
  have m (y) (hy : y ∈ U) := (sub hy).2.2.2.2
  have fc : ∀ y ∈ U, Local F y := fun y hy => (m y hy).1

  have cover {y} (hy : y ∈ U) {N} (hN : N ∈ 𝓝 y) :
      (∀ᶠ z in l ×ˢ 𝓝 (F y), z.2 ∈ H z.1 '' N) ∧ F '' N ∈ 𝓝 (F y) := by
    have yn := o.eventually_mem hy
    refine image_near_limit (yn.mono tu) ?_ (yn.mono fun _ hz => iU hz hy) hN
    filter_upwards [prod_mem_prod hA yn] with z hz
    exact (app _ hz.1 _ hz.2).1.map

  -- Inverse convergence near each point of the limiting image,
  -- by the same covering lemma.
  have inverse {z} (hz : z ∈ F '' U) : Tendsto
      (fun t => Function.invFunOn (H t.1) U t.2)
      (l ×ˢ 𝓝 z) (𝓝 (Function.invFunOn F U z)) := by
    obtain ⟨y,hy,rfl⟩ := hz
    rw [iU.leftInvOn_invFunOn hy]
    intro N hN
    rw [mem_map]
    filter_upwards [(cover hy (inter_mem (o.mem_nhds hy) hN)).1, tendsto_fst.eventually jU]
      with t ht ji
    obtain ⟨y',hy',ey⟩ := ht
    rw [mem_preimage, ← ey, ji.leftInvOn_invFunOn hy'.1]
    exact hy'.2

  -- A common compact neighborhood D contained in the images.
  have both := cover xu (o.mem_nhds xu)
  obtain ⟨L,nL,Y,nY,dy⟩ := mem_prod_iff.mp (both.1.and sc)
  obtain ⟨D, ⟨nD,k⟩, d⟩ := (compact_basis_nhds (F x)).mem_iff.mp
    (inter_mem nY (inter_mem both.2 slim))
  have dF : D ⊆ F '' U := fun _ hz => (d hz).2.1
  have dH (n) (hn : n ∈ L) : D ⊆ H n '' U := fun z hz => (@dy (n,z) ⟨hn,(d hz).1⟩).1

  -- Support tests on a fixed small neighborhood mapping into D.
  obtain ⟨P,nP,Q',nQ',toD⟩ := mem_prod_iff.mp (lim.self_of_nhds nD)
  let S := U ∩ F ⁻¹' D ∩ Q'
  refine ⟨S, inter_mem (inter_mem (o.mem_nhds xu) ((fc _ xu).1.continuousAt nD)) nQ',
    fun y hy => (m y hy.1.1).2.1, fun φ hp => ?_, fun φ hp => ?_⟩
  · filter_upwards [hA] with n hn
    exact hp.int (fun y hy => (app n hn y hy.1.1).2.1)
  · have lt := change_vars o iU fc k dF (r := 1) (v := density q) (σ := σ)
      (fun y hy => by rw [div_one]; exact (m y hy).2.2) (hp.mono inter_subset_left)
    rw [div_one] at lt
    rw [lt]
    let G (n : ℕ) (z : X) := φ (Function.invFunOn (H n) U z) * s n z
    refine (compact_integral (G := G) k
      ((hp.cont.comp_continuousOn (continuous_inv o iU fc dF)).mul
        (fun z hz => (d hz).2.2.1.continuousWithinAt)) ?_ ?_).congr' ?_
    · filter_upwards [hA,nL,jU] with n hn hL ji
      have ih := continuous_inv o ji (fun y hy => (app n hn y hy).1) (dH n hL)
      have sh : ContinuousOn (s n) D := fun z hz =>
        (@dy (n,z) ⟨hL,(d hz).1⟩).2.continuousWithinAt
      exact ((hp.cont.comp_continuousOn ih).mul sh).integrableOn_compact k
    · exact fun z hz => (((hp.cont.tendsto _).comp (inverse (dF hz))).mul (d hz).2.2.2).mono_left
        (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    · filter_upwards [hA,nL,jU,nP] with n hn hL ji np
      exact (change_vars o ji (fun y hy => (app n hn y hy).1) k (dH n hL)
        (fun y hy => (app n hn y hy).2.2)
        (hp.mono fun y hy => ⟨hy.1.1,@toD (n,y) ⟨np,hy.2⟩⟩)).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
