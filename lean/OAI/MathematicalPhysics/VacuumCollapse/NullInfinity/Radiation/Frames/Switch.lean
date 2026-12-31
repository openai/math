module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.SwitchAPI
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Inverse
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Induced
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Mobius
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two round markings differ by a conformal relabeling

Compose the new marking with the old inverse (both smooth).
Comparison of the induced degenerate metrics shows the map
preserves generators; the slope along a generator is the conformal
factor (gradient condition), hence constant there by the angular
cut equations.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching

open SmoothBranching.News SmoothBranching.NP Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

namespace Change
open SmoothBranching.Extensions

variable {p : V 4} {H : V 4 → V 4}

lemma tangent (hp : p ∈ cyl) (hm : ∀ᶠ y in 𝓝[cyl] p, H y ∈ cyl) (dh : DifferentiableAt ℝ H p) :
    sp (H p) ⬝ᵥ sp (pd 0 H p) = 0 ∧ ∀ i, sp (H p) ⬝ᵥ sp (da i H p) = 0 := by
  have hx := hm.self_of_nhdsWithin hp
  let F : V 4 → ℝ := rad ∘ sp
  have e : F ∘ H =ᶠ[𝓝[cyl] p] (fun _ => 1) := hm
  have hr := differentiableAt_rad (cyl_sp_ne hx)
  have hd : DifferentiableAt ℝ F (H p) := hr.comp _ (differentiable_sp _)
  have d x : fderiv ℝ F (H p) x = sp (H p) ⬝ᵥ sp x := by
    dsimp only [F]
    rw [fderiv_comp _ hr (differentiable_sp _), ContinuousLinearMap.comp_apply,
        fderiv_rad (cyl_sp_ne hx), dir_eq (mem_cyl.mp hx),
        show sp = ⇑(spCLM 3) from rfl, ContinuousLinearMap.fderiv]
  constructor
  · rw [← d, ← pd_comp hd dh, pd0_congr hp e (hd.comp _ dh) (differentiableAt_const _), pd_const]
  · intro i
    rw [← d, ← da_comp' hd dh, da_congr hp e (hd.comp _ dh) (differentiableAt_const _), da,
        fderiv_fun_const]; rfl

structure RespectAt (H : V 4 → V 4) (p : V 4) : Prop where
  mem : H p ∈ cyl
  cd : ContDiffAt ℝ ∞ H p
  generator : sp (pd 0 H p) = 0
  pos : 0 < pd 0 H p 0
  tan : ∀ i, sp (H p) ⬝ᵥ sp (da i H p) = 0
  cut : ∀ i j, sp (da i H p) ⬝ᵥ sp (da j H p) = pd 0 H p 0 ^ 2 * q p i j

variable {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {z v z' : V 4 → V 4} {w w' : V 4 → ℝ}

lemma respects (hf : OnFace g Ω) (hz : Parametrizes z) (hr : Round g Ω z w v)
    (hp : p ∈ cyl) (hm : ∀ᶠ y in 𝓝[cyl] p, WeakAt g Ω z' w' y)
    (hc : ContDiffAt ℝ ∞ H p) (he : ∀ᶠ y in 𝓝[cyl] p, H y ∈ cyl ∧ z' y = z (H y)) :
    RespectAt H p ∧ pd 0 H p 0 * w' p = w (H p) := by
  obtain ⟨hx, e⟩ := he.self_of_nhdsWithin hp
  have h := based_of_round hf hz hr hx
  have k := based hf hp hm
  have dz := h.cd.differentiableAt infinity
  have dz' := k.cd.differentiableAt infinity
  have dh := hc.differentiableAt infinity
  obtain ⟨ht, ha⟩ := tangent hp (he.mono fun _ => And.left) dh
  have ee : z' =ᶠ[𝓝[cyl] p] z ∘ H := he.mono fun _ => And.right
  have t := (pd0_congr hp ee dz' (dz.comp p dh)).trans (pd_comp dz dh)
  have ax : sp (pd 0 H p) = 0 := dotProduct_self_eq_zero.mp (by
    rw [← h.metric ht ht, ← t, ← e, k.ll, mul_zero])
  rw [fderiv_tangent _ ht, ax] at t
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at t
  have ew : pd 0 H p 0 * w' p = w (H p) := by
    let x := v (H p)
    have ne : bil (g (z (H p))) (pd 0 z (H p)) x ≠ 0 := by
      intro hh
      have y := (hr _ hx).transverse
      rw [bil_comm h.symm, hh, mul_zero] at y
      exact zero_ne_one y
    have et := k.gradient x
    rw [t, e, h.gradient, bil_smul_left, ← mul_assoc] at et
    rw [mul_comm]
    exact mul_right_cancel₀ ne et.symm
  refine ⟨⟨hx, hc, ax, ?_, ha, ?_⟩, ew⟩
  · exact pos_of_mul_pos_left (ew.symm ▸ h.positive) k.positive.le
  · intro i j
    have d l := (da_congr hp ee dz' (dz.comp p dh) l).trans (da_comp' dz dh l)
    rw [← h.metric (ha i) (ha j), ← d, ← d, ← e, ← ew, mul_pow, mul_assoc, k.cut]

variable {s : Set ℝ}

lemma germ (ho : IsOpen s) (hs : p 0 ∈ s) : ∀ᶠ y in 𝓝[cyl] p, y ∈ cyl ∧ y 0 ∈ s :=
  Eventually.and self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((continuous_apply _).continuousAt (ho.mem_nhds hs)))

lemma const (ho : IsOpen s) (hc : Convex ℝ s)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    {x y} (hx : x ∈ s) (hy : y ∈ s) (hd : ∀ t ∈ s, HasDerivAt f 0 t) :
    f x = f y :=
  hc.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [fderivWithin_of_isOpen ho ht, (hd t ht).hasFDerivAt.fderiv]; ext; simp)
    hx hy

lemma label (ho : IsOpen s) (hc : Convex ℝ s) (hne : s.Nonempty)
    (h : ∀ p ∈ cyl, p 0 ∈ s → RespectAt H p) :
    ∃ l : Label, l.Conformal ∧ ∀ p ∈ cyl, p 0 ∈ s →
      H p = l.map p ∧ pd 0 H p 0 = l.b (sp p) := by
  obtain ⟨r, hr⟩ := hne
  let ψ := fun n => sp (H (tx r n))
  let b := fun n => pd 0 H (tx r n) 0
  let c := fun n => H (tx r n) 0 - b n * r
  have h₀ {n} (hn : n ∈ sky) : RespectAt H (tx r n) := h _ (tx_mem_cyl.mpr hn) hr
  have cd {n} (hn : n ∈ sky) : ContDiffAt ℝ ∞ (fun n => H (tx r n)) n :=
    (h₀ hn).cd.comp n (contDiffAt_const.tx contDiffAt_id)
  have cb n (hn : n ∈ sky) : ContDiffAt ℝ ∞ b n :=
    contDiffAt_pi.mp (((h₀ hn).cd.pd 0 (by decide)).comp n
      (contDiffAt_const.tx contDiffAt_id)) 0
  have cψ n (hn : n ∈ sky) : ContDiffAt ℝ ∞ ψ n :=
    contDiff_sp.contDiffAt.comp n (cd hn)

  -- A single sky diffeomorphism.
  have angle {p : V 4} (hp : p ∈ cyl) (ht : p 0 ∈ s) : sp (H p) = ψ (sp p) := by
    nth_rw 1 [← tx_sp p]
    refine const ho hc (fun u => sp (H (tx u (sp p)))) ht hr (fun u hu => ?_)
    have he := h (tx u (sp p)) (tx_mem_cyl.mpr hp) hu
    have dh := he.cd.differentiableAt infinity
    have ds := (spCLM 3).differentiableAt (x := H (tx u (sp p)))
    have d := hasDerivAt_tx_left (ds.comp _ dh)
    rw [pd_comp ds dh, ContinuousLinearMap.fderiv] at d
    rw [← he.generator]
    exact d
  have ang {p : V 4} (hp : p ∈ cyl) (ht : p 0 ∈ s) i :
      da i (ψ ∘ sp) (tx 0 (sp p)) = sp (da i H p) := by
    have dp := (cψ (sp p) hp).differentiableAt infinity
    have e : ψ ∘ sp =ᶠ[𝓝[cyl] p] spCLM 3 ∘ H :=
      (germ ho ht).mono fun _ hy => (angle hy.1 hy.2).symm
    have dh := (h p hp ht).cd.differentiableAt infinity
    have ds := (spCLM 3).differentiableAt (x := H p)
    rw [← da_sp_comp dp, da_congr hp e (dp.comp _ (differentiable_sp _)) (ds.comp _ dh),
        da_comp' ds dh, ContinuousLinearMap.fderiv]
    rfl
  have ang₀ {n} (hn : n ∈ sky) i : da i (ψ ∘ sp) (tx 0 n) = sp (da i H (tx r n)) := by
    simpa only [sp_tx] using ang (p := tx r n) (tx_mem_cyl.mpr hn) hr i
  have sky' : SkyDiffeo ψ := by
    refine Mobius.sky_diffeo (fun _ hn => (h₀ hn).mem) cψ cb (fun _ hn => (h₀ hn).pos)
      (fun n hn i => ?_) (fun n hn i j => ?_)
    · rw [ang₀ hn]
      exact (h₀ hn).tan i
    · rw [ang₀ hn, ang₀ hn, (h₀ hn).cut]
      simp only [b, q, sp_tx]

  have cc {n} (hn : n ∈ sky) : ContDiffAt ℝ ∞ c n :=
    (contDiffAt_pi.mp (cd hn) 0).sub ((cb n hn).mul contDiffAt_const)
  let l : Label := ⟨b, c, ψ, fun hn => (h₀ hn).pos, fun hn => cb _ hn, cc, sky'⟩
  have gram {p : V 4} (hp : p ∈ cyl) i j :
      l.J (sp p) i ⬝ᵥ l.J (sp p) j = b (sp p) ^ 2 * q p i j := by
    change da i (ψ ∘ sp) _ ⬝ᵥ da j (ψ ∘ sp) _ = _
    rw [ang₀ hp, ang₀ hp, (h₀ hp).cut]
    simp only [b, q, sp_tx]

  -- The slope is constant along each generator.
  have slope {p : V 4} (hp : p ∈ cyl) (ht : p 0 ∈ s) : pd 0 H p 0 = b (sp p) := by
    have he := h p hp ht
    apply (sq_eq_sq₀ he.pos.le (h₀ hp).pos.le).mp
    change _ = b (sp p) ^ 2
    apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    rw [← q_trace hp, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← he.cut, ← ang hp ht]
      exact gram hp i i
  refine ⟨l, fun hp => Matrix.ext (gram hp), fun p hp ht => ⟨?_, slope hp ht⟩⟩
  have time : H p 0 - b (sp p) * p 0 = c (sp p) := by
    nth_rw 1 [← tx_sp p]
    refine const ho hc (fun u => H (tx u (sp p)) 0 - b (sp p) * u) ht hr (fun u hu => ?_)
    have hx : tx u (sp p) ∈ cyl := tx_mem_cyl.mpr hp
    have dh := (h _ hx hu).cd.differentiableAt infinity
    have d := (hasDerivAt_tx_left (differentiableAt_pi.mp dh 0)).fun_sub
      ((hasDerivAt_id' u).const_mul (b (sp p)))
    rwa [pd_apply dh, slope hx hu, sp_tx, mul_one, sub_self] at d
  exact (tx_sp (H p)).symm.trans (congrArg₂ tx (sub_eq_iff_eq_add'.mp time) (angle hp ht))

end Change

open Change

public theorem switchAPI : SwitchAPI where
  switch {g Ω z w v z' w' s} ho hc hne hf hz hr hm := by
    obtain ⟨k, hk⟩ := Inverse.marking hz
    let H := k ∘ z'
    have match_eq {p : V 4} (hp : p ∈ cyl) (ht : p 0 ∈ s) : H p ∈ cyl ∧ z' p = z (H p) := by
      have hx := hk _ (hm p hp ht).mem
      exact ⟨hx.1, hx.2.1.symm⟩
    have claim {p : V 4} (hp : p ∈ cyl) (ht : p 0 ∈ s) :
        RespectAt H p ∧ pd 0 H p 0 * w' p = w (H p) := by
      have h := hm p hp ht
      exact respects hf hz hr hp ((germ ho ht).mono fun _ hy => hm _ hy.1 hy.2)
        ((hk _ h.mem).2.2.comp p h.cd)
        ((germ ho ht).mono fun _ hy => match_eq hy.1 hy.2)
    obtain ⟨l, hl, he⟩ := label ho hc hne (fun _ hp ht => (claim hp ht).1)
    refine ⟨l, hl, fun p hp ht => ?_⟩
    obtain ⟨e, t⟩ := he p hp ht
    rw [← e]
    refine ⟨(match_eq hp ht).2, ?_⟩
    rw [← (claim hp ht).2, t, Label.a, inv_mul_cancel_left₀ (l.pos hp).ne']

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames
