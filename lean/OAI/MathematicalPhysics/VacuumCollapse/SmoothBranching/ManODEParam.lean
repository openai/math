module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Dependence on external parameters

Parametric version of `Evolution.Good.tendsCAt_flowMap`. As there, we apply
the implicit function theorem for `pathResidual`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff unitInterval

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ι : Type*} {l : Filter ι} {k : ℕ∞ω} {s t : ℝ} {x : E} {a : A}
  {D : A → Set (ℝ × E)} {D' : ι → A → Set (ℝ × E)}
  {v : A → ℝ × E → E} {w : ι → A → ℝ × E → E}

local notation "Par" => A × ℝ × E × ℝ
local notation "PathX" => C(I, E)
local notation "P" a => ode (D a) (v a)
local notation "Q" i:arg a:arg => ode (D' i a) (w i a)

attribute [local irreducible] pathPrimitive

omit [CompleteSpace A] in
lemma tendsCAt_pathResidual_param {p : Par × PathX}
    (hk : k ≠ ω) (hv : ∀ u, TendsCAt k l (fun i => Function.uncurry (w i))
      (Function.uncurry v) (p.1.1, pathTrack (p.1.2, p.2) u)) :
    TendsCAt k l (fun i q => pathResidual (w i q.1.1) (q.1.2, q.2))
      (fun q => pathResidual (v q.1.1) (q.1.2, q.2)) p := by
  have i := tendsCAt_id (n := k) (l := l) (x := p)
  have iy := i.fst.snd
  have ht := ((i.fst.fst.clm (pathConstL I)).prodMk
    ((iy.prodMk i.snd).clm pathTrack)).clm pathProdL
  have hn := ht.andThen (TendsCAt.nem (fun u => hv u) hk)
  have hr := (((iy.snd.snd.sub iy.fst).smul hn).clm pathPrimitive)
  exact (i.snd.sub hr).sub (iy.snd.fst.clm (pathConstL I))

omit [CompleteSpace A] in
private lemma flow_near {p : Par} {γ : PathX} {g : ι → Par → PathX}
    (hi : ∀ᶠ z in l ×ˢ 𝓝 p.1, (Q z.1 z.2).Good)
    (h : ∀ u, ∀ᶠ z in l ×ˢ 𝓝 (p.1, pathTrack (p.2, γ) u),
      z.2.2 ∈ D' z.1 z.2.1 ∧ ContinuousAt (Function.uncurry (w z.1)) z.2)
    (hg : Tendsto (fun z : ι × Par => g z.1 z.2) (l ×ˢ 𝓝 p) (𝓝 γ))
    (hr : ∀ᶠ z in l ×ˢ 𝓝 p, pathResidual (w z.1 z.2.1) (z.2.2, g z.1 z.2) = 0) :
    ∀ᶠ z in l ×ˢ 𝓝 p, z.2.2 ∈ (Q z.1 z.2.1).flowSet ∧
      g z.1 z.2 1 = (Q z.1 z.2.1).flowMap z.2.2 := by
  have i := tendsto_snd (f := l) (g := 𝓝 p)
  have ht := pathProdL.continuous.continuousAt.tendsto.comp
    (((pathConstL I).continuous.continuousAt.tendsto.comp i.fst_nhds).prodMk_nhds
      (pathTrack.continuous.continuousAt.tendsto.comp (i.snd_nhds.prodMk_nhds hg)))
  have h' := eventually_all_path
    (γ := pathProdL (pathConstL I p.1, pathTrack (p.2, γ))) (fun u => h u)
  filter_upwards [(tendsto_fst.prodMk i.fst_nhds).eventually hi, hr,
    (tendsto_fst.prodMk ht).eventually h'] with z hi hr hm
  obtain ⟨hl, he⟩ := hi.flowPath_eq_of_residual hr fun u =>
    ⟨(hm u).1, ContinuousAt.comp (f := fun y => (z.2.1, y)) (hm u).2
      (continuousAt_const.prodMk continuousAt_id)⟩
  exact ⟨hl, he ▸ hi.flowPath_one hl⟩

attribute [local irreducible] pathResidual pathTrack Evolution.flowPath
/-- Smooth convergence locally at a living trajectory with an external parameter.
Both families need a joint local domain condition. -/
theorem tendsCAt_flowMap_param
    (hl : (P a).Lives s x t)
    (h : ∀ᶠ b in 𝓝 a, (P b).Good) (hi : ∀ᶠ z in l ×ˢ 𝓝 a, (Q z.1 z.2).Good)
    (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hd₀ : ∀ u ∈ uIcc s t, ∀ᶠ y in 𝓝 (a, u, (P a).flow s x u), y.2 ∈ D y.1)
    (hd : ∀ u ∈ uIcc s t, ∀ᶠ z in l ×ˢ 𝓝 (a, u, (P a).flow s x u), z.2.2 ∈ D' z.1 z.2.1)
    (hv : ∀ u ∈ uIcc s t, TendsCAt k l (fun i => Function.uncurry (w i))
      (Function.uncurry v) (a, u, (P a).flow s x u)) :
    TendsCAt k l (fun i p => (Q i p.1).flowMap p.2)
      (fun p => (P p.1).flowMap p.2) (a, s, x, t) ∧
      (∀ᶠ z in l ×ˢ 𝓝 (a, s, x, t), z.2.2 ∈ (Q z.1 z.2.1).flowSet) ∧
      (∀ᶠ p in 𝓝 (a, s, x, t), p.2 ∈ (P p.1).flowSet) := by
  let p := (a, s, x, t)
  let γ := (P a).flowPath p.2
  let η := pathTrack (p.2, γ)
  have ha := h.self_of_nhds
  have eη (u : I) : η u = (pathTime s t u, (P a).flow s x (pathTime s t u)) :=
    (pathTrack_apply ..).trans (Prod.ext rfl (ha.flowPath_apply hl u))
  have heta (u : I) : TendsCAt k l (fun i => Function.uncurry (w i))
      (Function.uncurry v) (a, η u) := by rw [eη]; exact hv _ (pathTime_mem ..)
  have hf := tendsCAt_pathResidual_param (p := (p, γ)) hk' heta
  have hc u (hu : u ∈ uIcc s t) : ContDiffAt ℝ k (v a) (u, (P a).flow s x u) :=
    (hv u hu).contDiffAt.comp (f := fun y => (a, y)) _ (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨g, g₀, hg, he, hr, hr₀, -⟩ := hf.exists_implicit hk
    (ha.pathResidual_flowPath hl (fun u hu => (hc u hu).continuousAt))
    (isInvertible_pathResidual (v := v a) (p := (s, x, t)) (γ := γ)
      (ha.along_pathTrack hl (fun u hu => (hc u hu).of_le hk)))
  have hd' (u : I) : ∀ᶠ z in l ×ˢ 𝓝 (a, η u), z.2.2 ∈ D' z.1 z.2.1 :=
    by rw [eη]; exact hd _ (pathTime_mem ..)
  have h' := flow_near (D' := D') (w := w) (g := g) hi (p := p) (γ := γ)
    (fun u => (hd' u).and (heta u).eventually_continuousAt)
    (he ▸ hg.tendsto) hr
  have hd₀' (u : I) : ∀ᶠ y in 𝓝 (a, η u), y.2 ∈ D y.1 :=
    by rw [eη]; exact hd₀ _ (pathTime_mem ..)
  have ht : Tendsto g₀ (𝓝 p) (𝓝 γ) := he ▸ hg.contDiffAt.continuousAt.tendsto
  have h₀ := flow_near (l := pure ()) (D' := fun _ => D) (w := fun _ => v)
    (p := p) (γ := γ) (g := fun _ => g₀) (tendsto_snd.eventually h)
    (fun u => tendsto_snd.eventually ((hd₀' u).and (heta u).eventually_continuousAt₀))
    (ht.comp tendsto_snd) (tendsto_snd.eventually hr₀)
  have ht₀ : Tendsto (fun y => ((), y)) (𝓝 p) (pure () ×ˢ 𝓝 p) :=
    tendsto_const_pure.prodMk tendsto_id
  have h₀' := ht₀.eventually h₀
  exact ⟨(hg.clm (ContinuousMap.evalCLM ℝ 1)).congr
      (h'.mono fun _ => And.right) (h₀'.mono fun _ => And.right),
    h'.mono fun _ => And.left, h₀'.mono fun _ => And.left⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
