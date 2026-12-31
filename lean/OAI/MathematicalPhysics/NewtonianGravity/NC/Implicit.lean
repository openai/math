module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Newton
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Est

open Set Metric Filter
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

universe u
variable {α : Type u} {C : Ctx α}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]
attribute [local instance] Coord.finiteDimensional

section
variable {x : α → E} {f : α → E → F} {x₀ : E} {r : ℝ}

/-- NC root if chosen near enough to a reference point (not necessarily computable). -/
theorem RunsR.of_root_ball
    (M : ℝ) (hr : 0 < r) (hsmall : M * M * r ≤ 1 / 2)
    (hf : RunsROn .nc C f (fun _ => ball x₀ (2 * r)))
    (h : ∀ᶠ a in C.l,
      f a (x a) = 0 ∧
      dist (x a) x₀ ≤ r / 4 ∧
      (fderiv ℝ (f a) (x a)).IsInvertible ∧
      ‖(fderiv ℝ (f a) (x a)).inverse‖ ≤ M ∧
      ∀ y ∈ ball x₀ (2 * r), CBound 2 (f a) y M) :
    RunsR .nc C x := by
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp (dense_ncConst E x₀) _
    (ball_mem_nhds _ (show 0 < r / 4 by positivity))
  have sub : ∀ᶠ a in C.l, ball (x a) r ⊆ ball x₀ (2*r) :=
    h.mono fun _ h => ball_subset_ball' (by est [h.2.1, hr])
  refine RunsV.of_root (.const _) (.const _) (.const hr) (.const _)
    (NCConst.runsR_nc hz' C).v (hf.mono sub).v (.const M) (.const M) ?_
  filter_upwards [h, sub] with a h sub
  obtain ⟨he, hx, hi, hm, hb⟩ := h
  refine ⟨he, by est [hx, mem_ball.mp hz, dist_triangle z x₀ (x a), dist_comm x₀ (x a)],
    hi, hm, hsmall, fun y hy => ?_⟩
  have d := hb y (sub hy)
  exact ⟨d.contDiffAt, d.bound 2 le_rfl⟩

variable {s : Set E}

omit [NormedSpace ℝ E] [Coord E] in
private theorem exists_small_ball (hs : s ∈ 𝓝 x₀) (M : ℝ) :
    ∃ r > 0, M*M*r ≤ 1 / 2 ∧ ball x₀ (2*r) ⊆ s := by
  obtain ⟨d, hd, hd'⟩ := Metric.mem_nhds_iff.mp hs
  let r := min (d / 2) (1 / (2*M^2 + 1))
  exact ⟨r, lt_min (half_pos hd) (by positivity),
    by est [show r ≤ _ from min_le_right ..],
    (ball_subset_ball (by est [show r ≤ _ from min_le_left ..])).trans hd'⟩

theorem RunsR.of_root_local
    (hx : Tendsto x C.l (𝓝 x₀))
    (hs : s ∈ 𝓝 x₀)
    (hf : RunsROn .nc C f (fun _ => s))
    (M : ℝ)
    (h : ∀ᶠ a in C.l,
      f a (x a) = 0 ∧
      (fderiv ℝ (f a) (x a)).IsInvertible ∧
      ‖(fderiv ℝ (f a) (x a)).inverse‖ ≤ M ∧
      ∀ y ∈ s, CBound 2 (f a) y M) :
    RunsR .nc C x := by
  obtain ⟨r, hr, hm, sub⟩ := exists_small_ball hs M
  refine RunsR.of_root_ball M hr hm (hf.mono (Eventually.of_forall fun _ => sub)) ?_
  filter_upwards [h, hx.eventually (closedBall_mem_nhds x₀
    (show 0 < r / 4 by positivity))] with a h hx
  exact ⟨h.1, hx, h.2.1, h.2.2.1, fun y hy => h.2.2.2 y (sub hy)⟩

private def Regular (M : ℝ) (g : E → F) (y : E) : Prop :=
  (fderiv ℝ g y).IsInvertible ∧ ‖(fderiv ℝ g y).inverse‖ ≤ M ∧ CBound 2 g y M

omit [Coord F] in
private theorem eventually_regular {l : Filter α} {p : E → F}
    (hc : CConv 2 l x₀ f p)
    (hd : (fderiv ℝ p x₀).IsInvertible) :
    ∃ M, ∀ᶠ z in l ×ˢ 𝓝 x₀, Regular M (f z.1) z.2 := by
  have ht := (hc.fderiv (k' := 1) le_rfl).tendsto
  have hi : ∀ᶠ z in l ×ˢ 𝓝 x₀, (fderiv ℝ (f z.1) z.2).IsInvertible :=
    ht.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hd)
  obtain ⟨M, hM⟩ := exists_gt ‖(fderiv ℝ p x₀).inverse‖
  have hm := (((hd.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp ht).norm
    ).eventually (ge_mem_nhds hM)
  obtain ⟨K, _, hk⟩ := hc.eventually_bound 2 le_rfl
  refine ⟨max M K, ?_⟩
  filter_upwards [hi, hm, hk] with z hi hm hk
  exact ⟨hi, le_max_of_le_left hm, hk.contDiffAt,
    fun j hj => le_max_of_le_right (hk.bound j hj)⟩

theorem RunsR.of_root_conv {p : E → F}
    (hx : Tendsto x C.l (𝓝 x₀))
    (hs : s ∈ 𝓝 x₀)
    (hf : RunsROn .nc C f (fun _ => s))
    (hc : CConv 2 C.l x₀ f p)
    (hd : (fderiv ℝ p x₀).IsInvertible)
    (he : ∀ᶠ a in C.l, f a (x a) = 0) :
    RunsR .nc C x := by
  obtain ⟨M, h⟩ := eventually_regular hc hd
  obtain ⟨u, hu, t, ht, hub⟩ := mem_prod_iff.mp h
  refine RunsR.of_root_local hx (inter_mem hs ht)
    (hf.mono (Eventually.of_forall fun _ => inter_subset_left)) M ?_
  filter_upwards [hu, hx.eventually ht, he] with a hu hx he
  have hr y (hy : y ∈ t) : Regular M (f a) y := hub (a := (a,y)) ⟨hu, hy⟩
  exact ⟨he, (hr _ hx).1, (hr _ hx).2.1, fun y hy => (hr y hy.2).2.2⟩

end

variable {x : E} {y : F}

/-- NC implicit functions with local uniform bounds in the solved variable. This variant
chooses a neighborhood that works simultaneously in all contexts landing eventually in `A`. -/
theorem RunsROn.of_implicit_bound_uniform' {l : Filter α}
    {s : Set (E × F)} {f : α → E × F → G} {g : α → E → F}
    (hs : s ∈ 𝓝 (x, y))
    (hg : Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y))
    (he : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 (z.2, g z.1 z.2) = 0)
    (M : ℝ)
    (h : ∀ᶠ z in (l ×ˢ 𝓝 x) ×ˢ 𝓝 y,
      let q := fun b => f z.1.1 (z.1.2, b)
      (fderiv ℝ q z.2).IsInvertible ∧ ‖(fderiv ℝ q z.2).inverse‖ ≤ M ∧
        CBound 2 q z.2 M) :
    ∃ t ∈ 𝓝 x, ∃ A ∈ l, ∀ {ι : Type u} {D : Ctx ι} {a : ι → α},
      (∀ᶠ i in D.l, a i ∈ A) →
      RunsROn .nc D (fun i => f (a i)) (fun _ => s) →
      RunsROn .nc D (fun i => g (a i)) (fun _ => t) := by
  have hs' : ∀ᶠ z in (l ×ˢ 𝓝 x) ×ˢ 𝓝 y, (z.1.2, z.2) ∈ s :=
    ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually hs
  obtain ⟨v, hv, w, hw, hvw⟩ := mem_prod_iff.mp (hs'.and h)
  obtain ⟨r, hr, hm, sub⟩ := exists_small_ball hw M
  have hc := hg.eventually (closedBall_mem_nhds y (show 0 < r / 4 by positivity))
  obtain ⟨u, hu, t, ht, hut⟩ := mem_prod_iff.mp (he.and (hc.and (eventually_mem_set.mpr hv)))
  refine ⟨t, ht, u, hu, ?_⟩
  intro ι _ a ha hf β D p hp z hz hzt
  have hz' := ((hp.tendsto.eventually ha).and hzt).mono fun b h =>
    hut (a := (a (p b), z b)) h
  let q b := fun y' => f (a (p b)) (z b, y')
  have hreg : ∀ᶠ b in D.l, ∀ y' ∈ ball y (2*r), (z b, y') ∈ s ∧ Regular M (q b) y' :=
    hz'.mono fun b h y' hy' => hvw (a := ((a (p b), z b), y')) ⟨h.2.2, sub hy'⟩
  refine RunsR.of_root_ball (x₀ := y) (f := q) M hr hm ?_ ?_
  · intro _ _ p' hp' a ha ha'
    exact hf (hp.trans hp') ((hz.lift hp').pair ha)
      (((hp'.tendsto.eventually hreg).and ha').mono fun _ h => (h.1 _ h.2).1)
  · filter_upwards [hz', hreg] with b hz' hreg
    have d := (hreg _ (closedBall_subset_ball (show r / 4 < 2*r by est [hr]) hz'.2.1)).2
    exact ⟨hz'.1, hz'.2.1, d.1, d.2.1, fun y hy => (hreg y hy).2.2.2⟩

/-- NC implicit functions with convergence. Preserves NC evaluation on a fixed
neighborhood. This variant chooses a neighborhood that works simultaneously in all
contexts landing eventually in `A`. -/
theorem RunsROn.of_implicit_uniform' {l : Filter α}
    {s : Set (E × F)} {f : α → E × F → G} {p : E × F → G} {g : α → E → F}
    (hs : s ∈ 𝓝 (x, y))
    (hc : CConv 2 l (x, y) f p)
    (hd : (fderiv ℝ (fun z => p (x, z)) y).IsInvertible)
    (hg : Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y))
    (he : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 (z.2, g z.1 z.2) = 0) :
    ∃ t ∈ 𝓝 x, ∃ A ∈ l, ∀ {ι : Type u} {D : Ctx ι} {a : ι → α},
      (∀ᶠ i in D.l, a i ∈ A) →
      RunsROn .nc D (fun i => f (a i)) (fun _ => s) →
      RunsROn .nc D (fun i => g (a i)) (fun _ => t) := by
  have hc' : CConv 2 (l ×ˢ 𝓝 x) y (fun z b => f z.1 (z.2, b)) (fun b => p (x, b)) :=
    ((cConv_const tendsto_snd).prodMk cConv_id).post (hc.reindex tendsto_fst)
  obtain ⟨M, h⟩ := eventually_regular hc' hd
  exact RunsROn.of_implicit_bound_uniform' hs hg he M h

/-- NC implicit functions with local uniform bounds in the solved variable. This variant
chooses a neighborhood that works simultaneously in all contexts mapping to `l`. -/
theorem RunsROn.of_implicit_bound_uniform {l : Filter α}
    {s : Set (E × F)} {f : α → E × F → G} {g : α → E → F}
    (hs : s ∈ 𝓝 (x, y))
    (hg : Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y))
    (he : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 (z.2, g z.1 z.2) = 0)
    (M : ℝ)
    (h : ∀ᶠ z in (l ×ˢ 𝓝 x) ×ˢ 𝓝 y,
      let q := fun b => f z.1.1 (z.1.2, b)
      (fderiv ℝ q z.2).IsInvertible ∧ ‖(fderiv ℝ q z.2).inverse‖ ≤ M ∧
        CBound 2 q z.2 M) :
    ∃ t ∈ 𝓝 x, ∀ {ι : Type u} {D : Ctx ι} {a : ι → α}, Tendsto a D.l l →
      RunsROn .nc D (fun i => f (a i)) (fun _ => s) →
      RunsROn .nc D (fun i => g (a i)) (fun _ => t) := by
  obtain ⟨t, ht, u, hu, htu⟩ := RunsROn.of_implicit_bound_uniform' hs hg he M h
  exact ⟨t, ht, fun ha => htu (ha.eventually hu)⟩

/-- NC implicit functions with convergence. Preserves NC evaluation on a fixed
neighborhood. This variant chooses a neighborhood that works simultaneously in all
contexts mapping to `l`. -/
theorem RunsROn.of_implicit_uniform {l : Filter α}
    {s : Set (E × F)} {f : α → E × F → G} {p : E × F → G} {g : α → E → F}
    (hs : s ∈ 𝓝 (x, y))
    (hc : CConv 2 l (x, y) f p)
    (hd : (fderiv ℝ (fun z => p (x, z)) y).IsInvertible)
    (hg : Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y))
    (he : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 (z.2, g z.1 z.2) = 0) :
    ∃ t ∈ 𝓝 x, ∀ {ι : Type u} {D : Ctx ι} {a : ι → α}, Tendsto a D.l l →
      RunsROn .nc D (fun i => f (a i)) (fun _ => s) →
      RunsROn .nc D (fun i => g (a i)) (fun _ => t) := by
  obtain ⟨t, ht, u, hu, htu⟩ := RunsROn.of_implicit_uniform' hs hc hd hg he
  exact ⟨t, ht, fun ha => htu (ha.eventually hu)⟩

/-- NC implicit functions with local uniform bounds in the solved variable. -/
theorem RunsROn.of_implicit_bound
    {s : Set (E × F)} {f : α → E × F → G} {g : α → E → F}
    (hf : RunsROn .nc C f (fun _ => s))
    (hs : s ∈ 𝓝 (x, y))
    (hg : Tendsto (fun z => g z.1 z.2) (C.l ×ˢ 𝓝 x) (𝓝 y))
    (he : ∀ᶠ z in C.l ×ˢ 𝓝 x, f z.1 (z.2, g z.1 z.2) = 0)
    (M : ℝ)
    (h : ∀ᶠ z in (C.l ×ˢ 𝓝 x) ×ˢ 𝓝 y,
      let q := fun b => f z.1.1 (z.1.2, b)
      (fderiv ℝ q z.2).IsInvertible ∧ ‖(fderiv ℝ q z.2).inverse‖ ≤ M ∧
        CBound 2 q z.2 M) :
    ∃ t ∈ 𝓝 x, RunsROn .nc C g (fun _ => t) := by
  obtain ⟨t, ht, ht'⟩ := RunsROn.of_implicit_bound_uniform hs hg he M h
  exact ⟨t, ht, ht' tendsto_id hf⟩

/-- NC implicit functions with convergence. Preserves NC evaluation on a fixed
neighborhood. -/
theorem RunsROn.of_implicit
    {s : Set (E × F)} {f : α → E × F → G} {p : E × F → G} {g : α → E → F}
    (hf : RunsROn .nc C f (fun _ => s))
    (hs : s ∈ 𝓝 (x, y))
    (hc : CConv 2 C.l (x, y) f p)
    (hd : (fderiv ℝ (fun z => p (x, z)) y).IsInvertible)
    (hg : Tendsto (fun z => g z.1 z.2) (C.l ×ˢ 𝓝 x) (𝓝 y))
    (he : ∀ᶠ z in C.l ×ˢ 𝓝 x, f z.1 (z.2, g z.1 z.2) = 0) :
    ∃ t ∈ 𝓝 x, RunsROn .nc C g (fun _ => t) := by
  obtain ⟨t, ht, ht'⟩ := RunsROn.of_implicit_uniform hs hc hd hg he
  exact ⟨t, ht, ht' tendsto_id hf⟩

namespace NCAt

variable {f : E × F → G}

private theorem fixed_conv {p : E → F} (hp : NCAt p x) (l : Filter α) :
    CConv ω l x (fun _ => p) p := by
  exact cConv_fixed (hp.eventually.mono fun _ h => h.analyticAt.contDiffAt)

/-- A regular implicit branch is an NC analytic germ. -/
theorem of_implicit {g : E → F}
    (hf : NCAt f (x, g x))
    (hc : ContinuousAt g x)
    (hs : ∀ᶠ a in 𝓝 x, f (a, g a) = 0)
    (hi : (fderiv ℝ (fun b => f (x, b)) (g x)).IsInvertible) :
    NCAt g x := by
  have graph := (fixed_conv hf (⊤ : Filter Unit)).implicit_graph le_top hc hs hi
  refine of_runsR graph.conv.contDiffAt.analyticAt ?_
  intro β D z hz ht
  obtain ⟨s, hs', hs''⟩ := hf.nc
  have hrun : RunsROn .nc D (fun _ => f) (fun _ => s) := by
    intro _ _ _ _ _ ha ha'
    exact hs''.runsR ha ha'
  obtain ⟨t, ht', hg⟩ := hrun.of_implicit (g := fun _ => g) hs'
    ((fixed_conv hf D.l).of_le le_top) hi (hc.tendsto.comp tendsto_snd)
    (tendsto_snd.eventually hs)
  exact hg.apply hz (ht.eventually ht')

/-- Canonical branch, selecting the root near a reference. -/
theorem implicit_near {c : E → F}
    (hf : NCAt f (x, y))
    (h0 : f (x, y) = 0)
    (hi : (fderiv ℝ (fun b => f (x, b)) y).IsInvertible)
    (hc : Tendsto c (𝓝 x) (𝓝 y)) :
    let g := fun a => rootNear (fun b => f (a, b)) (c a)
    g x = y ∧ NCAt g x ∧ (∀ᶠ a in 𝓝 x, f (a, g a) = 0) ∧
      ∀ᶠ p in 𝓝 (x, y), f p = 0 ↔ g p.1 = p.2 := by
  intro g
  have h := (fixed_conv hf (⊤ : Filter Unit)).implicit_near (b := fun _ => c)
    le_top h0 hi (hc.comp tendsto_snd) hc
  change ImplicitConv _ _ _ _ _ _ _ g at h
  refine ⟨h.center, of_implicit ?_ h.conv.contDiffAt.continuousAt h.limit ?_, h.limit, ?_⟩
  · rwa [h.center]
  · rwa [h.center]
  · filter_upwards [h.unique_limit, continuous_fst.continuousAt.eventually h.limit] with p hu hp
    exact ⟨fun h => (hu h).symm, fun he => by rwa [he] at hp⟩

theorem exists_implicit
    (hf : NCAt f (x, y))
    (h0 : f (x, y) = 0)
    (hi : (fderiv ℝ (fun b => f (x, b)) y).IsInvertible) :
    ∃ g : E → F, g x = y ∧ NCAt g x ∧ (∀ᶠ a in 𝓝 x, f (a, g a) = 0) ∧
      ∀ᶠ p in 𝓝 (x, y), f p = 0 ↔ g p.1 = p.2 := by
  exact ⟨fun a => rootNear (fun b => f (a,b)) y, implicit_near hf h0 hi tendsto_const_nhds⟩

/-- For an injective Jacobian, choose NC output projection close to a left inverse. -/
private theorem exists_projection (A : F →L[ℝ] G) (hi : Function.Injective A) :
    ∃ B : G →L[ℝ] F, (B ∘L A).IsInvertible ∧ NCConst B := by
  obtain ⟨L, hL⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := L.toContinuousLinearMap
  have hb : (B ∘L A).IsInvertible :=
    ⟨.refl ℝ F, ContinuousLinearMap.ext fun z => (LinearMap.congr_fun hL z).symm⟩
  apply mem_closure_iff_nhds.mp (dense_ncConst _ B) {b | (b ∘L A).IsInvertible}
  exact (continuous_id'.clm_comp continuous_const).continuousAt
    (ContinuousLinearEquiv.isOpen.mem_nhds hb)

theorem of_implicit_inj {g : E → F}
    (hf : NCAt f (x, g x))
    (hc : ContinuousAt g x)
    (hs : ∀ᶠ a in 𝓝 x, f (a, g a) = 0)
    (hi : Function.Injective (fderiv ℝ (fun b => f (x, b)) (g x))) :
    NCAt g x := by
  obtain ⟨B, hi, hB⟩ := exists_projection _ hi
  refine ((const hB).clm_apply hf).of_implicit hc (hs.mono fun a ha => ?_) ?_
  · rw [ha, map_zero]
  · have hd : DifferentiableAt ℝ (fun b => f (x, b)) (g x) :=
      DifferentiableAt.comp _ hf.analyticAt.differentiableAt
        ((differentiableAt_const x).prodMk differentiableAt_id)
    change (fderiv ℝ (B ∘ fun b => f (x, b)) _).IsInvertible
    rwa [(B.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv]

theorem exists_inverse {f : E → F}
    (hf : NCAt f x)
    (hi : (fderiv ℝ f x).IsInvertible) :
    ∃ g : F → E, g (f x) = x ∧ NCAt g (f x) ∧
      (∀ᶠ b in 𝓝 (f x), f (g b) = b) ∧ (∀ᶠ a in 𝓝 x, g (f a) = a) := by
  have h : NCAt (fun p : F × E => f p.2 - p.1) (f x, x) :=
    (hf.fun_comp id.snd).sub id.fst
  obtain ⟨g, he, hg, hs, hu⟩ := exists_implicit h (sub_self _) (by rwa [fderiv_sub_const])
  refine ⟨g, he, hg, hs.mono fun _ h => sub_eq_zero.mp h, ?_⟩
  exact ((hf.analyticAt.continuousAt.prodMk_nhds tendsto_id).eventually hu).mono
    fun _ h => h.mp (sub_self _)

theorem of_inverse {f : E → F} {g : F → E}
    (hf : NCAt f (g y))
    (hc : ContinuousAt g y)
    (hs : ∀ᶠ b in 𝓝 y, f (g b) = b)
    (hi : (fderiv ℝ f (g y)).IsInvertible) :
    NCAt g y := by
  have h : NCAt (fun p : F × E => f p.2 - p.1) (y, g y) :=
    (hf.fun_comp (x := (y, g y)) (f := Prod.snd) id.snd).sub id.fst
  exact h.of_implicit hc (hs.mono fun _ h => sub_eq_zero.mpr h) (by rwa [fderiv_sub_const])

theorem const_of_zero {f : E → F}
    (hf : NCAt f x)
    (h0 : f x = 0)
    (hi : Function.Injective (fderiv ℝ f x)) :
    NCConst x := by
  have h : NCAt (fun p : E × E => f p.2) (x, x) := hf.fun_comp id.snd
  exact (of_implicit_inj (g := fun _ => x) h continuousAt_const
    (Eventually.of_forall fun _ => h0) hi).of_const

end NCAt

end OAI.MathematicalPhysics.NewtonianGravity.NC
