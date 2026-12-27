module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageOps
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth inverse function theorem. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}

private theorem ift_room {f : E → F} {x : E}
    (hf : (Room E).SmoothAt (Room F) f x)
    (hd : Bijective (fderiv ℝ f x)) :
    ∃ g, (Room E).LocalIso (Room F) f g x := by
  have := FiniteDimensional.complete ℝ E
  let d := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hd).toContinuousLinearEquiv
  have hdf : HasFDerivAt f (d : E →L[ℝ] F) x := hf.differentiableAt.hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hdf hn
  have hx : x ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hdf hn
  have he : LocalHomeo f e.symm x := LocalHomeo.of_openPartialHomeomorph e hx
  have hevent : ∀ᶠ a in 𝓝 x, fderiv ℝ f a ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) :=
    (hf.contDiffAt.continuousAt_fderiv hn).eventually
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨d, rfl⟩)
  refine ⟨e.symm, he.toNearInv, hf, smoothAt_room_iff.mpr ?_⟩
  filter_upwards [e.open_target.mem_nhds (show f x ∈ e.target from e.map_source hx),
    he.symm_tendsto.eventually hevent, he.symm_tendsto.eventually hf.eventually]
    with y hy h1 h2
  obtain ⟨d', hd'⟩ := h1
  refine e.contDiffAt_symm (f₀' := d') hy ?_ h2.contDiffAt
  rw [hd']
  exact h2.differentiableAt.hasFDerivAt

variable {f : X → Y}

/-- The smooth inverse function theorem. -/
theorem SmoothAt.localIso (hf : M.SmoothAt N f x) (hd : Bijective (M.D N f x)) :
    ∃ g, M.LocalIso N f g x := by
  let e := M.chart x
  let b := N.chart (f x)
  let a (v : M.Model x) := N.coord (f x) (f (M.param x v))
  have ha : (Room (M.Model x)).SmoothAt (Room (N.Model (f x))) a (M.coord x x) :=
    e.symm.smooth.trans_of_eq (hf.trans b.smooth) e.eq
  have hd' : Bijective (fderiv ℝ a (M.coord x x)) := by
    have he : ⇑(fderiv ℝ a (M.coord x x)) =
        N.dcoord (f x) ∘ M.D N f x ∘ (M.dcoord x).symm := by
      funext v
      change _ = N.dcoord _ ((N.dcoord _).symm
        (fderiv ℝ a (M.coord x x) (M.dcoord x ((M.dcoord x).symm v))))
      simp
    rw [he]
    exact (N.dcoord (f x)).bijective.comp (hd.comp (M.dcoord x).symm.bijective)
  obtain ⟨g, hg⟩ := ift_room ha hd'
  have h := e.trans hg
  have ht : a (M.coord x x) = N.coord (f x) (f x) := by simp [a, e.eq]
  have k := b.symm
  rw [← ht] at k
  refine ⟨_, (h.trans k).congr ?_ .rfl⟩
  filter_upwards [e.left, hf.continuousAt.eventually b.left] with z hz he
  change M.param x (M.coord x z) = z at hz
  change N.param (f x) (N.coord (f x) (f (M.param x (M.coord x z)))) = f z
  rw [hz]
  exact he

theorem exists_localIso_iff :
    (∃ g, M.LocalIso N f g x) ↔ M.SmoothAt N f x ∧ Bijective (M.D N f x) :=
  ⟨fun ⟨_, h⟩ => ⟨h.smooth, h.bijective⟩, fun h => h.1.localIso h.2⟩

theorem localIso_iff {g : Y → X} :
    M.LocalIso N f g x ↔
      M.SmoothAt N f x ∧ Bijective (M.D N f x) ∧ g ∘ f =ᶠ[𝓝 x] id := by
  refine ⟨fun h => ⟨h.smooth, h.bijective, h.left⟩, ?_⟩
  rintro ⟨hf, hd, hg⟩
  obtain ⟨g', h⟩ := hf.localIso hd
  exact h.congr .rfl (h.homeo.symm_eq hg)

theorem SmoothAt.DTo_leftInverse {g : Y → X}
    (hf : M.SmoothAt N f x) (hg : N.SmoothAt M g y)
    (hfx : f x = y) (he : g ∘ f =ᶠ[𝓝 x] id) :
    N.DTo M g y x ∘ₗ M.DTo N f x y = LinearMap.id := by
  subst y
  rw [← hf.DTo_trans hg rfl (show g (f x) = x from he.eq_of_nhds)]
  exact (M.DTo_congr M he (y := x)).trans (M.D_id x)

theorem SmoothAt.injective_of_leftInverse {g : Y → X}
    (hf : M.SmoothAt N f x) (hg : N.SmoothAt M g (f x))
    (he : g ∘ f =ᶠ[𝓝 x] id) :
    Injective (M.D N f x) :=
  LeftInverse.injective (g := N.DTo M g (f x) x)
    (fun v => LinearMap.congr_fun (hf.DTo_leftInverse hg rfl he) v)

theorem SmoothAt.surjective_of_rightInverse {g : Y → X}
    (hf : M.SmoothAt N f x) (hg : N.SmoothAt M g (f x))
    (hgx : g (f x) = x) (he : f ∘ g =ᶠ[𝓝 (f x)] id) :
    Surjective (M.D N f x) :=
  fun v => ⟨_, LinearMap.congr_fun (hg.DTo_leftInverse hf hgx he) v⟩

variable (M N) in
/-- A smooth germ realizing any prescribed differential. -/
theorem exists_smoothAt (x : X) (y : Y) (L : M.Tx x →ₗ[ℝ] N.Tx y) :
    ∃ a, M.SmoothAt N a x ∧ a x = y ∧ M.DTo N a x y = L := by
  let P := Room (Fin (M.dim x) → ℝ)
  let Q := Room (Fin (N.dim y) → ℝ)
  obtain ⟨c, d, hc, hx⟩ := M.exists_chart x
  obtain ⟨a, b, ha, hy⟩ := N.exists_chart y
  let g : (Fin (M.dim x) → ℝ) →ₗ[ℝ] (Fin (N.dim y) → ℝ) :=
    ha.equiv.toLinearMap ∘ₗ L ∘ₗ hc.equiv.symm.toLinearMap
  have hg : P.SmoothAt Q g (c x) := smooth_linear g _
  have hgy : g (c x) = a y := by rw [hx, hy, map_zero]
  refine ⟨_, (hc.smooth.trans hg).trans_of_eq ha.smooth_inv hgy,
    (congrArg b hgy).trans ha.eq, ?_⟩
  rw [(hc.smooth.trans hg).DTo_trans ha.smooth_inv hgy ha.eq,
    hc.smooth.DTo_trans hg rfl hgy]
  have dg : P.DTo Q g (c x) (a y) = g := D_linear g _
  rw [dg]
  ext v
  change ha.equiv.symm (ha.equiv (L (hc.equiv.symm (hc.equiv v)))) = L v
  simp

theorem SmoothAt.localIso_of_eq (hf : M.SmoothAt N f x)
    (he : f x = y) (hd : Bijective (M.DTo N f x y)) :
    ∃ g, M.LocalIso N f g x := by
  subst y
  exact hf.localIso hd

theorem SmoothAt.exists_leftInverse (hf : M.SmoothAt N f x)
    (hd : Injective (M.D N f x)) :
    ∃ g, N.SmoothAt M g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id := by
  obtain ⟨L, hL⟩ := (M.D N f x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hd)
  obtain ⟨a, ha, hx, hda⟩ := N.exists_smoothAt M (f x) x L
  have he : M.DTo M (fun x => a (f x)) x x = LinearMap.id := by
    rw [hf.DTo_trans ha rfl hx, hda]
    exact hL
  obtain ⟨b, hb⟩ := (hf.trans ha).localIso_of_eq hx (by rw [he]; exact bijective_id)
  exact ⟨_, ha.trans hb.smooth_inv, hb.left⟩

theorem SmoothAt.exists_rightInverse (hf : M.SmoothAt N f x)
    (hd : Surjective (M.D N f x)) :
    ∃ g, N.SmoothAt M g (f x) ∧ g (f x) = x ∧ f ∘ g =ᶠ[𝓝 (f x)] id := by
  obtain ⟨L, hL⟩ := (M.D N f x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hd)
  obtain ⟨a, ha, hx, hda⟩ := N.exists_smoothAt M (f x) x L
  have he : N.DTo N (fun y => f (a y)) (f x) (f x) = LinearMap.id := by
    rw [ha.DTo_trans hf hx rfl, hda]
    exact hL
  obtain ⟨b, hb⟩ := (ha.trans_of_eq hf hx).localIso_of_eq (congrArg f hx)
    (by rw [he]; exact bijective_id)
  have hc := hb.symm
  simp only [hx] at hc
  have hbx : b (f x) = f x := by simpa only [hx] using hb.eq
  exact ⟨_, hc.smooth.trans_of_eq ha hbx, (congrArg a hbx).trans hx, hc.left⟩

theorem SmoothAt.map_nhds_eq (hf : M.SmoothAt N f x)
    (hd : Surjective (M.D N f x)) :
    (𝓝 x).map f = 𝓝 (f x) := by
  obtain ⟨g, hg, hgx, h⟩ := hf.exists_rightInverse hd
  have ht : Tendsto g (𝓝 (f x)) (𝓝 x) := by
    simpa only [ContinuousAt, hgx] using hg.continuousAt
  refine le_antisymm hf.continuousAt (fun s hs => ?_)
  filter_upwards [ht.eventually (show ∀ᶠ z in 𝓝 x, f z ∈ s from hs), h]
    with y hy he
  exact (show f (g y) = y from he) ▸ hy

/-- Smoothness at an image point can be tested after precomposing
with a submersion germ. -/
theorem SmoothAt.smoothAt_iff_surjective (hf : M.SmoothAt N f x)
    (hd : Surjective (M.D N f x)) {p : Y → Z} :
    N.SmoothAt P p (f x) ↔ M.SmoothAt P (fun x => p (f x)) x := by
  refine ⟨hf.trans, fun hp => ?_⟩
  obtain ⟨g, hg, hgx, he⟩ := hf.exists_rightInverse hd
  exact (hg.trans_of_eq hp hgx).congr (he.mono fun _ => congrArg p)

/-- Assuming continuity at the point, smoothness can be tested after
postcomposing with an immersion germ. -/
theorem SmoothAt.smoothAt_iff_injective {p : Y → Z}
    (hp : N.SmoothAt P p (f x)) (hd : Injective (N.D P p (f x)))
    (hf : ContinuousAt f x) :
    M.SmoothAt N f x ↔ M.SmoothAt P (fun x => p (f x)) x := by
  refine ⟨(·.trans hp), fun h => ?_⟩
  obtain ⟨g, hg, he⟩ := hp.exists_leftInverse hd
  exact (h.trans hg).congr (hf.eventually he)

theorem SmoothAt.eventually_injective (hf : M.SmoothAt N f x)
    (hd : Injective (M.D N f x)) :
    ∀ᶠ z in 𝓝 x, Injective (M.D N f z) := by
  obtain ⟨g, hg, he⟩ := hf.exists_leftInverse hd
  filter_upwards [hf.eventually, hf.continuousAt.eventually hg.eventually,
    he.eventuallyEq_nhds] with z h1 h2 h3
  exact h1.injective_of_leftInverse h2 h3

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
