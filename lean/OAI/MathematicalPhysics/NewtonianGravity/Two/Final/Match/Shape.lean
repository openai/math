module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.MatchSpec
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.ChainTo
import OAI.MathematicalPhysics.NewtonianGravity.Attitude
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Calculus for matching

Small-disk, transverse shooting arguments of §Match: on the
blow-up scale we will work with actual C¹ convergence.

## Rank arguments

Square Jacobians at a single point. In particular:

* One may work on a parameterized slice, check invertibility of a
  smaller test there, then restore complementary scalar equations
  and return to unparameterized variables (`Regular.unslice`).
* At an endpoint whose orbital data already immerse the plaque, one
  wide coordinate can replace phase (`Regular.find_axis`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Function Filter Module
open scoped Topology FastNormed

namespace Regular

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {x : E}

theorem comp (hg : Regular g (f x)) (hf : Regular f x) :
    Regular (fun y => g (f y)) x := by
  refine ⟨hg.1.comp x hf.1, ?_⟩
  rw [fderiv_fun_comp x hg.1 hf.1]
  exact hg.2.comp hf.2

theorem congr (hf : Regular f x) {k : E → F} (he : k =ᶠ[𝓝 x] f) : Regular k x :=
  ⟨hf.1.congr_of_eventuallyEq he, (he.fderiv_eq (𝕜 := ℝ)).symm ▸ hf.2⟩

theorem cle (L : E ≃L[ℝ] F) (x) : Regular L x := by
  refine ⟨L.hasFDerivAt.differentiableAt, ?_⟩
  rw [L.hasFDerivAt.fderiv]
  exact ⟨L, rfl⟩

theorem rank (hf : Regular f x) : finrank ℝ E = finrank ℝ F :=
  let ⟨L, _⟩ := hf.2
  L.toLinearEquiv.finrank_eq

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem of_injective (hd : finrank ℝ E = finrank ℝ F)
    (hf : DifferentiableAt ℝ f x) (hi : Injective (fderiv ℝ f x)) :
    Regular f x :=
  ⟨hf, Symp.isInvertible_of_injective hi hd⟩

theorem of_zero (hd : finrank ℝ E = finrank ℝ F)
    (hf : DifferentiableAt ℝ f x) (hi : ∀ v, fderiv ℝ f x v = 0 → v = 0) :
    Regular f x :=
  of_injective hd hf ((injective_iff_map_eq_zero _).mpr hi)

end

theorem injective_factor (h : Regular (fun y => g (f y)) x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    Injective (fderiv ℝ f x) := by
  have i := h.2.injective
  rw [fderiv_fun_comp x hg hf] at i
  exact fun _ _ he => i (congrArg (fderiv ℝ g (f x)) he)

theorem of_left_inv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : finrank ℝ E = finrank ℝ F) {g : F → E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (he : ∀ᶠ y in 𝓝 x, g (f y) = y) : Regular f x := by
  have : Regular (fun y => g (f y)) x :=
    (cle (.refl ℝ E) x).congr he
  exact of_injective hd hf (this.injective_factor hf hg)

theorem of_precomp [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hd : finrank ℝ F = finrank ℝ G)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : Regular (fun y => g (f y)) x) : Regular g (f x) := by
  have hs := h.2.surjective
  rw [fderiv_fun_comp x hg hf] at hs
  refine of_injective hd hg ?_
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ g (f x)).toLinearMap) hd).mpr fun z => ?_
  obtain ⟨v, hv⟩ := hs z
  exact ⟨_, hv⟩

theorem comp_deriv (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) (v) :
    fderiv ℝ (fun y => g (f y)) x v = fderiv ℝ g (f x) (fderiv ℝ f x v) := by
  rw [fderiv_fun_comp x hg hf]
  rfl

theorem comp_zero (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    {v} (h : fderiv ℝ f x v = 0) : fderiv ℝ (fun y => g (f y)) x v = 0 := by
  rw [comp_deriv hf hg, h, map_zero]

theorem slice_deriv {x : E × F} {f : E × F → G} (hf : DifferentiableAt ℝ f x) (v) :
    fderiv ℝ (fun y => f (x.1, y)) x.2 v = fderiv ℝ f x (0, v) := by
  have h := ((hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun (hf.hasFDerivAt.comp x.2 h).fderiv v

/-- Lift a slice test on a parameterized set.

Here `p` goes from disk parameters (`B` for the scalars, `G` on slices)
to the original variables. `s` and `r` read out the scalar part
and the rest of the equations, respectively. -/
theorem unslice {B C : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ G]
    (hd : finrank ℝ E = finrank ℝ F)
    (hp_dim : finrank ℝ B + finrank ℝ G = finrank ℝ E)
    {x : B × G} {p : B × G → E} {s : F → B} {r : F → C}
    (hf : DifferentiableAt ℝ f (p x)) (hp : DifferentiableAt ℝ p x)
    (hs : DifferentiableAt ℝ s (f (p x))) (hr : DifferentiableAt ℝ r (f (p x)))
    (scalar : ∀ᶠ y in 𝓝 x, s (f (p y)) = y.1)
    (slice : Regular (fun z => r (f (p (x.1, z)))) x.2) :
    Regular f (p x) := by
  apply of_precomp hd hp hf
  have h := hf.comp x hp
  refine of_zero ((finrank_prod ..).trans (hp_dim.trans hd)) h ?_
  rintro ⟨a, b⟩ hv
  have ha := comp_zero h hs hv
  have he : (fun y => s ((f ∘ p) y)) =ᶠ[𝓝 x] (ContinuousLinearMap.fst ℝ B G) :=
    scalar
  rw [he.fderiv_eq, ContinuousLinearMap.fderiv] at ha
  change a = 0 at ha
  subst a
  refine Prod.ext rfl (slice.2.injective ?_)
  exact (slice_deriv (hr.comp x h) b).trans ((comp_zero h hr hv).trans (map_zero _).symm)

/-- If two sets of observables are tested together by a regular
system in both sets of variables, each separately is immersive.
Here the two observable spaces are the same. -/
theorem immersive {x y : E} {f g : E → F} {k : F × F → G}
    (h : Regular (fun z => k (f z.1, g z.2)) (x, y))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y)
    (hk : DifferentiableAt ℝ k (f x, g y)) :
    Injective (fderiv ℝ f x) ∧ Injective (fderiv ℝ g y) := by
  have H := HasFDerivAt.prodMap (x, y) hf.hasFDerivAt hg.hasFDerivAt
  have hi := injective_factor (f := Prod.map f g) (g := k) h H.differentiableAt hk
  rw [H.fderiv] at hi
  refine ⟨fun a b he => ?_, fun a b he => ?_⟩
  · exact (Prod.mk.inj (hi (a₁ := (a, 0)) (a₂ := (b, 0)) (Prod.ext he rfl))).1
  · exact (Prod.mk.inj (hi (a₁ := (0, a)) (a₂ := (0, b)) (Prod.ext rfl he))).2

private theorem replace_last [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F × ℝ} (hf : Regular f x)
    {v} (hv : fderiv ℝ f x v = (0, 1))
    (p : E →L[ℝ] ℝ) (hp : p v ≠ 0) :
    Regular (fun y => ((f y).1, p y)) x := by
  have H := hf.1.hasFDerivAt.fst.prodMk p.hasFDerivAt
  refine of_zero hf.rank H.differentiableAt ?_
  rw [H.fderiv]
  intro u hu
  change ((fderiv ℝ f x u).1, p u) = (0, 0) at hu
  have h₁ := (Prod.mk.inj hu).1
  have h₂ := (Prod.mk.inj hu).2
  -- Kernel vectors would have to be vertical.
  let t := (fderiv ℝ f x u).2
  have ht : t • v = u := by
    apply hf.2.injective
    rw [map_smul, hv]
    exact Prod.ext ((smul_zero _).trans h₁.symm) (mul_one _)
  rw [← ht, map_smul] at h₂
  have : t = 0 := (mul_eq_zero.mp h₂).resolve_right hp
  rw [← ht, this, zero_smul]

/-- Which wide coordinate can replace phase? Suppose varying
the narrow coordinates alone already gives an immersion into
the orbital data. Then the phase direction must have some
nonzero wide component. -/
theorem find_axis {d : ℕ} [FiniteDimensional ℝ E]
    {X : Rn d} {f : PC d → E × ℝ} (hf : Regular f (0, X))
    (hi : Injective (fderiv ℝ (fun x => (f (0, x)).1) X)) :
    ∃ i : Fin d, Regular (fun z => ((f z).1, z.1 i)) (0, X) := by
  obtain ⟨⟨y, x⟩, hv⟩ := hf.2.surjective (0, 1)
  have hy : y ≠ 0 := by
    rintro rfl
    have h : x = 0 := by
      apply hi
      rw [map_zero]
      refine (slice_deriv hf.1.fst x).trans ?_
      exact (DFunLike.congr_fun hf.1.hasFDerivAt.fst.fderiv (0, x)).trans (congrArg Prod.fst hv)
    subst x
    have hz := (map_zero _).symm.trans hv
    exact zero_ne_one (congrArg Prod.snd hz)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact ⟨i, hf.replace_last hv
    ((ContinuousLinearMap.proj i).comp (.fst ℝ _ _)) hi⟩

end Regular

/-! ## Persistence and convergence on the blow-up scale -/

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma Regular.persist [CompleteSpace E]
    {ι : Type*} {l : Filter ι} {p : E → F} {f : ι → E → F} {x}
    (hp : Regular p x) (hf : CConv 1 l x f p) :
    ∀ᶠ z in l ×ˢ 𝓝 x, Regular (f z.1) z.2 := by
  have d := (hf.fderiv (k' := 0) (by simp)).tendsto
  have ho : IsOpen {L : E →L[ℝ] F | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  filter_upwards [hf.eventually_contDiffAt, d (ho.mem_nhds hp.2)]
    with z hx hd using ⟨hx.differentiableAt one_ne_zero, hd⟩

lemma zoom_ne (i) : zoom i ≠ 0 := Real.exp_ne_zero _

lemma zoom_tendsto : Tendsto zoom atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const
      (by norm_num))

@[expose] def lens (y : F) (f : ℕ → E → F) (i : ℕ) (u : E) : F :=
  (zoom i)⁻¹ • (f i u - y)

/-- A sequence of disks (or maps) which give a prescribed profile
in the blow-up whose scale is `zoom`. In applications the profile
will be linear. -/
structure Focus (f : ℕ → E → F) (y : F) (L : E → F) : Prop where
  center : L 0 = 0
  conv : CConv 1 atTop 0 (lens y f) L

namespace Focus

variable {f : ℕ → E → F} {y : F} {L : E → F}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem zoom_lens (i : ℕ) (u : E) : y + zoom i • lens y f i u = f i u := by
  rw [lens, smul_inv_smul₀ (zoom_ne _), add_sub_cancel]

theorem model (y : F) : Focus (fun i u => y + zoom i • u) y (fun u => u) := by
  refine ⟨rfl, cConv_id.congr (.of_forall fun z => ?_) (.refl ..)⟩
  rw [lens, add_sub_cancel_left, inv_smul_smul₀ (zoom_ne _)]

theorem plain [FiniteDimensional ℝ E] (hf : Focus f y L) :
    CConv 1 atTop 0 f (fun _ => y) := by
  have h := (cConv_const (tendsto_const_nhds (x := y))).add
    ((cConv_const zoom_tendsto).smul hf.conv)
  exact h.congr (.of_forall fun _ => (zoom_lens ..).symm)
    (.of_forall fun u => by simp)

theorem congr (hf : Focus f y L)
    {f' : ℕ → E → F}
    (hf' : ∀ᶠ z in atTop ×ˢ 𝓝 0, f' z.1 z.2 = f z.1 z.2) :
    Focus f' y L := by
  refine ⟨hf.center, hf.conv.congr (hf'.mono ?_) (.refl ..)⟩
  intro z hz
  rw [lens, lens, hz]

theorem prodMk (hf : Focus f y L)
    {g : ℕ → E → G} {z : G} {M : E → G} (hg : Focus g z M) :
    Focus (fun i u => (f i u, g i u)) (y, z) (fun u => (L u, M u)) :=
  ⟨Prod.ext hf.center hg.center, hf.conv.prodMk hg.conv⟩

theorem pre [FiniteDimensional ℝ G] (hf : Focus f y L)
    {g : ℕ → G → E} {Q : G → E} (hg : CConv 1 atTop 0 g Q) (hq : Q 0 = 0) :
    Focus (fun i u => f i (g i u)) y (fun u => L (Q u)) := by
  refine ⟨by rw [hq, hf.center], hg.post (g := lens y f) ?_⟩
  rw [hq]
  exact hf.conv

theorem before (hf : Focus f y L) (g : G →L[ℝ] E) :
    Focus (fun i u => f i (g u)) y (fun u => L (g u)) := by
  refine ⟨by rw [map_zero, hf.center],
    CConv.comp_clm (f := lens y f) g ?_⟩
  rw [map_zero]
  exact hf.conv

theorem thenMap [FiniteDimensional ℝ E] (hf : Focus f y L)
    {g : ℕ → F → G} {z : G} {M : F → G}
    (hg : Focus (fun i u => g i (y + zoom i • u)) z M) :
    Focus (fun i u => g i (f i u)) z (fun u => M (L u)) := by
  refine (hg.pre hf.conv hf.center).congr (.of_forall fun z => ?_)
  rw [zoom_lens]

private theorem lens_secant_deriv {g : ℕ → E → F} {x : E} {i u}
    (hd : DifferentiableAt ℝ (g i) (x + zoom i • u)) (y : F) :
    HasFDerivAt (lens y (fun i u => g i (x + zoom i • u)) i)
      (fderiv ℝ (g i) (x + zoom i • u)) u := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul (zoom i)).const_add x
  refine (((hd.hasFDerivAt.comp u h).sub_const y).const_smul (zoom i)⁻¹).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    map_smul, inv_smul_smul₀ (zoom_ne _)]
  rfl

/-- General criterion to compute a blow-up limit from value and
Jacobian data. -/
theorem secant {g : ℕ → E → F} {x : E} {M : E →L[ℝ] F}
    (hy : Tendsto (fun i => (zoom i)⁻¹ • (g i x - y)) atTop (𝓝 0))
    (hd : ∀ᶠ z in atTop ×ˢ 𝓝 0, DifferentiableAt ℝ (g z.1) (x + zoom z.1 • z.2))
    (hm : CConv 0 atTop 0 (fun i u => fderiv ℝ (g i) (x + zoom i • u)) (fun _ => M)) :
    Focus (fun i u => g i (x + zoom i • u)) y M := by
  have h := hd.mono fun _ h => lens_secant_deriv h y
  refine ⟨map_zero _,
    CConv.of_fderiv (k := 0) ?_ (.of_forall fun u => M.differentiableAt)
      (h.mono fun _ h => h.differentiableAt) ?_ ?_⟩
  · exact WithTop.coe_ne_top
  · simpa only [lens, smul_zero, add_zero, map_zero] using hy
  · exact hm.congr (h.mono fun _ h => h.fderiv) (.of_forall fun _ => M.fderiv)

/-- Blowing up a fixed map. -/
theorem of_smooth [FiniteDimensional ℝ E]
    {g : E → F} {x} (hg : ContDiffAt ℝ 1 g x) :
    Focus (fun i u => g (x + zoom i • u)) (g x) (fderiv ℝ g x) := by
  have h : CConv 1 atTop x (fun _ : ℕ => g) g :=
    cConv_fixed (hg.eventually (by simp))
  have s := (model x).plain
  refine secant ?_ ?_ ?_
  · simpa only [sub_self, smul_zero] using
      (tendsto_const_nhds (x := (0 : F)) (f := (atTop : Filter ℕ)))
  · exact (s.tendsto_nhds.eventually h.eventually_contDiffAt).mono fun _ h =>
      h.differentiableAt one_ne_zero
  · exact (s.of_le (k' := 0) (by simp)).post (h.fderiv (by simp))

theorem post [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hf : Focus f y L)
    {g : F → G} (hg : ContDiffAt ℝ 1 g y) :
    Focus (fun i u => g (f i u)) (g y) (fun u => fderiv ℝ g y (L u)) :=
  hf.thenMap (of_smooth hg)

theorem regular [CompleteSpace E] [FiniteDimensional ℝ F]
    (hf : Focus f y L) (h : Regular L 0) :
    ∀ᶠ z in atTop ×ˢ 𝓝 0, Regular (f z.1) z.2 := by
  refine (h.persist hf.conv).mono ?_
  rintro ⟨i, x⟩ hx
  have A : Regular (fun v => y + zoom i • v) (lens y f i x) := by
    refine Regular.of_left_inv rfl ?_ (g := fun v => (zoom i)⁻¹ • (v - y)) ?_ ?_
    · exact (differentiableAt_const y).add (differentiableAt_id.const_smul _)
    · exact (differentiableAt_id.sub (differentiableAt_const y)).const_smul _
    · exact .of_forall fun v => by rw [add_sub_cancel_left, inv_smul_smul₀ (zoom_ne _)]
  exact (A.comp hx).congr (.of_forall fun u => (zoom_lens ..).symm)

/-- A regular limit test fires. -/
theorem fires [CompleteSpace E] [CompleteSpace F]
    (hf : Focus f y L) (h : Regular L 0) :
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 0) ∧ ∀ᶠ i in atTop, f i (u i) = y := by
  let fs (i) (p : ℝ × E) := lens y f i p.2
  have conv : CConv 1 atTop (0, 0) fs (fun p => L p.2) :=
    hf.conv.comp_clm (ContinuousLinearMap.snd ℝ ℝ E)
  have a := conv.implicit le_rfl hf.center h.2
  refine ⟨fun i => rootNear (lens y f i) 0, ?_, ?_⟩
  · have h := a.conv.tendsto_center
    rw [a.center] at h
    exact h
  · have b := (tendsto_id.prodMk (tendsto_const_nhds (x := (0 : ℝ)))).eventually a.solves
    refine b.mono fun i hi => ?_
    change lens y f i (rootNear (lens y f i) 0) = 0 at hi
    rw [← zoom_lens (f := f) (y := y), hi, smul_zero, add_zero]

open Set ContinuousLinearMap

private theorem injective_id [FiniteDimensional ℝ E]
    {f : ℕ → E → E} (hf : CConv 1 atTop 0 f (fun x => x)) :
    ∃ U ∈ 𝓝 0, ∀ᶠ i in atTop, U.InjOn (f i) := by
  have c : CConv 1 atTop ((0 : E), (0 : E)) (fun i p => f i p.2 - f i p.1)
      (fun p => p.2 - p.1) :=
    (CConv.comp_clm (z := (0, 0)) (snd ℝ E E) hf).sub (CConv.comp_clm (z := (0, 0)) (fst ℝ E E) hf)
  have h := c.implicit le_rfl (sub_self _) (by
    change (fderiv ℝ (fun x => x - 0) (0 : E)).IsInvertible
    simp only [sub_zero]
    exact (Regular.cle (.refl ℝ E) 0).2)
  obtain ⟨I, hI, U, hU, h⟩ := mem_prod_iff.mp h.unique
  rw [nhds_prod_eq] at hU
  obtain ⟨A, hA, B, hB, e⟩ := mem_prod_iff.mp hU
  refine ⟨A ∩ B, inter_mem hA hB, ?_⟩
  filter_upwards [hI] with i hi
  intro x hx y hy he
  have h1 := @h (i, x, x) ⟨hi, e hx⟩ (sub_self _)
  have h2 := @h (i, x, y) ⟨hi, e ⟨hx.1, hy.2⟩⟩ (sub_eq_zero.mpr he.symm)
  exact h1.trans h2.symm

theorem injectivity [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {M : E →L[ℝ] F} (hf : Focus f y M) (hi : Injective M) :
    ∃ U ∈ 𝓝 0, ∀ᶠ i in atTop, U.InjOn (f i) := by
  obtain ⟨a, ha⟩ := M.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have c := hf.conv.clm a.toContinuousLinearMap
  have e : (fun x => a.toContinuousLinearMap (M x)) = (fun x => x) :=
    funext (DFunLike.congr_fun ha)
  rw [e] at c
  obtain ⟨U, hU, h⟩ := injective_id c
  refine ⟨U, hU, h.mono fun i h x hx z hz e => h hx hz ?_⟩
  exact congrArg (fun t => a ((zoom i)⁻¹ • (t - y))) e

end Focus

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match
end
end

/-!
# Shape test
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Function Module
open scoped FastNormed ContDiff

variable {d : ℕ}

lemma finrank_Rn (d) : finrank ℝ (Rn d) = d := by
  simp [Rn]

lemma finrank_pair : finrank ℝ Pair = 2 := by
  simp [Pair]

lemma finrank_tang (hd : d = 2 ∨ d = 3) : finrank ℝ (Tang d) = d - 1 := by
  rcases hd with rfl | rfl
  · exact finrank_self ℝ
  · exact finrank_pair

lemma line_injective (hd : d = 2 ∨ d = 3) {e n : Pair} (he : e ≠ 0) (hn : n ≠ 0) :
    Injective (line d e n) := by
  apply (injective_iff_map_eq_zero _).2
  rcases hd with rfl | rfl
  · change ∀ x : ℝ, x • e = 0 → x = 0
    exact fun x h => (smul_eq_zero.mp h).resolve_right he
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    exact Prod.ext ((smul_eq_zero.mp hx).resolve_right he) ((smul_eq_zero.mp hy).resolve_right hn)

variable {k : ℕ∞ω}

lemma swivel_smooth (d) :
    ContDiff ℝ k (fun p : ℝ × Center d => swivel d p.1 p.2) := by
  unfold swivel
  split
  · exact contDiff_snd
  · have hi : ContDiff ℝ k (fun p : ℝ × Center d => p) := contDiff_id
    have h1 := (Center.pair1 d).contDiff.comp hi.snd
    have h2 := (Center.pair2 d).contDiff.comp hi.snd
    exact (Center.pack d).contDiff.comp
      (((hi.fst.cos.smul h1).sub (hi.fst.sin.smul h2)).prodMk
        ((hi.fst.sin.smul h1).add (hi.fst.cos.smul h2)))

lemma area_smooth (d) : ContDiff ℝ k (Center.area d) := by
  have h1 := (Center.pair1 d).contDiff (n := k)
  have h2 := (Center.pair2 d).contDiff (n := k)
  exact (h1.fst.mul h2.snd).sub (h2.fst.mul h1.snd)

lemma reflect_plane (i) (c : Center 2) : reflect 2 i c = c := by
  cases i <;> rfl

lemma swivel_three (t) (c : Center 3) :
    swivel 3 t c = (Real.cos t • c.1 - Real.sin t • c.2, Real.sin t • c.1 + Real.cos t • c.2) :=
  rfl

lemma swivel_zero (hd : d = 2 ∨ d = 3) (c : Center d) :
    swivel d 0 c = c := by
  rcases hd with rfl | rfl
  · rfl
  · simp only [swivel_three, Real.cos_zero, Real.sin_zero, zero_smul, one_smul, sub_zero,
      zero_add]
    rfl

lemma swivel_flip (hd : d = 2 ∨ d = 3) (t) (c : Center d) :
    swivel d (-t) (Center.equator d c) = Center.equator d (swivel d t c) := by
  rcases hd with rfl | rfl
  · rfl
  · simp only [Center.equator_three, swivel_three, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg,
      neg_neg, neg_add_rev]
    rw [add_comm]

lemma reflect_flip (hd : d = 2 ∨ d = 3) (i) (c : Center d) :
    reflect d (!i) c = Center.equator d (reflect d i c) := by
  rcases hd with rfl | rfl
  · rw [reflect_plane, reflect_plane]; rfl
  · cases i
    · rfl
    · exact Prod.ext rfl (neg_neg c.2).symm

lemma reflect_aim (hd : d = 2 ∨ d = 3) (i z) : reflect d i (aim d z) = aim d z := by
  rcases hd with rfl | rfl
  · exact reflect_plane ..
  · cases i
    · rfl
    · exact Prod.ext rfl (neg_zero)

lemma area_aim (hd : d = 2 ∨ d = 3) (z) : Center.area d (aim d z) = 0 := by
  rcases hd with rfl | rfl
  · exact Center.area_two _
  · exact Center.area_incl _

lemma area_reflect_eq_zero (i) (c : Center d) :
    Center.area d (reflect d i c) = 0 ↔ Center.area d c = 0 := by
  cases i
  · rfl
  · change Center.area d (Center.equator d c) = 0 ↔ _
    rw [Center.area_equator, neg_eq_zero]

private lemma rotation_alg (c s x y a b : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    (c * x - s * a) * (s * y + c * b) - (s * x + c * a) * (c * y - s * b) = x * b - a * y := by
  linear_combination (x * b - a * y) * h

lemma area_swivel (hd : d = 2 ∨ d = 3) (t) (c : Center d) :
    Center.area d (swivel d t c) = Center.area d c := by
  rcases hd with rfl | rfl
  · rfl
  · exact rotation_alg _ _ c.1.1 c.1.2 c.2.1 c.2.2 (Real.sin_sq_add_cos_sq t)

/-! ## The test -/

namespace Shape

/-- Shape and axial equations. -/
def test (d) (i j : Bool) (p : (Center d × Center d) × ℝ) : Center d × ℝ :=
  (reflect d j p.1.2 - swivel d p.2 (reflect d i p.1.1),
    if d = 2 then p.2 else Center.area d (reflect d j p.1.2))

lemma test_smooth (d i j) : ContDiff ℝ k (test d i j) := by
  have h : ContDiff ℝ k (fun p : (Center d × Center d) × ℝ => p) := contDiff_id
  have l := (reflect d i).contDiff.comp h.fst.fst
  have r := (reflect d j).contDiff.comp h.fst.snd
  refine (r.sub ((swivel_smooth d).comp (h.snd.prodMk l))).prodMk ?_
  split
  · exact h.snd
  · exact (area_smooth d).comp r

lemma test_aim (hd : d = 2 ∨ d = 3) (i j z) :
    test d i j ((aim d z, aim d z), 0) = 0 := by
  simp only [test, reflect_aim hd, swivel_zero hd, area_aim hd, sub_self, ite_self]
  rfl

lemma test_flip (hd : d = 2 ∨ d = 3) {i j a b t} (h : test d i j ((a, b), t) = 0) :
    test d (!i) (!j) ((a, b), -t) = 0 := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  simp only [test, reflect_flip hd, swivel_flip hd, Center.area_equator, ← map_sub, h1, map_zero]
  exact Prod.ext rfl ((apply_ite Neg.neg ..).symm.trans ((congrArg Neg.neg h2).trans neg_zero))

lemma test_area (hd : d = 2 ∨ d = 3) {i j a b t} (h : test d i j ((a, b), t) = 0) :
    Center.area d a = 0 ∧ Center.area d b = 0 := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hz : Center.area d (reflect d j b) = 0 := by
    by_cases h : d = 2
    · subst d
      exact Center.area_two _
    · exact (ite_eq_right h).symm.trans h2
  refine ⟨(area_reflect_eq_zero i a).mp ?_, (area_reflect_eq_zero j b).mp hz⟩
  rw [← area_swivel hd t, ← sub_eq_zero.mp h1]
  exact hz

/-! ## Linearization -/

private lemma swivel_dx (z v w : Pair) (t : ℝ) :
    Dx (0, aim 3 z) (t, (v, w)) (fun p => swivel 3 p.1 p.2) (v, w + t • z) := by
  have h := Dx.id ((0 : ℝ), z, (0 : Pair)) (t, v, w)
  have c := h.fst.cos
  have s := h.fst.sin
  refine (((c.smul h.snd.fst).sub (s.smul h.snd.snd)).prodMk
    ((s.smul h.snd.fst).add (c.smul h.snd.snd))).congr ?_
  simp only [Real.cos_zero, Real.sin_zero, neg_zero, zero_mul, one_mul,
    zero_smul, smul_zero, one_smul, zero_add, sub_zero, add_zero]
  rw [add_comm]

private lemma area_dx (z : Pair) (c : Center 3) :
    Dx (aim 3 z) c (Center.area 3) (z.1 * c.2.2 - c.2.1 * z.2) := by
  have h := Dx.id (z, (0 : Pair)) c
  refine ((h.fst.fst.mul h.snd.snd).sub (h.snd.fst.mul h.fst.snd)).congr ?_
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, zero_add, add_zero]

private def D (d) (i j : Bool) (z : Pair) :=
  fderiv ℝ (test d i j) ((aim d z, aim d z), 0)

private lemma D_two (i j z v w t) :
    D 2 i j z ((v, w), t) = (w - v, t) := by
  have h := Dx.id ((aim 2 z, aim 2 z), (0 : ℝ)) ((v, w), t)
  have l := h.fst.fst.clm_comp (reflect 2 i)
  have r := h.fst.snd.clm_comp (reflect 2 j)
  refine (((r.sub l).prodMk h.snd).congr ?_).eq
  rw [reflect_plane, reflect_plane]

private lemma D_three (i j z v w t) :
    let l := reflect 3 i v
    let r := reflect 3 j w
    D 3 i j z ((v, w), t) = (r - (l.1, l.2 + t • z), z.1 * r.2.2 - r.2.1 * z.2) := by
  intro l r
  have h := Dx.id ((aim 3 z, aim 3 z), (0 : ℝ)) ((v, w), t)
  have hl := h.fst.fst.clm_comp (reflect 3 i)
  have hr := h.fst.snd.clm_comp (reflect 3 j)
  have ht := (h.snd.prodMk hl).chainTo (swivel_dx z l.1 l.2 t)
    (Prod.ext rfl (reflect_aim (.inr rfl) i z))
  have ha := hr.chainTo (area_dx z r) (reflect_aim (.inr rfl) j z)
  exact ((hr.sub ht).prodMk ha).eq

/-! ## Choosing lines

In a kernel of the matching derivative, compare components.
In the east pair the two variations are equal; choice of
distinct lines implies they vanish. In the north pair the
variations differ by the twist variation times the target vector;
vanishing of the axial derivative says that one is parallel to
the target vector. Again the choice of lines implies both vanish.
Then so does the twist variation.
-/

/-- Use horizontal lines (in both pairs) on the left. -/
def flat : Pair := (1, 0)

/-- On the right add the target vector to the horizontal. -/
def tilt (z : Pair) := flat + z

lemma flat_ne : flat ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)

lemma tilt_ne {z : Pair} (hz : z.2 ≠ 0) : tilt z ≠ 0 :=
  fun h => hz ((zero_add _).symm.trans (congrArg Prod.snd h))

def left (d) := line d flat flat

def right (d) (z : Pair) := line d (tilt z) (tilt z)

private lemma relation {z : Pair} (hz : z.2 ≠ 0) {a b t : ℝ}
    (h : b • tilt z = a • flat + t • z) :
    a = t ∧ b = t := by
  have hb : b * (0 + z.2) = a * 0 + t * z.2 := congrArg Prod.snd h
  rw [zero_add, mul_zero, zero_add] at hb
  have := mul_right_cancel₀ hz hb
  subst b
  have ha : t * (1 + z.1) = a * 1 + t * z.1 := congrArg Prod.fst h
  rw [mul_add, mul_one, mul_one] at ha
  exact ⟨add_right_cancel ha.symm, rfl⟩

private lemma east {z : Pair} (hz : z.2 ≠ 0) {a b : ℝ} (h : b • tilt z = a • flat) :
    a = 0 ∧ b = 0 :=
  relation hz (by rw [zero_smul, add_zero, h])

private lemma north {z : Pair} (hz : z.2 ≠ 0) {a b t : ℝ}
    (h : b • tilt z = a • flat + t • z)
    (k : t = 0 ∨ z.1 * (b • tilt z).2 - (b • tilt z).1 * z.2 = 0) :
    a = 0 ∧ b = 0 ∧ t = 0 := by
  obtain ⟨ha, hb⟩ := relation hz h
  subst a
  subst t
  rcases k with rfl | k
  · exact ⟨rfl, rfl, rfl⟩
  · change z.1 * (b * (0 + z.2)) - b * (1 + z.1) * z.2 = 0 at k
    have : b * z.2 = 0 := by linear_combination -k
    have hb := (mul_eq_zero.mp this).resolve_right hz
    exact ⟨hb, hb, hb⟩

private def sign (i : Bool) (x : ℝ) := bif i then -x else x

private lemma sign_zero {i x} (h : sign i x = 0) : x = 0 := by
  cases i
  · exact h
  · exact neg_eq_zero.mp h

private lemma reflect_line (i e) (x : Pair) :
    reflect 3 i (line 3 e e x) = (x.1 • e, sign i x.2 • e) := by
  cases i
  · rfl
  · exact Prod.ext rfl (neg_smul x.2 e).symm

/-- Linearization on the chosen lines, with twist. -/
def tangent (d) (i j : Bool) (z : Pair) :
    (Tang d × Tang d) × ℝ →L[ℝ] Center d × ℝ :=
  (fderiv ℝ (test d i j) ((aim d z, aim d z), 0)).comp
    (((left d).prodMap (right d z)).prodMap (.id ℝ ℝ))

private lemma kernel (hd : d = 2 ∨ d = 3) (i j) {z : Pair} (hz : z.2 ≠ 0)
    (x y : Tang d) (t) :
    let w := tangent d i j z ((x, y), t)
    w.1 = 0 → (t = 0 ∨ w.2 = 0) → ((x, y), t) = 0 := by
  change let w := D d i j z ((line d flat flat x, line d (tilt z) (tilt z) y), t)
         w.1 = 0 → (t = 0 ∨ w.2 = 0) → ((x, y), t) = 0
  rcases hd with rfl | rfl
  · rw [D_two]
    intro _ h k
    obtain ⟨hx, hy⟩ := east hz (a := x) (b := y) (sub_eq_zero.mp h)
    exact Prod.ext (Prod.ext hx hy) (or_self_iff.mp k)
  · rw [D_three]
    simp only [reflect_line]

    intro h k
    obtain ⟨he, hn⟩ := Prod.mk.inj (sub_eq_zero.mp h)
    obtain ⟨hx, hy⟩ := east hz he
    obtain ⟨ha, hb, ht⟩ := north hz hn k
    exact Prod.ext (Prod.ext (Prod.ext hx (sign_zero ha)) (Prod.ext hy (sign_zero hb))) ht

private lemma clm_regular {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (hd : finrank ℝ E = finrank ℝ F)
    (hi : ∀ v, L v = 0 → v = 0) : Regular L 0 := by
  apply Regular.of_zero hd L.differentiableAt
  rw [L.fderiv]
  exact hi

lemma tangent_full (hd : d = 2 ∨ d = 3) (i j) {z : Pair} (hz : z.2 ≠ 0) :
    Regular (tangent d i j z) 0 := by
  refine clm_regular _ ?_ ?_
  · rw [finrank_prod, finrank_prod, finrank_prod, finrank_tang hd, finrank_center, two_mul]
  · rintro ⟨⟨x, y⟩, t⟩ h
    exact kernel hd i j hz x y t (congrArg Prod.fst h) (.inr (congrArg Prod.snd h))

lemma tangent_fixed (hd : d = 2 ∨ d = 3) (i j) {z : Pair} (hz : z.2 ≠ 0) :
    Regular (fun p => (tangent d i j z (p, 0)).1) 0 := by
  refine clm_regular ((ContinuousLinearMap.fst ..).comp
    ((tangent d i j z).comp (.inl ℝ _ _))) ?_ ?_

  · rw [finrank_prod, finrank_tang hd, finrank_center, two_mul]
  · rintro ⟨x, y⟩ h
    exact congrArg Prod.fst (kernel hd i j hz x y 0 h (.inl rfl))

end Shape

/-! ## Persistence of the tests

§Match uses a general transverse test argument, here applied
directly to the systems at hand. The slice equations are solved
on variables for the two disks, on the shrinking scale. At this
step we have actual disks with actual passages (represented here
only by a convergence hypothesis). The order variation with
respect to the manuscript is immaterial: cf. the shooting
argument, where arbitrary accuracy is available in rendering
the disks with passages.
-/

open Filter
open scoped Topology

lemma Focus.fst {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : ℕ → E → F × G} {y L} (hp : Focus p y L) :
    Focus (fun i u => (p i u).1) y.1 (fun u => (L u).1) :=
  ⟨congrArg Prod.fst hp.center, hp.conv.fst⟩

lemma Focus.prodMap {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℕ → E → F} {g : ℕ → G → H} {y z L M}
    (hf : Focus f y L) (hg : Focus g z M) :
    Focus (fun n p => (f n p.1, g n p.2)) (y, z)
      (fun p : E × G => (L p.1, M p.2)) :=
  (hf.before (.fst ℝ E G)).prodMk (hg.before (.snd ℝ E G))

namespace Shape

def sliced (i j) (f g : Tang d → Center d) (t) (p : Tang d × Tang d) :=
  test d i j ((f p.1, g p.2), t)

/-- Success for shape equality at fixed twist. -/
structure Fixed (i j) (f g : Tang d → Center d) (t) (u v : Tang d) : Prop where
  eqn : (sliced i j f g t (u, v)).1 = 0
  jac : Regular (fun p => (sliced i j f g t p).1) (u, v)

/-- Success with axial equation. -/
structure Full (i j) (f g : Tang d → Center d) (t) (u v : Tang d) : Prop where
  eqn : sliced i j f g t (u, v) = 0
  fixed : Fixed i j f g t u v
  jac : Regular (fun p => sliced i j f g p.2 p.1) ((u, v), t)

private lemma unscale {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : a ≠ 0) {f : E × ℝ → F} {x b}
    (h : Regular (fun p => f (p.1, a * p.2)) (x, b)) :
    Regular f (x, a * b) := by
  let s : ℝ ≃L[ℝ] ℝ := Units.mk0 a ha • ContinuousLinearEquiv.refl ℝ ℝ
  let L := (ContinuousLinearEquiv.refl ℝ E).prodCongr s
  change Regular (fun p => f (L p)) (x, b) at h
  have h' : Regular (fun p => f (L p)) (L.symm (L (x, b))) := by
    rw [L.symm_apply_apply]
    exact h
  exact (h'.comp (Regular.cle L.symm _)).congr (.of_forall fun p =>
    (congrArg f (L.apply_symm_apply p)).symm)

section Shooting

variable (hd : d = 2 ∨ d = 3) {f g : ℕ → Tang d → Center d} {z : Pair}
    (hf : Focus f (aim d z) (left d)) (hg : Focus g (aim d z) (right d z))
include hd hf hg

private theorem full_conv (i j) :
    Focus (fun n p => sliced i j (f n) (g n) (zoom n * p.2) p.1) 0 (tangent d i j z) := by
  have hfg := hf.prodMap hg
  have ht : Focus (fun n t => zoom n * t) 0 (fun t => t) :=
    (Focus.model 0).congr (.of_forall fun _ => (zero_add _).symm)
  have h := (hfg.prodMap ht).post
    (test_smooth d i j).contDiffAt
  exact (test_aim hd i j z) ▸ h

private theorem fixed_conv (i j) {s} (hs : Tendsto s atTop (𝓝 0)) :
    Focus (fun n p => (sliced i j (f n) (g n) (zoom n * s n) p).1) 0
      (fun p => (tangent d i j z (p, 0)).1) :=
  (full_conv hd hf hg i j).fst.pre (cConv_id.prodMk (cConv_const hs)) rfl

/-- Shape matching at twist zero. -/
theorem solve_fixed (i j) (hz : z.2 ≠ 0) :
    ∃ u v : ℕ → Tang d, Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Fixed i j (f n) (g n) 0 (u n) (v n) := by
  have h := fixed_conv hd hf hg i j tendsto_const_nhds
  simp only [mul_zero] at h
  have r := tangent_fixed hd i j hz
  obtain ⟨q, hq, he⟩ := h.fires r
  have hj := (tendsto_id.prodMk hq).eventually (h.regular r)
  exact ⟨_, _, hq.fst_nhds, hq.snd_nhds, (he.and hj).mono fun _ h => ⟨h.1, h.2⟩⟩

private theorem jac_both (i j) (hz : z.2 ≠ 0)
    {q : ℕ → Tang d × Tang d} {s : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0)) :
    ∀ᶠ n in atTop, sliced i j (f n) (g n) (zoom n * s n) (q n) = 0 →
      Full i j (f n) (g n) (zoom n * s n) (q n).1 (q n).2 := by
  have h₁ := (tendsto_id.prodMk hq).eventually
    ((fixed_conv hd hf hg i j hs).regular (tangent_fixed hd i j hz))
  have h₂ := (tendsto_id.prodMk (hq.prodMk_nhds hs)).eventually
    ((full_conv hd hf hg i j).regular (tangent_full hd i j hz))
  exact (h₁.and h₂).mono fun n h e =>
    ⟨e, ⟨congrArg Prod.fst e, h.1⟩, unscale (zoom_ne n) h.2⟩

/-- Augmented shape matching; both tests succeed, also with
reflections toggled (negate twist). -/
theorem solve_full (i j) (hz : z.2 ≠ 0) :
    ∃ u v : ℕ → Tang d, ∃ t : ℕ → ℝ,
      Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        Full i j (f n) (g n) (t n) (u n) (v n) ∧
        Full (!i) (!j) (f n) (g n) (-t n) (u n) (v n) := by
  obtain ⟨p, hp, he⟩ := (full_conv hd hf hg i j).fires (tangent_full hd i j hz)
  have hq := hp.fst_nhds
  have hs : Tendsto (fun n => (p n).2) atTop (𝓝 0) := hp.snd_nhds
  have ht := zoom_tendsto.mul hs
  rw [mul_zero] at ht
  have hs' := hs.neg
  rw [neg_zero] at hs'
  refine ⟨_, _, _, hq.fst_nhds, hq.snd_nhds, ht, ?_⟩
  filter_upwards [he, jac_both hd hf hg i j hz hq hs, jac_both hd hf hg (!i) (!j) hz hq hs']
    with n e h h'
  rw [mul_neg] at h'
  exact ⟨h e, h' (test_flip hd e)⟩

end Shooting
end Shape

/-! ## Transfer from disks

A slice in disk parameters gets realized as a slice through the
plaque data. Here we restore the scalar variables and transfer
to the actual plaque coordinates.
-/

lemma dim_disk (hd : d = 2 ∨ d = 3) :
    finrank ℝ ℝ + finrank ℝ (Tang d) = finrank ℝ (Rn d) := by
  rw [finrank_self, finrank_tang hd, finrank_Rn]
  omega

section Transfer

variable {X S Z U : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A parameterized slice, extended to allow scalar variation.
In applications `X` is a plaque parameter and `U` a slice
parameter. The data `g` give scalar and shape readings in
`S × Z`. -/
structure Realizes (f : U → Z) (s : S) (u : U) (g : X → S × Z) (x : X) : Prop where
  diff : DifferentiableAt ℝ g x
  dim : finrank ℝ S + finrank ℝ U = finrank ℝ X
  reparam : ∃ p : S × U → X,
    DifferentiableAt ℝ p (s, u) ∧ p (s, u) = x ∧
      (∀ᶠ a in 𝓝 (s, u), (g (p a)).1 = a.1) ∧
      ∀ᶠ b in 𝓝 u, (g (p (s, b))).2 = f b

namespace Realizes

variable {f : U → Z} {s : S} {u : U} {g : X → S × Z} {x : X}

lemma value (h : Realizes f s u g x) : g x = (s, f u) := by
  obtain ⟨_, _, rfl, h1, h2⟩ := h.reparam
  exact Prod.ext h1.self_of_nhds h2.self_of_nhds

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]

lemma transfer (h : Realizes f s u g x) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : Z → E} (hr : DifferentiableAt ℝ r (f u))
    (jac : Regular (fun b => r (f b)) u) :
    Regular (fun y => ((g y).1, r (g y).2)) x := by
  obtain ⟨p, dp, rfl, hs, hz⟩ := h.reparam
  have ha : DifferentiableAt ℝ r (g (p (s, u))).2 := by
    rw [h.value]
    exact hr
  refine Regular.unslice ?_ h.dim (h.diff.fst.prodMk (DifferentiableAt.chainTo h.diff.snd ha)) dp
    differentiableAt_fst differentiableAt_snd hs ?_
  · rw [finrank_prod, ← jac.rank, h.dim]
  · exact jac.congr (hz.mono fun _ => congrArg r)

omit [FiniteDimensional ℝ S] in
lemma extra (h : Realizes f s u g x) (t : ℝ) :
    Realizes (fun p => (f p.1, p.2)) s (u, t)
      (fun y => ((g y.1).1, (g y.1).2, y.2)) (x, t) := by
  obtain ⟨p, dp, rfl, hs, hz⟩ := h.reparam
  have hg := DifferentiableAt.chainTo (differentiableAt_fst (p := (p (s, u), t))) h.diff
  have dq := differentiableAt_id (𝕜 := ℝ) (x := (s, u, t))
  have da := dq.fst.prodMk dq.snd.fst
  refine ⟨hg.fst.prodMk (hg.snd.prodMk differentiableAt_snd), ?_, _,
    (DifferentiableAt.chainTo da dp).prodMk dq.snd.snd, rfl, da.continuousAt.eventually hs, ?_⟩
  · rw [finrank_prod, finrank_prod, ← add_assoc, h.dim]
  · exact ((continuous_fst.tendsto (u, t)).eventually hz).mono fun _ h => Prod.ext h rfl

lemma pair (h : Realizes f s u g x) {f' : U → Z} {s' u'} {g' : X → S × Z} {x'}
    (h' : Realizes f' s' u' g' x') :
    Realizes (fun p => (f p.1, f' p.2)) (s, s') (u, u')
      (fun y => (((g y.1).1, (g' y.2).1), (g y.1).2, (g' y.2).2)) (x, x') := by
  have dg := DifferentiableAt.chainTo (differentiableAt_fst (p := (x, x'))) h.diff
  have dg' := DifferentiableAt.chainTo (differentiableAt_snd (p := (x, x'))) h'.diff
  refine ⟨(dg.fst.prodMk dg'.fst).prodMk (dg.snd.prodMk dg'.snd), ?_, ?_⟩
  · rw [finrank_prod, finrank_prod, finrank_prod, add_add_add_comm, h.dim]
  · obtain ⟨_, dp, rfl, hs, hz⟩ := h.reparam
    obtain ⟨_, dp', rfl, hs', hz'⟩ := h'.reparam
    have dq := differentiableAt_id (𝕜 := ℝ) (x := ((s, s'), u, u'))
    have da := dq.fst.fst.prodMk dq.snd.fst
    have da' := dq.fst.snd.prodMk dq.snd.snd
    refine ⟨_, (DifferentiableAt.chainTo da dp).prodMk (DifferentiableAt.chainTo da' dp'), rfl, ?_, ?_⟩
    · exact ((da.continuousAt.eventually hs).and (da'.continuousAt.eventually hs')).mono
        fun _ h => Prod.ext h.1 h.2
    · exact (((continuous_fst.tendsto (u, u')).eventually hz).and
        ((continuous_snd.tendsto (u, u')).eventually hz')).mono fun _ h => Prod.ext h.1 h.2

end Realizes
end Transfer

lemma augmented_smooth (d i j) :
    ContDiff ℝ k (fun p : (OrbitLabel d × OrbitLabel d) × ℝ =>
      augmented i j p.2 p.1.1 p.1.2) := by
  have h := contDiff_id (𝕜 := ℝ) (n := k) (E := (OrbitLabel d × OrbitLabel d) × ℝ)
  have ht := (Shape.test_smooth d i j).comp
    ((h.fst.fst.snd.prodMk h.fst.snd.snd).prodMk h.snd)
  exact ((h.fst.fst.fst.prodMk h.fst.snd.fst).prodMk ht.fst).prodMk ht.snd

lemma gap_smooth (d i j t) :
    ContDiff ℝ k (fun p : OrbitLabel d × OrbitLabel d => gap i j t p.1 p.2) :=
  ((augmented_smooth d i j).comp
    (contDiff_id.prodMk (contDiff_const (c := t)))).fst

lemma augmented_area (hd : d = 2 ∨ d = 3) {i j t} {a b : OrbitLabel d} {wv}
    (he : augmented i j t a b = ((wv, 0), 0)) :
    Center.area d a.2 = 0 ∧ Center.area d b.2 = 0 :=
  Shape.test_area hd (i := i) (j := j) (t := t)
    (congrArg (fun p => (p.1.2, p.2)) he)

namespace Shape

variable {i j : Bool} {t : ℝ}
  {f g : Tang d → Center d} {u v}
  {a b : Rn d → OrbitLabel d} {w w' : ℝ} {x y : Rn d}

/-- Restore scalar equations in a fixed-twist test. -/
theorem Fixed.transfer (h : Fixed i j f g t u v)
    (ha : Realizes f w u a x) (hb : Realizes g w' v b y) :
    gap i j t (a x) (b y) = ((w, w'), 0) ∧
    Regular (fun p => gap i j t (a p.1) (b p.2)) (x, y) ∧
    Injective (fderiv ℝ a x) ∧ Injective (fderiv ℝ b y) := by
  have ht := ((test_smooth d i j (k := 1)).comp
    (contDiff_id.prodMk (contDiff_const (c := t)))).fst
  have jac := (ha.pair hb).transfer (ht.differentiable one_ne_zero _) h.jac
  refine ⟨?_, jac, Regular.immersive
    (k := fun p => gap i j t p.1 p.2) jac ha.diff hb.diff
    ((gap_smooth d i j t (k := 1)).differentiable one_ne_zero _)⟩
  rw [ha.value, hb.value]
  exact Prod.ext rfl h.eqn

/-- Restore scalar equations in an augmented test. For the same
solution `Fixed.transfer` applies also (by `Full.fixed`). -/
theorem Full.transfer (h : Full i j f g t u v)
    (ha : Realizes f w u a x) (hb : Realizes g w' v b y) :
    augmented i j t (a x) (b y) = (((w, w'), 0), 0) ∧
    Regular (fun p => augmented i j p.2 (a p.1.1) (b p.1.2)) ((x, y), t) := by
  constructor
  · rw [ha.value, hb.value]
    exact congrArg (fun r => (((w, w'), r.1), r.2)) h.eqn
  · have jac := ((ha.pair hb).extra t).transfer
      ((test_smooth d i j (k := 1)).differentiable one_ne_zero _) h.jac
    let e := ContinuousLinearEquiv.prodAssoc ℝ Pair (Center d) ℝ
    exact (Regular.cle e.symm _).comp jac

end Shape
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match
