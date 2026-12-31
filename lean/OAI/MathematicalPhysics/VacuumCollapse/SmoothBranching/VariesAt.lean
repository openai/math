module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# First variation of fields

Bookkeeping joint smoothness, the base field and variation, locally at
a point. To differentiate an expression built from a field and its jets we
commute variation with spatial derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near `x`, the family `f` of fields varies with base `u` and velocity `v`. -/
structure VariesAt (n : ℕ) (f : ℝ → X → E) (x : X) (u v : X → E) : Prop where
  smooth : ContDiffAt ℝ n (Function.uncurry f) (0, x)
  base : f 0 =ᶠ[𝓝 x] u
  variation : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => f t y) (v y) 0

namespace VariesAt

variable {f : ℝ → X → E} {x : X} {u v : X → E} {n : ℕ}

lemma of_le (h : VariesAt n f x u v) {m} (hm : m ≤ n) : VariesAt m f x u v :=
  { h with smooth := h.smooth.of_le (by exact_mod_cast hm) }

lemma eq (h : VariesAt n f x u v) : f 0 x = u x := h.base.self_of_nhds

lemma deriv (h : VariesAt n f x u v) : HasDerivAt (fun t => f t x) (v x) 0 :=
  h.variation.self_of_nhds

lemma contDiffAt (h : VariesAt n f x u v) : ContDiffAt ℝ n u x :=
  (h.smooth.comp x (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq h.base.symm

lemma eventually (h : VariesAt n f x u v) : ∀ᶠ y in 𝓝 x, VariesAt n f y u v := by
  have ht : Tendsto (fun y => ((0 : ℝ), y)) (𝓝 x) (𝓝 (0, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (h.smooth.eventually (by simp)), h.base.eventually_nhds,
    h.variation.eventually_nhds] with y a b c using ⟨a, b, c⟩

lemma basic (h : ContDiffAt ℝ n (Function.uncurry f) (0, x)) (hn : n ≠ 0) :
    VariesAt n f x (f 0) (fun y => fderiv ℝ (Function.uncurry f) (0, y) (1, 0)) := by
  have ht : Tendsto (fun y => ((0 : ℝ), y)) (𝓝 x) (𝓝 (0, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨h, .rfl, ?_⟩
  filter_upwards [ht.eventually (h.eventually (by simp))] with y hy
  exact (hy.differentiableAt (by exact_mod_cast hn)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (f := fun t => (t, y)) ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ y))

lemma unique (h : VariesAt n f x u v) {m : ℕ} {u' v' : X → E}
    (h' : VariesAt m f x u' v') : v =ᶠ[𝓝 x] v' := by
  filter_upwards [h.variation, h'.variation] with y a b using a.unique b

lemma velocity (h : VariesAt n f x u v) {m : ℕ} (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m v x :=
  (((h.smooth.fderiv_right (m := m) (by exact_mod_cast hm)).comp x
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply
      contDiffAt_const).congr_of_eventuallyEq (h.unique (basic h.smooth (by omega)))

lemma post (h : VariesAt n f x u v) {g : E → F}
    (hg : ContDiffAt ℝ n g (u x)) (hn : n ≠ 0) :
    VariesAt n (fun t y => g (f t y)) x (fun y => g (u y))
      (fun y => fderiv ℝ g (u y) (v y)) := by
  have e : Function.uncurry f (0, x) = u x := h.eq
  refine ⟨(e.symm ▸ hg).comp _ h.smooth, h.base.fun_comp g, ?_⟩
  filter_upwards [h.base, h.variation,
    h.contDiffAt.continuousAt.eventually (hg.eventually (by simp))] with y he hv hc
  rw [← he] at hc ⊢
  exact (hc.differentiableAt (by exact_mod_cast hn)).hasFDerivAt.comp_hasDerivAt _ hv

lemma map (h : VariesAt n f x u v) (g : E →L[ℝ] F) :
    VariesAt n (fun t y => g (f t y)) x (fun y => g (u y)) (fun y => g (v y)) :=
  ⟨g.contDiff.comp_contDiffAt _ h.smooth, h.base.fun_comp g,
    h.variation.mono fun _ hv => g.hasFDerivAt.comp_hasDerivAt _ hv⟩

lemma prodMk (h : VariesAt n f x u v) {g : ℝ → X → F} {w r : X → F}
    (hg : VariesAt n g x w r) :
    VariesAt n (fun t y => (f t y, g t y)) x
      (fun y => (u y, w y)) (fun y => (v y, r y)) :=
  ⟨h.smooth.prodMk hg.smooth,
    (h.base.and hg.base).mono fun _ e => Prod.ext e.1 e.2,
    (h.variation.and hg.variation).mono fun _ e => e.1.prodMk e.2⟩

lemma pi {ι : Type*} [Fintype ι] {f : ℝ → X → ι → E} {u v : X → ι → E}
    (h : ∀ i, VariesAt n (fun t y => f t y i) x (fun y => u y i) (fun y => v y i)) :
    VariesAt n f x u v :=
  ⟨contDiffAt_pi.mpr fun i => (h i).smooth,
    (eventually_all.mpr fun i => (h i).base).mono fun _ => funext,
    (eventually_all.mpr fun i => (h i).variation).mono fun _ => hasDerivAt_pi.mpr⟩

private lemma spatial (h : VariesAt n f x u v) (hn : n ≠ 0) (z : X) :
    (fun p : ℝ × X => fderiv ℝ (f p.1) p.2 z) =ᶠ[𝓝 (0, x)]
      fun p => fderiv ℝ (Function.uncurry f) p (0, z) := by
  filter_upwards [h.smooth.eventually (by simp)] with p hp
  have e := ((hp.differentiableAt (by exact_mod_cast hn)).hasFDerivAt.comp p.2
    (f := fun y => (p.1, y))
    ((hasFDerivAt_const p.1 _).prodMk (hasFDerivAt_id p.2))).fderiv
  exact congrArg (fun d => d z) e

private lemma commute (h : VariesAt 2 f x u v) (z : X) :
    HasDerivAt (fun t => fderiv ℝ (f t) x z) (fderiv ℝ v x z) 0 := by
  let g := fderiv ℝ (Function.uncurry f)
  let b := fderiv ℝ g (0, x)
  have hg : HasFDerivAt g b (0, x) :=
    ((h.smooth.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hd (a : ℝ × X) :
      HasFDerivAt (fun p => g p a) ((ContinuousLinearMap.apply ℝ E a).comp b) (0, x) :=
    (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp _ hg
  have e : fderiv ℝ v x z = b (0, z) (1, 0) := by
    have c := (hd (1, 0)).comp x ((hasFDerivAt_const 0 _).prodMk (hasFDerivAt_id _))
    exact congrArg (fun d : X →L[ℝ] E => d z)
      (c.congr_of_eventuallyEq (h.unique (basic h.smooth (by decide)))).fderiv
  have s : b (0, z) (1, 0) = b (1, 0) (0, z) :=
    (h.smooth.isSymmSndFDerivAt (by simp)).eq _ _
  rw [e, s]
  have c : HasDerivAt (fun t => g (t, x) (0, z)) (b (1, 0) (0, z)) 0 :=
    (hd (0, z)).comp_hasDerivAt 0 (f := fun t => (t, x))
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _))
  exact c.congr_of_eventuallyEq ((h.spatial (by decide) z).comp_tendsto
    (tendsto_id.prodMk_nhds tendsto_const_nhds))

lemma directional (h : VariesAt n f x u v) (z : X) {m : ℕ}
    (hm : m + 1 ≤ n) (hn : 2 ≤ n) :
    VariesAt m (fun t y => fderiv ℝ (f t) y z) x
      (fun y => fderiv ℝ u y z) (fun y => fderiv ℝ v y z) := by
  refine ⟨?_, (h.base.eventually_nhds).mono (fun _ e =>
    congrArg (fun d => d z) (EventuallyEq.fderiv_eq (𝕜 := ℝ) e)),
    h.eventually.mono fun _ hy => (hy.of_le hn).commute z⟩
  exact ((h.smooth.fderiv_right (by exact_mod_cast hm)).clm_apply
    (contDiffAt_const (c := (0, z)))).congr_of_eventuallyEq (h.spatial (by omega) z)

lemma pd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → (ι → ℝ) → E} {x : ι → ℝ} {u v : (ι → ℝ) → E}
    (h : VariesAt n f x u v) (i : ι) {m : ℕ} (hm : m + 1 ≤ n) (hn : 2 ≤ n) :
    VariesAt m (fun t => pd i (f t)) x (pd i u) (pd i v) :=
  h.directional _ hm hn

lemma affine (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    VariesAt n (fun t y => u y + t • v y) x u v :=
  ⟨(hu.comp _ contDiffAt_snd).add (contDiffAt_fst.smul (hv.comp _ contDiffAt_snd)),
    by simp, .of_forall fun y => by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (v y)).const_add (u y)⟩

end VariesAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
