module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Holo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.KahlerBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageExp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Potentials

Curvature of a potential, chain rule, positivity.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Filter
open scoped ComplexConjugate Topology
open Complex (I)
open VK

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {φ ψ : X → ℝ}

namespace Scene
variable (C : Scene X)

private def realFn : (X → ℝ) →ₗ[ℝ] C.Form where
  toFun φ := C.fn (fun x ↦ φ x)
  map_add' φ ψ := by rw [← map_add]; congr 1; ext; simp
  map_smul' r φ := by
    funext x
    simp [Stage.fn_apply, ← Complex.coe_smul, mul_smul]

private structure PotOps (C : Scene X) where
  blue : (X → ℝ) →ₗ[ℝ] C.Form
  red : (X → ℝ) →ₗ[ℝ] C.Form
  curv : (X → ℝ) →ₗ[ℝ] C.Form
  blue_def (f) : blue f = C.del (C.fn (fun x ↦ f x))
  red_def (f) : red f = C.delbar (C.fn (fun x ↦ f x))
  curv_def (f) : curv f = I • C.del (red f)

-- Keep opaque for kernel performance.
private noncomputable opaque potOps : C.PotOps :=
  let r := (C.delbar.restrictScalars ℝ).comp C.realFn
  ⟨(C.del.restrictScalars ℝ).comp C.realFn, r,
    ((I • C.del).restrictScalars ℝ).comp r,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- ∂φ -/
def blueD : (X → ℝ) →ₗ[ℝ] C.Form := C.potOps.blue
/-- ∂bar φ -/
def redD : (X → ℝ) →ₗ[ℝ] C.Form := C.potOps.red
/-- i ∂∂bar φ -/
def curvature : (X → ℝ) →ₗ[ℝ] C.Form := C.potOps.curv

lemma blueD_def (φ) : C.blueD φ = C.del (C.fn (fun x ↦ φ x)) := C.potOps.blue_def φ
lemma redD_def (φ) : C.redD φ = C.delbar (C.fn (fun x ↦ φ x)) := C.potOps.red_def φ
lemma curvature_def (φ) : C.curvature φ = I • C.del (C.redD φ) := C.potOps.curv_def φ

lemma both_blueD (φ) : C.Both 1 0 (C.blueD φ) := by
  rw [C.blueD_def]
  exact (C.both_fn _).del
lemma both_redD (φ) : C.Both 0 1 (C.redD φ) := by
  rw [C.redD_def]
  exact (C.both_fn _).delbar
lemma both_curvature (φ) : C.Both 1 1 (C.curvature φ) := by
  rw [C.curvature_def]
  exact (C.both_redD _).del.smul I

lemma bar_blueD (φ) : C.bar (C.blueD φ) = C.redD φ := by
  simp [blueD_def,redD_def,← C.delbar_bar,C.bar_fn]

lemma bar_redD (φ) : C.bar (C.redD φ) = C.blueD φ := by
  rw [← C.bar_blueD,C.bar_bar]

lemma blueD_const (c) : C.blueD (fun _ ↦ c) = 0 := by
  rw [C.blueD_def,C.fn_const,map_smul,C.del_one,smul_zero]
lemma redD_const (c) : C.redD (fun _ ↦ c) = 0 := by
  rw [← C.bar_blueD,C.blueD_const,map_zero]
lemma curvature_const (c) : C.curvature (fun _ ↦ c) = 0 := by
  rw [C.curvature_def,C.redD_const,map_zero,smul_zero]

lemma agree_blueD (h : φ =ᶠ[𝓝 x] ψ) : C.Agree x (C.blueD φ) (C.blueD ψ) := by
  rw [C.blueD_def,C.blueD_def]
  apply Stage.Agree.del
  filter_upwards [h] with y e
  rw [C.fn_apply,C.fn_apply,e]

lemma agree_redD (h : φ =ᶠ[𝓝 x] ψ) : C.Agree x (C.redD φ) (C.redD ψ) := by
  rw [← C.bar_blueD,← C.bar_blueD]
  exact (C.agree_blueD h).bar

lemma agree_curvature (h : φ =ᶠ[𝓝 x] ψ) :
    C.Agree x (C.curvature φ) (C.curvature ψ) := by
  rw [C.curvature_def,C.curvature_def]
  exact (C.agree_redD h).del.smul I

lemma curvature_congr (h : φ =ᶠ[𝓝 x] ψ) :
    C.curvature φ x = C.curvature ψ x :=
  (C.agree_curvature h).eq

section Smooth
variable (h : C.SmoothAt (Room ℝ) φ x)
include h

lemma good_blueD : C.Good (C.blueD φ) x := by
  rw [C.blueD_def]
  exact h.ofReal.good_fn.del
lemma good_redD : C.Good (C.redD φ) x := by
  rw [C.redD_def]
  exact h.ofReal.good_fn.delbar
lemma good_curvature : C.Good (C.curvature φ) x := by
  rw [C.curvature_def]
  exact (C.good_redD h).del.smul I

lemma curvature_eq : C.curvature φ x = I • C.d (C.redD φ) x := by
  rw [C.curvature_def,C.redD_def,h.ofReal.good_fn.d_delbar,Pi.smul_apply]

lemma d_curvature : C.d (C.curvature φ) x = 0 := by
  have e : C.Agree x (C.curvature φ) (I • C.d (C.redD φ)) :=
    h.eventually.mono fun _ k ↦ C.curvature_eq k
  rw [e.d.eq,map_smul,Pi.smul_apply,(C.good_redD h).d_d,smul_zero]

lemma bar_curvature : C.bar (C.curvature φ) x = C.curvature φ x := by
  rw [C.curvature_def,C.bar_smul,← C.delbar_bar,C.bar_redD,
    Complex.conj_I,Pi.smul_apply,Pi.smul_apply,C.blueD_def,C.redD_def,
    h.ofReal.good_fn.delbar_del,neg_smul,smul_neg,neg_neg]

end Smooth

namespace HolAt
variable {C} {D : Scene Y} {f : X → Y} {u : Y → ℝ}
    (hf : C.HolAt D f x) (hu : D.SmoothAt (Room ℝ) u (f x))
include hf hu

lemma agree_pull_blueD :
    C.Agree x (C.pull D f (D.blueD u)) (C.blueD (fun y ↦ u (f y))) := by
  have e := (hu.ofReal.good_fn.agree_del_pull hf).symm
  rw [C.pull_fn] at e
  rw [C.blueD_def,D.blueD_def]
  exact e

lemma agree_pull_redD :
    C.Agree x (C.pull D f (D.redD u)) (C.redD (fun y ↦ u (f y))) := by
  rw [← C.bar_blueD,← D.bar_blueD,C.pull_bar]
  exact (hf.agree_pull_blueD hu).bar

lemma agree_pull_curvature :
    C.Agree x (C.pull D f (D.curvature u)) (C.curvature (fun y ↦ u (f y))) := by
  rw [C.curvature_def,D.curvature_def,map_smul]
  exact (((D.good_redD hu).agree_del_pull hf).symm.trans (hf.agree_pull_redD hu).del).smul _

lemma pull_curvature :
    C.pull D f (D.curvature u) x = C.curvature (fun y ↦ u (f y)) x :=
  (hf.agree_pull_curvature hu).eq

end HolAt

section Chain
variable {u v : ℝ → ℝ}
    (h : C.SmoothAt (Room ℝ) φ x) (hu : (Room ℝ).SmoothAt (Room ℝ) u (φ x))
include h hu

private lemma df_real {c} (e : HasDerivAt u c (φ x)) :
    C.df (fun y ↦ u (φ y)) x = (c:ℂ) • C.df (fun y ↦ φ y) x := by
  rw [(h.trans hu).ofReal.df_apply,h.ofReal.df_apply,← map_smul]
  congr 1
  apply LinearMap.ext
  intro w
  rw [(h.trans hu).dv_ofReal,LinearMap.smul_apply,h.dv_ofReal,h.dv_chain hu,e.hasFDerivAt.fderiv]
  simp [mul_comm]

lemma blueD_comp {c} (e : HasDerivAt u c (φ x)) :
    C.blueD (fun y ↦ u (φ y)) x = (c:ℂ) • C.blueD φ x := by
  rw [C.blueD_def,C.blueD_def,C.del_fn,C.del_fn,C.left_apply,C.left_apply,
    C.df_real h hu e,map_smul]

lemma redD_comp {c} (e : HasDerivAt u c (φ x)) :
    C.redD (fun y ↦ u (φ y)) x = (c:ℂ) • C.redD φ x := by
  rw [← C.bar_blueD,← C.bar_blueD φ,C.bar_apply,C.bar_apply,C.blueD_comp h hu e,
    Blade.bar_smul,Complex.conj_ofReal]

lemma curvature_comp
    (hv : (Room ℝ).SmoothAt (Room ℝ) v (φ x))
    (e : ∀ᶠ t in 𝓝 (φ x), HasDerivAt u (v t) t)
    {c} (e' : HasDerivAt v c (φ x)) :
    C.curvature (fun y ↦ u (φ y)) x =
      (v (φ x) : ℂ) • C.curvature φ x + (c:ℂ) • leviSq (C.blueD φ x) := by
  have a : C.Agree x (C.redD (fun y ↦ u (φ y)))
      ((fun y ↦ (v (φ y) : ℂ)) • C.redD φ) := by
    filter_upwards [h.eventually,h.continuousAt.eventually (hu.eventually.and e)]
      with y hy hv
    exact C.redD_comp hy hv.1 hv.2
  rw [C.curvature_def,C.curvature_def,Pi.smul_apply,Pi.smul_apply,a.del.eq,
    (C.good_redD h).del_smul_fn (h.trans hv).ofReal,← C.blueD_def,C.blueD_comp h hv e',
    leviSq, ← C.bar_apply,C.bar_blueD,smul_mul_assoc,smul_add,add_comm,
    smul_comm I,smul_comm I (c : ℂ)]

end Chain

lemma blueD_log (h : C.SmoothAt (Room ℝ) φ x) (h0 : φ x ≠ 0) :
    C.blueD (fun y ↦ Real.log (φ y)) x =
      (((φ x)⁻¹:ℝ):ℂ) • C.blueD φ x :=
  C.blueD_comp h ((Room ℝ).smoothAt_id.log h0) (Real.hasDerivAt_log h0)

lemma curvature_log (h : C.SmoothAt (Room ℝ) φ x) (h0 : φ x ≠ 0) :
    C.curvature (fun y ↦ Real.log (φ y)) x =
      (((φ x)⁻¹:ℝ):ℂ) • C.curvature φ x +
      ((-((φ x)⁻¹ ^ 2):ℝ):ℂ) • leviSq (C.blueD φ x) := by
  rw [inv_pow]
  exact C.curvature_comp h ((Room ℝ).smoothAt_id.log h0)
    ((Room ℝ).smoothAt_id.inv h0)
    ((eventually_ne_nhds h0).mono fun _ hz ↦ Real.hasDerivAt_log hz) (hasDerivAt_inv h0)

/-- Smooth and strictly plurisubharmonic (Levi positive at the point). -/
structure StrictPSH (φ : X → ℝ) (x : X) : Prop where
  smooth : C.SmoothAt (Room ℝ) φ x
  pos : C.Strict (C.curvature φ) x

namespace StrictPSH
variable {C} (h : C.StrictPSH φ x)
include h

lemma congr (e : φ =ᶠ[𝓝 x] ψ) : C.StrictPSH ψ x :=
  ⟨h.smooth.congr e,h.pos.congr (C.curvature_congr e)⟩

lemma add (h' : C.StrictPSH ψ x) : C.StrictPSH (φ + ψ) x := by
  refine ⟨h.smooth.add h'.smooth,?_⟩
  rw [map_add]
  exact h.pos.add h'.pos

lemma smul {r : ℝ} (hr : 0 < r) : C.StrictPSH (r • φ) x := by
  refine ⟨(C.smoothAt_const _).mul h.smooth, ?_⟩
  rw [map_smul, ← Complex.coe_smul]
  exact h.pos.smul hr

lemma sub_const (r : ℝ) : C.StrictPSH (fun y ↦ φ y - r) x := by
  refine ⟨h.smooth.sub (C.smoothAt_const _), ?_⟩
  rw [show (fun y ↦ φ y - r) = φ - fun _ ↦ r from rfl,map_sub,C.curvature_const,sub_zero]
  exact h.pos

end StrictPSH

variable {C} in
lemma StrictPSH.comp {D : Scene Y} {f : X → Y} {u}
    (h : D.StrictPSH u (f x)) (hf : C.HolAt D f x)
    (hi : Function.Injective (C.D D f x)) :
    C.StrictPSH (fun y ↦ u (f y)) x :=
  ⟨hf.smooth.trans h.smooth,(h.pos.pull hf hi).congr (hf.pull_curvature h.smooth)⟩

section Blend
open Real

lemma curvature_blend (h : C.SmoothAt (Room ℝ) φ x)
    (h' : C.SmoothAt (Room ℝ) ψ x) :
    C.curvature (φ + bend ∘ (ψ-φ)) x =
      blend (C.curvature φ x) (C.curvature ψ x) (ψ x - φ x) (C.blueD (ψ-φ) x) := by
  have hdiff : C.SmoothAt (Room ℝ) (ψ-φ) x := h'.sub h
  have hu := Stage.smooth_room_iff.mpr bend_smooth
  have hv := Stage.smooth_room_iff.mpr (smoothTransition.contDiff)
  rw [map_add, Pi.add_apply]
  have e := C.curvature_comp hdiff (hu _) (hv _)
    (.of_forall hasDerivAt_bend) (hv _).differentiableAt.hasDerivAt
  rw [map_sub,Pi.sub_apply] at e
  exact congrArg (_ + ·) e

variable {C} in
lemma StrictPSH.blend (h : C.StrictPSH φ x) (h' : C.StrictPSH ψ x) :
    C.StrictPSH (φ + bend ∘ (ψ-φ)) x := by
  refine ⟨h.smooth.add ((h'.smooth.sub h.smooth).trans
    ((Stage.smooth_room_iff.mpr bend_smooth) _)), ?_⟩
  unfold Strict
  rw [C.curvature_blend h.smooth h'.smooth]
  exact LeviPos.blend h.pos h'.pos _ (C.both_iff_forall.mp (C.both_blueD _) x)

end Blend

/-- Conditions for a Kähler metric at one point. -/
structure KahlerAt (a : C.Form) (x : X) : Prop where
  good : C.Good a x
  closed : C.d a x = 0
  real : C.bar a x = a x
  type : (C.J x).Both 1 1 (a x)
  pos : C.Strict a x

variable {C}

lemma StrictPSH.kahlerAt (h : C.StrictPSH φ x) : C.KahlerAt (C.curvature φ) x where
  good := C.good_curvature h.smooth
  closed := C.d_curvature h.smooth
  real := C.bar_curvature h.smooth
  type := C.both_iff_forall.mp (C.both_curvature _) x
  pos := h.pos

lemma KahlerAt.congr {a b} (h : C.KahlerAt a x) (e : C.Agree x a b) :
    C.KahlerAt b x where
  good := h.good.congr e
  closed := e.d.eq.symm.trans h.closed
  real := e.bar.eq.symm.trans (h.real.trans e.eq)
  type := by rw [← e.eq]; exact h.type
  pos := h.pos.congr e.eq

end Scene

namespace Kahler
variable {C : Scene X}

lemma kahlerAt (g : Kahler C) (x : X) : C.KahlerAt g.ω x where
  good := g.good x
  closed := congrFun g.closed x
  real := congrFun g.real x
  type := g.type x
  pos := g.pos x

@[expose] def ofLocal (a) (h : ∀ x, C.KahlerAt a x) : Kahler C where
  ω := a
  good x := (h x).good
  closed := funext fun x ↦ (h x).closed
  real := funext fun x ↦ (h x).real
  type x := (h x).type
  pos x := (h x).pos

@[expose] def ofPotential (φ) (h : ∀ x, C.StrictPSH φ x) : Kahler C :=
  ofLocal (C.curvature φ) (fun x ↦ (h x).kahlerAt)

end Kahler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
