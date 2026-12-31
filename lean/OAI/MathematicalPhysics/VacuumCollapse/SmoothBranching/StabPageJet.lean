module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Joint jets of differentiated pages
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed
open Weyl
open scoped Weyl.Fast

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {f : X → SchwartzMap (V 3) E} {x : X × V 3}

private lemma D1_germ (h : ContDiffAt ℝ 1 (fun y : X × V 3 => f y.1 y.2) x)
    (i : Fin 3) :
    (fun y : X × V 3 => D1 i (f y.1) y.2) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fun y : X × V 3 => f y.1 y.2) y (0, Pi.single i 1) := by
  filter_upwards [h.eventually (by decide)] with y hy
  rw [D1_apply]
  exact congrArg (· (Pi.single i 1))
    (((hy.differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun z => (y.1, z)) y.2
      ((hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id _))).fderiv)

theorem Extensions.ContDiffAt.weylD1
    (h : ContDiffAt ℝ ∞ (fun y : X × V 3 => f y.1 y.2) x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun y : X × V 3 => D1 i (f y.1) y.2) x :=
  ((h.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (D1_germ (h.of_le (by simp)) _)

theorem Extensions.ContDiffAt.weylDv
    (h : ContDiffAt ℝ ∞ (fun y : X × V 3 => f y.1 y.2) x) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun y : X × V 3 => Dv n (f y.1) y.2) x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp_rw [add_comm n, Dv_add, Dv_one]
    exact ContDiffAt.weylD1 (f := fun x => Dv n (f x)) ih _

namespace Ultra.AllJetAt
variable {b : Budget} {A : Hy ℝ} {f : Hy (X → SchwartzMap (V 3) E)} {x : Hy (X × V 3)}

theorem weylD1 (h : AllJetAt b A (fun y : X × V 3 => f y.1 y.2) x) (i : Fin 3) :
    AllJetAt b A (fun y : X × V 3 => D1 i (f y.1) y.2) x := by
  have he := h.fderiv.clm_apply_const (c := (0, Pi.single i 1)) (.const _)
  simp only [one_mul] at he
  exact he.congr ((h 1).cd.mono fun h => D1_germ h _)

theorem weylDv (h : AllJetAt b A (fun y : X × V 3 => f y.1 y.2) x) (n : ℕ) :
    AllJetAt b A (fun y : X × V 3 => Dv n (f y.1) y.2) x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp_rw [add_comm n, Dv_add, Dv_one]
    exact weylD1 (f := fun x => Dv n (f x)) ih _

theorem long {f : Hy (X → Page)}
    (h : AllJetAt b A (fun y : X × V 3 => f y.1 y.2) x) (θ : Turf) :
    AllJetAt b A (fun y : X × V 3 => Page.long θ (f y.1) y.2) x :=
  weylDv h _

end Ultra.AllJetAt

namespace Weyl
open SmoothBranching.Extensions

/-- Pointwise parameter velocity. -/
structure Speed (f : X → SchwartzMap (V 3) E) (p v : X) (g : SchwartzMap (V 3) E) : Prop where
  cd (x : V 3) : ContDiffAt ℝ ∞ (fun y : X × V 3 => f y.1 y.2) (p, x)
  eq (x : V 3) : fderiv ℝ (fun q => f q x) p v = g x

variable {p v : X} {g : SchwartzMap (V 3) E}

private lemma slice_fd {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : X → Y} {du : X →L[ℝ] Y} {z : X} {F : Y → E}
    (hu : HasFDerivAt u du z) (h : DifferentiableAt ℝ (fderiv ℝ F) (u z))
    (v : X) (w : Y) :
    fderiv ℝ (fun x => fderiv ℝ F (u x) w) z v = fderiv ℝ (fderiv ℝ F) (u z) (du v) w :=
  congrArg (· v) (((ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp z
    (h.hasFDerivAt.comp z hu)).fderiv)

lemma Speed.D1 (h : Speed f p v g) (i : Fin 3) : Speed (fun q => D1 i (f q)) p v (D1 i g) where
  cd x := (h.cd x).weylD1 i
  eq x := by
    let F (y : X × V 3) := f y.1 y.2
    let d := Pi.single (M := fun _ : Fin 3 => ℝ) i 1
    have he (z) : g z = fderiv ℝ F (p, z) (v, 0) := by
      rw [← h.eq]
      exact congrArg (· v) (((h.cd z).differentiableAt (by simp)).hasFDerivAt.comp
        (f := fun q => (q, z)) p ((hasFDerivAt_id p).prodMk (hasFDerivAt_const z p))).fderiv
    have he' : (fun q => Weyl.D1 i (f q) x) =ᶠ[𝓝 p] (fun q => fderiv ℝ F (q, x) (0, d)) :=
      (show ContinuousAt (fun q => (q, x)) p from continuousAt_id.prodMk continuousAt_const)
        (D1_germ ((h.cd x).of_le (by simp)) i)
    rw [he'.fderiv_eq, D1_apply]
    rw [funext he]
    have hc : ContDiffAt ℝ ∞ F (p, x) := h.cd x
    have hd := (hc.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
    rw [slice_fd (u := fun q => (q, x)) ((hasFDerivAt_id p).prodMk (hasFDerivAt_const _ _)) hd,
      slice_fd (u := fun z => (p, z)) ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id x)) hd]
    exact hc.isSymmSndFDerivAt (by simp) _ _

theorem Speed.Dv (h : Speed f p v g) (n : ℕ) :
    Speed (fun q => Dv n (f q)) p v (Dv n g) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    simp_rw [add_comm n, Dv_add, Dv_one]
    exact ih.D1 _

theorem Speed.long {f : X → Page} {g : Page} (h : Speed f p v g) (θ : Turf) :
    Speed (fun q => Page.long θ (f q)) p v (Page.long θ g) :=
  h.Dv _

end Weyl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
