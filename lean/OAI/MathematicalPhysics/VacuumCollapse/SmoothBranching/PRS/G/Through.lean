module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetTools

/-!
Closure properties of `Through`, for the coordinate construction in Gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Through

set_option autoImplicit false

public section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter TopologicalSpace
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {X : Type} [TopologicalSpace X] {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : X} {p : E} {f g : X → E → F} {a b : X → E → ℝ}

lemma param {f : X → F} (hf : Continuous f) : Through (fun y (_ : E) => f y) x p :=
  Eventually.of_forall fun _ => tendsCAt_const hf.continuousAt

lemma basic {f : E → F} (hf : ContDiff ℝ ∞ f) : Through (fun _ => f) x p :=
  const (.of_forall fun _ => hf.contDiffAt)

lemma analytic {f : E → F} (hf : ContDiffAt ℝ ω f p) : Through (fun _ => f) x p :=
  const ((hf.eventually (by simp)).mono fun _ h => h.of_le le_top)

lemma fixed {c : F} : Through (fun _ _ => c) x p :=
  basic contDiff_const

lemma id : Through (fun _ q => q) x p :=
  basic contDiff_id

lemma post (hf : Through f x p) {g : F → G}
    (hg : ∀ᶠ u in 𝓝 (f x p), ContDiffAt ℝ ∞ g u) :
    Through (fun y q => g (f y q)) x p :=
  hf.andThen (const hg)

lemma post_global (hf : Through f x p) {g : F → G} (hg : ContDiff ℝ ∞ g) :
    Through (fun y q => g (f y q)) x p :=
  hf.andThen (basic hg)

lemma post_analytic (hf : Through f x p) {g : F → G} (hg : ContDiffAt ℝ ω g (f x p)) :
    Through (fun y q => g (f y q)) x p :=
  hf.andThen (analytic hg)

lemma da (hf : Through f x p) : DifferentiableAt ℝ (f x) p :=
  hf.cd.differentiableAt (by simp)

lemma fderiv (hf : Through f x p) : Through (fun y => fderiv ℝ (f y)) x p :=
  hf.mono fun _ h => h.fderiv_right (by simp)

lemma prodMk {g : X → E → G} (hf : Through f x p) (hg : Through g x p) :
    Through (fun y q => (f y q, g y q)) x p :=
  (hf.and hg).mono fun _ h => h.1.prodMk h.2

lemma fst {f : X → E → F × G} (hf : Through f x p) :
    Through (fun y q => (f y q).1) x p :=
  hf.mono fun _ h => h.fst

lemma snd {f : X → E → F × G} (hf : Through f x p) :
    Through (fun y q => (f y q).2) x p :=
  hf.mono fun _ h => h.snd

lemma add (hf : Through f x p) (hg : Through g x p) :
    Through (fun y q => f y q + g y q) x p :=
  (hf.and hg).mono fun _ h => h.1.add h.2

lemma neg (hf : Through f x p) :
    Through (fun y q => -f y q) x p :=
  hf.mono fun _ h => h.neg

lemma sub (hf : Through f x p) (hg : Through g x p) :
    Through (fun y q => f y q - g y q) x p :=
  (hf.and hg).mono fun _ h => h.1.sub h.2

lemma mul {f : X → E → ℝ} {g : X → E → ℝ}
    (hf : Through f x p) (hg : Through g x p) :
    Through (fun y q => f y q * g y q) x p :=
  (hf.and hg).mono fun _ h => h.1.mul h.2

lemma smul {f : X → E → ℝ}
    (hf : Through f x p) (hg : Through g x p) :
    Through (fun y q => f y q • g y q) x p :=
  (hf.and hg).mono fun _ h => h.1.smul h.2

lemma clm_apply {f : X → E → F →L[ℝ] G}
    (hf : Through f x p) (hg : Through g x p) :
    Through (fun y q => f y q (g y q)) x p :=
  (hf.and hg).mono fun _ h => h.1.clm_apply h.2

lemma clm_comp {f : X → E → G →L[ℝ] H} {g : X → E → F →L[ℝ] G}
    (hf : Through f x p) (hg : Through g x p) :
    Through (fun y q => (f y q).comp (g y q)) x p :=
  (hf.and hg).mono fun _ h => h.1.clm_comp h.2

lemma pow (ha : Through a x p) (k : ℕ) :
    Through (fun y q => a y q ^ k) x p :=
  ha.mono fun _ h => h.pow k

lemma inv (ha : Through a x p) (hne : a x p ≠ 0) :
    Through (fun y q => (a y q)⁻¹) x p :=
  (ha.and (ha.ten.eventually (eventually_ne_nhds hne))).mono fun _ h => h.1.inv h.2

lemma div (ha : Through a x p) (hb : Through b x p) (hne : b x p ≠ 0) :
    Through (fun y q => a y q / b y q) x p := by
  simp only [div_eq_mul_inv]
  exact ha.mul (hb.inv hne)

lemma sqrt (ha : Through a x p) (hne : a x p ≠ 0) :
    Through (fun y q => √(a y q)) x p :=
  ha.post_analytic (Real.contDiffAt_sqrt hne)

lemma transition (ha : Through a x p) :
    Through (fun y q => Real.smoothTransition (a y q)) x p :=
  ha.post_global Real.smoothTransition.contDiff

lemma eval {α : Type*} [Fintype α] {f : X → E → α → F} (hf : Through f x p) (j : α) :
    Through (fun y q => f y q j) x p :=
  hf.mono fun _ h => h.apply j

variable {n : ℕ}

lemma tx {v : X → E → V n} (ha : Through a x p) (hv : Through v x p) :
    Through (fun y q => tx (a y q) (v y q)) x p :=
  (ha.prodMk hv).post_global (contDiff_fst.tx contDiff_snd)

lemma sp {f : X → E → V (n+1)} (hf : Through f x p) :
    Through (fun y q => sp (f y q)) x p :=
  hf.post_global contDiff_sp

lemma rad {f : X → E → V n} (hf : Through f x p) (hne : f x p ≠ 0) :
    Through (fun y q => rad (f y q)) x p :=
  hf.post_analytic (contDiffAt_rad hne)

lemma dir {f : X → E → V n} (hf : Through f x p) (hne : f x p ≠ 0) :
    Through (fun y q => dir (f y q)) x p :=
  hf.post_analytic (contDiffAt_dir hne)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Through
