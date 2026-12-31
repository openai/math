module

public import OAI.AlgebraicGeometry.Langlands.Betti.Scalar
import Mathlib.Analysis.Calculus.MeanValue

/-!
Degree zero forms and locally constant functions.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology
variable {X : Type} [TopologicalSpace X] [PlotSpace X] {m n : ℕ}

namespace Blade

lemma cov_injective : Function.Injective (cov (n := n)) :=
  ExteriorAlgebra.ι_leftInverse.injective

/-- Degree-zero component. -/
def ε : Blade n →ₐ[ℂ] ℂ :=
  ExteriorAlgebra.lift ℂ ⟨0, fun _ => mul_zero _⟩

lemma ε_cov (u : Cot n) : ε (cov u) = 0 :=
  ExteriorAlgebra.lift_ι_apply ℂ 0 (fun _ => mul_zero _) u

instance : Nontrivial (Blade n) :=
  ⟨0, 1, fun h => zero_ne_one (α := ℂ) (by simpa using congrArg ε h)⟩

lemma ε_pull (L : V m →L[ℝ] V n) (a : Blade n) :
    ε (pull L a) = ε a := by
  induction a using induction with
  | one => simp
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp only [map_smul, h]
  | cov => simp [pull_cov, ε_cov]

lemma pull_zero (a : Blade n) :
    pull (0 : V m →L[ℝ] V n) a = ε a • 1 := by
  induction a using induction with
  | one => simp
  | add _ _ h g => simp only [map_add, h, g, add_smul]
  | smul _ _ h => simp only [map_smul, h, smul_eq_mul, smul_smul]
  | cov => simp [pull_cov, ε_cov]

lemma paint_zero (a : Blade n) :
    paint (fun p q => if p+q=0 then 1 else 0) a = ε a • 1 := by
  induction a using induction_z with
  | one => simp [paint_one]
  | add _ _ h g => simp only [map_add, h, g, add_smul]
  | smul _ _ h => simp only [map_smul, h, smul_eq_mul, smul_smul]
  | dz =>
    rw [paint_dz_mul]
    simp [paint_const, dz, ε_cov]
  | db =>
    rw [paint_db_mul]
    simp [paint_const, db, ε_cov]

end Blade

namespace Form

/-- Evaluation of the degree-zero component. -/
def valAt (x : X) : Form X →ₐ[ℂ] ℂ :=
  Blade.ε.comp (eval (fun _ => x) (0 : V 0))

lemma valAt_plot (a : Form X) {p : V n → X} {z} (hp : Plot p z) :
    valAt (p z) a = Blade.ε (a.ev p z) := by
  change Blade.ε (a.ev (p ∘ fun _ => z) (0 : V 0)) = _
  rw [a.rule (h := fun _ => z) hp analyticAt_const EventuallyEq.rfl,
    Blade.ε_pull]

lemma psmooth_valAt (a : Form X) : PSmooth (fun x => valAt x a) := by
  intro _ _ p z _ hp
  apply (cdLinC Blade.ε.toLinearMap (a.cd hp)).congr_of_eventuallyEq
  exact hp.eventually.mono fun _ => valAt_plot a

lemma valAt_c {f : X → ℂ} (hf : PSmooth f) (x) :
    valAt x (c hf) = f x := by
  change Blade.ε (f x • (1 : Blade 0)) = f x
  simp

lemma c_inj {f g : X → ℂ} {hf : PSmooth f} {hg : PSmooth g} (e : c hf = c hg) :
    f = g :=
  funext fun x => by rw [← valAt_c hf, ← valAt_c hg, e]

lemma paint_zero (a : Form X) :
    paint (fun p q => if p+q=0 then 1 else 0) a = c (psmooth_valAt a) :=
  ext fun _ _ _ hp => by
    rw [ev_paint, Blade.paint_zero, ev_c, valAt_plot _ hp]

lemma c_valAt {a : Form X} (ha : a ∈ grade X 0) :
    c (psmooth_valAt a) = a := by
  rw [← paint_zero, paint_eq_of_mem_band (r := 1) ha, one_smul]
  exact fun _ _ h => ite_eq_left h

lemma grade_zero {a : Form X} (ha : a ∈ grade X 0) :
    ∃ f : X → ℂ, ∃ hf : PSmooth f, a = c hf :=
  ⟨_, _, (c_valAt ha).symm⟩

lemma ev_const (a : Form X) (x : X) (z : V n) :
    a.ev (fun _ => x) z = valAt x a • 1 := by
  have hp := plot_const x (0 : V 0)
  have e := a.rule (h := fun _ => (0 : V 0)) (w := z)
    hp analyticAt_const EventuallyEq.rfl
  simp only [fderiv_fun_const, Pi.zero_apply, Blade.pull_zero] at e
  exact e

lemma pull_const {Y : Type} [TopologicalSpace Y] [PlotSpace Y]
    (a : Form X) (x : X) :
    pull (holo_const (Y := Y) x) a = valAt x a • 1 :=
  ext fun _ _ z hp => (ev_pull _ a hp).trans (ev_const a x z)

lemma d_c_zero {f : X → ℂ} (hf : PSmooth f)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x) :
    d (c hf) = 0 := by
  apply ext
  intro _ p z hp
  have e : f ∘ p =ᶠ[𝓝 z] fun _ => f (p z) :=
    hp.continuousAt.eventually (h _)
  rw [ev_d_c hf hp, e.fderiv_eq]
  simp

lemma const_of_d_c_zero [Nice X] {f : X → ℂ} (hf : PSmooth f)
    (h : d (c hf) = 0) (x : X) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨n, e, hx⟩ := Nice.patch x
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (e.open_source.mem_nhds (e.map_target hx))
  filter_upwards [e.open_target.mem_nhds hx,
    (e.holoAt_symm hx).continuousAt (Metric.ball_mem_nhds _ hr)]
    with y hy hy'
  rw [← e.right_inv hy, ← e.right_inv hx]
  refine Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (𝕜 := ℝ) (f := f ∘ e) (convex_ball _ _).isPreconnected
    (fun z hz => (cdDiff (hf.plot (e.plot (hs hz)))).differentiableWithinAt)
    ?_ hy' (Metric.mem_ball_self hr)
  intro z hz
  change fderiv ℝ (f ∘ e) z = 0
  apply Blade.cov_injective
  rw [← ev_d_c hf (e.plot (hs hz)), h, ev_zero, map_zero]

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
