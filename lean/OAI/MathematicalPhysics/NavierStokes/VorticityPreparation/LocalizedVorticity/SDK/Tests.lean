module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The two-mode test

To propagate reality at real input and holomorphy, test on families
parametrised by the unit disk. Here the two modes:

* holomorphy on holomorphic inputs;
* reality throughout, on real-valued inputs.

The second family is not assumed holomorphic (pointwise use). This
unification can save duplication of guards in complex calculations.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.SDK

open Set
open scoped FastNormed FastVector

inductive Mode
  | hol
  | real

abbrev disk := Metric.ball (0 : ℂ) 1

def Test (m : Mode) (f : ℂ → ℂ) : Prop :=
  match m with
  | .hol => DifferentiableOn ℂ f disk
  | .real => ∀ z ∈ disk, (f z).im = 0

namespace Test

variable {m : Mode} {f g : ℂ → ℂ}

theorem congr (hf : Test m f) (he : ∀ z ∈ disk, g z = f z) : Test m g := by
  cases m
  · exact DifferentiableOn.congr hf he
  · exact fun z hz => by rw [he z hz, hf z hz]

theorem const {c : ℂ} (hc : c.im = 0) : Test m (fun _ => c) := by
  cases m
  · exact differentiableOn_const _
  · exact fun _ _ => hc

theorem real (c : ℝ) : Test m (fun _ => (c : ℂ)) := const (Complex.ofReal_im _)
theorem zero : Test m (fun _ => 0) := const rfl
theorem one : Test m (fun _ => 1) := const rfl

theorem add (hf : Test m f) (hg : Test m g) : Test m (fun z => f z + g z) := by
  cases m
  · exact DifferentiableOn.add hf hg
  · exact fun z hz => by simp [hf z hz, hg z hz]

theorem neg (hf : Test m f) : Test m (fun z => -f z) := by
  cases m
  · exact DifferentiableOn.neg hf
  · exact fun z hz => by simp [hf z hz]

theorem sub (hf : Test m f) (hg : Test m g) : Test m (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Test m f) (hg : Test m g) : Test m (fun z => f z * g z) := by
  cases m
  · exact DifferentiableOn.mul hf hg
  · exact fun z hz => by simp [hf z hz, hg z hz]

theorem inv (hf : Test m f) (h : ∀ z ∈ disk, f z ≠ 0) : Test m (fun z => (f z)⁻¹) := by
  cases m
  · exact DifferentiableOn.inv hf h
  · exact fun z hz => by simp [Complex.inv_im, hf z hz]

theorem div (hf : Test m f) (hg : Test m g) (h : ∀ z ∈ disk, g z ≠ 0) :
    Test m (fun z => f z / g z) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)

theorem div_real (hf : Test m f) (c : ℝ) : Test m (fun z => f z / c) := by
  simpa only [div_eq_mul_inv, Complex.ofReal_inv] using hf.mul (real (c⁻¹))

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, Test m (f i)) : Test m (fun z => ∑ i ∈ s, f i z) :=
  (Finset.sum_induction f (Test m) (fun _ _ => add) zero h).congr
    fun _ _ => by rw [Finset.sum_apply]

end Test

open Metric in
/-- Dilation on the disk: one test through the two marks 0, 1. -/
theorem dilate_test {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ∃ (a : ℂ) (s : ℂ → ℂ), a ∈ disk ∧ ‖a‖ = η ∧ Test .hol s ∧ s 0 = 0 ∧ s a = 1 ∧
      ∀ z ∈ disk, ‖s z‖ * η ≤ 1 := by
  have he : ‖(η : ℂ)‖ = η := Complex.norm_of_nonneg h0.le
  have ne : (η : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  refine ⟨η, (· / (η : ℂ)), mem_ball_zero_iff.mpr (he.trans_lt h1), he,
    differentiableOn_id.div_const _, zero_div _, div_self ne, fun z hz => ?_⟩
  rw [norm_div, he, div_mul_cancel₀ _ h0.ne']
  exact (mem_ball_zero_iff.mp hz).le

/-! ## Pointwise tests for vector fields -/

def TestVec (m : Mode) (f : ℂ → C3) := ∀ i, Test m fun z => f z i
def TestVF (m : Mode) (f : ℂ → VF) := ∀ x, TestVec m fun z => f z x

def TestTape (m : Mode) (I : Set ℝ) (w : ℂ → ℝ → VF) :=
  ∀ t ∈ I, TestVF m fun z => w z t

structure TestEnv (m : Mode) (I : Set ℝ) (e : ℂ → Env) : Prop where
  w : TestTape m I fun z => (e z).w
  ν : ∀ t, Test m fun z => (e z).ν t

variable {m : Mode} {f g : ℂ → VF} {I I' : Set ℝ} {w v : ℂ → ℝ → VF}

theorem vec_real_iff {F : ℂ → C3} :
    TestVec .real F ↔ ∀ z ∈ disk, imVec ℂ (F z) = 0 :=
  ⟨fun h z hz => by ext i; exact h i z hz, fun h i z hz =>
    congrArg (fun v : R3 => v i) (h z hz)⟩

theorem vec_hol_iff {F : ℂ → C3} :
    TestVec .hol F ↔ DifferentiableOn ℂ F disk :=
  (differentiableOn_piLp 2).symm

namespace TestVF

theorem hol_iff : TestVF .hol f ↔ ∀ x, DifferentiableOn ℂ (fun z => f z x) disk :=
  forall_congr' fun _ => vec_hol_iff

theorem real_iff : TestVF .real f ↔ ∀ z ∈ disk, RealVF (f z) :=
  ⟨fun h z hz x => vec_real_iff.mp (h x) z hz, fun h x =>
    vec_real_iff.mpr (fun z hz => h z hz x)⟩

theorem congr (hf : TestVF m f) (h : ∀ z ∈ disk, g z = f z) : TestVF m g :=
  fun x i => (hf x i).congr fun z hz => congrArg (fun F : VF => F x i) (h z hz)

theorem hol_const {F : VF} : TestVF .hol (fun _ => F) :=
  hol_iff.mpr fun _ => differentiableOn_const _

theorem const {F : VF} (h : RealVF F) : TestVF m (fun _ => F) := by
  cases m
  · exact hol_const
  · exact real_iff.mpr fun _ _ => h

theorem zero : TestVF m (fun _ => 0) := fun _ _ => Test.zero

theorem add (hf : TestVF m f) (hg : TestVF m g) :
    TestVF m (fun z => f z + g z) :=
  fun x i => (hf x i).add (hg x i)

theorem sub (hf : TestVF m f) (hg : TestVF m g) :
    TestVF m (fun z => f z - g z) :=
  fun x i => (hf x i).sub (hg x i)

theorem neg (hf : TestVF m f) : TestVF m (fun z => -f z) :=
  fun x i => (hf x i).neg

theorem smul (hf : TestVF m f) {c : ℂ → ℂ} (hc : Test m c) :
    TestVF m (fun z => c z • f z) :=
  fun x i => hc.mul (hf x i)

theorem rsmul (hf : TestVF m f) (a : ℝ) :
    TestVF m (fun z => a • f z) := by
  simpa only [Complex.coe_smul] using hf.smul (Test.real a)

theorem sum {ι : Type*} (s : Finset ι) {F : ℂ → ι → VF}
    (h : ∀ i ∈ s, TestVF m (fun z => F z i)) :
    TestVF m (fun z => ∑ i ∈ s, F z i) :=
  (Finset.sum_induction _ (TestVF m) (fun _ _ => add) zero h).congr
    fun _ _ => by rw [Finset.sum_apply]

end TestVF

theorem TestTape.zero : TestTape m I (fun _ => 0) :=
  fun _ _ => TestVF.zero

theorem TestTape.congr (hw : TestTape m I w) (h : ∀ z ∈ disk, EqOn (v z) (w z) I) :
    TestTape m I v :=
  fun _ ht => (hw _ ht).congr fun z hz => h z hz ht

theorem TestTape.mono (hw : TestTape m I w) (h : I' ⊆ I) :
    TestTape m I' w :=
  fun _ ht => hw _ (h ht)

namespace TestEnv

variable {e e' : ℂ → Env}

theorem hol_iff : TestEnv .hol I e ↔ Env.Hol I e disk :=
  ⟨fun h => ⟨fun _ ht => TestVF.hol_iff.mp (h.w _ ht), h.ν⟩,
   fun h => ⟨fun _ ht => TestVF.hol_iff.mpr (h.1 _ ht), h.2⟩⟩

theorem mono (he : TestEnv m I e) (h : I' ⊆ I) : TestEnv m I' e :=
  ⟨he.w.mono h, he.ν⟩

theorem congr (he : TestEnv m I e) (h : ∀ z ∈ disk, e' z = e z) :
    TestEnv m I e' where
  w := he.w.congr fun z hz t _ => congrArg (fun a => a.w t) (h z hz)
  ν t := (he.ν t).congr fun z hz => congrArg (fun a => a.ν t) (h z hz)

theorem blow (ha : TestEnv m I e) {f} (hf : TestTape m I f) :
    TestEnv m I (fun z => (e z).blow (f z)) :=
  ⟨fun t ht => (ha.w t ht).add (hf t ht), ha.ν⟩

theorem line (ha : TestEnv m I e) (hb : TestEnv m I e') {s} (hs : Test m s) :
    TestEnv m I (fun z => (e z).line (e' z) (s z)) :=
  ha.blow fun t ht => ((hb.w t ht).sub (ha.w t ht)).smul hs

theorem hol_const {e : Env} : TestEnv .hol I (fun _ => e) :=
  ⟨fun _ _ => TestVF.hol_const, fun _ => differentiableOn_const _⟩

end TestEnv

end VorticityPreparation.LocalizedVorticity.SDK

end

end OAI.MathematicalPhysics.NavierStokes
