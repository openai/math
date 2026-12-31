module

public import OAI.AlgebraicGeometry.Langlands.Betti.Window
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Smoothness on plots. On manifolds this is the usual notion in charts.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology
open scoped ContDiff

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ}

/-- Smooth at a point: smooth on every plot through it. -/
def PSmoothAt (f : X → E) (x : X) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, p z = x → Plot p z → ContDiffAt ℝ ∞ (f ∘ p) z

def PSmooth (f : X → E) : Prop := ∀ x, PSmoothAt f x

variable {f g : X → E} {h : X → F} {x : X}

lemma PSmooth.psmoothAt (hf : PSmooth f) : PSmoothAt f x := hf x

lemma PSmoothAt.plot {p : V n → X} {z}
    (hf : PSmoothAt f (p z)) (hp : Plot p z) :
    ContDiffAt ℝ ∞ (f ∘ p) z :=
  hf rfl hp

lemma PSmooth.plot {p : V n → X} {z} (hf : PSmooth f) (hp : Plot p z) :
    ContDiffAt ℝ ∞ (f ∘ p) z :=
  hf _ rfl hp

lemma PSmoothAt.congr (hf : PSmoothAt f x) (e : f =ᶠ[𝓝 x] g) : PSmoothAt g x := by
  rintro _ _ _ rfl hp
  exact (hf.plot hp).congr_of_eventuallyEq (hp.continuousAt.eventually e.symm)

lemma psmooth_const (c : E) : PSmooth (fun _ : X => c) :=
  fun _ _ _ _ _ _ => contDiffAt_const

lemma PSmoothAt.comp {r : Y → X} {y}
    (hf : PSmoothAt f (r y)) (hr : HoloAt r y) :
    PSmoothAt (f ∘ r) y := by
  rintro _ _ _ rfl hp
  exact hf rfl (hr.plot hp)

lemma PSmooth.comp {r : Y → X} (hf : PSmooth f) (hr : Holo r) :
    PSmooth (f ∘ r) :=
  fun _ => (hf _).comp hr.holoAt

lemma PSmoothAt.post {r : E → F} (hf : PSmoothAt f x)
    (hr : ContDiffAt ℝ ∞ r (f x)) :
    PSmoothAt (r ∘ f) x := by
  rintro _ _ _ rfl hp
  rename_i p z
  exact hr.comp (f := f ∘ p) z (hf.plot hp)

lemma PSmooth.post {r : E → F} (hf : PSmooth f) (hr : ContDiff ℝ ∞ r) :
    PSmooth (r ∘ f) :=
  fun _ => (hf _).post hr.contDiffAt

lemma PSmoothAt.prodMk (hf : PSmoothAt f x) (hh : PSmoothAt h x) :
    PSmoothAt (fun y => (f y, h y)) x :=
  fun _ _ _ e hp => (hf e hp).prodMk (hh e hp)

lemma PSmooth.prodMk (hf : PSmooth f) (hh : PSmooth h) :
    PSmooth (fun y => (f y, h y)) :=
  fun _ => (hf _).prodMk (hh _)

lemma PSmoothAt.add (hf : PSmoothAt f x) (hg : PSmoothAt g x) :
    PSmoothAt (fun y => f y + g y) x :=
  fun _ _ _ e hp => (hf e hp).add (hg e hp)

lemma PSmooth.add (hf : PSmooth f) (hg : PSmooth g) :
    PSmooth (fun y => f y + g y) :=
  fun _ => (hf _).add (hg _)

lemma PSmoothAt.sub (hf : PSmoothAt f x) (hg : PSmoothAt g x) :
    PSmoothAt (fun y => f y - g y) x :=
  fun _ _ _ e hp => (hf e hp).sub (hg e hp)

lemma PSmooth.sub (hf : PSmooth f) (hg : PSmooth g) :
    PSmooth (fun y => f y - g y) :=
  fun _ => (hf _).sub (hg _)

lemma PSmoothAt.neg (hf : PSmoothAt f x) :
    PSmoothAt (fun y => -f y) x :=
  fun _ _ _ e hp => (hf e hp).neg

lemma PSmooth.neg (hf : PSmooth f) :
    PSmooth (fun y => -f y) :=
  fun _ => (hf _).neg

lemma PSmoothAt.mul {K : Type} [NormedRing K] [NormedAlgebra ℝ K]
    {f g : X → K}
    (hf : PSmoothAt f x) (hg : PSmoothAt g x) :
    PSmoothAt (fun y => f y * g y) x :=
  fun _ _ _ e hp => (hf e hp).mul (hg e hp)

lemma PSmooth.mul {K : Type} [NormedRing K] [NormedAlgebra ℝ K]
    {f g : X → K}
    (hf : PSmooth f) (hg : PSmooth g) :
    PSmooth (fun y => f y * g y) :=
  fun _ => (hf _).mul (hg _)

lemma PSmoothAt.smul {K : Type} [NormedRing K] [NormedAlgebra ℝ K] [Module K E]
    [IsBoundedSMul K E] [IsScalarTower ℝ K E] {f : X → K}
    (hf : PSmoothAt f x) (hg : PSmoothAt g x) :
    PSmoothAt (fun y => f y • g y) x :=
  fun _ _ _ e hp => (hf e hp).smul (hg e hp)

lemma PSmooth.smul {K : Type} [NormedRing K] [NormedAlgebra ℝ K] [Module K E]
    [IsBoundedSMul K E] [IsScalarTower ℝ K E] {f : X → K}
    (hf : PSmooth f) (hg : PSmooth g) :
    PSmooth (fun y => f y • g y) :=
  fun _ => (hf _).smul (hg _)

lemma PSmoothAt.sum {ι : Type*} {s : Finset ι} {f : ι → X → E}
    (hf : ∀ i ∈ s, PSmoothAt (f i) x) :
    PSmoothAt (fun y => ∑ i ∈ s, f i y) x :=
  fun _ _ _ e hp => ContDiffAt.sum fun i hi => hf i hi e hp

lemma PSmooth.sum {ι : Type*} {s : Finset ι} {f : ι → X → E}
    (hf : ∀ i ∈ s, PSmooth (f i)) :
    PSmooth (fun y => ∑ i ∈ s, f i y) :=
  fun _ => PSmoothAt.sum fun i hi => hf i hi _

lemma psmoothAt_coord {f : V n → E} {x} :
    PSmoothAt f x ↔ ContDiffAt ℝ ∞ f x :=
  ⟨fun h => h rfl (plot_id x), fun h => by
    rintro _ _ _ rfl hp
    exact h.comp _ hp.analyticAt.restrictScalars.contDiffAt⟩

lemma psmooth_coord {f : V n → E} :
    PSmooth f ↔ ContDiff ℝ ∞ f := by
  simp only [PSmooth, psmoothAt_coord, contDiff_iff_contDiffAt]

lemma psmoothAt_window (e : Window Y X) (hx : x ∈ e.target) :
    PSmoothAt f x ↔ PSmoothAt (f ∘ e) (e.symm x) := by
  constructor
  · intro hf
    refine PSmoothAt.comp ?_ (e.holoAt (e.map_target hx))
    rwa [e.right_inv hx]
  · intro h
    apply (h.comp (e.holoAt_symm hx)).congr
    filter_upwards [e.open_target.mem_nhds hx] with _ hy
    exact congrArg f (e.right_inv hy)

lemma psmoothAt_patch (e : Patch X n) (hx : x ∈ e.target) :
    PSmoothAt f x ↔ ContDiffAt ℝ ∞ (f ∘ e) (e.symm x) := by
  rw [psmoothAt_window e hx, psmoothAt_coord]

lemma PSmoothAt.continuousAt [Nice X] (hf : PSmoothAt f x) :
    ContinuousAt f x := by
  obtain ⟨n, e, hx⟩ := Nice.patch x
  rw [psmoothAt_patch e hx] at hf
  apply (hf.continuousAt.comp (e.holoAt_symm hx).continuousAt).congr
  filter_upwards [e.open_target.mem_nhds hx] with _ hy
  exact congrArg f (e.right_inv hy)

lemma PSmooth.continuous [Nice X] (hf : PSmooth f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun _ => (hf _).continuousAt

lemma Plot.analyticAtC {p : V n → ℂ} {z} (hp : Plot p z) : AnalyticAt ℂ p z := hp

lemma HoloAt.psmoothAt {f : X → ℂ} (hf : HoloAt f x) : PSmoothAt f x := by
  rintro _ _ _ rfl hp
  exact (hf.plot hp).analyticAtC.restrictScalars.contDiffAt

lemma Holo.psmooth {f : X → ℂ} (hf : Holo f) : PSmooth f :=
  fun _ => hf.holoAt.psmoothAt

lemma HoloAt.psmoothAtV {f : X → V n} (hf : HoloAt f x) : PSmoothAt f x := by
  rintro _ _ _ rfl hp
  exact (hf.plot hp).analyticAt.restrictScalars.contDiffAt

lemma Holo.psmoothV {f : X → V n} (hf : Holo f) : PSmooth f :=
  fun _ => hf.holoAt.psmoothAtV

end OAI.AlgebraicGeometry.Langlands.Betti
