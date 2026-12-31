module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Smooth limits: a shorthand for local convergence

We often need convergence at points and also smooth convergence at all
points tending to a given point. This file sets up notation to reason
about both with minimal duplication.

Read `𝕊 E` like `ℋ E` (a sequence), but with an extra value at the
"top of the stair". Hence `row` for the sequence proper, `tip` for that
extra value; `Close` says it's the limit.

`Reg k f x` for a stair of functions sets up local smooth convergence
at x via `CvJet`. In finite dimension we test with any finite axes.
For example, given such f,

* `cat`: `CAt k (tip f) x`.
* `close`: `Close (f a)` if `Close a` and x is `tip a`.
* `solve`: submersion persistence (order 1).
* Composition lemmas and `est` support.

In particular, apply to a constant sequence to analyze the limiting
configuration without a separate set of arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

public section
noncomputable section

open scoped Est

open scoped Accelerate FastAdditive
open Filter Topology

/-- Sequence index including an extra index for the limit. -/
class inductive Stair
  | now (i : Cur)
  | top

/-- A diagram consisting of a sequence and an intended limit. -/
scoped macro:max "𝕊 " E:term:max : term => `([Stair] → $E)

@[expose] section

abbrev row {E : Type*} (x : 𝕊 E) [i : Cur] := @x (.now i)

abbrev tip {E : Type*} (x : 𝕊 E) := @x .top

abbrev lay {E : Type*} (x : ℋ E) (y : E) [s : Stair] : E :=
  match s with
  | .now i => @x i
  | .top => y

@[estimate x] def Close {E : Type*} [TopologicalSpace E] (x : 𝕊 E) : Prop :=
  Cv (row x) (tip x)

/-- Local smooth convergence. -/
@[estimate f +k]
structure Reg {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ∞) (f : 𝕊 (E → F)) (x : E) : Prop where
  jet {ι : Type} [Axes E ι] [Fintype ι] {z : ℋ E} :
    Cv z x → CvJet k (row f) z (tip f) x

end

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def coord : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

@[instance_reducible] def anyAxes : Axes E (Fin (Module.finrank ℝ E)) :=
  Axes.ofBasis (Module.finBasis ℝ E)
end

namespace Close

variable {E F ι : Type} [TopologicalSpace E] [TopologicalSpace F] {x : 𝕊 E} {y : 𝕊 F}

@[est high]
theorem fixed (a : E) : Close a :=
  tendsto_const_nhds

theorem cv (h : Close x) : Cv (row x) (tip x) := h

@[elab_without_expected_type]
theorem map {f : E → F} (hx : Close x) (hf : ContinuousAt f (tip x)) :
    Close (f x) :=
  hf.tendsto.comp hx

@[est] theorem pair (hx : Close x) (hy : Close y) : Close (x, y) :=
  hx.cv.prodMk_nhds hy.cv

@[est] theorem fst {z : 𝕊 (E × F)} (h : Close z) : Close z.1 := h.map continuous_fst.continuousAt

@[est] theorem snd {z : 𝕊 (E × F)} (h : Close z) : Close z.2 := h.map continuous_snd.continuousAt

@[est] theorem pi {x : 𝕊 (ι → E)} (h : ∀ i, Close (x i)) : Close (fun i => x i) :=
  tendsto_pi_nhds.mpr h

@[est] theorem apply {x : 𝕊 (ι → E)} (h : Close x) (i : ι) : Close (x i) :=
  h.map (continuous_apply i).continuousAt

end Close

variable {E F G ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k m : ℕ∞} {x : E} {f f' : 𝕊 (E → F)} {g : 𝕊 (E → G)}

namespace Reg

theorem cat [FiniteDimensional ℝ E] (h : Reg k f x) : CAt k (tip f) x :=
  letI := anyAxes E
  (h.jet tendsto_const_nhds).reg

theorem close [FiniteDimensional ℝ E] {a : 𝕊 E} (h : Reg k f (tip a)) (ha : Close a) :
    Close (f a) :=
  letI := anyAxes E
  (h.jet ha.cv).val

@[est_weaken] theorem lower (h : Reg k f x) (hm : m ≤ k) : Reg m f x where
  jet hz := (h.jet hz).lower hm

/-- Produce local smooth convergence using a single choice of coordinates. -/
theorem mk' [ax : Axes E ι] [Fintype ι]
    (h : ∀ z : ℋ E, Cv z x → CvJet k (row f) z (tip f) x) :
    Reg k f x where
  -- Change axes by precomposing with the identity. Supply the instance
  -- explicitly: the composition has the same space twice with two axes.
  jet hz := @CvJet.comp E E F _ _ _ _ _ _ _ ι _ _ _ _ _ _ _ _ ax _ (h _ hz) (CvJet.id hz)

@[est high] theorem id : Reg k (fun a => a) x where
  jet := CvJet.id

@[est 500] theorem const {b : 𝕊 F} (h : Close b) : Reg k (fun _ => b) x where
  jet _ := CvJet.const h.cv

theorem fixed {f : E → F} (h : CAt k f x) : Reg k f x where
  jet := CvJet.fixed h

@[est low, elab_without_expected_type]
theorem chain [FiniteDimensional ℝ F] {g : 𝕊 (F → G)}
    (hf : Reg k f x) (hg : Reg k g (tip f x)) :
    Reg k (fun a => g (f a)) x where
  jet {ι} _ _ _ hz :=
    letI := anyAxes F
    let j := hf.jet (ι := ι) hz
    (hg.jet j.val).comp j

@[elab_without_expected_type]
theorem smooth {g : F → G} (hf : Reg k f x) (hg : CAt k g (tip f x)) :
    Reg k (fun a => g (f a)) x where
  jet hz := (hf.jet hz).smooth hg

@[est] theorem pair (hf : Reg k f x) (hg : Reg k g x) :
    Reg k (fun a => (f a, g a)) x where
  jet hz := (hf.jet hz).prodMk (hg.jet hz)

@[est] theorem fst {g : 𝕊 (E → F × G)} (h : Reg k g x) :
    Reg k (fun a => (g a).1) x where
  jet hz := (h.jet hz).fst

@[est] theorem snd {g : 𝕊 (E → F × G)} (h : Reg k g x) :
    Reg k (fun a => (g a).2) x where
  jet hz := (h.jet hz).snd

@[est] theorem pi [Fintype ι] {f : 𝕊 (E → ι → F)} (h : ∀ i, Reg k (fun a => f a i) x) :
    Reg k (fun a i => f a i) x where
  jet hz := CvJet.pi fun i => (h i).jet hz

@[est] theorem apply [Fintype ι] {f : 𝕊 (E → ι → F)} (h : Reg k f x) (i : ι) :
    Reg k (fun a => f a i) x where
  jet hz := (h.jet hz).apply i

@[est] theorem add (hf : Reg k f x) (hg : Reg k f' x) :
    Reg k (fun a => f a + f' a) x where
  jet hz := (hf.jet hz).add (hg.jet hz)

@[est] theorem sub (hf : Reg k f x) (hg : Reg k f' x) :
    Reg k (fun a => f a - f' a) x where
  jet hz := (hf.jet hz).sub (hg.jet hz)

@[est] theorem neg (hf : Reg k f x) : Reg k (fun a => -f a) x where
  jet hz := (hf.jet hz).neg

@[est] theorem mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : 𝕊 (E → A)}
    (hf : Reg k f x) (hg : Reg k g x) :
    Reg k (fun a => f a * g a) x where
  jet hz := (hf.jet hz).mul (hg.jet hz)

@[est] theorem smul {f : 𝕊 (E → ℝ)} (hf : Reg k f x) (hg : Reg k g x) :
    Reg k (fun a => f a • g a) x where
  jet hz := (hf.jet hz).smul (hg.jet hz)

@[est] theorem eval {L : 𝕊 (E → F →L[ℝ] G)}
    (hL : Reg k L x) (hf : Reg k f x) :
    Reg k (fun a => L a (f a)) x where
  jet hz := (hL.jet hz).eval (hf.jet hz)

@[est] theorem der (hf : Reg k f x) (hm : m+1 ≤ k) :
    Reg m (fun a => fderiv ℝ f a) x where
  jet hz := (hf.jet hz).fderivJet hm

theorem congr (h : Reg k f x) (he : ∀ z : ℋ E, Cv z x → Ev (row f' =ᶠ[𝓝 z] row f))
    (he' : tip f' =ᶠ[𝓝 x] tip f) : Reg k f' x where
  jet hz := (h.jet hz).congr (he _ hz) he'

/-- Local persistence at a submersion. -/
theorem solve [FiniteDimensional ℝ E] [CompleteSpace F] (h : Reg 1 f x)
    (hs : Function.Surjective (fderiv ℝ (tip f) x)) {y : ℋ F}
    (hy : Cv y (tip f x)) :
    ∃ z : ℋ E, Cv z x ∧ Ev (row f z = y) :=
  letI := anyAxes E
  CvJet.exists_cv_preimage (fun _ hz => h.jet hz) hs hy

/-- Stability under small changes. -/
theorem stable [FiniteDimensional ℝ E] (h : Reg 1 f x)
    {z w : ℋ E} (hz : Cv z x) (hw : Cv w x)
    {P : Gauge} {d : ℋ ℝ} (hd : P.Dom (z - w) d) :
    P.Dom (row f z - row f w) d := by
  let := anyAxes E
  apply Gauge.dom_segment'
  intro a ha
  have j := h.jet (cv_segment hw hz ha)
  refine ⟨j.uc.diff le_rfl, ?_⟩
  simpa only [one_mul] using ((j.fderiv_cv le_rfl).dom.of_ordinary.eval hd)

theorem congr_fun (h : Reg k f x) (he : ∀ [Stair] a, f a = f' a) : Reg k f' x := by
  have e : @f = @f' := funext fun _ => funext (he)
  exact e ▸ h

theorem clm (h : Reg k f x) (L : F →L[ℝ] G) :
    Reg k (fun a => L (f a)) x where
  jet hz := (h.jet hz).clm L

@[est] theorem sum (s : Finset ι) {f : 𝕊 (ι → E → F)} (h : ∀ i ∈ s, Reg k (f i) x) :
    Reg k (fun a => ∑ i ∈ s, f i a) x where
  jet hz := CvJet.sum s fun i hi => (h i hi).jet hz

theorem of_eval [FiniteDimensional ℝ F] {A : 𝕊 (E → F →L[ℝ] G)}
    (h : ∀ v : F, Reg k (fun a => A a v) x) : Reg k A x := by
  let := anyAxes F
  have z := sum Finset.univ fun i _ => (h (axis F i)).clm (columnL F G i)
  exact z.congr_fun fun _ => sum_columnL _

/-- Partial derivative in second variable. -/
theorem slice {f : 𝕊 (E × F → G)} {x : E × F} (h : Reg k f x) (hm : m + 1 ≤ k) :
    Reg m (fun z => fderiv ℝ (fun b => f (z.1, b)) z.2) x where
  jet hz := (h.jet hz).fderivR hm

end Reg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
