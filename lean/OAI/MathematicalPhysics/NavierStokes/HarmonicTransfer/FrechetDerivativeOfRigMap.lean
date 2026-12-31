module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall

/-!
# Fréchet derivative of a rig map

On a ball, provided the output is bounded, we recover `DiscMap` easily
and hence genuine Fréchet derivatives.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace HarmonicTransfer.Asymptotic

open Set Filter
open scoped Topology

variable [Scale]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Tangent values in a closed cone. -/
theorem tangent_mem {S : Set X} (hc : IsClosed S) (hs : ∀ x ∈ S, ∀ c : 𝓡, c • x ∈ S)
    {f : 𝓡 → X} {v : X} (hd : HasDerivAt f v 0)
    (hm : ∀ᶠ t in 𝓝 0, f t - f 0 ∈ S) : v ∈ S := by
  apply hc.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp hd)
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
  rw [zero_add]
  exact hs _ ht _

private theorem curve_submodule (S : Submodule 𝓡 X)
    {f : 𝓡 → X} {v : S} (hd : HasDerivAt f (v : X) 0)
    (hm : ∀ᶠ t in 𝓝 0, f t ∈ S) :
    ∃ g : 𝓡 → S, (∀ᶠ t in 𝓝 0, (g t : X) = f t) ∧ HasDerivAt g v 0 := by
  classical
  let g (t) : S := if h : f t ∈ S then ⟨f t, h⟩ else 0
  have he : (fun t => (g t : X)) =ᶠ[𝓝 0] f := hm.mono fun t ht => by simp [g, ht]
  refine ⟨g, he, hasDerivAt_iff_tendsto_slope_zero.mpr ?_⟩
  rw [tendsto_subtype_rng]
  have hv := hasDerivAt_iff_tendsto_slope_zero.mp (hd.congr_of_eventuallyEq he)
  exact hv

open Metric

variable [IsUltrametricDist X] {U : Set X} {f : X → Y} {A r : ℝ}
variable [IsUltrametricDist Y] [CompleteSpace Y]

/-- Derivative on a subspace. We phrase it in terms of curves to avoid
having to introduce functions on subtypes in the applications. -/
theorem RigOn.tangent (hf : RigOn f U) (hb : ∀ x ∈ U, ‖f x‖ ≤ A)
    (S : Submodule 𝓡 X) (x₀ : X) (hr : 0 < r)
    (hu : ∀ x ∈ S, ‖x‖ ≤ r → x₀ + x ∈ U) :
    ∃ L : S →L[𝓡] Y, ‖L‖ ≤ A / r ∧
    ∀ (p : 𝓡 → X) (v : S), p 0 = x₀ → HasDerivAt p (v : X) 0 →
      (∀ᶠ t in 𝓝 0, p t - x₀ ∈ S) →
      HasDerivAt (fun t => f (p t)) (L v) 0 := by
  let g (x : S) := x₀ + (x : X)
  have hm : MapsTo g (ball 0 r) U :=
    fun x hx => hu _ x.prop (mem_ball_zero_iff.mp hx).le
  have h := hf.comp ((RigOn.const x₀).add (rigOn_clm S.subtypeL)) hm
  have region := discRegion_ball (x := (0 : S)) hr le_rfl
  have dm := h.discMap (fun _ hx => hb _ (hm hx)) region
  have hd := dm.differentiableAt region (mem_ball_self hr)
  have hn := (dm.fderiv_map region hr um_box_eq.ge).norm_le region (mem_ball_self hr)
  refine ⟨_, hn, fun p v hp hp' hS => ?_⟩
  obtain ⟨q, he, hq⟩ := curve_submodule S (v := v) (hp'.sub_const x₀) hS
  have hz : q 0 = 0 := Subtype.ext (by simpa [hp] using he.self_of_nhds)
  apply (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hq hz.symm).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  change f _ = f (x₀ + (q t : X))
  rw [ht, add_sub_cancel]

end HarmonicTransfer.Asymptotic

namespace HarmonicTransfer.BroadInversion

/-! ## Calculator for first variations -/

open Analysis.AsymptoticField Filter
open scoped Topology

variable [Scale] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Variation along a curve: base value and derivative. -/
structure Var (p : 𝓡 → X) (x dx : X) : Prop where
  zero : p 0 = x
  deriv : HasDerivAt p dx 0

namespace Var

variable {p q : 𝓡 → X} {x dx y dy : X}

lemma eq (h : Var p x dx) (k : Var q y dy) (he : p =ᶠ[𝓝 0] q) : dx = dy :=
  h.deriv.unique (k.deriv.congr_of_eventuallyEq he)

lemma const (x : X) : Var (fun _ => x) x 0 :=
  ⟨rfl, hasDerivAt_const ..⟩

lemma vanishes (h : Var p x dx) (he : ∀ᶠ t in 𝓝 0, p t = 0) : dx = 0 :=
  h.eq (const 0) he

lemma cong (h : Var p x dx) (he : dx = dy) : Var p x dy := he ▸ h

lemma add (h : Var p x dx) (k : Var q y dy) :
    Var (fun t => p t + q t) (x + y) (dx + dy) :=
  ⟨congrArg₂ _ h.zero k.zero, h.deriv.add k.deriv⟩

lemma neg (h : Var p x dx) : Var (fun t => -p t) (-x) (-dx) :=
  ⟨congrArg _ h.zero, h.deriv.neg⟩

lemma sub (h : Var p x dx) (k : Var q y dy) :
    Var (fun t => p t - q t) (x - y) (dx - dy) :=
  ⟨congrArg₂ _ h.zero k.zero, h.deriv.sub k.deriv⟩

lemma const_add (h : Var p x dx) (y) : Var (fun t => y + p t) (y + x) dx :=
  ((const y).add h).cong (zero_add _)

lemma const_sub (h : Var p x dx) (y) : Var (fun t => y - p t) (y - x) (-dx) :=
  ((const y).sub h).cong (zero_sub _)

lemma sub_const (h : Var p x dx) (y) : Var (fun t => p t - y) (x - y) dx :=
  (h.sub (const y)).cong (sub_zero _)

lemma map (h : Var p x dx) (L : X →L[𝓡] Y) :
    Var (fun t => L (p t)) (L x) (L dx) :=
  ⟨congrArg _ h.zero, L.hasFDerivAt.comp_hasDerivAt 0 h.deriv⟩

lemma line (x v : X) : Var (fun t : 𝓡 => x + t • v) x v :=
  ⟨by simp, by simpa using ((hasDerivAt_id' (𝕜 := 𝓡) 0).smul_const v).const_add x⟩

lemma at_zero [IsUltrametricDist X] [CompleteSpace X] {S : Set 𝓡}
    (h : RigOn p S) (hs : S ∈ 𝓝 0) (he : p 0 = x) :
    Var p x (_root_.deriv p 0) := by
  obtain ⟨ε, pos, near⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r, hr, hre⟩ := NormedField.exists_norm_lt 𝓡 pos
  have d : Disc (fun t => p (r * t)) :=
    h ((Disc.const r).mul Disc.id) fun _ ht => near (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul]
      exact (mul_lt_of_lt_one_right hr ht).trans hre)
  refine ⟨he, DifferentiableAt.hasDerivAt ?_⟩
  have hd := DifferentiableAt.comp (f := fun t => r⁻¹ * t) 0
    (d.differentiableAt (by simp)) (by fun_prop)
  simpa only [Function.comp_def, mul_inv_cancel_left₀ (norm_pos_iff.mp hr)] using hd

lemma prodMk (h : Var p x dx) {s : 𝓡 → Y} {y v : Y} (g : Var s y v) :
    Var (fun t => (p t, s t)) (x, y) (dx, v) :=
  ⟨congrArg₂ _ h.zero g.zero, h.deriv.prodMk g.deriv⟩

lemma apply {ι : Type*} [Fintype ι] {p : 𝓡 → (ι → X)} {x dx} (h : Var p x dx) (i : ι) :
    Var (fun t => p t i) (x i) (dx i) :=
  h.map (ContinuousLinearMap.proj i)

lemma cmap [NormedSpace 𝓒 X] [IsScalarTower 𝓡 𝓒 X] [NormedSpace 𝓒 Y] [IsScalarTower 𝓡 𝓒 Y]
    (h : Var p x dx) (L : X →L[𝓒] Y) :
    Var (fun t => L (p t)) (L x) (L dx) :=
  h.map (L.restrictScalars 𝓡)

section
variable {p : 𝓡 → X × Y} {x dx : X × Y}

lemma fst (h : Var p x dx) : Var (fun t => (p t).1) x.1 dx.1 :=
  h.map (.fst ..)

lemma snd (h : Var p x dx) : Var (fun t => (p t).2) x.2 dx.2 :=
  h.map (.snd ..)

end

variable {R : Type*} [NormedCommRing R] [NormedAlgebra 𝓡 R]
  {a b : 𝓡 → R} {u du v dv : R}

lemma mul (h : Var a u du) (k : Var b v dv) :
    Var (fun t => a t * b t) (u * v) (du * v + u * dv) :=
  ⟨congrArg₂ _ h.zero k.zero, by rw [← h.zero, ← k.zero]; exact h.deriv.mul k.deriv⟩

lemma const_mul (h : Var a u du) (c) : Var (fun t => c * a t) (c * u) (c * du) :=
  ((const c).mul h).cong (by simp)

lemma sq (h : Var a u du) : Var (fun t => a t ^ 2) (u ^ 2) (2 * u * du) := by
  simp only [pow_two]
  exact (h.mul h).cong (by ring)

lemma inv [CompleteSpace R] (h : Var a u du) (hu : IsUnit u) :
    Var (fun t => Ring.inverse (a t)) (Ring.inverse u)
      (-(Ring.inverse u * (Ring.inverse u * du))) := by
  refine ⟨congrArg _ h.zero, ?_⟩
  obtain ⟨j, rfl⟩ := hu
  rw [Ring.inverse_unit, mul_comm _ (_ * du)]
  exact (hasFDerivAt_ringInverse j).comp_hasDerivAt_of_eq 0 h.deriv h.zero.symm

end Var
end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
