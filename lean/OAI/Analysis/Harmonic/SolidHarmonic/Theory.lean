module

public import OAI.Analysis.Harmonic.SolidHarmonic.Algebra
public import OAI.Analysis.Calculus.JetBounds.Basic

/-! # Harmonic functions and their jets: interface

Use `[HarmTheory]` (bundles the smaller classes in this file).

* `IsHarmonicAt`, `IsPotentialAt`: closure properties, analyticity and interior bounds.
* `Solid`: homogeneous harmonic identities, Kelvin exterior.
* `HPoly`, `VJet`: Taylor jets on arbitrary smooth data, exact on harmonic
  or potential data; regular translations.
* Quantitative bounds in `JetBoundAt`, with the interior constant `harmC`.

See `SolidHarmonic.Frame` for velocity readings and transfer.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

@[expose] public noncomputable section

open Filter Metric Set
open scoped Topology ContDiff

namespace SolidHarmonic

open scoped FastNormed FastVector FastRealJet

/-! ## Harmonic functions and potential velocities -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : R3}

theorem IsHarmonicAt.coordLaplacian_zero {f : R3 → E}
    (h : IsHarmonicAt f x) : coordLaplacian f x = 0 :=
  h.coordLaplacian_eq.self_of_nhds

theorem IsPotentialAt.coordDivergence_zero {v : R3 → R3}
    (h : IsPotentialAt v x) : coordDivergence v x = 0 :=
  h.coordDivergence_eq.self_of_nhds

theorem IsPotentialAt.curl_zero {v : R3 → R3} (h : IsPotentialAt v x) : curl v x = 0 :=
  h.curl_eq.self_of_nhds

theorem IsHarmonicAt.eventually {f : R3 → E}
    (h : IsHarmonicAt f x) : ∀ᶠ y in 𝓝 x, IsHarmonicAt f y := by
  filter_upwards [h.cd2.eventually (by simp), h.coordLaplacian_eq.eventually_nhds]
  exact fun _ h₁ h₂ => ⟨h₁, h₂⟩

theorem IsPotentialAt.eventually {v : R3 → R3}
    (h : IsPotentialAt v x) : ∀ᶠ y in 𝓝 x, IsPotentialAt v y := by
  filter_upwards [h.cd2.eventually
    (by simp), h.coordDivergence_eq.eventually_nhds, h.curl_eq.eventually_nhds]
  exact fun _ h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩

namespace IsHarmonicAt

class Basic : Prop where
  congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f g : R3 → E} {x} (h : IsHarmonicAt f x) (he : g =ᶠ[𝓝 x] f) : IsHarmonicAt g x
  const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (a : E) (x : R3) : IsHarmonicAt (fun _ => a) x
  add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f g : R3 → E} {x} (h : IsHarmonicAt f x) (h' : IsHarmonicAt g x) :
    IsHarmonicAt (fun y => f y + g y) x
  map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : R3 → E} {x}
      (h : IsHarmonicAt f x) (L : E →L[ℝ] F) : IsHarmonicAt (fun y => L (f y)) x
  rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : R3 → E} {x p : R3} {r : ℝ} (h : IsHarmonicAt f (p + r • x)) :
    IsHarmonicAt (fun y => f (p + r • y)) x
  analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : R3 → E} {x} (h : IsHarmonicAt f x) : AnalyticAt ℝ f x
  grad_pot {f : R3 → ℝ} {x} (h : IsHarmonicAt f x) : IsPotentialAt (grad f) x
  fderiv_harm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : R3 → E} {x} (h : IsHarmonicAt f x) : IsHarmonicAt (fderiv ℝ f) x

export Basic (congr const add map rescale analytic grad_pot fderiv_harm)

variable [Basic]

theorem smul {f : R3 → E} (h : IsHarmonicAt f x) (a : ℝ) :
    IsHarmonicAt (fun y => a • f y) x :=
  h.map (a • .id ℝ E)

theorem sub {f g : R3 → E} (h : IsHarmonicAt f x) (h' : IsHarmonicAt g x) :
    IsHarmonicAt (fun y => f y - g y) x := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (h'.smul (-1))

theorem comp_add_left {f : R3 → E} {p} (h : IsHarmonicAt f (p + x)) :
    IsHarmonicAt (fun y => f (p + y)) x := by
  have h' : IsHarmonicAt f (p + (1 : ℝ) • x) := by simpa
  simpa using h'.rescale

theorem comp_smul {f : R3 → E} {r : ℝ} (h : IsHarmonicAt f (r • x)) :
    IsHarmonicAt (fun y => f (r • y)) x := by
  have h' : IsHarmonicAt f (0 + r • x) := by simpa
  simpa using h'.rescale

theorem contDiffAt [CompleteSpace E] {f : R3 → E}
    (h : IsHarmonicAt f x) {n : ℕ∞ω} : ContDiffAt ℝ n f x :=
  h.analytic.contDiffAt

theorem smooth [CompleteSpace E] {f : R3 → E}
    (h : IsHarmonicAt f x) : ContDiffAt ℝ ∞ f x :=
  h.contDiffAt

theorem partialDeriv_harm [CompleteSpace E]
    {f : R3 → E} (h : IsHarmonicAt f x) (i : Fin 3) : IsHarmonicAt (partialDeriv i f) x :=
  h.fderiv_harm.map (ContinuousLinearMap.apply ℝ E (unitVec i))

end IsHarmonicAt

namespace IsPotentialAt

class Basic : Prop where
  congr {v w : R3 → R3} {x} (h : IsPotentialAt v x) (he : w =ᶠ[𝓝 x] v) : IsPotentialAt w x
  const (a x : R3) : IsPotentialAt (fun _ => a) x
  add {v w : R3 → R3} {x} (h : IsPotentialAt v x) (h' : IsPotentialAt w x) :
    IsPotentialAt (fun y => v y + w y) x
  smul {v : R3 → R3} {x} (h : IsPotentialAt v x) (a : ℝ) : IsPotentialAt (fun y => a • v y) x
  rescale {v : R3 → R3} {x p : R3} {r : ℝ} (h : IsPotentialAt v (p + r • x)) :
    IsPotentialAt (fun y => v (p + r • y)) x
  harm {v : R3 → R3} {x} (h : IsPotentialAt v x) : IsHarmonicAt v x
  exists_harm {v : R3 → R3} {x} (h : IsPotentialAt v x) :
    ∃ f : R3 → ℝ, IsHarmonicAt f x ∧ grad f =ᶠ[𝓝 x] v

export Basic (congr const add smul rescale harm exists_harm)

variable [Basic]

theorem sub {v w : R3 → R3} (h : IsPotentialAt v x) (h' : IsPotentialAt w x) :
    IsPotentialAt (fun y => v y - w y) x := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (h'.smul (-1))

theorem comp_add_left {v : R3 → R3} {p} (h : IsPotentialAt v (p + x)) :
    IsPotentialAt (fun y => v (p + y)) x := by
  have h' : IsPotentialAt v (p + (1 : ℝ) • x) := by simpa
  simpa using h'.rescale

theorem comp_smul {v : R3 → R3} {r : ℝ} (h : IsPotentialAt v (r • x)) :
    IsPotentialAt (fun y => v (r • y)) x := by
  have h' : IsPotentialAt v (0 + r • x) := by simpa
  simpa using h'.rescale

theorem contDiffAt [IsHarmonicAt.Basic] {v : R3 → R3}
    (h : IsPotentialAt v x) {n : ℕ∞ω} : ContDiffAt ℝ n v x :=
  h.harm.contDiffAt

end IsPotentialAt

theorem IsHarmonicOn.analytic [IsHarmonicAt.Basic] [CompleteSpace E] {f : R3 → E} {s}
    (h : IsHarmonicOn f s) : AnalyticOnNhd ℝ f s :=
  fun x hx => (h x hx).analytic

theorem IsPotentialOn.harm [IsPotentialAt.Basic] {v : R3 → R3} {s} (h : IsPotentialOn v s) :
    IsHarmonicOn v s :=
  fun x hx => (h x hx).harm

/-! ## Analytic estimates on interior balls -/

structure HarmInteriorBound (C : ℝ) : Prop where
  one_le : 1 ≤ C
  center {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : R3 → E} {p : R3} {r A : ℝ} (hr : 0 < r) (hf : IsHarmonicOn f (ball p r))
      (hb : ∀ x ∈ ball p r, ‖f x‖ ≤ A) (k : ℕ) :
    JetBoundAt k 1 (r / C) f p (2 * A)

/-- Universal constant in harmonic interior bounds. -/
def harmC : ℝ := Classical.epsilon HarmInteriorBound

class HarmInterior : Prop where
  bound : HarmInteriorBound harmC

theorem harmC_pos [HarmInterior] : 0 < harmC := zero_lt_one.trans_le HarmInterior.bound.one_le

theorem IsHarmonicOn.interior_bound [HarmInterior] [CompleteSpace E] {f : R3 → E} {p : R3} {r A : ℝ}
    (hf : IsHarmonicOn f (ball p r)) (hr : 0 < r) (hb : ∀ x ∈ ball p r, ‖f x‖ ≤ A) (k : ℕ) :
    JetBoundAt k 1 (r / harmC) f p (2 * A) :=
  HarmInterior.bound.center hr hf hb k

/-- Analytic radius is controlled by the margin `s`. -/
theorem IsHarmonicOn.interior_ball [HarmInterior] [CompleteSpace E] {f : R3 → E} {r A : ℝ}
    (hf : IsHarmonicOn f (ball x r)) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ A)
    {s t : ℝ} (hs : 0 < s) (hst : s + t ≤ r) (k : ℕ) :
    JetBoundOn k 1 (s / harmC) f (closedBall x t) (2 * A) := by
  intro y hy
  have hsub : ball y s ⊆ ball x r := ball_subset_ball' (by
    rw [mem_closedBall] at hy
    linarith)
  exact HarmInterior.bound.center hs (fun z hz => hf z (hsub hz)) (fun z hz => hb z (hsub hz)) k

end

theorem HarmInterior.fixed_radius [HarmInterior] (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : R3 → E} {p : R3} {A : ℝ}, IsHarmonicOn f (ball p r) →
      (∀ x ∈ ball p r, ‖f x‖ ≤ A) → JetBoundAt k 1 1 f p (C * A) := by
  let a := max 1 (r / harmC)⁻¹
  have ha : 1 ≤ a := le_max_left _ _
  refine ⟨a ^ k * 2, by positivity, ?_⟩
  intro E _ _ _ f p A hf hb
  rw [mul_assoc]
  apply ((hf.interior_bound hr hb k).scale ha).shrink
  exact (div_le_iff₀ (div_pos hr harmC_pos)).mp (by rw [one_div]; exact le_max_right _ _)

namespace IsHarmonicOn

class Principles : Prop where
  liouville {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : R3 → E} (hf : IsHarmonicOn f univ) {A : ℝ} (hb : ∀ x, ‖f x‖ ≤ A) (x y : R3) :
    f x = f y
  maximum {f : R3 → ℝ} {s : Set R3} {A : ℝ}
      (hf : IsHarmonicOn f (interior s)) (hs : IsCompact s) (hc : ContinuousOn f s)
      (hb : ∀ x ∈ frontier s, f x ≤ A) : ∀ x ∈ s, f x ≤ A

export Principles (liouville maximum)

end IsHarmonicOn

/-! ## Homogeneous pieces -/

namespace Solid

class Regular : Prop where
  harm_eval {k} (m : Solid k) (x) : IsHarmonicAt m.eval x
  grad_eval {k} (m : Solid (k + 1)) : VectorCalculus.grad m.eval = m.grad
  deriv_eval {k} (m : Solid k) (x) :
    iteratedFDeriv ℝ k m.eval x = (k.factorial : ℝ) • m.tensor

class Exterior : Prop where
  harm_outer {k} (m : Solid k) {x} (hx : x ≠ 0) : IsHarmonicAt m.outer x
  grad_outer {k} (m : Solid (k + 1)) {x} (hx : x ≠ 0) :
    VectorCalculus.grad m.outer x = m.outerGrad x

export Regular (harm_eval grad_eval deriv_eval)
export Exterior (harm_outer grad_outer)

theorem pot_grad [Regular] [IsHarmonicAt.Basic] {k} (m : Solid (k + 1)) (x) :
    IsPotentialAt m.grad x := by
  rw [← grad_eval]
  exact (m.harm_eval x).grad_pot

theorem pot_outerGrad [Exterior] [IsHarmonicAt.Basic] [IsPotentialAt.Basic]
    {k} (m : Solid (k + 1)) {x} (hx : x ≠ 0) : IsPotentialAt m.outerGrad x := by
  apply (m.harm_outer hx).grad_pot.congr
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact (m.grad_outer hy).symm

end Solid

/-! ## Scalar and velocity jets -/

/-- Smooth operators with polynomial bounds after scaling to any large radius. -/
def HarmProof.PolyJet {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (d : ℕ) (f : E → F) : Prop :=
  ∀ k, ∃ C : ℝ, 0 < C ∧ ∀ R x, max 1 ‖x‖ ≤ R → JetBoundAt k 1 R f x (C * R ^ d)

namespace VJet

class Regular : Prop where
  pot_eval {d} (j : VJet d) (x) : IsPotentialAt j.eval x
  contDiff_evalL (d) : ContDiff ℝ ω (evalL (d := d))
  high_deriv_eval {d} (j : VJet d) {k} (h : d < k) :
    iteratedFDeriv ℝ k j.eval = 0
  harm_potential {d} (j : VJet d) (x) : IsHarmonicAt j.potential x
  grad_potential {d} (j : VJet d) : grad j.potential = j.eval
  high_deriv_potential {d} (j : VJet d) {k} (h : d + 1 < k) :
    iteratedFDeriv ℝ k j.potential = 0
  ofScalar_tensor (d) {f : R3 → ℝ} {p} (h : IsHarmonicAt f p) (i : Fin (d + 1)) :
    (ofScalar d f p i).tensor =
      ((i.1 + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (i.1 + 1) f p
  taylor_grad (d : ℕ) {f : R3 → ℝ} {p} (h : IsHarmonicAt f p) :
    taylor d (grad f) p = ofScalar d f p
  deriv_taylor (d) {v : R3 → R3} {p} (h : IsPotentialAt v p) {k} (hk : k ≤ d) :
    iteratedFDeriv ℝ k (taylor d v p).eval 0 = iteratedFDeriv ℝ k v p
  taylor_eval {d} (j : VJet d) (e : ℕ) : taylor e j.eval 0 = cut e j

class Exterior : Prop where
  harm_outerPotential {d} (j : VJet d) {x} (hx : x ≠ 0) : IsHarmonicAt j.outerPotential x
  grad_outerPotential {d} (j : VJet d) {x} (hx : x ≠ 0) :
    grad j.outerPotential x = j.outer x
  pot_outer {d} (j : VJet d) {x} (hx : x ≠ 0) : IsPotentialAt j.outer x
  contDiffAt_outerL (d) {x} (hx : x ≠ 0) : ContDiffAt ℝ ω (outerL (d := d)) x

export Regular (pot_eval contDiff_evalL high_deriv_eval harm_potential grad_potential
  high_deriv_potential ofScalar_tensor taylor_grad deriv_taylor taylor_eval)
export Exterior (harm_outerPotential grad_outerPotential pot_outer contDiffAt_outerL)

theorem eval_injective [Regular] (d : ℕ) : Function.Injective (eval (d := d)) := by
  intro j k h
  have := congrArg (fun f => taylor d f 0) h
  simpa [taylor_eval] using this

class Translation : Prop where
  eval_taylor_of_high (d) {v : R3 → R3} (hv : IsPotentialOn v univ)
      (hz : iteratedFDeriv ℝ (d + 1) v = 0) (p x) :
    (taylor d v p).eval x = v (p + x)
  eval_translate {d} (j : VJet d) (p x) : (translate p j).eval x = j.eval (p + x)
  contDiff_translate (d) : ContDiff ℝ ω (translate (d := d))
  poly_translate (d) : HarmProof.PolyJet d (translate (d := d))
  /-- Finite Taylor tail. -/
  taylor_tail (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : R3 → R3} {p : R3} {r s A : ℝ},
      0 < s → s ≤ r / 2 → IsPotentialOn v (ball p r) → (∀ x ∈ ball p r, ‖v x‖ ≤ A) →
      ∀ x ∈ closedBall 0 s, ‖v (p + x) - (taylor d v p).eval x‖ ≤ C * A * (s / r) ^ (d + 1)

export Translation (eval_taylor_of_high eval_translate contDiff_translate poly_translate
  taylor_tail)

theorem translate_bound [Translation] (d) : ∃ C : ℝ, 0 < C ∧ ∀ p,
    ‖translate (d := d) p‖ ≤ C * (max 1 ‖p‖) ^ d := by
  obtain ⟨C, hC, h⟩ := poly_translate d 0
  exact ⟨C, hC, fun p => (h _ p le_rfl).norm_le⟩

end VJet

/-! ## Scalar expansion (including constants) -/

/-- Harmonic polynomials through degree `d + 1`. -/
abbrev HPoly (d : ℕ) := ℝ × VJet d

namespace HPoly

section
variable {d e : ℕ}

def evalL (x : R3) : HPoly d →L[ℝ] ℝ :=
  .fst .. + (VJet.potentialL x).comp (.snd ..)

def eval (j : HPoly d) (x : R3) : ℝ := evalL x j

def grad : HPoly d →L[ℝ] VJet d := .snd ..

def taylor (d : ℕ) (f : R3 → ℝ) (p : R3) : HPoly d :=
  (f p, VJet.ofScalar d f p)

/-- Truncate or pad with zeros. -/
def cut (e : ℕ) : HPoly d →L[ℝ] HPoly e :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (VJet.cut e)

theorem eval_cut (j : HPoly d) (h : d ≤ e) : (j.cut e).eval = j.eval := by
  funext x
  exact congrArg (j.1 + ·) (congrFun (j.2.potential_cut h) x)

theorem harm_eval [IsHarmonicAt.Basic] [VJet.Regular] (j : HPoly d) (x) : IsHarmonicAt j.eval x :=
  (IsHarmonicAt.const j.1 x).add (j.2.harm_potential x)

end

class Expansion : Prop where
  grad_eval {k} (j : HPoly k) : VectorCalculus.grad j.eval = (grad j).eval
  contDiff_evalL (d) : ContDiff ℝ ω (evalL (d := d))
  eval_taylor_of_high (d) {f : R3 → ℝ} (hf : IsHarmonicOn f univ)
      (hz : iteratedFDeriv ℝ (d + 2) f = 0) (p x) :
    (taylor d f p).eval x = f (p + x)
  taylor_tendsto {f : R3 → ℝ} {p} {r : ℝ} (hr : 0 < r) (hf : IsHarmonicOn f (ball p r)) :
    TendstoUniformlyOn (fun d => (taylor d f p).eval) (fun x => f (p + x)) atTop
      (closedBall 0 (r / (8 * harmC)))

export Expansion (grad_eval contDiff_evalL eval_taylor_of_high taylor_tendsto)

end HPoly

/-- Harmonic function theory and regular and exterior jets. -/
class HarmTheory : Prop where
  harmBasic : IsHarmonicAt.Basic
  potBasic : IsPotentialAt.Basic
  interior : HarmInterior
  principles : IsHarmonicOn.Principles
  solidRegular : Solid.Regular
  solidExterior : Solid.Exterior
  velocity : VJet.Regular
  velocityExterior : VJet.Exterior
  translation : VJet.Translation
  expansion : HPoly.Expansion

namespace HarmTheory

attribute [instance] harmBasic potBasic interior principles solidRegular solidExterior
  velocity velocityExterior translation expansion

end HarmTheory

end SolidHarmonic

end

end OAI.Analysis.Harmonic
